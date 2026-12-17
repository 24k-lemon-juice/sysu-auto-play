// ==UserScript==
// @name         SYSU LMS 课件自动连播
// @namespace    local.sysu-autoplay
// @version      1.7.2
// @description  中山大学 LMS 视频课件自动连播：换账号自动清空上个账号的本机数据并从服务器重新同步 + 按课程隔离的列表(可排除非必修项) + 自动播放/跳转 + 扫描真实进度 + 后台防暂停/防冻结 + 影子心跳 + 同时观看弹窗自动处理。支持油猴/脚本猫。
// @match        https://lms.sysu.edu.cn/*
// @exclude      https://lms.sysu.edu.cn/mod/*/attempt.php*
// @run-at       document-idle
// @grant        none
// ==/UserScript==

(function () {
  'use strict';

  /* ================= 基本防护 ================= */
  if (window.top !== window.self) return; // 不在 iframe 中运行
  if (!/(^|\.)sysu\.edu\.cn$/i.test(location.hostname)) {
    console.warn('[SYSU连播] 非 SYSU 站点，脚本未启动');
    return;
  }
  if (window.__SYSU_AUTO_PLAY__) { console.warn('[SYSU连播] 已有一个实例在运行'); return; }
  window.__SYSU_AUTO_PLAY__ = '1.7.2';

  /* ================= 状态 ================= */
  // 本地数据按账号隔离：换账号登录自动是干净的一套数据
  function detectUid() {
    try {
      if (window.playerdata && window.playerdata.userid) {
        sessionStorage.setItem('sap-uid', String(playerdata.userid));
        return String(playerdata.userid);
      }
    } catch (e) {}
    try { const u = sessionStorage.getItem('sap-uid'); if (u) return u; } catch (e) {}
    return 'anon';
  }
  const CUR_UID = detectUid();
  const LS_KEY = 'sysu-auto-play:v1:u' + CUR_UID;
  // 策略：当前账号独占本地存储。其他账号/旧版本的数据直接删除，需要时从服务器扫描重建
  try {
    const removed = [];
    Object.keys(localStorage).forEach(k => {
      if (k === 'sysu-auto-play:v1' || (k.indexOf('sysu-auto-play:v1:u') === 0 && k !== LS_KEY)) {
        localStorage.removeItem(k);
        removed.push(k);
      }
    });
    if (removed.length) log('已清除上个账号/旧版本的数据（' + removed.length + ' 项），将从服务器重新同步');
  } catch (e) {}
  const SS_KEY = 'sap-running';  // 连播开关存 sessionStorage：跳转新页面后自动恢复
  const TICK_MS = 5000;          // 主循环间隔
  const STALL_TICKS = 6;         // 连续 6 次(约30s)播放进度无变化判定卡死

  let needRescan = false;      // 账号切换后为 true：拿到课程列表后自动扫描服务器进度重建
  let S = loadState();         // { done:{id:1}, prog:{id:pct}, plan:[...]|null }
  let running = false;
  let timer = null;
  let lastProbe = null;
  let stallKey = null, stallN = 0;
  let counterKey = null, counterStill = 0, counterWarned = false; // 计数器停滞检测
  let navLockUntil = 0;
  const logs = [];

  /* ================= 反"切后台暂停"检测 =================
     平台普遍用 visibilitychange / blur / document.hidden 检测切后台并暂停视频。
     三重防护：
     1. 伪造 document.hidden / visibilityState / hasFocus —— 轮询类检测永远看到"前台"
     2. 拦截 HTMLMediaElement.prototype.pause —— 页面调暂停被无视（仅连播运行时）
     3. 过滤之后注册的 visibility/blur/focus 类监听器 —— 新检测装不上 */
  try {
    Object.defineProperty(document, 'hidden', { configurable: true, get: () => false });
    Object.defineProperty(document, 'visibilityState', { configurable: true, get: () => 'visible' });
    Object.defineProperty(document, 'onvisibilitychange', { configurable: true, set: () => {}, get: () => null });
    document.hasFocus = () => true;
  } catch (e) {}

  const _origPause = HTMLMediaElement.prototype.pause;
  HTMLMediaElement.prototype.pause = function () {
    if (running) { console.log('[SYSU连播] 已拦截页面的暂停调用'); return; }
    return _origPause.apply(this, arguments);
  };

  const _origAEL = EventTarget.prototype.addEventListener;
  const BLOCKED_EVENTS = /^(visibilitychange|webkitvisibilitychange|mozvisibilitychange|blur|focus|focusin|focusout|pagehide|pageshow|freeze|resume)$/i;
  EventTarget.prototype.addEventListener = function (type, listener, options) {
    if (BLOCKED_EVENTS.test(String(type))) {
      console.log('[SYSU连播] 已拦截页面注册事件: ' + type);
      return;
    }
    return _origAEL.call(this, type, listener, options);
  };

  /* ---- 拦截 alert 弹窗：平台弹"禁止同时观看"等对话框会卡死页面 JS，
     全部改为记录到面板日志，绝不阻塞 ---- */
  try {
    window.alert = function (msg) { console.log('[SYSU连播] 拦截弹窗:', msg); if (typeof log === 'function') log('ℹ️ 拦截弹窗: ' + String(msg).slice(0, 50)); };
  } catch (e) {}

  /* ---- 嗅探页面自己上传进度时用的 unique ID（闭包里拿不到，只能抓包）。
     代传进度必须沿用页面自己的 ID，用新 ID 会触发"同时观看"反作弊（实测） ---- */
  let pageUnique = null, pageFsResId = null, lastPageUploadTs = 0;
  function sniffBody(body) {
    try {
      const s = String(body || '');
      if (s.indexOf('mod_fsresource_set_time') >= 0) {
        const m = s.match(/"unique"\s*:\s*"([^"]+)"/);
        const f = s.match(/"fsresourceid"\s*:\s*(\d+)/);
        if (m) { pageUnique = m[1]; lastPageUploadTs = Date.now(); }
        if (f) pageFsResId = +f[1];
      }
    } catch (e) {}
  }
  try {
    const _sb = navigator.sendBeacon.bind(navigator);
    navigator.sendBeacon = function (url, data) { sniffBody(data); return _sb(url, data); };
  } catch (e) {}
  try {
    const _xsend = XMLHttpRequest.prototype.send;
    XMLHttpRequest.prototype.send = function (body) { sniffBody(body); return _xsend.call(this, body); };
  } catch (e) {}

  /* ================= 元素级暂停拦截 =================
     页面/播放器可能提前保存了 pause 引用(bind 后不再走原型)，
     所以给每个 <video> 元素实例直接覆盖 pause 方法，双保险 */
  function armorVideo(v) {
    if (!v || v.nodeName !== 'VIDEO' || v.__sapArmored) return;
    try {
      Object.defineProperty(v, 'pause', {
        configurable: true,
        value: function () {
          if (running) { console.log('[SYSU连播] 拦截元素级 pause'); return; }
          return _origPause.apply(this, arguments);
        }
      });
      v.__sapArmored = true;
    } catch (e) {}
  }
  document.querySelectorAll('video').forEach(armorVideo);
  new MutationObserver(ms => {
    for (const m of ms) for (const nd of m.addedNodes) {
      if (nd.nodeType !== 1) continue;
      if (nd.nodeName === 'VIDEO') armorVideo(nd);
      if (nd.querySelectorAll) nd.querySelectorAll('video').forEach(armorVideo);
    }
  }).observe(document.documentElement, { childList: true, subtree: true });

  /* ================= 无声保活音频 =================
     Chrome 会对隐藏标签页重度节流并在约5分钟后冻结整个标签页，
     但"正在播放音频(未静音+音量>0)"的标签页可豁免。
     循环播放 1 秒静音 WAV(有声音轨、不静音)，让 Chrome 认为本页在播放音频。
     注意: 有声无声音量开到 1 人也听不到，因为采样值本身就是静音 */
  let hum = null, humUrl = null;
  function makeSilenceWavUrl() {
    const sr = 8000, n = sr; // 1 秒 8bit 单声道
    const buf = new ArrayBuffer(44 + n);
    const dv = new DataView(buf);
    const ws = (o, s) => { for (let i = 0; i < s.length; i++) dv.setUint8(o + i, s.charCodeAt(i)); };
    ws(0, 'RIFF'); dv.setUint32(4, 36 + n, true); ws(8, 'WAVE'); ws(12, 'fmt ');
    dv.setUint32(16, 16, true); dv.setUint16(20, 1, true); dv.setUint16(22, 1, true);
    dv.setUint32(24, sr, true); dv.setUint32(28, sr, true);
    dv.setUint16(32, 1, true); dv.setUint16(34, 8, true);
    ws(36, 'data'); dv.setUint32(40, n, true);
    for (let i = 0; i < n; i++) dv.setUint8(44 + i, 128); // 8bit 静音中值
    return URL.createObjectURL(new Blob([buf], { type: 'audio/wav' }));
  }
  function startHum() {
    if (!hum) {
      try {
        humUrl = makeSilenceWavUrl();
        hum = new Audio(humUrl);
        hum.loop = true;
        hum.volume = 1;
      } catch (e) { hum = null; return; }
    }
    if (hum.paused) {
      const p = hum.play();
      if (p && p.catch) p.catch(() => {
        // 自动恢复(无用户手势)时浏览器可能拒绝有声自动播放 → 退化为静音循环，等下次点击再升级
        hum.muted = true;
        hum.play().catch(() => {});
      });
    }
  }
  function stopHum() {
    if (hum) { try { hum.pause(); } catch (e) {} hum = null; }
    if (humUrl) { URL.revokeObjectURL(humUrl); humUrl = null; }
  }
  // 用户一旦在页面任意处点击，就把保活音频升级回"可闻"状态
  document.addEventListener('click', () => {
    if (hum && hum.muted) { hum.muted = false; hum.play().catch(() => {}); }
  }, true);

  /* ================= 影子心跳（后台代传观看进度） =================
     播放器靠 setInterval(250ms) 累计观看时长、每15s 上传到 /lib/ajax/service.php；
     标签页隐藏后 Chrome 把 250ms 定时器压到 1s(增速变1/4)，隐藏5分钟后所有定时器压到1次/分，
     观看时长几乎停涨 → 视频照播但计数器停摆。
     这里用不被节流的 timeupdate 心跳驱动，在页面真实处于后台时代为上传同样的报文。
     若服务器返回 tostop（同时观看检测）则自动停用这个功能。 */
  const realHidden = (() => {
    try {
      const d = Object.getOwnPropertyDescriptor(Document.prototype, 'hidden');
      return (d && d.get) ? d.get.bind(document) : () => false;
    } catch (e) { return () => false; }
  })();
  let shadowAccMs = 0, shadowLastTs = 0, shadowBusy = false;
  let shadowOff = false, shadowLastUpload = 0, lastServerTotalSec = 0;
  try { if (sessionStorage.getItem('sap-shadow-off') === '1') shadowOff = true; } catch (e) {}

  function shadowTick() {
    if (!running || shadowOff) { shadowLastTs = 0; return; }
    const v = document.querySelector('video');
    if (!v || v.paused || !v.duration) return;
    // 只在真实后台、且页面自己的心跳饿死时，按真实经过时间接管代传（不伪造时长）
    if (!realHidden()) { shadowLastTs = 0; return; }
    const now = Date.now();
    if (shadowLastTs) shadowAccMs += now - shadowLastTs;
    shadowLastTs = now;
    if (shadowAccMs < 15000 || shadowBusy) return;
    if (!pageUnique) return; // 必须沿用页面自己的ID，没抓到就憋着
    if (now - lastPageUploadTs < 45000) { shadowAccMs = 0; return; } // 页面自己心跳还活着，不抢
    const pd = window.playerdata;
    const fsid = (pd && pd.fsresourceid) || pageFsResId;
    if (!pd || !pd.sesskey || !fsid) return;
    const nowpoint = Math.floor(v.currentTime * 1000);
    const durMs = Math.floor(v.duration * 1000);
    let finish = 0, progress = 0;
    if (nowpoint + 250 >= durMs) { finish = 1; progress = 100; }
    else progress = Number(((nowpoint / durMs) * 100).toFixed(2));
    const timeSec = Math.max(1, Math.round(shadowAccMs / 1000));
    shadowAccMs = 0; shadowBusy = true;
    // 服务器累计时长已覆盖全长时也报 finish，让平台及时标记完成
    if (!finish && lastServerTotalSec > 0 && (lastServerTotalSec + timeSec) * 1000 >= durMs) finish = 1;
    if (finish) progress = 100;
    fetch(pd.siteUrl + '/lib/ajax/service.php?timestamp=' + now + '&sesskey=' + encodeURIComponent(pd.sesskey), {
      method: 'POST',
      credentials: 'same-origin',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify([{
        index: 0,
        methodname: 'mod_fsresource_set_time',
        args: { fsresourceid: fsid, time: timeSec, finish: finish, progress: progress, unique: pageUnique }
      }])
    }).then(r => r.json()).then(resp => {
      shadowBusy = false; shadowLastUpload = Date.now();
      const d = resp && resp[0] && resp[0].data;
      if (d && d.status) {
        if (d.totaltime != null) lastServerTotalSec = parseFloat(d.totaltime) || lastServerTotalSec;
        try { // 把服务器返回的真实进度写回页面显示
          const n1 = document.querySelector('.num-bfjd span'); if (n1 && d.progress != null) n1.textContent = d.progress;
          const n2 = document.querySelector('.num-gksc span'); if (n2 && d.totaltime != null) n2.textContent = d.totaltime;
          const t3 = document.querySelector('.tips span.tips-completion'); if (t3 && d.completion != null) t3.textContent = d.completion;
        } catch (e) {}
        if (d.warnings && d.warnings[0] && d.warnings[0].warningcode === 'tostop') {
          shadowOff = true;
          try { sessionStorage.setItem('sap-shadow-off', '1'); } catch (e) {}
          log('⚠️ 服务器拒绝代传进度(疑似同时观看检测)，已停用影子心跳，由页面自己上传');
        } else {
          log('☁️ 后台代传进度 ' + progress + '%（+' + timeSec + 's）');
        }
      } else {
        const msg = (d && d.warnings && d.warnings[0]) ? d.warnings[0].message : '未知原因';
        log('⚠️ 进度代传被拒：' + msg);
        shadowAccMs += timeSec * 1000; // 失败累回，下次补传
      }
    }).catch(() => { shadowBusy = false; shadowAccMs += timeSec * 1000; });
  }

  function freshState() { return { done: {}, prog: {}, plan: null, plans: {}, planCourse: null, skip: {} }; }

  function loadState() {
    try {
      const s = JSON.parse(localStorage.getItem(LS_KEY));
      if (s && typeof s === 'object') {
        if (!s.uid || s.uid !== CUR_UID) {
          log('本地数据不属于当前账号，已清空，将从服务器重新同步');
          needRescan = true;
          return freshState();
        }
        return Object.assign(freshState(), s);
      }
    } catch (e) {}
    return freshState();
  }
  function save() { try { localStorage.setItem(LS_KEY, JSON.stringify(Object.assign({}, S, { uid: CUR_UID }))); } catch (e) {} }
  function log(msg) {
    logs.push(new Date().toLocaleTimeString() + '  ' + msg);
    if (logs.length > 6) logs.shift();
    renderLog();
    console.log('[SYSU连播]', msg);
  }

  /* ================= 页面探测 ================= */
  function lastNum(txt) {
    const m = String(txt || '').replace(/,/g, '').match(/\d+(?:\.\d+)?/g);
    return m ? parseFloat(m[m.length - 1]) : null;
  }
  function probe() {
    const v = document.querySelector('video');
    const numEl = document.querySelector('.num-bfjd');
    const watchP = Array.from(document.querySelectorAll('p.title')).find(p => p.textContent.includes('观看时长'));
    const st = document.body.innerText.match(/当前状态为\s*(\S+)/);
    const idm = location.href.match(/id=(\d+)/);
    return {
      url: location.href,
      id: idm ? +idm[1] : null,
      title: document.title,
      hasVideo: !!v,
      paused: v ? v.paused : null,
      ct: v ? v.currentTime : null,
      dur: v ? v.duration : null,
      progress: numEl ? (parseFloat(numEl.textContent) || 0) : null,
      watch: watchP ? lastNum(watchP.parentElement.textContent) : null,
      status: st ? st[1] : null,
    };
  }

  // 当前课程 ID：优先取页面 URL（课程主页），其次面包屑
  function currentCourseId() {
    const m = location.href.match(/course\/view\.php\?id=(\d+)/);
    if (m) return +m[1];
    const links = Array.from(document.querySelectorAll('.breadcrumb a[href*="course/view.php?id="], #page-navbar a[href*="course/view.php?id="]'));
    for (let i = links.length - 1; i >= 0; i--) {
      const mm = links[i].href.match(/course\/view\.php\?id=(\d+)/);
      if (mm) return +mm[1];
    }
    return null;
  }

  // 从课程页面的下拉菜单拉取课件列表。
  // 页面可能有多个含链接的 select（甚至别的课程的），优先选"包含当前课件ID"的那个
  function getPlan() {
    const curIdm = location.href.match(/id=(\d+)/);
    const curId = curIdm ? curIdm[1] : null;
    const cands = Array.from(document.querySelectorAll('select')).map(s => {
      const items = Array.from(s.options).map(o => {
        const m = (o.value || '').match(/\/mod\/(\w+)\/view\.php\?id=(\d+)/);
        return m ? { id: +m[2], type: m[1], url: new URL(o.value, location.origin).href, title: o.textContent.trim() } : null;
      }).filter(Boolean);
      return items.length ? items : null;
    }).filter(Boolean);
    if (!cands.length) return null;
    if (curId) {
      const hit = cands.find(items => items.some(it => String(it.id) === curId));
      if (hit) return hit;
    }
    cands.sort((a, b) => b.filter(i => i.type === 'fsresource').length - a.filter(i => i.type === 'fsresource').length);
    return cands[0];
  }

  /* ================= 扫描服务器真实进度 =================
     完成记录只存在本机 localStorage，手动看过的/换浏览器看的都看不到。
     每个课件页的 HTML 里都有真实进度(.num-bfjd 百分比 / 当前状态为 已完成)，
     并发抓取全部课件页解析合并，即可恢复"上次做到哪"。 */
  let scanning = false, scanDone = 0, scanTotal = 0, stopScan = false;
  async function scanAll() {
    if (!S.plan || !S.plan.length) { log('没有课程列表，请先进入课程页面'); return; }
    if (scanning) return;
    const vids = S.plan.filter(it => it.type === 'fsresource');
    if (!vids.length) return;
    scanning = true; stopScan = false; scanDone = 0; scanTotal = vids.length;
    log('🔍 扫描 ' + vids.length + ' 个课件的真实进度…');
    renderBtnState(); render(lastProbe, false);
    const queue = vids.slice();
    async function worker() {
      while (queue.length && !stopScan) {
        const it = queue.shift();
        try {
          const ctl = new AbortController();
          const to = setTimeout(() => ctl.abort(), 10000);
          const r = await fetch(it.url, { credentials: 'same-origin', signal: ctl.signal });
          clearTimeout(to);
          const doc = new DOMParser().parseFromString(await r.text(), 'text/html');
          const numEl = doc.querySelector('.num-bfjd');
          const stm = (doc.body && doc.body.textContent.match(/当前状态为\s*(\S+)/)) || null;
          const prog = numEl ? (parseFloat(numEl.textContent) || 0) : null;
          if (prog != null) S.prog[it.id] = prog;
          if ((prog != null && prog >= 99.9) || (stm && stm[1] === '已完成')) S.done[it.id] = 1;
        } catch (e) {}
        scanDone++;
        if (scanDone % 5 === 0) { save(); render(lastProbe, false); }
        await new Promise(r => setTimeout(r, 250));
      }
    }
    await Promise.all([worker(), worker(), worker()]);
    scanning = false;
    save(); renderBtnState(); render(lastProbe, false);
    log('🔍 扫描完成，当前已完成 ' + Object.keys(S.done).length + ' 个');
  }

  /* ================= 导航 ================= */
  function goTo(it) {
    if (Date.now() < navLockUntil) return;
    navLockUntil = Date.now() + 8000;
    let u = it.url;
    if (it.type === 'fsresource' && !/[?&]forceview=1/.test(u)) u += (u.includes('?') ? '&' : '?') + 'forceview=1';
    log('跳转 → ' + it.title);
    location.href = u;
  }
  function nextIncomplete(curId) {
    if (!S.plan) return null;
    const vids = S.plan.filter(it => it.type === 'fsresource' && !S.skip[it.id]); // 只自动播放视频课件，跳过被排除项
    if (!vids.length) return null;
    const idx = vids.findIndex(it => it.id === curId);
    if (idx >= 0) {
      const after = vids.slice(idx + 1).find(it => !S.done[it.id]);
      if (after) return after;
    }
    return vids.find(it => !S.done[it.id]) || null; // 从头找（含回卷）
  }

  /* ================= 主循环 ================= */
  function tick() {
    let p;
    try { p = probe(); } catch (e) { return; }
    lastProbe = p;
    if (p.id != null && p.progress != null) S.prog[p.id] = p.progress;

    const doneNow = (p.progress != null && p.progress >= 99.9) || p.status === '已完成';
    if (p.id != null && doneNow && !S.done[p.id]) { S.done[p.id] = 1; save(); }

    // 课程感知的列表管理：抓到目录就刷新本课缓存；抓不到就从缓存恢复本课列表
    const cc = currentCourseId();
    const plan = getPlan();
    if (plan) {
      S.plan = plan;
      if (cc) { S.planCourse = cc; S.plans = S.plans || {}; S.plans[cc] = plan; }
      save();
    } else if (cc && S.plans && S.plans[cc] && S.planCourse !== cc) {
      S.plan = S.plans[cc]; S.planCourse = cc; save();
    }
    // 课程不匹配（列表是别的课的）→ 禁止自动跳转，防止跑到别的课程里去
    const planMismatch = !!(cc && S.planCourse && cc !== S.planCourse);

    // 账号切换/本地数据被清空后：一旦拿到课程列表，自动从服务器扫描重建进度
    if (needRescan && S.plan && S.plan.length && !scanning) { needRescan = false; scanAll(); }

    render(p, doneNow);
    if (!running) return;

    // 自动叉掉"禁止同时观看多个视频"提示条（弹窗本体已被 alert 拦截，不会卡住页面）
    try {
      const banners = Array.from(document.querySelectorAll('#user-notifications .alert, .alert-warning, [role="alert"]'));
      for (const b of banners) {
        if (/同时观看|多个视频/.test(b.textContent)) {
          const c = b.querySelector('.close, button');
          if (c) c.click(); else b.remove();
          log('🚫 检测到"同时观看"警告，已自动叉掉并恢复播放');
        }
      }
    } catch (e) {}

    const target = p.id != null && S.plan ? S.plan.find(it => it.id === p.id) : null;

    if (doneNow) {
      const nxt = nextIncomplete(p.id);
      if (nxt && !planMismatch) { goTo(nxt); }
      else if (nxt && planMismatch) { log('⚠️ 列表属于别的课程，已暂停自动跳转'); }
      else if (S.plan && S.plan.some(it => it.type === 'fsresource')) {
        stop(); log('🎉 全部视频课件已完成');
      }
      return;
    }

    if (document.readyState !== 'complete') return; // 页面还没加载完

    if (performance.now() < 15000) {
      // 播放器初始化需要时间，页面打开 15 秒内不要因为"没看到 video"就跳走
      const nxt0 = nextIncomplete(p.id);
      if (nxt0 && p.id != null && target && target.type === 'fsresource') return;
    }

    if (p.hasVideo) {
      keepAlive();
      // 计数器停滞检测：视频在播放，但 进度%/观看时长 长时间不涨 → 站点在掐后台心跳
      const ckey = (p.progress || 0) + '|' + (p.watch || 0);
      if (ckey === counterKey) {
        counterStill++;
        if (counterStill >= 12 && !counterWarned) {
          counterWarned = true;
          log('⚠️ 计数器约60秒未增长：站点可能限制了后台计时(切回该标签页可恢复)');
        }
      } else { counterStill = 0; counterKey = ckey; counterWarned = false; }
      // 卡死检测：currentTime 与观看时长都不动 → 刷新
      const key = Math.round((p.ct || 0) * 10) + '|' + (p.watch || 0);
      if (key === stallKey) stallN++; else { stallN = 0; stallKey = key; }
      if (stallN >= STALL_TICKS) {
        stallN = 0; stallKey = null;
        log('进度卡住，刷新本页');
        location.reload();
      }
      return;
    }

    // 非视频页：讨论/作业/测验等 → 自动跳过，找下一个未完成课件
    if (target && target.type !== 'fsresource') {
      const nxt = nextIncomplete(p.id);
      if (nxt && !planMismatch) goTo(nxt);
      return;
    }
    // 视频课件页但没渲染出 video（或为课程主页）→ 去第一个未完成课件
    const nxt = nextIncomplete(p.id);
    if (nxt && !planMismatch) goTo(nxt);
    else if (!nxt && S.plan) { stop(); log('🎉 全部视频课件已完成'); }
  }

  function keepAlive() {
    const v = document.querySelector('video');
    if (!v) return;
    armorVideo(v);
    v.muted = true; v.playbackRate = 1;
    if (v.paused) {
      if (v.duration && v.currentTime >= v.duration - 1) v.currentTime = 0; // 播完但观看时长不够 → 重播
      const p = v.play();
      if (p && p.catch) p.catch(() => {
        // 原始元素 play 被播放器状态机拒绝时，改走 TCPlayer 播放器 API
        try {
          const el = document.getElementById('fsplayer-container-id');
          const pl = el && el.player;
          if (pl && pl.play) pl.play().catch(() => {});
        } catch (e) {}
      });
    }
  }

  // 后台标签页 setInterval 会被浏览器节流(隐藏5分钟后甚至降到1次/分钟)，
  // 而 video 的 timeupdate 事件(约4次/秒)不被节流 —— 用它做后台的保活+导航心跳
  let lastVideoTick = 0;
  document.addEventListener('timeupdate', e => {
    if (!running) return;
    const v = e.target;
    if (!v || v.tagName !== 'VIDEO') return;
    v.muted = true; v.playbackRate = 1;
    if (v.paused) {
      if (v.duration && v.currentTime >= v.duration - 1) v.currentTime = 0;
      v.play().catch(() => {});
    }
    shadowTick(); // 影子心跳：timeupdate 不被节流，用它驱动后台进度代传
    const now = Date.now();
    if (now - lastVideoTick > 4500) {
      lastVideoTick = now;
      if (hum && hum.paused) startHum(); // 保活音频被浏览器打断就重试
      tick();
    }
  }, true);

  function start() {
    if (running) return;
    running = true;
    try { sessionStorage.setItem(SS_KEY, '1'); } catch (e) {}
    startHum();
    if ('mediaSession' in navigator) { try { navigator.mediaSession.playbackState = 'playing'; } catch (e) {} }
    timer = setInterval(tick, TICK_MS);
    log('▶ 连播已启动');
    render(lastProbe, false);
    tick();
    // 本课程还没有任何完成记录 → 自动扫描服务器真实进度，恢复"上次做到哪"
    if (S.plan && !S.plan.some(it => S.done[it.id]) && !scanning) scanAll();
  }
  function stop() {
    running = false;
    try { sessionStorage.removeItem(SS_KEY); } catch (e) {}
    stopHum();
    if ('mediaSession' in navigator) { try { navigator.mediaSession.playbackState = 'paused'; } catch (e) {} }
    if (timer) { clearInterval(timer); timer = null; }
    shadowAccMs = 0; shadowLastTs = 0;
    log('⏸ 已暂停');
    render(lastProbe, false);
  }

  /* ================= 可视化面板 ================= */
  const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));

  const CSS = `
#sap-panel{position:fixed;top:80px;right:20px;width:330px;z-index:999999;background:#fff;color:#222;
  border-radius:10px;box-shadow:0 6px 24px rgba(0,0,0,.25);font:13px/1.5 -apple-system,"Segoe UI",Microsoft YaHei,sans-serif;overflow:hidden}
#sap-head{display:flex;align-items:center;gap:6px;padding:8px 10px;background:#005826;color:#fff;cursor:move;user-select:none}
#sap-head b{font-size:13px;white-space:nowrap}
#sap-dot{font-size:11px}
#sap-summary{flex:1;font-size:11px;opacity:.85;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;text-align:right}
#sap-collapse{border:0;background:rgba(255,255,255,.2);color:#fff;width:20px;height:20px;border-radius:4px;cursor:pointer;line-height:1}
#sap-body{padding:8px 10px}
#sap-status{font-size:12px;margin-bottom:6px;color:#005826;font-weight:600}
#sap-btns{display:flex;gap:5px;margin-bottom:8px}
#sap-btns button{flex:1;border:1px solid #005826;background:#fff;color:#005826;border-radius:6px;padding:4px 0;cursor:pointer;font-size:12px}
#sap-btns button:hover{background:#005826;color:#fff}
#sap-btns button.on{background:#005826;color:#fff}
#sap-list{max-height:300px;overflow-y:auto;border:1px solid #e3e3e3;border-radius:6px}
.sap-meta{padding:4px 8px;font-size:11px;color:#888;border-bottom:1px solid #eee;position:sticky;top:0;background:#fafafa}
.sap-row{display:flex;align-items:center;gap:6px;padding:5px 8px;border-bottom:1px solid #f3f3f3;cursor:pointer}
.sap-row:hover{background:#f0f7f2}
.sap-row.cur{background:#e3f1e8}
.sap-ic{flex:none;font-size:12px}
.sap-title{flex:1;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-size:12px}
.sap-bar{flex:none;width:56px;height:5px;background:#e5e5e5;border-radius:3px;overflow:hidden}
.sap-bar i{display:block;height:100%;background:#2e9e5b;transition:width .5s}
.sap-pct{flex:none;width:34px;text-align:right;font-size:11px;color:#666}
.sap-pct.sap-na{color:#aaa}
.sap-empty{padding:12px;text-align:center;color:#999;font-size:12px}
.sap-skipbtn{flex:none;border:0;background:none;cursor:pointer;color:#c0c0c0;font-size:13px;padding:0 3px;line-height:1}
.sap-skipbtn:hover{color:#c0392b}
.sap-row.skip .sap-title{color:#999;text-decoration:line-through}
.sap-row.skip .sap-bar i{background:#ccc}
#sap-log{margin-top:6px;font-size:11px;color:#999;max-height:70px;overflow-y:auto}
#sap-log div{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
`;

  const panel = document.createElement('div');
  panel.id = 'sap-panel';
  panel.innerHTML = `
    <div id="sap-head">
      <span id="sap-dot">⚪</span><b>SYSU 课件连播</b><span id="sap-ver" style="font-size:10px;opacity:.7">v1.7.2</span>
      <span id="sap-summary"></span>
      <button id="sap-collapse" title="收起/展开">—</button>
    </div>
    <div id="sap-body">
      <div id="sap-status">未启动 — 点击 ▶ 开始</div>
      <div id="sap-btns">
        <button id="sap-start">▶ 开始</button>
        <button id="sap-pause">⏸ 暂停</button>
        <button id="sap-scan" title="抓取所有课件页，恢复服务器上的真实完成进度">🔍 扫描</button>
        <button id="sap-refresh" title="重新拉取课程列表">↻</button>
        <button id="sap-clear" title="重置本机全部数据（换账号/换人刷课时使用）">♻</button>
      </div>
      <div id="sap-list"></div>
      <div id="sap-log"></div>
    </div>`;
  const style = document.createElement('style');
  style.textContent = CSS;
  document.head.appendChild(style);
  document.body.appendChild(panel);

  const $ = id => panel.querySelector('#' + id);
  const dotEl = $('sap-dot'), summaryEl = $('sap-summary'), statusEl = $('sap-status'),
        listEl = $('sap-list'), logEl = $('sap-log'),
        btnStart = $('sap-start'), btnPause = $('sap-pause'), btnScan = $('sap-scan');

  function renderBtnState() {
    btnScan.disabled = scanning;
    btnScan.textContent = scanning ? '⏳' : '🔍 扫描';
  }

  // 拖拽
  $('sap-head').addEventListener('mousedown', e => {
    if (e.target.tagName === 'BUTTON') return;
    const r = panel.getBoundingClientRect();
    const ox = e.clientX - r.left, oy = e.clientY - r.top;
    const mv = ev => {
      panel.style.left = (ev.clientX - ox) + 'px';
      panel.style.top = (ev.clientY - oy) + 'px';
      panel.style.right = 'auto';
    };
    const up = () => { document.removeEventListener('mousemove', mv); document.removeEventListener('mouseup', up); };
    document.addEventListener('mousemove', mv);
    document.addEventListener('mouseup', up);
  });
  $('sap-collapse').addEventListener('click', () => {
    const b = $('sap-body');
    b.style.display = b.style.display === 'none' ? '' : 'none';
  });
  btnStart.addEventListener('click', start);
  btnPause.addEventListener('click', stop);
  btnScan.addEventListener('click', scanAll);
  $('sap-refresh').addEventListener('click', () => {
    const plan = getPlan();
    if (plan) { S.plan = plan; save(); log('已拉取 ' + plan.length + ' 个课件'); }
    else log('本页没有课程菜单，请先进到课程页面');
    render(lastProbe, false);
  });
  $('sap-clear').addEventListener('click', () => {
    if (!confirm('重置本机全部数据？\n完成记录、进度、排除项、课程列表都会清空（不影响服务器上的记录）')) return;
    S = { done: {}, prog: {}, plan: null, plans: {}, planCourse: null, skip: {} };
    save();
    const plan = getPlan();
    if (plan) {
      S.plan = plan;
      const cc = currentCourseId();
      if (cc) { S.planCourse = cc; S.plans[cc] = plan; }
      save();
      log('已重置，重新拉取 ' + plan.length + ' 个课件；点 🔍 扫描可同步服务器真实进度');
    } else {
      log('已重置本机数据');
    }
    render(lastProbe, false);
  });
  // 点击列表行 → 跳转该课件；点 ⊘/↩ → 切换排除状态
  listEl.addEventListener('click', e => {
    const sb = e.target.closest('[data-skip]');
    if (sb) {
      const id = +sb.dataset.skip;
      if (S.skip[id]) { delete S.skip[id]; log('已恢复：' + id); }
      else { S.skip[id] = 1; log('已排除（连播跳过）：' + id); }
      save(); render(lastProbe, false);
      return;
    }
    const row = e.target.closest('.sap-row');
    if (!row) return;
    const it = (S.plan || []).find(x => x.id === +row.dataset.id);
    if (it) goTo(it);
  });

  function renderLog() { logEl.innerHTML = logs.map(l => '<div>' + esc(l) + '</div>').join(''); }

  function renderList(p, doneNow) {
    const plan = S.plan || [];
    if (!plan.length) {
      listEl.innerHTML = '<div class="sap-empty">未检测到课程菜单<br>进入课程页面后点 ↻ 刷新列表</div>';
      return;
    }
    const vids = plan.filter(it => it.type === 'fsresource');
    let doneN = 0;
    const rows = plan.map(it => {
      const done = !!S.done[it.id];
      const skipped = !!S.skip[it.id];
      if (done) doneN++;
      const cur = p && p.id === it.id;
      const isVid = it.type === 'fsresource';
      const pct = done ? 100 : (cur && p && p.progress != null ? p.progress : (S.prog[it.id] || 0));
      const ic = done ? '✅' : skipped ? '⏭️' : cur ? '▶️' : isVid ? '⬜' : '📄';
      const bar = isVid ? '<div class="sap-bar"><i style="width:' + Math.min(100, pct) + '%"></i></div>' : '';
      const pt = isVid
        ? '<span class="sap-pct">' + Math.round(pct) + '%</span>'
        : '<span class="sap-pct sap-na">跳过</span>';
      return '<div class="sap-row' + (cur ? ' cur' : '') + (skipped ? ' skip' : '') + '" data-id="' + it.id + '" title="' + esc(it.title) + '">'
        + '<span class="sap-ic">' + ic + '</span>'
        + '<span class="sap-title">' + esc(it.title) + '</span>'
        + bar + pt
        + '<button class="sap-skipbtn" data-skip="' + it.id + '" title="排除/恢复：连播与完成计数将跳过此项">' + (skipped ? '↩' : '⊘') + '</button></div>';
    }).join('');
    listEl.innerHTML = (function () {
      const cc = currentCourseId();
      if (cc && S.planCourse && cc !== S.planCourse) {
        return '<div class="sap-meta" style="color:#c0392b">⚠️ 列表属于课程 ' + S.planCourse + '，与当前课程 ' + cc + ' 不符，已停止自动跳转</div>';
      }
      const need = vids.filter(it => !S.skip[it.id]);
      return '<div class="sap-meta">必修视频完成 ' + doneN + '/' + need.length + '（排除 ' + (vids.length - need.length) + '）· 共 ' + plan.length + ' 项</div>' + rows;
    })();
  }

  function render(p, doneNow) {
    dotEl.textContent = running ? '🟢' : '⚪';
    btnStart.classList.toggle('on', running);
    btnPause.classList.toggle('on', !running);
    if (p) {
      const bits = [];
      if (p.progress != null) bits.push(p.progress + '%');
      if (p.watch != null) bits.push('观看 ' + p.watch + 's');
      if (p.status) bits.push('状态:' + p.status);
      summaryEl.textContent = p.id != null ? ('#' + p.id + ' ' + bits.join(' · ')) : '';
    }
    const fin = S.plan && S.plan.length && S.plan.filter(it => it.type === 'fsresource' && !S.skip[it.id]).every(it => S.done[it.id]);
    statusEl.textContent = scanning ? ('🔍 扫描真实进度 ' + scanDone + '/' + scanTotal + '…')
      : counterWarned ? '⚠️ 计数器停滞(站点限制后台计时) — 切回本标签页可恢复'
      : fin ? '🎉 全部课件已完成'
      : (running ? '连播中 · 后台防暂停/防冻结已启用' : '已暂停 — 点击 ▶ 开始');
    renderList(p, doneNow);
  }

  /* ================= 启动 ================= */
  const initial = getPlan();
  if (initial) {
    S.plan = initial;
    const cc0 = currentCourseId();
    if (cc0) { S.planCourse = cc0; S.plans = S.plans || {}; S.plans[cc0] = initial; }
    save();
  } else if (!S.planCourse && S.plan) {
    // 旧版本数据迁移：给已有列表打上当前课程标签
    try {
      const cc0 = currentCourseId();
      if (cc0) { S.planCourse = cc0; S.plans = S.plans || {}; S.plans[cc0] = S.plan; save(); }
    } catch (e) {}
  }
  renderBtnState();
  render(null, false);
  log('脚本已加载(v1.7.2)，点击 ▶ 开始自动连播');
  // 调试接口：控制台执行 __sapDebug() 可查看运行/保活音频/影子心跳/进度状态
  window.__sapDebug = () => ({
    ver: window.__SYSU_AUTO_PLAY__,
    uid: CUR_UID,
    key: LS_KEY,
    running, scanning,
    hum: hum ? { paused: hum.paused, muted: hum.muted, volume: hum.volume } : null,
    shadow: { off: shadowOff, accMs: shadowAccMs, lastUpload: shadowLastUpload || null, pageUnique: pageUnique ? 'sniffed' : 'none', pageAliveAgo: lastPageUploadTs ? (Date.now() - lastPageUploadTs) : null },
    realHidden: realHidden(),
    done: Object.keys(S.done).length,
    plan: S.plan ? S.plan.length : 0,
    counterStill,
    probe: lastProbe,
  });
  let resumed = false;
  try { resumed = sessionStorage.getItem(SS_KEY) === '1'; } catch (e) {}
  if (resumed) { log('检测到连播状态，本页自动恢复'); start(); }
})();
