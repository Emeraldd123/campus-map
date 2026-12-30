'use strict';
const $ = id => document.getElementById(id);
const DAYS = ['Sunday', 'Monday', 'Tuesday', 'Wednesday', 'Thursday', 'Friday', 'Saturday'];
const MONTHS = ['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec'];
const RIDES = { 'gym-up': 'gym elevator up to 5', 'gym-down': 'gym elevator down to 1', 'pete-up': 'Pete escalators up', 'pete-down': 'Pete escalators down' };
const KEY = 'class-map', NEAR = 25, INSIDE = 3; // metres that count as arrived; minutes from the door to your seat

/* ---------- your schedule: only ever in your link and this browser ---------- */
const hash = () => new URLSearchParams(location.hash.slice(1));
async function unpack(code) {
  const bytes = Uint8Array.from(atob(code.replace(/-/g, '+').replace(/_/g, '/')), c => c.charCodeAt(0));
  return JSON.parse(await new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream('deflate-raw'))).text());
}
async function loadConfig() {
  const code = hash().get('me');
  if (code) { const c = await unpack(code); try { localStorage.setItem(KEY, JSON.stringify(c)); } catch {} return c; }
  try { return JSON.parse(localStorage.getItem(KEY)); } catch { return null; }
}

/* ---------- dates, always Pittsburgh time ---------- */
const mins = s => { const [h, m] = s.split(':').map(Number); return h * 60 + m; };
const utc = iso => new Date(iso + 'T00:00:00Z');
const addDays = (iso, n) => new Date(utc(iso).getTime() + n * 864e5).toISOString().slice(0, 10);
const dow = iso => utc(iso).getUTCDay();
const nice = iso => `${DAYS[dow(iso)].slice(0, 3)}, ${MONTHS[utc(iso).getUTCMonth()]} ${utc(iso).getUTCDate()}`;
const clock = m => `${Math.floor(m / 60) % 12 || 12}:${String(Math.floor(m) % 60).padStart(2, '0')}${m >= 720 ? 'pm' : 'am'}`;
function now() { // add &now=2027-01-13T08:20 to the link to preview a moment
  const t = /^(\d{4}-\d\d-\d\d)T(\d\d:\d\d)$/.exec(hash().get('now') || '');
  if (t) return { iso: t[1], min: mins(t[2]) };
  const p = Object.fromEntries(new Intl.DateTimeFormat('en-US', { timeZone: 'America/New_York', hourCycle: 'h23', year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit' })
    .formatToParts(new Date()).map(x => [x.type, x.value]));
  return { iso: `${p.year}-${p.month}-${p.day}`, min: +p.hour * 60 + +p.minute };
}

/* ---------- walking routes, worked out on the phone ---------- */
const KX = 111320 * Math.cos(40.444 * Math.PI / 180), KY = 110950; // metres per degree here
const metres = (a, b) => Math.hypot((b[0] - a[0]) * KX, (b[1] - a[1]) * KY);
let G = null;
function buildGraph(raw) {
  const pt = raw.nodes.map(n => [n[0] / 1e6, n[1] / 1e6, n[2] / 10]);
  G = { pt, edges: raw.edges, out: pt.map(() => []) };
  for (const [a, b, k, w, name] of raw.edges) { G.out[a].push([b, k, w, name && name + '-up']); G.out[b].push([a, k, w, name && name + '-down']); }
}
// Seconds to walk between two points. Uphill is slower (Tobler), stairs slower still, crossings have a wait.
function secs(a, b, k) {
  const d = metres(a, b); if (!d) return 0;
  if (k === 2) return d / 0.5;
  const slope = Math.max(-.25, Math.min(.25, (b[2] - a[2]) / Math.max(d, 8)));
  return d / (6 / 3.6 * Math.exp(-3.5 * Math.abs(slope + .05))) + (k === 1 ? d : 0);
}
const cost = (t, k) => k === 3 ? t * 1.3 : k === 4 ? t * .6 : t; // prefer sidewalks to roads, and riding up to climbing outside
function snap(p) { // nearest spot on any path
  let best = null;
  for (const [a, b, k, w] of G.edges) {
    const A = G.pt[a], B = G.pt[b], ax = (A[0] - p[0]) * KX, ay = (A[1] - p[1]) * KY, dx = (B[0] - A[0]) * KX, dy = (B[1] - A[1]) * KY;
    const t = Math.max(0, Math.min(1, -(ax * dx + ay * dy) / (dx * dx + dy * dy || 1))), d = Math.hypot(ax + t * dx, ay + t * dy);
    if (!best || d < best.d) best = { d, a, b, k, w, t };
  }
  const A = G.pt[best.a], B = G.pt[best.b];
  best.at = A.map((v, i) => v + (B[i] - v) * best.t);
  return best;
}
const part = (s, i) => s.k === 4 ? s.w * (i === s.a ? s.t : 1 - s.t) : secs(s.at, G.pt[i], s.k); // from a snapped spot to an end of its path
function route(from, doors) { // from [lon,lat]; doors [[lat,lon],...]; returns the quickest door
  const s = snap(from), ends = doors.map(d => { const p = [d[1], d[0]]; return { p, s: snap(p) }; });
  const n = G.pt.length, best = new Float64Array(n).fill(Infinity), time = new Float64Array(n), prev = new Int32Array(n).fill(-1), via = [], heap = [];
  const push = (c, i) => { let k = heap.push([c, i]) - 1; while (k) { const u = k - 1 >> 1; if (heap[u][0] <= heap[k][0]) break; [heap[u], heap[k]] = [heap[k], heap[u]]; k = u; } };
  const pop = () => { const top = heap[0], x = heap.pop(); if (heap.length) { heap[0] = x; let k = 0; for (;;) { let c = 2 * k + 1; if (c >= heap.length) break; if (c + 1 < heap.length && heap[c + 1][0] < heap[c][0]) c++; if (heap[k][0] <= heap[c][0]) break; [heap[k], heap[c]] = [heap[c], heap[k]]; k = c; } } return top; };
  for (const i of [s.a, s.b]) { const t = part(s, i), c = cost(t, s.k); if (c < best[i]) { best[i] = c; time[i] = t; push(c, i); } }
  while (heap.length) {
    const [c, i] = pop(); if (c > best[i]) continue;
    for (const [j, k, w, name] of G.out[i]) { const t = k === 4 ? w : secs(G.pt[i], G.pt[j], k), c2 = c + cost(t, k); if (c2 < best[j]) { best[j] = c2; time[j] = time[i] + t; prev[j] = i; via[j] = name; push(c2, j); } }
  }
  let win = null;
  for (const e of ends) {
    const off = e.s.d / 1.3, same = e.s.a === s.a && e.s.b === s.b;
    const tries = [e.s.a, e.s.b].map(i => { const t = secs(G.pt[i], e.s.at, e.s.k); return { i, c: best[i] + cost(t, e.s.k) + off, t: time[i] + t + off }; });
    if (same) { const t = secs(s.at, e.s.at, s.k); tries.push({ i: -1, c: cost(t, s.k) + off, t: t + off }); }
    for (const x of tries) if (isFinite(x.c) && (!win || x.c < win.c)) win = { ...x, e };
  }
  if (!win) return null;
  const mid = [], rides = []; for (let i = win.i; i >= 0; i = prev[i]) { mid.push(G.pt[i]); if (via[i]) rides.unshift(via[i]); }
  const line = [from, s.at, ...mid.reverse(), win.e.s.at, win.e.p].map(p => p.slice(0, 2)).filter((p, i, l) => !i || metres(p, l[i - 1]) > .3);
  return { line, secs: win.t + s.d / 1.3, metres: line.reduce((d, p, i) => i ? d + metres(p, line[i - 1]) : 0, 0), door: win.e.p, rides };
}

/* ---------- the app ---------- */
let C, map, ready = false, day = null, sel = 0, picked = false, me = null, heading = null, follow = false, current = null, pins = [], meMark = null, asked = false, watch = null, lastDraw = null, lock = null;
const offOn = iso => C.off.some(b => iso >= b.from && iso <= b.to);
const classes = iso => iso < C.first || iso > C.last || offOn(iso) ? [] : C.m.filter(x => x.d.includes(dow(iso))).map(x => ({ ...x, s: mins(x.f), e: mins(x.t) })).sort((a, b) => a.s - b.s);
function step(iso, dir) { for (let d = dir > 0 && iso < C.first ? C.first : addDays(iso, dir); d >= C.first && d <= C.last; d = addDays(d, dir)) if (classes(d).length) return d; return null; }
const stops = iso => { const l = classes(iso); return l.length ? [...l, { p: 'home', home: true }] : []; };
const onCampus = p => p && p[0] > -79.9665 && p[0] < -79.947 && p[1] > 40.4365 && p[1] < 40.449;
function auto() { // which day and stop to show without being asked
  const n = now(), today = classes(n.iso), i = today.findIndex(x => n.min < x.s + 10);
  if (today.length && i >= 0) return [n.iso, i];
  const last = today[today.length - 1];
  if (last && n.min < last.e + 90) return [n.iso, today.length]; // walk home
  return [step(n.iso, 1), 0];
}
const el = (tag, cls, text) => { const x = document.createElement(tag); if (cls) x.className = cls; if (text !== undefined) x.textContent = text; return x; };
const color = s => s.home ? '#5f6368' : C.colors[s.c] || '#5f6368';
const text = (id, t) => { if ($(id).textContent !== t) $(id).textContent = t; };
function note(t) { $('note').hidden = !t; text('note', t || ''); }

function choose(i, d = day) { picked = true; day = d; sel = i; draw(true); }
function drawStops() {
  const list = stops(day), n = now(), box = $('stops');
  text('day', day === n.iso ? 'Today' : nice(day));
  $('prev').disabled = !step(day, -1); $('next').disabled = !step(day, 1);
  box.replaceChildren(...list.map((s, i) => {
    const b = el('button', 'stop' + (i === sel ? ' on' : '') + (!s.home && day === n.iso && n.min >= s.e ? ' done' : ''));
    const dot = el('i', '', s.home ? 'H' : i + 1), w = el('div'); dot.style.background = color(s);
    w.append(el('b', '', s.home ? 'Back home' : C.places[s.p].name), el('span', '', s.home ? C.places.home.name : `${clock(s.s)}, ${s.r}`));
    b.append(dot, w); b.setAttribute('aria-pressed', i === sel); b.onclick = () => choose(i); return b;
  }));
  const on = box.children[sel]; if (on) box.scrollLeft = on.offsetLeft - 16;
  pins.forEach(p => p.remove()); pins = [];
  const by = new Map(); list.forEach((s, i) => { if (!by.has(s.p)) by.set(s.p, []); by.get(s.p).push(i); });
  for (const [p, is] of by) {
    const onNow = is.includes(sel), s = list[onNow ? sel : is[0]], b = el('button', 'pin' + (onNow ? ' on' : '') + (is.length > 1 ? ' wide' : ''), s.home ? 'H' : is.map(i => i + 1).join(', '));
    b.style.background = color(s); b.setAttribute('aria-label', C.places[p].name); b.onclick = e => { e.stopPropagation(); choose(onNow ? is[(is.indexOf(sel) + 1) % is.length] : is[0]); };
    const d = onNow && current ? current.door : [C.places[p].doors[0][1], C.places[p].doors[0][0]];
    pins.push(new maplibregl.Marker({ element: b }).setLngLat(d).addTo(map));
  }
  document.documentElement.style.setProperty('--sheet', $('sheet').offsetHeight + 'px');
}
function draw(fit) {
  if (!G) return;
  if (!picked) { const [d, i] = auto(); if (d !== day || i !== sel) { day = d; sel = i; fit = true; } }
  $('sheet').hidden = $('tools').hidden = !day;
  if (!day) {
    text('place', 'No more classes'); text('class', 'The term is over.'); text('leave', ''); note('');
    $('eta').hidden = $('tip').hidden = true; current = null; pins.forEach(p => p.remove()); pins = [];
    if (ready) map.getSource('route').setData({ type: 'FeatureCollection', features: [] });
    return;
  }
  const list = stops(day), s = list[sel], to = C.places[s.p], n = now(), live = onCampus(me?.p);
  const before = sel ? C.places[list[sel - 1].p] : C.places.home;
  const from = live ? me.p : [before.doors[0][1], before.doors[0][0]];
  current = route(from, to.doors); lastDraw = from;
  const m = Math.max(1, Math.ceil(current.secs / 60)), here = live && metres(me.p, current.door) < NEAR;
  text('place', s.home ? to.name : `${to.name}, ${s.r}`);
  text('class', s.home ? 'Back home' : `${s.c} ${s.k.toLowerCase()}, ${(s.s < 720) === (s.e < 720) ? clock(s.s).slice(0, -2) : clock(s.s)} to ${clock(s.e)}`);
  $('eta').hidden = here; text('mins', `${m} min`);
  text('feet', current.metres < 300 ? `${Math.round(current.metres * 3.281 / 10) * 10} ft` : `${(current.metres / 1609.34).toFixed(1)} mi`);
  const same = !live && sel && list[sel - 1].p === s.p;
  if (same) $('eta').hidden = true;
  let l = '', late = false;
  if (here) l = s.home ? "You're home" : `You're here. Go to ${s.r}`;
  else if (same) l = `Same building as your last class. Go to ${s.r}`;
  else if (!s.home) {
    const inside = to.inside || INSIDE, by = Math.floor(s.s - current.secs / 60 - inside), prevClass = sel ? list[sel - 1] : null;
    const today = day === n.iso;
    if (today && live && n.min > by) {
      const over = Math.ceil(n.min + current.secs / 60 + inside - s.s); late = over > 0;
      l = n.min >= s.s ? `Class started at ${clock(s.s)}` : late ? `Go now, about ${over} min late` : 'Go now';
    } else if (!live && prevClass && by < prevClass.e) { l = `Tight: only ${s.s - prevClass.e} min after your last class`; late = true; }
    else l = `Leave ${!live && !sel ? 'home ' : ''}by ${clock(by)}`;
  }
  text('leave', l); $('leave').classList.toggle('late', late);
  const ride = current.rides.map(x => RIDES[x]).join(', then the ');
  const tip = [ride && !same && !here && `Take the ${ride}`, to.tip, to.approx && !here && !same ? 'Door spot is approximate' : ''].filter(Boolean).join('. ');
  $('tip').hidden = !tip; text('tip', tip);
  const door = to.approx ? `${to.name}, University of Pittsburgh` : `${current.door[1]},${current.door[0]}`;
  $('gmaps').href = `https://www.google.com/maps/dir/?api=1&travelmode=walking&destination=${encodeURIComponent(door)}`;
  if (ready) {
    map.getSource('route').setData({ type: 'Feature', properties: {}, geometry: { type: 'LineString', coordinates: same ? [] : current.line } });
    drawStops();
    if (fit && !follow) whole();
  }
}
function whole() {
  if (!current) return;
  const b = new maplibregl.LngLatBounds(); current.line.forEach(p => b.extend(p));
  const wide = innerWidth >= 760, h = innerHeight;
  map.fitBounds(b, { padding: wide ? { top: 60, bottom: Math.min(200, h * .25), left: 440, right: 90 } : { top: $('card').offsetHeight + 50, bottom: $('sheet').offsetHeight + 45, left: 45, right: 75 }, maxZoom: 18, bearing: 0, pitch: 0, duration: calm() ? 0 : 700 });
}
const calm = () => matchMedia('(prefers-reduced-motion: reduce)').matches;

/* ---------- live tracking ---------- */
function setFollow(on) {
  follow = on; $('follow').setAttribute('aria-pressed', on);
  if (on) { track(); if (me) center(); keepAwake(); } else { lock?.release?.(); lock = null; }
}
async function keepAwake() { try { lock = await navigator.wakeLock?.request('screen'); if (!follow) { lock?.release(); lock = null; } } catch {} }
function center() {
  if (!me) return;
  map.easeTo({ center: me.p, zoom: Math.max(map.getZoom(), 17.3), bearing: heading ?? map.getBearing(), pitch: 45, offset: [0, innerHeight * .12], duration: calm() ? 0 : 600 });
}
function track() {
  if (!navigator.geolocation) return note("This browser can't share your location.");
  if (watch === null) {
    if (!me) note('Finding you...');
    watch = navigator.geolocation.watchPosition(onFix, onFail, { enableHighAccuracy: true, maximumAge: 2000, timeout: 20000 });
  }
  if (!asked) { // iPhone only shows the compass prompt after a tap
    asked = true;
    const D = window.DeviceOrientationEvent, go = () => { addEventListener('deviceorientationabsolute', turn); addEventListener('deviceorientation', turn); };
    if (D?.requestPermission) D.requestPermission().then(r => r === 'granted' && go()).catch(() => {}); else if (D) go();
  }
}
let turned = 0;
function turn(e) {
  const h = e.webkitCompassHeading ?? (e.absolute && e.alpha !== null ? 360 - e.alpha : null);
  if (h === null || Number.isNaN(h) || Date.now() - turned < 250) return;
  turned = Date.now(); heading = (h + (screen.orientation?.angle || 0)) % 360; showMe(); if (follow) center();
}
function onFix(g) {
  const p = [g.coords.longitude, g.coords.latitude];
  if (g.coords.speed > .7 && g.coords.heading !== null && !turned) heading = g.coords.heading;
  me = { p, acc: g.coords.accuracy, at: Date.now() };
  showMe();
  if (!onCampus(p)) { note(`You're not on campus yet, so this shows the walk from ${sel ? 'your last class' : 'home'}. Tap Google Maps for directions from where you are.`); if (follow) setFollow(false); draw(); return; }
  note(me.acc > 60 ? `Your location is only good to about ${Math.round(me.acc)} m right now.` : '');
  if (!lastDraw || metres(lastDraw, p) > 5) draw();
  if (follow) center();
}
function onFail(e) {
  if (e.code === 1) { navigator.geolocation.clearWatch(watch); watch = null; setFollow(false); note("Location is off for this page. Allow it in your browser's site settings, then tap the arrow."); }
  else note("Can't find you right now. Still trying.");
}
function showMe() {
  if (!me || !ready) return;
  if (!meMark) { const d = el('div', 'me'); d.setAttribute('aria-label', 'You are here'); meMark = new maplibregl.Marker({ element: d, rotationAlignment: 'map' }).setLngLat(me.p).addTo(map); }
  meMark.setLngLat(me.p); if (heading !== null) meMark.setRotation(heading);
  const c = meMark.getElement().classList; c.toggle('dir', heading !== null); c.toggle('old', Date.now() - me.at > 30000);
  const ring = Array.from({ length: 49 }, (_, i) => [me.p[0] + Math.cos(i * Math.PI / 24) * me.acc / KX, me.p[1] + Math.sin(i * Math.PI / 24) * me.acc / KY]);
  map.getSource('acc').setData({ type: 'Feature', properties: {}, geometry: { type: 'Polygon', coordinates: [ring] } });
}

async function start() {
  try { C = await loadConfig(); } catch { C = null; }
  if (!C) { text('place', 'Open your own link'); text('class', 'This map needs the private link with your classes in it.'); $('sheet').hidden = $('tools').hidden = true; return; }
  map = new maplibregl.Map({ container: 'map', style: 'https://tiles.openfreemap.org/styles/liberty', center: [-79.9565, 40.4443], zoom: 15, minZoom: 12, maxZoom: 20, attributionControl: false });
  map.addControl(new maplibregl.AttributionControl({ compact: true }), 'bottom-left');
  map.on('dragstart', () => follow && setFollow(false));
  map.on('load', () => {
    const empty = { type: 'FeatureCollection', features: [] }, round = { 'line-cap': 'round', 'line-join': 'round' };
    map.addSource('route', { type: 'geojson', data: empty }); map.addSource('acc', { type: 'geojson', data: empty });
    map.addLayer({ id: 'acc', type: 'fill', source: 'acc', paint: { 'fill-color': '#1a73e8', 'fill-opacity': .13 } });
    map.addLayer({ id: 'route-edge', type: 'line', source: 'route', layout: round, paint: { 'line-color': '#0b57c2', 'line-width': 10 } });
    map.addLayer({ id: 'route', type: 'line', source: 'route', layout: round, paint: { 'line-color': '#4a90f7', 'line-width': 6.5 } });
    if (map.getLayer('building-3d')) map.setPaintProperty('building-3d', 'fill-extrusion-opacity', .3);
    document.querySelector('.maplibregl-ctrl-attrib')?.classList.remove('maplibregl-compact-show');
    ready = true; draw(true); showMe();
  });
  const r = await fetch('paths.json'); buildGraph(await r.json()); draw(true);
  $('follow').onclick = () => setFollow(!follow);
  $('whole').onclick = () => { setFollow(false); whole(); };
  $('prev').onclick = () => { const d = step(day, -1); if (d) choose(0, d); };
  $('next').onclick = () => { const d = step(day, 1); if (d) choose(0, d); };
  try { if ((await navigator.permissions.query({ name: 'geolocation' })).state === 'granted') track(); } catch {}
  if (!me && watch === null) note('Tap the arrow to turn on live tracking.');
}
setInterval(() => { if (C && G) { draw(); showMe(); } }, 15000);
document.addEventListener('visibilitychange', () => { if (document.visibilityState === 'visible' && C && G) { picked = false; draw(); if (follow) keepAwake(); } });
addEventListener('hashchange', () => location.reload());
start().catch(e => { console.error(e); text('place', "The map didn't load"); text('class', 'Check your connection and reload.'); });
