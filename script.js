/* KERALA RUN: a 3D endless runner built with Three.js */
(async function () {
'use strict';

const THREE_URL = 'https://cdn.jsdelivr.net/npm/three@0.187.0/build/three.module.min.js';

let THREE;
try {
  THREE = await import(THREE_URL);
} catch (err) {
  document.getElementById('loading-text').textContent =
    'Could not load Three.js. Check your internet connection and reload.';
  document.querySelector('.spinner').classList.add('hidden');
  throw err;
}

/* =============================== Config =============================== */
// Shared leaderboard (Firebase Realtime Database). The URL is public; the database rules protect the data.
const DB_URL = 'https://kerala-run-default-rtdb.asia-southeast1.firebasedatabase.app';

const LANES = [-2.2, 0, 2.2];
const SEG_LEN = 24;
const SEG_COUNT = 10;
const SPAWN_Z = -150;
const START_SPEED = 13;
const MAX_SPEED = 32;
const GRAVITY = 28;
const JUMP_VELOCITY = 9.6;
const SLIDE_TIME = 0.75;

const rand = (a, b) => a + Math.random() * (b - a);
const randInt = (a, b) => Math.floor(rand(a, b + 1));
const pick = (list) => list[Math.floor(Math.random() * list.length)];
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const damp = (a, b, rate, dt) => a + (b - a) * (1 - Math.exp(-rate * dt));

function setPose(target, a, b, c) {
  target[0] = a;
  target[1] = b;
  if (c !== undefined) target[2] = c;
}

const storage = {
  get(key, fallback) {
    try { const v = localStorage.getItem(key); return v === null ? fallback : v; }
    catch (e) { return fallback; }
  },
  set(key, value) {
    try { localStorage.setItem(key, String(value)); } catch (e) { /* storage blocked */ }
  }
};

/* =============================== Geometry kit =============================== */
// Unit primitives, shared by every model that the builder assembles.
const PRIM = {
  box: new THREE.BoxGeometry(1, 1, 1),
  cyl: new THREE.CylinderGeometry(0.5, 0.5, 1, 10),
  taper: new THREE.CylinderGeometry(0.38, 0.5, 1, 7),
  cone: new THREE.ConeGeometry(0.5, 1, 9),
  sphere: new THREE.SphereGeometry(0.5, 12, 9),
  ball: new THREE.IcosahedronGeometry(0.5, 1),
  rock: new THREE.DodecahedronGeometry(0.5, 0),
  torus: new THREE.TorusGeometry(0.5, 0.09, 6, 16)
};

function geometryFromTriangles(vertices) {
  const g = new THREE.BufferGeometry();
  g.setAttribute('position', new THREE.BufferAttribute(new Float32Array(vertices), 3));
  g.computeVertexNormals();
  return g;
}

// A curved, serrated leaf that grows along +x and droops towards its tip.
function leafGeometry(length, width, lift, droop, serrated) {
  const steps = 9;
  const v = [];
  const point = (i, side) => {
    const t = i / steps;
    const jag = serrated && i % 2 ? 0.55 : 1;
    const w = width * Math.sin(Math.PI * Math.min(0.96, t * 0.9 + 0.06)) * jag;
    const y = lift * t - droop * t * t;
    return [length * t, y - (side ? w * 0.25 : 0), side * w];
  };
  for (let i = 0; i < steps; i++) {
    for (const side of [-1, 1]) {
      const a = point(i, 0), b = point(i + 1, 0), c = point(i + 1, side), d = point(i, side);
      v.push(...a, ...b, ...c, ...a, ...c, ...d);
    }
  }
  return geometryFromTriangles(v);
}

// One horizontal band of a sloping (hip) roof, from rectangle 0 up to rectangle 1.
function roofBand(w0, d0, y0, w1, d1, y1) {
  const a = [[-w0 / 2, y0, d0 / 2], [w0 / 2, y0, d0 / 2], [w0 / 2, y0, -d0 / 2], [-w0 / 2, y0, -d0 / 2]];
  const b = [[-w1 / 2, y1, d1 / 2], [w1 / 2, y1, d1 / 2], [w1 / 2, y1, -d1 / 2], [-w1 / 2, y1, -d1 / 2]];
  const v = [];
  for (let i = 0; i < 4; i++) {
    const j = (i + 1) % 4;
    v.push(...a[i], ...a[j], ...b[j], ...a[i], ...b[j], ...b[i]);
  }
  return geometryFromTriangles(v);
}

const LEAF_PALM = leafGeometry(2.9, 0.55, 1.5, 2.5, true);
const LEAF_BANANA = leafGeometry(1.7, 0.42, 1.3, 1.1, false);
const LEAF_SMALL = leafGeometry(0.9, 0.16, 0.8, 0.8, false);
const LEAF_ARECA = leafGeometry(1.5, 0.28, 0.8, 1.2, true);

const tmpMatrix = new THREE.Matrix4();
const tmpPos = new THREE.Vector3();
const tmpScale = new THREE.Vector3();
const tmpQuat = new THREE.Quaternion();
const tmpEuler = new THREE.Euler();
const tmpColor = new THREE.Color();

function compose(x, y, z, rx, ry, rz, sx, sy, sz) {
  tmpEuler.set(rx, ry, rz, 'YXZ');
  tmpQuat.setFromEuler(tmpEuler);
  return new THREE.Matrix4().compose(tmpPos.set(x, y, z), tmpQuat, tmpScale.set(sx, sy, sz));
}

// Collects coloured parts and merges them into one geometry (one draw call).
class Builder {
  constructor() {
    this.pos = [];
    this.nor = [];
    this.col = [];
    this.stack = [new THREE.Matrix4()];
  }
  push(x, y, z, ry = 0, s = 1) {
    const top = this.stack[this.stack.length - 1];
    this.stack.push(top.clone().multiply(compose(x, y, z, 0, ry, 0, s, s, s)));
    return this;
  }
  pop() { this.stack.pop(); return this; }
  add(geo, color, x = 0, y = 0, z = 0, sx = 1, sy = 1, sz = 1, rx = 0, ry = 0, rz = 0) {
    const g = geo.index ? geo.toNonIndexed() : geo.clone();
    tmpMatrix.copy(this.stack[this.stack.length - 1]).multiply(compose(x, y, z, rx, ry, rz, sx, sy, sz));
    g.applyMatrix4(tmpMatrix);
    const p = g.attributes.position.array;
    const n = g.attributes.normal.array;
    tmpColor.set(color);
    for (let i = 0; i < p.length; i += 3) {
      this.pos.push(p[i], p[i + 1], p[i + 2]);
      this.nor.push(n[i], n[i + 1], n[i + 2]);
      this.col.push(tmpColor.r, tmpColor.g, tmpColor.b);
    }
    g.dispose();
    return this;
  }
  box(color, x, y, z, w, h, d, rx, ry, rz) { return this.add(PRIM.box, color, x, y, z, w, h, d, rx, ry, rz); }
  cyl(color, x, y, z, dia, h, rx, ry, rz) { return this.add(PRIM.cyl, color, x, y, z, dia, h, dia, rx, ry, rz); }
  build() {
    const g = new THREE.BufferGeometry();
    g.setAttribute('position', new THREE.BufferAttribute(new Float32Array(this.pos), 3));
    g.setAttribute('normal', new THREE.BufferAttribute(new Float32Array(this.nor), 3));
    g.setAttribute('color', new THREE.BufferAttribute(new Float32Array(this.col), 3));
    g.computeBoundingSphere();
    return g;
  }
}

const MAT = new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.82, metalness: 0, side: THREE.DoubleSide });

function mergedMesh(builder, cast = true, receive = true) {
  const m = new THREE.Mesh(builder.build(), MAT);
  m.castShadow = cast;
  m.receiveShadow = receive;
  return m;
}

/* =============================== Textures =============================== */
function canvasTexture(w, h, draw) {
  const c = document.createElement('canvas');
  c.width = w;
  c.height = h;
  draw(c.getContext('2d'), w, h);
  const t = new THREE.CanvasTexture(c);
  t.colorSpace = THREE.SRGBColorSpace;
  t.anisotropy = 8;
  return t;
}

const SIGN_FONT = "'Baloo Chettan 2', 'Noto Sans Malayalam', 'Nirmala UI', sans-serif";

function signMesh(title, subtitle, bg, fg, w, h) {
  const tex = canvasTexture(512, Math.round(512 * h / w), (g, cw, ch) => {
    g.fillStyle = bg;
    g.fillRect(0, 0, cw, ch);
    g.strokeStyle = fg;
    g.lineWidth = 10;
    g.strokeRect(10, 10, cw - 20, ch - 20);
    g.fillStyle = fg;
    g.textAlign = 'center';
    g.textBaseline = 'middle';
    g.font = `800 ${Math.round(ch * (subtitle ? 0.4 : 0.52))}px ${SIGN_FONT}`;
    g.fillText(title, cw / 2, ch * (subtitle ? 0.38 : 0.52), cw - 44);
    if (subtitle) {
      g.font = `600 ${Math.round(ch * 0.22)}px ${SIGN_FONT}`;
      g.fillText(subtitle, cw / 2, ch * 0.74, cw - 44);
    }
  });
  return new THREE.Mesh(new THREE.PlaneGeometry(w, h), new THREE.MeshLambertMaterial({ map: tex }));
}

/* =============================== Kerala props =============================== */
const GREENS = ['#1f7a35', '#2b8f3a', '#3fa544', '#227046', '#57a832'];
const WALLS = ['#f6edd8', '#f3d9a4', '#bfe0d6', '#f2b8a0', '#d9e7f5'];
const ROOFS = [['#b6482c', '#993720'], ['#c05a2e', '#a44622'], ['#8f3626', '#78291d']];

function coconutPalm(b, x, z, scale) {
  b.push(x, 0, z, rand(0, 6.28), scale);
  const lean = rand(0.3, 1.1);
  const height = rand(5.6, 7.4);
  let px = 0;
  const parts = 8;
  for (let i = 0; i < parts; i++) {
    const t = (i + 0.5) / parts;
    const nx = lean * t * t;
    const dia = 0.42 - t * 0.17;
    b.add(PRIM.taper, i % 2 ? '#8a6a46' : '#7a5c3c', nx, height * t, 0, dia, height / parts * 1.08, dia,
      0, 0, -Math.atan2(2 * lean * t, height));
    px = lean;
  }
  for (let i = 0; i < 11; i++) {
    const s = rand(0.85, 1.15);
    b.add(LEAF_PALM, pick(GREENS), px, height + rand(-0.12, 0.2), 0, s, s, s, 0, (i / 11) * 6.283 + rand(-0.2, 0.2), rand(-0.18, 0.3));
  }
  for (let i = 0; i < 5; i++) {
    const a = i * 1.26;
    b.add(PRIM.ball, i % 2 ? '#7f9a2b' : '#a07c28', px + Math.cos(a) * 0.24, height - 0.22, Math.sin(a) * 0.24, 0.3, 0.36, 0.3);
  }
  b.pop();
}

function arecaPalm(b, x, z) {
  const h = rand(4.2, 5.6);
  b.push(x, 0, z, rand(0, 6.28));
  b.cyl('#b7b49a', 0, h / 2, 0, 0.13, h);
  for (let i = 1; i < 9; i++) b.cyl('#8f8d76', 0, h * i / 9, 0, 0.15, 0.05);
  b.cyl('#6fae3c', 0, h + 0.2, 0, 0.18, 0.5);
  for (let i = 0; i < 7; i++) b.add(LEAF_ARECA, pick(GREENS), 0, h + 0.45, 0, 1, 1, 1, 0, i * 0.9, rand(0, 0.35));
  b.add(PRIM.ball, '#e08a1e', 0.14, h - 0.1, 0.05, 0.26, 0.34, 0.26);
  b.pop();
}

function bananaPlant(b, x, z, scale = 1) {
  b.push(x, 0, z, rand(0, 6.28), scale * rand(0.85, 1.15));
  b.add(PRIM.taper, '#8cae45', 0, 0.75, 0, 0.26, 1.5, 0.26);
  for (let i = 0; i < 8; i++) {
    const s = rand(0.8, 1.15);
    b.add(LEAF_BANANA, pick(['#4fae3c', '#66bd45', '#3d9a39']), 0, rand(1.15, 1.6), 0, s, s, s, rand(-0.25, 0.25), i * 0.8, rand(0, 0.4));
  }
  if (Math.random() < 0.6) {
    for (let i = 0; i < 6; i++) b.add(PRIM.ball, '#c9c93a', 0.34 + (i % 2) * 0.12, 1.25 - Math.floor(i / 2) * 0.13, 0.05, 0.15, 0.2, 0.15);
    b.add(PRIM.cone, '#7a2140', 0.4, 0.75, 0.05, 0.18, 0.28, 0.18, Math.PI);
  }
  b.pop();
}

function shrub(b, x, z) {
  b.push(x, 0, z, rand(0, 6.28), rand(0.7, 1.25));
  if (Math.random() < 0.5) {
    for (let i = 0; i < 4; i++) {
      b.add(PRIM.ball, pick(GREENS), rand(-0.35, 0.35), rand(0.18, 0.4), rand(-0.35, 0.35), rand(0.5, 0.8), rand(0.4, 0.65), rand(0.5, 0.8));
    }
    const flower = pick(['#e8362f', '#ffb800', '#ff5c9d', '#ffffff']);
    for (let i = 0; i < 6; i++) b.add(PRIM.ball, flower, rand(-0.45, 0.45), rand(0.45, 0.7), rand(-0.45, 0.45), 0.13, 0.11, 0.13);
  } else {
    const c = pick(['#2f9e44', '#73b82c', '#b5473a']);
    for (let i = 0; i < 9; i++) b.add(LEAF_SMALL, c, 0, 0.05, 0, 1, 1, 1, 0, i * 0.7, rand(0, 0.6));
  }
  b.pop();
}

function tiledRoof(b, w, d, y, h, colors) {
  const bands = 6;
  const ridge = Math.max(0.3, w - d * 0.9);
  for (let i = 0; i < bands; i++) {
    const t0 = i / bands, t1 = (i + 1) / bands;
    b.add(roofBand(w + (ridge - w) * t0, d * (1 - t0) + 0.14 * t0, y + h * t0 + (i ? -0.04 : 0),
      w + (ridge - w) * t1, d * (1 - t1) + 0.14 * t1, y + h * t1), colors[i % 2]);
  }
  b.box('#6d2517', 0, y + h + 0.04, 0, ridge + 0.2, 0.13, 0.22);
  b.add(PRIM.cone, '#d9a13b', -ridge / 2, y + h + 0.25, 0, 0.18, 0.34, 0.18);
  b.add(PRIM.cone, '#d9a13b', ridge / 2, y + h + 0.25, 0, 0.18, 0.34, 0.18);
  b.box('#5b3620', 0, y + 0.02, d / 2 - 0.02, w, 0.14, 0.1);
  b.box('#5b3620', 0, y + 0.02, -d / 2 + 0.02, w, 0.14, 0.1);
}

function window3d(b, x, y, z) {
  b.box('#5b3620', x, y, z, 0.72, 0.82, 0.08);
  b.box('#21364a', x, y, z + 0.04, 0.56, 0.66, 0.04);
  for (let i = -2; i <= 2; i++) b.box('#c9a46a', x + i * 0.11, y, z + 0.07, 0.035, 0.66, 0.03);
}

// Front of the house faces +z.
function keralaHouse(b) {
  const wall = pick(WALLS);
  const roof = pick(ROOFS);
  b.box('#9b5a3c', 0, 0.18, 0.35, 4.8, 0.36, 3.9);
  b.box(wall, 0, 1.33, -0.25, 4.0, 1.95, 2.4);
  b.box('#5b3620', 0, 1.14, 0.98, 0.86, 1.56, 0.1);
  b.box('#7a4a2a', -0.19, 1.14, 1.05, 0.3, 1.38, 0.04);
  b.box('#7a4a2a', 0.19, 1.14, 1.05, 0.3, 1.38, 0.04);
  window3d(b, -1.3, 1.35, 0.97);
  window3d(b, 1.3, 1.35, 0.97);
  for (const x of [-2.2, -0.75, 0.75, 2.2]) {
    b.box('#cbb894', x, 0.5, 2.1, 0.28, 0.28, 0.28);
    b.add(PRIM.taper, '#7a4a2a', x, 1.45, 2.1, 0.19, 1.75, 0.19);
  }
  for (let i = 0; i < 2; i++) b.box('#b46f4c', 0, 0.06 + i * 0.12, 2.62 - i * 0.22, 1.3, 0.12, 0.3);
  tiledRoof(b, 5.3, 4.5, 2.32, 1.55, roof);
  b.push(0, 2.95, 1.3, 0, 1);
  b.box('#5b3620', 0, 0.24, 0, 1.0, 0.48, 0.5);
  tiledRoof(b, 1.5, 1.1, 0.48, 0.5, roof);
  b.pop();
  b.cyl('#c98a2b', 1.55, 0.65, 1.8, 0.3, 0.58);
  b.add(PRIM.sphere, '#2f8f3a', 1.55, 1.05, 1.8, 0.42, 0.36, 0.42);
}

function shopShell(b, wall, awningA, awningB) {
  b.box('#8b6a50', 0, 0.12, 0.2, 3.8, 0.24, 2.8);
  b.box(wall, 0, 1.35, -0.85, 3.5, 2.3, 0.16);
  b.box(wall, -1.7, 1.35, -0.2, 0.16, 2.3, 1.4);
  b.box(wall, 1.7, 1.35, -0.2, 0.16, 2.3, 1.4);
  b.box('#8a5a34', 0, 0.72, 0.5, 3.4, 0.96, 0.4);
  b.box('#c99a5b', 0, 1.23, 0.55, 3.55, 0.09, 0.56);
  for (let row = 0; row < 2; row++) {
    b.box('#6d4527', 0, 1.5 + row * 0.52, -0.66, 3.2, 0.07, 0.3);
    for (let i = 0; i < 11; i++) {
      b.cyl(pick(['#d9422e', '#f0b429', '#2e8bc0', '#5aa845', '#eee6d0']), -1.45 + i * 0.29, 1.67 + row * 0.52, -0.66, 0.19, rand(0.2, 0.32));
    }
  }
  for (const x of [-1.75, 1.75]) b.cyl('#5b3620', x, 1.2, 1.45, 0.1, 2.4);
  for (let i = 0; i < 12; i++) {
    b.box(i % 2 ? awningA : awningB, -1.73 + i * 0.314, 2.42, 1.2, 0.314, 0.06, 1.15, 0.28);
  }
  tiledRoof(b, 4.3, 2.7, 2.56, 0.9, pick(ROOFS));
}

function teaShop(b) {
  shopShell(b, '#7fc4b8', '#1d7a52', '#f4efe0');
  b.cyl('#b8c0c8', -1.0, 1.55, 0.55, 0.38, 0.56);
  b.add(PRIM.sphere, '#d4a63a', -1.0, 1.88, 0.55, 0.36, 0.2, 0.36);
  for (let i = 0; i < 5; i++) b.add(PRIM.taper, '#d8f0f4', -0.2 + i * 0.22, 1.36, 0.62, 0.13, 0.17, 0.13, Math.PI);
  for (let i = 0; i < 3; i++) b.cyl('#e9d3a0', 0.95 + i * 0.3, 1.43, 0.58, 0.25, 0.3);
  for (let i = 0; i < 7; i++) b.add(PRIM.ball, '#f2d338', 1.2 + rand(-0.14, 0.14), 2.1 - i * 0.07, 1.1, 0.13, 0.19, 0.13);
  b.box('#8a5a34', 0, 0.5, 1.55, 2.2, 0.09, 0.36);
  b.box('#6d4527', -0.9, 0.25, 1.55, 0.1, 0.5, 0.3);
  b.box('#6d4527', 0.9, 0.25, 1.55, 0.1, 0.5, 0.3);
}

function groceryShop(b) {
  shopShell(b, '#f3d28a', '#d8462f', '#fff0c9');
  for (let i = 0; i < 5; i++) {
    const x = -1.4 + i * 0.7;
    b.add(PRIM.taper, '#c7ab7a', x, 0.5, 1.05, 0.55, 0.55, 0.55);
    b.add(PRIM.sphere, pick(['#f5f0e2', '#b3261e', '#e0a100', '#6b8e23', '#7a4b2a']), x, 0.78, 1.05, 0.42, 0.2, 0.42);
  }
}

function fruitStall(b) {
  b.box('#8a5a34', 0, 0.75, 0, 2.6, 0.12, 1.2, 0.18);
  for (const x of [-1.2, 1.2]) {
    for (const z of [-0.55, 0.55]) b.cyl('#6d4527', x, z < 0 ? 1.15 : 0.4, z, 0.09, z < 0 ? 2.3 : 0.8);
    b.cyl('#6d4527', x, 1.0, 0.55, 0.07, 2.0);
  }
  for (let i = 0; i < 9; i++) b.box(i % 2 ? '#2e8b57' : '#ffd24a', -1.24 + i * 0.31, 2.18, 0, 0.31, 0.07, 1.7, 0.14);
  const fruit = ['#ff8c1a', '#d9283a', '#8cc63f', '#f4d03f'];
  for (let c = 0; c < 4; c++) {
    for (let i = 0; i < 9; i++) {
      b.add(PRIM.ball, fruit[c], -0.95 + c * 0.63 + (i % 3 - 1) * 0.16, 0.9 - (Math.floor(i / 3) - 1) * 0.04, (Math.floor(i / 3) - 1) * 0.22, 0.18, 0.18, 0.18);
    }
  }
  for (let i = 0; i < 10; i++) b.add(PRIM.ball, '#f2d338', -1.0 + (i % 5) * 0.09, 1.95 - Math.floor(i / 5) * 0.17, 0.6, 0.11, 0.2, 0.11);
  b.add(PRIM.sphere, '#3f7d2c', 1.45, 0.25, 0.4, 0.55, 0.5, 0.55);
}

function busStop(b) {
  b.box('#b9a58a', 0, 0.1, 0, 3.8, 0.2, 1.9);
  b.box('#f1d9a0', 0, 1.25, -0.75, 3.5, 2.1, 0.14);
  b.box('#b33a2a', 0, 0.55, -0.66, 3.5, 0.6, 0.05);
  for (const x of [-1.65, 1.65]) b.cyl('#1f6f50', x, 1.3, 0.75, 0.15, 2.3);
  b.box('#8a5a34', 0, 0.68, -0.4, 2.9, 0.1, 0.46);
  for (const x of [-1.2, 0, 1.2]) b.box('#5b3620', x, 0.43, -0.4, 0.1, 0.45, 0.4);
  tiledRoof(b, 4.3, 2.4, 2.4, 0.85, ROOFS[0]);
}

function compoundWall(b, side, z0, z1) {
  const len = z1 - z0, mid = (z0 + z1) / 2, x = side * 5.75;
  b.box('#b9603f', x, 0.45, mid, 0.26, 0.9, len);
  b.box('#e8dcc0', x, 0.95, mid, 0.36, 0.12, len);
  for (let z = z0; z <= z1 + 0.01; z += len / Math.max(1, Math.round(len / 2.4))) {
    b.box('#e8dcc0', x, 0.6, z, 0.42, 1.2, 0.42);
    b.add(PRIM.cone, '#a8432b', x, 1.33, z, 0.5, 0.28, 0.5);
  }
  for (let z = z0 + 0.3; z < z1; z += 0.6) b.box('#9d4f33', x - side * 0.14, 0.45, z, 0.02, 0.7, 0.04);
}

/* =============================== Scene, lights, sky =============================== */
const canvas = document.getElementById('game');
let renderer;
try {
  renderer = new THREE.WebGLRenderer({ canvas, antialias: true, powerPreference: 'high-performance' });
} catch (err) {
  document.getElementById('loading-text').textContent = 'This browser could not start WebGL.';
  document.querySelector('.spinner').classList.add('hidden');
  throw err;
}
let pixelRatio = Math.min(window.devicePixelRatio || 1, 1.75);
renderer.setPixelRatio(pixelRatio);
renderer.shadowMap.enabled = true;
renderer.shadowMap.type = THREE.PCFShadowMap;
renderer.toneMapping = THREE.ACESFilmicToneMapping;
renderer.toneMappingExposure = 1.05;
renderer.outputColorSpace = THREE.SRGBColorSpace;

const scene = new THREE.Scene();
scene.background = new THREE.Color('#bfe6f7');
scene.fog = new THREE.Fog('#c6e8f2', 55, 175);
const camera = new THREE.PerspectiveCamera(60, 1, 0.1, 600);

scene.add(new THREE.HemisphereLight('#cfeaff', '#6f7a3a', 1.35));
const sun = new THREE.DirectionalLight('#ffe9bd', 2.6);
sun.position.set(-18, 30, 12);
sun.target.position.set(0, 0, -18);
sun.castShadow = true;
sun.shadow.mapSize.set(2048, 2048);
Object.assign(sun.shadow.camera, { left: -32, right: 32, top: 34, bottom: -34, near: 1, far: 100 });
sun.shadow.bias = -0.0005;
sun.shadow.normalBias = 0.03;
scene.add(sun, sun.target);

function buildSky() {
  const sky = new THREE.Mesh(
    new THREE.SphereGeometry(420, 24, 16),
    new THREE.ShaderMaterial({
      side: THREE.BackSide,
      depthWrite: false,
      fog: false,
      vertexShader: 'varying vec3 vDir; void main(){ vDir = normalize(position); gl_Position = projectionMatrix * modelViewMatrix * vec4(position,1.0); }',
      fragmentShader: `
        varying vec3 vDir;
        void main(){
          float h = clamp(vDir.y, 0.0, 1.0);
          vec3 col = mix(vec3(0.60,0.80,0.89), vec3(0.09,0.34,0.76), pow(h, 0.55));
          float s = max(dot(vDir, normalize(vec3(-0.45,0.32,-0.83))), 0.0);
          col += vec3(1.0,0.82,0.45) * (pow(s, 600.0) * 1.3 + pow(s, 14.0) * 0.22);
          gl_FragColor = vec4(col, 1.0);
          #include <colorspace_fragment>
        }`
    })
  );
  scene.add(sky);

  const puff = canvasTexture(128, 128, (g) => {
    const grd = g.createRadialGradient(64, 64, 4, 64, 64, 62);
    grd.addColorStop(0, 'rgba(255,255,255,0.95)');
    grd.addColorStop(0.6, 'rgba(255,255,255,0.55)');
    grd.addColorStop(1, 'rgba(255,255,255,0)');
    g.fillStyle = grd;
    g.fillRect(0, 0, 128, 128);
  });
  const cloudMat = new THREE.SpriteMaterial({ map: puff, fog: false, transparent: true, depthWrite: false, opacity: 0.9 });
  for (let c = 0; c < 9; c++) {
    const cx = -220 + c * 55 + rand(-20, 20), cy = rand(48, 95);
    for (let i = 0; i < 6; i++) {
      const s = new THREE.Sprite(cloudMat);
      s.position.set(cx + i * 9 - 22 + rand(-3, 3), cy + rand(-3, 3), -290);
      const size = rand(16, 30);
      s.scale.set(size, size * 0.62, 1);
      scene.add(s);
    }
  }

  // Layered hills of the Western Ghats.
  const hillGeo = new THREE.SphereGeometry(1, 20, 12);
  const layers = [['#5f9c79', -200, 16], ['#7fb3a4', -240, 28], ['#9cc6cb', -280, 42]];
  for (const [color, z, height] of layers) {
    const mat = new THREE.MeshBasicMaterial({ color, fog: false });
    for (let x = -260; x <= 260; x += 52) {
      const hill = new THREE.Mesh(hillGeo, mat);
      hill.position.set(x + rand(-18, 18), -3, z + rand(-6, 6));
      hill.scale.set(rand(38, 62), height * rand(0.6, 1.15), 16);
      scene.add(hill);
    }
  }
}

/* =============================== Road generation =============================== */
function asphaltTexture() {
  return canvasTexture(512, 1024, (g, w, h) => {
    g.fillStyle = '#474a4f';
    g.fillRect(0, 0, w, h);
    for (let i = 0; i < 14000; i++) {
      const v = randInt(45, 115);
      g.fillStyle = `rgba(${v},${v},${v + 4},0.55)`;
      g.fillRect(Math.random() * w, Math.random() * h, rand(1, 3), rand(1, 3));
    }
    // Lanes are centred at -2.2, 0 and 2.2 on a 7.4 unit road.
    const px = (x) => (x + 3.7) / 7.4 * w;
    g.fillStyle = '#f4f1e6';
    for (const x of [-1.1, 1.1]) {
      for (let y = 0; y < h; y += h / 4) g.fillRect(px(x) - 5, y, 10, h / 8);
    }
    g.fillStyle = '#ffd43b';
    g.fillRect(px(-3.4) - 5, 0, 10, h);
    g.fillRect(px(3.4) - 5, 0, 10, h);
  });
}

function grassTexture(base, speck) {
  const t = canvasTexture(256, 256, (g) => {
    g.fillStyle = base;
    g.fillRect(0, 0, 256, 256);
    for (let i = 0; i < 2600; i++) {
      g.fillStyle = pick(speck);
      g.fillRect(Math.random() * 256, Math.random() * 256, 2, rand(2, 6));
    }
  });
  t.wrapS = t.wrapT = THREE.RepeatWrapping;
  t.repeat.set(8, 4);
  return t;
}

// Theme content lives on one side of a segment. side is -1 (left) or +1 (right).
function faceRoad(side) { return -side * 1.08; }

const THEMES = {
  houses(b, side, extras) {
    b.push(side * 10.8, 0, rand(-3, 3), faceRoad(side));
    keralaHouse(b);
    b.pop();
    compoundWall(b, side, -11, -3);
    compoundWall(b, side, 3, 11);
    coconutPalm(b, side * 7.4, -8, 1);
    coconutPalm(b, side * 15, 7, 1.15);
    arecaPalm(b, side * 7, 8.5);
    arecaPalm(b, side * 8, 10);
    bananaPlant(b, side * 9.5, -9.5);
    bananaPlant(b, side * 15, -5);
    for (let i = 0; i < 6; i++) shrub(b, side * rand(6.4, 7.6), rand(-11, 11));
  },
  tea(b, side, extras) {
    b.push(side * 8.3, 0, 0, faceRoad(side));
    teaShop(b);
    b.pop();
    const sign = signMesh('ചായക്കട', 'TEA SHOP', '#0f5c3b', '#ffe27a', 2.7, 0.85);
    sign.position.set(side * 6.85, 3.0, 0.75);
    sign.rotation.y = faceRoad(side);
    extras.add(sign);
    coconutPalm(b, side * 12, -6, 1.1);
    coconutPalm(b, side * 6.8, 8, 0.95);
    bananaPlant(b, side * 11, 6);
    bananaPlant(b, side * 12.5, 8);
    for (let i = 0; i < 7; i++) shrub(b, side * rand(6, 7), pick([-1, 1]) * rand(4, 11));
  },
  grocery(b, side, extras) {
    b.push(side * 8.3, 0, -3, faceRoad(side));
    groceryShop(b);
    b.pop();
    const sign = signMesh('പലചരക്ക് കട', 'GROCERY STORE', '#b3261e', '#fff3c4', 2.9, 0.9);
    sign.position.set(side * 6.85, 3.02, -2.25);
    sign.rotation.y = faceRoad(side);
    extras.add(sign);
    b.push(side * 7.2, 0, 6, faceRoad(side));
    fruitStall(b);
    b.pop();
    coconutPalm(b, side * 12, 3, 1.05);
    arecaPalm(b, side * 11, -9);
    arecaPalm(b, side * 6.5, 10.5);
    for (let i = 0; i < 4; i++) shrub(b, side * rand(10, 14), rand(-11, 11));
  },
  banana(b, side, extras) {
    for (let x = 0; x < 4; x++) {
      for (let z = -9; z <= 9; z += 3.6) bananaPlant(b, side * (7.2 + x * 2.4 + rand(-0.4, 0.4)), z + rand(-0.6, 0.6), 1.1);
    }
    coconutPalm(b, side * 6.4, rand(-10, 10), 1);
    coconutPalm(b, side * 17, rand(-10, 10), 1.2);
    for (let i = 0; i < 5; i++) shrub(b, side * rand(5.6, 6.3), rand(-11, 11));
  },
  paddy(b, side, extras) {
    b.box('#8a6a3d', side * 12.6, 0.05, 0, 12.6, 0.1, 20.6);
    b.box('#7dbb8d', side * 12.6, 0.11, 0, 12, 0.04, 20);
    for (let x = 7; x <= 18.3; x += 0.75) {
      for (let z = -9.6; z <= 9.6; z += 0.8) {
        b.add(PRIM.cone, pick(['#8fd13f', '#a5dc45', '#79c23a']), side * (x + rand(-0.12, 0.12)), 0.32, z + rand(-0.15, 0.15), 0.34, rand(0.35, 0.55), 0.34, rand(-0.1, 0.1), 0, rand(-0.1, 0.1));
      }
    }
    b.box('#9a7b4f', side * 12.6, 0.16, 0, 12.6, 0.14, 0.5);
    arecaPalm(b, side * 5.8, -11);
    coconutPalm(b, side * 6, 11, 1);
    coconutPalm(b, side * 20.5, -6, 1.2);
    coconutPalm(b, side * 21, 5, 1.1);
  },
  pond(b, side, extras) {
    for (let i = 0; i < 34; i++) {
      const a = (i / 34) * 6.283;
      b.add(PRIM.rock, pick(['#8d8f86', '#a39f90', '#76786f']), side * (11.5 + Math.cos(a) * 4.6), 0.14, Math.sin(a) * 7.6, rand(0.9, 1.4), rand(0.4, 0.7), rand(0.9, 1.4), 0, a, 0);
    }
    b.add(PRIM.cyl, '#3f9fc0', side * 11.5, 0.05, 0, 9.2, 0.08, 15.2);
    for (let i = 0; i < 16; i++) {
      const x = side * (11.5 + rand(-3, 3)), z = rand(-5.5, 5.5);
      b.cyl('#3f9142', x, 0.11, z, rand(0.45, 0.8), 0.03);
      if (i % 3 === 0) {
        for (let p = 0; p < 6; p++) b.add(LEAF_SMALL, '#ff7fb0', x, 0.14, z, 0.34, 0.5, 0.8, 0, p * 1.047, 0.2);
      }
    }
    for (let z = -10; z <= 10; z += 4) coconutPalm(b, side * rand(17, 20), z, rand(0.9, 1.2));
    bananaPlant(b, side * 6.5, -9);
    arecaPalm(b, side * 6.5, 9.5);
    for (let i = 0; i < 6; i++) shrub(b, side * rand(5.8, 6.5), rand(-10, 10));
  },
  busstop(b, side, extras) {
    b.push(side * 7.6, 0, 0, faceRoad(side));
    busStop(b);
    b.pop();
    const sign = signMesh('ബസ് സ്റ്റോപ്പ്', 'BUS STOP', '#ffd23f', '#16324a', 2.6, 0.78);
    sign.position.set(side * 6.4, 2.72, 0.7);
    sign.rotation.y = faceRoad(side);
    extras.add(sign);
    b.cyl('#77706a', side * 5.5, 0.9, 8, 0.1, 1.8);
    const board = signMesh('കുമരകം 4 km', 'ആലപ്പുഴ 16 km', '#1b7a43', '#ffffff', 1.9, 1.0);
    board.position.set(side * 5.6, 2.0, 8);
    board.rotation.y = -side * 0.3;
    extras.add(board);
    compoundWall(b, side, -11, -3.6);
    for (let i = 0; i < 4; i++) coconutPalm(b, side * rand(11, 17), -9 + i * 6, rand(0.9, 1.2));
    for (let i = 0; i < 5; i++) bananaPlant(b, side * rand(10, 16), rand(-11, 11));
  }
};
const THEME_NAMES = Object.keys(THEMES);

class World {
  constructor() {
    this.segments = [];
    this.themeGeo = { '-1': [], '1': [] };
    this.buildThemes();
    this.buildSegments();
    this.buildInstances();
  }

  buildThemes() {
    for (const side of [-1, 1]) {
      for (const name of THEME_NAMES) {
        const b = new Builder();
        const extras = new THREE.Group();
        THEMES[name](b, side, extras);
        const group = new THREE.Group();
        group.add(mergedMesh(b), extras);
        this.themeGeo[side].push(group);
      }
    }
  }

  buildSegments() {
    const roadMat = new THREE.MeshStandardMaterial({ map: asphaltTexture(), roughness: 0.93 });
    const groundMat = new THREE.MeshStandardMaterial({ map: grassTexture('#5fa83b', ['#4c922f', '#73bd47', '#89c74d']), roughness: 1 });
    const roadGeo = new THREE.PlaneGeometry(7.4, SEG_LEN);
    const groundGeo = new THREE.PlaneGeometry(60, SEG_LEN);

    // Curbs, drainage channels, electric pole and wires are identical on every segment.
    const b = new Builder();
    for (const s of [-1, 1]) {
      b.box('#8b6f4e', s * 4.05, -0.02, 0, 0.7, 0.08, SEG_LEN);
      b.box('#c9c5b6', s * 4.45, 0.07, 0, 0.16, 0.22, SEG_LEN);
      b.box('#2f6f78', s * 4.78, 0.02, 0, 0.5, 0.05, SEG_LEN);
      b.box('#c9c5b6', s * 5.11, 0.07, 0, 0.16, 0.22, SEG_LEN);
      for (let z = -SEG_LEN / 2 + 1; z < SEG_LEN / 2; z += 2) {
        b.box(Math.round((z + 100) / 2) % 2 ? '#1d1d1f' : '#f2c230', s * 4.45, 0.19, z, 0.17, 0.03, 1);
      }
    }
    b.cyl('#8d8a84', -5.35, 3.4, 0, 0.24, 6.8);
    b.box('#6b675f', -5.35, 6.35, 0, 1.5, 0.09, 0.12);
    b.box('#6b675f', -5.35, 5.85, 0, 1.1, 0.09, 0.12);
    for (const dx of [-0.65, 0.65, -0.45, 0.45]) {
      const y = Math.abs(dx) > 0.5 ? 6.45 : 5.95;
      b.cyl('#e8eef2', -5.35 + dx, y, 0, 0.1, 0.14);
      b.box('#222428', -5.35 + dx, y + 0.02, 0, 0.018, 0.018, SEG_LEN);
    }
    const trim = b.build();

    for (let i = 0; i < SEG_COUNT; i++) {
      const group = new THREE.Group();
      const road = new THREE.Mesh(roadGeo, roadMat);
      road.rotation.x = -Math.PI / 2;
      road.position.y = 0.005;
      road.receiveShadow = true;
      const ground = new THREE.Mesh(groundGeo, groundMat);
      ground.rotation.x = -Math.PI / 2;
      ground.position.y = -0.07;
      ground.receiveShadow = true;
      const details = new THREE.Mesh(trim, MAT);
      details.castShadow = details.receiveShadow = true;
      group.add(road, ground, details);
      const sides = { '-1': [], '1': [] };
      for (const side of [-1, 1]) {
        for (const theme of this.themeGeo[side]) {
          const copy = theme.clone();
          copy.visible = false;
          group.add(copy);
          sides[side].push(copy);
        }
      }
      group.position.z = 14 - i * SEG_LEN;
      scene.add(group);
      this.segments.push({ group, sides, current: { '-1': -1, '1': -1 } });
    }
    this.themeCursor = 0;
    for (const seg of this.segments) this.dress(seg);
  }

  dress(seg) {
    // Cycle through themes with a random skip so neighbours differ.
    this.themeCursor += 1 + randInt(0, 2);
    const n = THEME_NAMES.length;
    const picks = { '-1': this.themeCursor % n, '1': (this.themeCursor + 2 + randInt(0, 2)) % n };
    for (const side of [-1, 1]) {
      if (seg.current[side] >= 0) seg.sides[side][seg.current[side]].visible = false;
      seg.sides[side][picks[side]].visible = true;
      seg.current[side] = picks[side];
    }
  }

  // Instanced grass tufts and a dense belt of distant coconut palms.
  buildInstances() {
    const tuft = new Builder();
    for (let i = 0; i < 6; i++) tuft.add(LEAF_SMALL, i % 2 ? '#62ad35' : '#8cc84a', 0, 0, 0, 0.55, 0.65, 0.5, 0, i * 1.05, 0.5);
    this.grass = this.makeField(tuft.build(), 420, false, (i) => ({
      x: (i % 2 ? 1 : -1) * rand(5.25, 6.6), z: rand(-190, 24), s: rand(0.6, 1.25), r: rand(0, 6.28)
    }));
    const palm = new Builder();
    coconutPalm(palm, 0, 0, 1);
    this.farPalms = this.makeField(palm.build(), 150, false, (i) => ({
      x: (i % 2 ? 1 : -1) * rand(22, 46), z: rand(-190, 24), s: rand(0.8, 1.35), r: rand(0, 6.28)
    }));
  }

  makeField(geo, count, shadows, spec) {
    const mesh = new THREE.InstancedMesh(geo, MAT, count);
    mesh.frustumCulled = false;
    mesh.castShadow = shadows;
    const items = [];
    for (let i = 0; i < count; i++) items.push(spec(i));
    scene.add(mesh);
    const field = { mesh, items, dummy: new THREE.Object3D() };
    this.moveField(field, 0);
    return field;
  }

  moveField(field, dz) {
    const { mesh, items, dummy } = field;
    for (let i = 0; i < items.length; i++) {
      const it = items[i];
      it.z += dz;
      if (it.z > 24) it.z -= 214;
      dummy.position.set(it.x, 0, it.z);
      dummy.rotation.y = it.r;
      dummy.scale.setScalar(it.s);
      dummy.updateMatrix();
      mesh.setMatrixAt(i, dummy.matrix);
    }
    mesh.instanceMatrix.needsUpdate = true;
  }

  update(dz) {
    for (const seg of this.segments) {
      seg.group.position.z += dz;
      if (seg.group.position.z > 14 + SEG_LEN) {
        seg.group.position.z -= SEG_LEN * SEG_COUNT;
        this.dress(seg);
      }
    }
    this.moveField(this.grass, dz);
    this.moveField(this.farPalms, dz);
  }
}

/* =============================== Player and character animation =============================== */
class Player {
  constructor() {
    this.root = new THREE.Group();
    this.buildModel();
    this.legPose = [[0, 0], [0, 0]];
    this.armPose = [[0, 0, 0], [0, 0, 0]];
    scene.add(this.root);
    this.reset();
  }

  part(parent, geo, color, x, y, z, sx, sy, sz, rx = 0, ry = 0, rz = 0) {
    let mat = this.mats.get(color);
    if (!mat) {
      mat = new THREE.MeshStandardMaterial({ color, roughness: 0.7 });
      this.mats.set(color, mat);
    }
    const m = new THREE.Mesh(geo, mat);
    m.position.set(x, y, z);
    m.scale.set(sx, sy, sz);
    m.rotation.set(rx, ry, rz);
    m.castShadow = true;
    parent.add(m);
    return m;
  }

  joint(parent, x, y, z) {
    const g = new THREE.Group();
    g.position.set(x, y, z);
    parent.add(g);
    return g;
  }

  // The boy faces -z, so the camera sees his back and backpack.
  buildModel() {
    this.mats = new Map();
    const { sphere, cyl, taper, box } = PRIM;
    const skin = '#c98a5e', shirt = '#f2542d', trim = '#ffd23f', pants = '#232b45', shoe = '#f4f4f4', hair = '#19120e';

    this.hips = this.joint(this.root, 0, 0.92, 0);
    this.part(this.hips, sphere, pants, 0, 0.02, 0, 0.48, 0.3, 0.34);
    this.torso = this.joint(this.hips, 0, 0.08, 0);
    this.part(this.torso, taper, shirt, 0, 0.29, 0, 0.56, 0.58, 0.38, Math.PI);
    this.part(this.torso, sphere, shirt, 0, 0.56, 0, 0.62, 0.24, 0.36);
    this.part(this.torso, cyl, trim, 0, 0.04, 0, 0.43, 0.07, 0.31);

    this.part(this.torso, box, '#14785a', 0, 0.34, 0.27, 0.4, 0.46, 0.2);
    this.part(this.torso, sphere, '#14785a', 0, 0.56, 0.27, 0.4, 0.2, 0.2);
    this.part(this.torso, box, '#0d5740', 0, 0.22, 0.39, 0.29, 0.19, 0.06);
    this.part(this.torso, box, trim, 0, 0.45, 0.375, 0.3, 0.035, 0.02);
    for (const s of [-1, 1]) this.part(this.torso, box, '#0d5740', s * 0.17, 0.42, -0.2, 0.07, 0.4, 0.04, -0.08);

    this.head = this.joint(this.torso, 0, 0.68, 0);
    this.part(this.head, cyl, skin, 0, 0.01, 0, 0.14, 0.14, 0.14);
    this.part(this.head, sphere, skin, 0, 0.23, 0, 0.42, 0.44, 0.4);
    this.part(this.head, sphere, hair, 0, 0.31, 0.035, 0.47, 0.34, 0.45);
    this.part(this.head, sphere, hair, 0, 0.22, 0.09, 0.42, 0.34, 0.3);
    this.part(this.head, sphere, hair, 0.05, 0.43, -0.09, 0.28, 0.16, 0.24, 0.3);
    for (const s of [-1, 1]) {
      this.part(this.head, sphere, skin, s * 0.215, 0.22, 0, 0.08, 0.12, 0.08);
      this.part(this.head, sphere, '#ffffff', s * 0.085, 0.24, -0.18, 0.08, 0.09, 0.05);
      this.part(this.head, sphere, hair, s * 0.085, 0.24, -0.208, 0.045, 0.055, 0.025);
    }
    this.part(this.head, sphere, '#8d3b2b', 0, 0.13, -0.185, 0.11, 0.035, 0.04);

    this.arms = [-1, 1].map((s) => {
      const shoulder = this.joint(this.torso, s * 0.34, 0.54, 0);
      this.part(shoulder, sphere, shirt, 0, 0, 0, 0.19, 0.19, 0.19);
      this.part(shoulder, taper, shirt, 0, -0.11, 0, 0.17, 0.24, 0.17, Math.PI);
      this.part(shoulder, cyl, skin, 0, -0.26, 0, 0.11, 0.14, 0.11);
      const elbow = this.joint(shoulder, 0, -0.32, 0);
      this.part(elbow, taper, skin, 0, -0.13, 0, 0.12, 0.28, 0.12, Math.PI);
      this.part(elbow, sphere, skin, 0, -0.3, 0, 0.13, 0.15, 0.12);
      return { shoulder, elbow, side: s };
    });

    this.legs = [-1, 1].map((s) => {
      const hip = this.joint(this.hips, s * 0.14, 0, 0);
      this.part(hip, taper, pants, 0, -0.21, 0, 0.23, 0.44, 0.23, Math.PI);
      const knee = this.joint(hip, 0, -0.43, 0);
      this.part(knee, sphere, pants, 0, 0, 0, 0.17, 0.17, 0.17);
      this.part(knee, taper, pants, 0, -0.19, 0, 0.18, 0.4, 0.18, Math.PI);
      this.part(knee, sphere, shoe, 0, -0.42, -0.07, 0.22, 0.16, 0.38);
      this.part(knee, box, '#e8362f', 0, -0.485, -0.07, 0.2, 0.05, 0.36);
      return { hip, knee, side: s };
    });
  }

  reset() {
    this.lane = 1;
    this.x = 0;
    this.y = 0;
    this.vy = 0;
    this.slideTimer = 0;
    this.phase = 0;
    this.crash = 0;
    this.dead = false;
    this.stepCount = 0;
    this.root.position.set(0, 0, 0);
    this.root.rotation.set(0, 0, 0);
    this.hips.rotation.set(0, 0, 0);
  }

  get sliding() { return this.slideTimer > 0; }
  get grounded() { return this.y <= 0.001 && this.vy <= 0; }
  get height() { return this.sliding ? 0.85 : 1.75; }

  move(dir) { this.lane = clamp(this.lane + dir, 0, 2); }

  jump() {
    if (!this.grounded) return false;
    this.vy = JUMP_VELOCITY;
    this.slideTimer = 0;
    return true;
  }

  slide() {
    if (this.sliding) return false;
    this.slideTimer = SLIDE_TIME;
    if (!this.grounded) this.vy = -14;
    return true;
  }

  // Returns true on the frames where a foot strikes the road.
  update(dt, speed) {
    if (this.dead) {
      this.crash = Math.min(1, this.crash + dt * 2.6);
      this.y = Math.max(0, this.y - 7 * dt);
      this.root.position.y = this.y;
      this.hips.rotation.x = 1.45 * this.crash;
      this.hips.position.y = 0.92 - 0.62 * this.crash;
      for (const a of this.arms) a.shoulder.rotation.set(2.6 * this.crash, 0, a.side * 0.7 * this.crash);
      for (const l of this.legs) { l.hip.rotation.x = 0.5 * this.crash * l.side; l.knee.rotation.x = -0.4; }
      return false;
    }

    const target = LANES[this.lane];
    this.x = damp(this.x, target, 16, dt);
    this.vy -= GRAVITY * dt;
    this.y += this.vy * dt;
    if (this.y <= 0) { this.y = 0; this.vy = 0; }
    this.slideTimer = Math.max(0, this.slideTimer - dt);

    this.phase += dt * (7 + speed * 0.28);
    const s = Math.sin(this.phase), c = Math.cos(this.phase);
    const lean = target - this.x;
    this.root.position.set(this.x, this.y, 0);
    this.root.rotation.z = -lean * 0.12;
    this.root.rotation.y = -lean * 0.22;

    let hipY = 0.92, hipRx = -0.14, twist = s * 0.14;
    const [legL, legR] = this.legPose;
    const [armL, armR] = this.armPose;
    if (this.sliding) {
      hipY = 0.36;
      hipRx = 1.18;
      twist = 0;
      setPose(legL, 0.32, -0.08);
      setPose(legR, 0.72, -0.95);
      setPose(armL, -0.5, 0.35, -0.55);
      setPose(armR, 0.9, 0.9, 0.35);
    } else if (!this.grounded) {
      hipRx = -0.2;
      setPose(legL, 1.15, -1.55);
      setPose(legR, 0.2, -1.1);
      setPose(armL, 2.1, 0.5, -0.35);
      setPose(armR, -0.6, 0.9, 0.35);
    } else {
      hipY = 0.92 + Math.abs(c) * 0.09;
      setPose(legL, s * 0.95, -0.2 - Math.max(0, c) * 1.35);
      setPose(legR, -s * 0.95, -0.2 - Math.max(0, -c) * 1.35);
      setPose(armL, -s, 1.25, -0.12);
      setPose(armR, s, 1.25, 0.12);
    }

    const rate = 22;
    this.hips.position.y = damp(this.hips.position.y, hipY, rate, dt);
    this.hips.rotation.x = damp(this.hips.rotation.x, hipRx, rate, dt);
    this.torso.rotation.y = twist;
    this.head.rotation.y = -twist * 0.7;
    this.head.rotation.x = this.sliding ? -0.85 : 0.08;
    for (let i = 0; i < 2; i++) {
      const leg = this.legs[i], arm = this.arms[i];
      const lp = this.legPose[i], ap = this.armPose[i];
      leg.hip.rotation.x = damp(leg.hip.rotation.x, lp[0], rate, dt);
      leg.knee.rotation.x = damp(leg.knee.rotation.x, lp[1], rate, dt);
      arm.shoulder.rotation.x = damp(arm.shoulder.rotation.x, ap[0], rate, dt);
      arm.elbow.rotation.x = damp(arm.elbow.rotation.x, ap[1], rate, dt);
      arm.shoulder.rotation.z = damp(arm.shoulder.rotation.z, ap[2], rate, dt);
    }

    const steps = Math.floor(this.phase / Math.PI);
    const struck = steps !== this.stepCount && this.grounded && !this.sliding;
    this.stepCount = steps;
    return struck;
  }
}

/* =============================== Obstacle manager =============================== */
// kind: 'jump' (low), 'slide' (overhead) or 'dodge' (change lane).
// y0..y1 and d are the collision box; it matches the visible model.
const OBSTACLES = {
  crate: {
    kind: 'jump', y0: 0, y1: 0.95, w: 1.3, d: 0.95,
    build(b) {
      b.box('#b7813f', 0, 0.47, 0, 1.2, 0.9, 0.9);
      for (const z of [-0.47, 0.47]) {
        for (const y of [0.07, 0.87]) b.box('#7d5124', 0, y, z, 1.3, 0.14, 0.06);
        for (const x of [-0.58, 0.58]) b.box('#7d5124', x, 0.47, z, 0.14, 0.94, 0.07);
        b.box('#8d5d2b', 0, 0.47, z, 0.12, 1.25, 0.04, 0, 0, 0.93);
      }
      b.box('#c99752', 0, 0.94, 0, 1.24, 0.04, 0.94);
    }
  },
  bananaBox: {
    kind: 'jump', y0: 0, y1: 0.85, w: 1.45, d: 0.9,
    build(b) {
      b.box('#c9a15f', 0, 0.28, 0, 1.45, 0.54, 0.9);
      b.box('#1f7a46', 0, 0.3, 0.46, 1.1, 0.22, 0.02);
      for (let i = 0; i < 22; i++) {
        b.add(PRIM.ball, i % 3 ? '#f7d431' : '#e9be1c', -0.55 + (i % 6) * 0.22, 0.6 + Math.floor(i / 12) * 0.14, -0.24 + (Math.floor(i / 6) % 2) * 0.46, 0.18, 0.17, 0.42, 0, rand(-0.4, 0.4), 0);
      }
    }
  },
  rocks: {
    kind: 'jump', y0: 0, y1: 0.72, w: 1.4, d: 0.9,
    build(b) {
      b.add(PRIM.rock, '#83857d', -0.25, 0.3, 0, 0.95, 0.85, 0.85, 0.3, 0.5, 0);
      b.add(PRIM.rock, '#9a968a', 0.4, 0.24, 0.1, 0.75, 0.65, 0.7, 0, 1.2, 0.4);
      b.add(PRIM.rock, '#6e7068', 0.12, 0.13, 0.35, 0.45, 0.35, 0.4);
    }
  },
  barricade: {
    kind: 'jump', y0: 0, y1: 0.95, w: 1.75, d: 0.45,
    build(b) {
      for (const x of [-0.72, 0.72]) {
        b.box('#4b4f57', x, 0.45, 0, 0.1, 0.9, 0.1);
        b.box('#4b4f57', x, 0.04, 0, 0.18, 0.08, 0.55);
      }
      for (const y of [0.45, 0.8]) {
        b.box('#f7f7f2', 0, y, 0, 1.75, 0.26, 0.1);
        for (let x = -0.65; x <= 0.7; x += 0.43) b.box('#e5372a', x, y, 0.055, 0.17, 0.3, 0.012, 0, 0, -0.6);
      }
    }
  },
  branch: {
    kind: 'jump', y0: 0, y1: 0.66, w: 1.95, d: 0.75,
    build(b) {
      b.add(PRIM.taper, '#6b4a2b', 0, 0.28, 0, 0.46, 2.0, 0.46, 0, 0.1, Math.PI / 2);
      b.cyl('#7a5834', 0.3, 0.45, 0, 0.16, 0.55, 0, 0, -0.8);
      b.cyl('#7a5834', -0.45, 0.42, 0.1, 0.12, 0.4, 0.3, 0, 0.7);
      for (let i = 0; i < 12; i++) b.add(LEAF_SMALL, pick(['#4e9b35', '#7ab23b', '#b59a35']), rand(-0.9, 0.9), 0.3, rand(-0.1, 0.1), 0.7, 0.45, 0.9, 0, rand(0, 6.28), 0.2);
    }
  },
  cart: {
    kind: 'dodge', y0: 0, y1: 2.05, w: 1.7, d: 1.5,
    build(b) {
      b.box('#8a5a30', 0, 0.82, 0, 1.45, 0.16, 1.5);
      for (const x of [-0.72, 0.72]) {
        b.box('#a2703c', x, 1.1, 0, 0.09, 0.42, 1.5);
        b.add(PRIM.torus, '#3d2817', x * 1.12, 0.55, 0.05, 1.0, 1.0, 1.7, 0, Math.PI / 2, 0);
        for (let i = 0; i < 4; i++) b.box('#7a5330', x * 1.12, 0.55, 0.05, 0.06, 0.95, 0.07, i * Math.PI / 4);
        b.cyl('#c58a2e', x * 1.12, 0.55, 0.05, 0.2, 0.14, 0, 0, Math.PI / 2);
      }
      for (let i = 0; i < 16; i++) {
        const row = Math.floor(i / 6);
        b.add(PRIM.ball, i % 2 ? '#8a9c2c' : '#a8792a', -0.45 + (i % 3) * 0.45, 1.12 + row * 0.33, -0.4 + (Math.floor(i / 3) % 2) * 0.55, 0.46, 0.5, 0.46);
      }
      b.add(PRIM.ball, '#8a9c2c', 0, 1.82, -0.1, 0.46, 0.46, 0.46);
      for (const x of [-0.5, 0.5]) b.cyl('#6d4527', x, 0.66, 1.1, 0.09, 0.95, 1.35);
    }
  },
  roadwork: {
    kind: 'dodge', y0: 0, y1: 2.3, w: 1.6, d: 0.5,
    build(b) {
      for (const x of [-0.65, 0.65]) {
        b.box('#53575e', x, 1.0, 0, 0.11, 2.0, 0.11);
        b.box('#53575e', x, 0.05, 0, 0.3, 0.1, 0.5);
      }
      b.box('#d92f23', 0, 1.6, 0, 1.6, 1.3, 0.1);
      b.box('#f5f1e4', 0, 0.62, 0, 1.55, 0.45, 0.1);
      for (let x = -0.55; x <= 0.6; x += 0.37) b.box('#1c1c1f', x, 0.62, 0.056, 0.15, 0.5, 0.012, 0, 0, -0.6);
      b.add(PRIM.ball, '#ffb200', 0, 2.34, 0, 0.22, 0.22, 0.22);
    },
    sign: ['റോഡ് പണി', 'ROAD WORK', '#d92f23', '#ffffff', 1.5, 1.15, 1.6, 0.07]
  },
  banner: {
    kind: 'slide', y0: 1.12, y1: 2.9, w: 1.95, d: 0.4,
    build(b) {
      for (const x of [-1.02, 1.02]) {
        b.cyl('#b08d3e', x, 1.45, 0, 0.11, 2.9);
        for (let y = 0.4; y < 2.9; y += 0.55) b.cyl('#77602a', x, y, 0, 0.14, 0.05);
      }
      b.cyl('#b08d3e', 0, 2.82, 0, 0.11, 2.2, 0, 0, Math.PI / 2);
      b.box('#f6b81f', 0, 1.95, 0, 1.95, 1.3, 0.06);
      for (let i = 0; i < 9; i++) b.add(PRIM.cone, i % 2 ? '#e5372a' : '#1f8a50', -0.86 + i * 0.215, 1.22, 0, 0.21, 0.22, 0.06, Math.PI);
      for (let i = 0; i < 14; i++) b.add(PRIM.ball, i % 2 ? '#ff8c1a' : '#ffffff', -0.94 + i * 0.145, 2.68, 0.08, 0.14, 0.14, 0.14);
    },
    sign: ['ഓണാശംസകൾ', 'SLIDE UNDER', '#f6b81f', '#7a1f12', 1.8, 0.95, 1.95, 0.05]
  },
  treeArch: {
    kind: 'slide', y0: 1.12, y1: 2.3, w: 2.0, d: 0.6,
    build(b) {
      b.add(PRIM.taper, '#6b4a2b', 0, 1.5, 0, 0.52, 2.35, 0.52, 0, 0, Math.PI / 2 + 0.07);
      b.cyl('#5d4025', -1.12, 0.75, 0, 0.3, 1.5, 0, 0, 0.12);
      b.cyl('#5d4025', 1.12, 0.75, 0, 0.3, 1.5, 0, 0, -0.12);
      for (let i = 0; i < 26; i++) b.add(PRIM.ball, pick(GREENS), rand(-1, 1), rand(1.6, 2.05), rand(-0.2, 0.2), rand(0.3, 0.55), rand(0.25, 0.45), rand(0.3, 0.45));
      for (let i = 0; i < 9; i++) b.box('#f7d431', -0.8 + i * 0.2, 1.21, 0.2, 0.09, 0.2, 0.03);
    }
  }
};

class ObstacleManager {
  constructor() {
    this.pool = {};
    this.active = [];
    for (const [name, def] of Object.entries(OBSTACLES)) {
      const b = new Builder();
      def.build(b);
      const geo = b.build();
      let signProto = null;
      if (def.sign) {
        const [t, s, bg, fg, w, h, y, z] = def.sign;
        signProto = signMesh(t, s, bg, fg, w, h);
        signProto.position.set(0, y, z);
      }
      this.pool[name] = [];
      for (let i = 0; i < 9; i++) {
        const group = new THREE.Group();
        const mesh = new THREE.Mesh(geo, MAT);
        mesh.castShadow = mesh.receiveShadow = true;
        group.add(mesh);
        if (signProto) group.add(signProto.clone());
        group.visible = false;
        scene.add(group);
        this.pool[name].push({ group, def, name });
      }
    }
    this.byKind = { jump: [], slide: [], dodge: [] };
    for (const [name, def] of Object.entries(OBSTACLES)) this.byKind[def.kind].push(name);
  }

  spawn(kind, lane, z) {
    const free = [];
    for (const name of this.byKind[kind]) {
      const item = this.pool[name].find((o) => !o.group.visible);
      if (item) free.push(item);
    }
    if (!free.length) return false;
    const item = pick(free);
    item.group.position.set(LANES[lane], 0, z);
    item.group.visible = true;
    item.prevZ = z;
    this.active.push(item);
    return true;
  }

  update(dz) {
    for (let i = this.active.length - 1; i >= 0; i--) {
      const o = this.active[i];
      o.prevZ = o.group.position.z;
      o.group.position.z += dz;
      if (o.group.position.z > 12) {
        o.group.visible = false;
        this.active.splice(i, 1);
      }
    }
  }

  reset() {
    for (const o of this.active) o.group.visible = false;
    this.active.length = 0;
  }
}

/* =============================== Collectible manager =============================== */
class CollectibleManager {
  constructor() {
    const b = new Builder();
    b.add(PRIM.sphere, '#ffffff', 0, 0, 0, 0.56, 0.66, 0.56);
    for (let i = 0; i < 3; i++) {
      const a = i * 2.094;
      b.add(PRIM.sphere, '#7a5200', Math.cos(a) * 0.1, 0.29, Math.sin(a) * 0.1, 0.09, 0.07, 0.09);
    }
    b.add(PRIM.torus, '#ffd860', 0, 0, 0, 0.55, 0.55, 0.3, Math.PI / 2);
    const geo = b.build();
    const gold = new THREE.MeshStandardMaterial({
      color: '#ffc21f', vertexColors: true, metalness: 0.65, roughness: 0.25, emissive: '#8a5200', emissiveIntensity: 0.7
    });
    const glowTex = canvasTexture(128, 128, (g) => {
      const grd = g.createRadialGradient(64, 64, 2, 64, 64, 64);
      grd.addColorStop(0, 'rgba(255,240,150,0.9)');
      grd.addColorStop(0.35, 'rgba(255,205,60,0.38)');
      grd.addColorStop(1, 'rgba(255,180,0,0)');
      g.fillStyle = grd;
      g.fillRect(0, 0, 128, 128);
    });
    const glow = new THREE.SpriteMaterial({ map: glowTex, transparent: true, depthWrite: false, blending: THREE.AdditiveBlending });

    this.items = [];
    for (let i = 0; i < 90; i++) {
      const group = new THREE.Group();
      const nut = new THREE.Mesh(geo, gold);
      nut.castShadow = true;
      nut.scale.setScalar(0.82);
      const halo = new THREE.Sprite(glow);
      halo.scale.setScalar(1.2);
      group.add(nut, halo);
      group.visible = false;
      scene.add(group);
      this.items.push({ group, nut, state: 0, t: 0 });
    }

    const sparkMat = new THREE.SpriteMaterial({ map: glowTex, transparent: true, depthWrite: false, blending: THREE.AdditiveBlending });
    this.sparks = [];
    for (let i = 0; i < 48; i++) {
      const s = new THREE.Sprite(sparkMat);
      s.visible = false;
      scene.add(s);
      this.sparks.push({ s, vx: 0, vy: 0, vz: 0, life: 0 });
    }
    this.sparkCursor = 0;
    this.time = 0;
  }

  spawn(lane, y, z) {
    const c = this.items.find((i) => i.state === 0);
    if (!c) return;
    c.state = 1;
    c.group.visible = true;
    c.group.scale.setScalar(1);
    c.group.position.set(LANES[lane], y, z);
    c.prevZ = z;
  }

  burst(x, y, z) {
    for (let i = 0; i < 8; i++) {
      const p = this.sparks[this.sparkCursor++ % this.sparks.length];
      p.s.position.set(x, y, z);
      p.s.visible = true;
      p.vx = rand(-2.5, 2.5);
      p.vy = rand(0.5, 4);
      p.vz = rand(-1.5, 1.5);
      p.life = 0.45;
    }
  }

  // Returns how many coconuts were picked up this frame.
  update(dt, dz, player) {
    this.time += dt;
    let got = 0;
    for (const c of this.items) {
      if (c.state === 0) continue;
      const p = c.group.position;
      if (c.state === 1) {
        const prev = p.z;
        p.z += dz;
        c.nut.rotation.y = this.time * 3.2 + p.z * 0.25;
        const mid = player.y + player.height / 2;
        if (p.z > -0.55 && prev < 0.55 && Math.abs(p.x - player.x) < 0.8 && Math.abs(p.y - mid) < player.height / 2 + 0.35) {
          c.state = 2;
          c.t = 0;
          got++;
          this.burst(p.x, p.y, p.z);
        } else if (p.z > 10) {
          this.release(c);
        }
      } else {
        // Collection animation: rise, spin fast and shrink.
        c.t += dt * 4;
        p.x = damp(p.x, player.x, 10, dt);
        p.y += dt * 5;
        c.nut.rotation.y += dt * 18;
        c.group.scale.setScalar(Math.max(0.01, 1 - c.t));
        if (c.t >= 1) this.release(c);
      }
    }
    for (const s of this.sparks) {
      if (s.life <= 0) continue;
      s.life -= dt;
      s.vy -= 9 * dt;
      s.s.position.x += s.vx * dt;
      s.s.position.y += s.vy * dt;
      s.s.position.z += s.vz * dt;
      s.s.scale.setScalar(Math.max(0, s.life) * 1.1);
      if (s.life <= 0) s.s.visible = false;
    }
    return got;
  }

  release(c) {
    c.state = 0;
    c.group.visible = false;
  }

  reset() {
    for (const c of this.items) this.release(c);
    for (const s of this.sparks) { s.life = 0; s.s.visible = false; }
  }
}

/* =============================== Spawning and difficulty =============================== */
class Spawner {
  constructor(obstacles, coconuts) {
    this.obstacles = obstacles;
    this.coconuts = coconuts;
    this.reset();
  }

  reset() {
    this.nextZ = -48;
  }

  update(dz, speed, distance) {
    this.nextZ += dz;
    while (this.nextZ > SPAWN_Z) {
      const gap = Math.max(15, speed * 1.05) + rand(0, 7);
      this.spawnRow(this.nextZ, gap, distance);
      this.nextZ -= gap;
    }
  }

  spawnRow(z, gap, distance) {
    const difficulty = clamp(distance / 1500, 0, 1);
    const r = Math.random();
    let count = 1;
    if (r < 0.2 + difficulty * 0.55) count = 2;
    if (r < difficulty * 0.2) count = 3;

    const lanes = [0, 1, 2].sort(() => Math.random() - 0.5).slice(0, count);
    let kinds = [];
    for (const lane of lanes) {
      // A full row never contains a lane-change obstacle, so there is always a way through.
      const roll = Math.random();
      const kind = count === 3
        ? (roll < 0.6 ? 'jump' : 'slide')
        : (roll < 0.45 ? 'jump' : roll < 0.7 ? 'slide' : 'dodge');
      if (this.obstacles.spawn(kind, lane, z)) kinds[lane] = kind;
    }

    // Coconuts: an arc over a jumpable, a low line under an overhead, then a run in an open lane.
    const jumpLane = kinds.indexOf('jump');
    const slideLane = kinds.indexOf('slide');
    const openLanes = [0, 1, 2].filter((l) => !kinds[l]);
    if (jumpLane >= 0 && Math.random() < 0.45) {
      for (let i = -2; i <= 2; i++) this.coconuts.spawn(jumpLane, 2.15 - i * i * 0.26, z + i * 1.5);
    } else if (slideLane >= 0 && Math.random() < 0.35) {
      for (let i = -2; i <= 2; i++) this.coconuts.spawn(slideLane, 0.5, z + i * 1.3);
    }
    if (Math.random() < 0.7) {
      const lane = openLanes.length ? pick(openLanes) : randInt(0, 2);
      const n = Math.min(7, Math.floor((gap - 7) / 1.6));
      const zigzag = Math.random() < 0.2 && n >= 4;
      const other = lane === 1 ? pick([0, 2]) : 1;
      for (let i = 0; i < n; i++) {
        this.coconuts.spawn(zigzag && i >= n / 2 ? other : lane, 0.75, z - 4 - i * 1.6);
      }
    }
  }
}

/* =============================== Collision detection =============================== */
function collides(player, obstacle) {
  const { def, group, prevZ } = obstacle;
  const z = group.position.z;
  // Swept along z so fast obstacles cannot skip past the player between frames.
  const halfD = def.d / 2;
  if (z + halfD < -0.25 || prevZ - halfD > 0.25) return false;
  if (Math.abs(group.position.x - player.x) > def.w / 2 + 0.24) return false;
  return player.y < def.y1 - 0.08 && player.y + player.height > def.y0 + 0.05;
}

/* =============================== Camera controller =============================== */
class CameraController {
  constructor() {
    this.pos = new THREE.Vector3(3.4, 3.2, 7.4);
    this.look = new THREE.Vector3(-0.6, 1.3, -8);
    this.wantPos = new THREE.Vector3();
    this.wantLook = new THREE.Vector3();
    this.shake = 0;
    this.time = 0;
  }

  resize(w, h) {
    camera.aspect = w / h;
    // Widen the vertical view on tall screens so all three lanes stay visible.
    camera.fov = camera.aspect >= 1.2 ? 60 : Math.min(82, 60 + (1.2 - camera.aspect) * 30);
    camera.updateProjectionMatrix();
  }

  update(dt, player, state) {
    this.time += dt;
    if (state === 'menu') {
      this.wantPos.set(2.6 + Math.sin(this.time * 0.25) * 1.2, 3.1, 7.2);
      this.wantLook.set(-1.0, 1.5, -8);
    } else {
      const tall = camera.aspect < 0.8 ? 1 : 0;
      this.wantPos.set(player.x * 0.72, 3.75 + player.y * 0.4 + tall * 0.6, 6.4 + tall * 1.1);
      this.wantLook.set(player.x * 0.55, 1.35 + player.y * 0.25, -7);
    }
    const k = 1 - Math.exp(-(state === 'menu' ? 2 : 8) * dt);
    this.pos.lerp(this.wantPos, k);
    this.look.lerp(this.wantLook, k);
    camera.position.copy(this.pos);
    if (this.shake > 0) {
      this.shake = Math.max(0, this.shake - dt * 1.8);
      camera.position.x += Math.sin(this.time * 71) * this.shake * 0.35;
      camera.position.y += Math.cos(this.time * 57) * this.shake * 0.25;
    }
    camera.lookAt(this.look);
  }
}

/* =============================== Audio manager =============================== */
class AudioManager {
  constructor() {
    this.ctx = null;
    this.muted = storage.get('keralaRunMuted', '0') === '1';
    this.ambienceTimer = 0;
  }

  // Browsers only allow audio after a user gesture, so this is called from input handlers.
  unlock() {
    const Ctx = window.AudioContext || window.webkitAudioContext;
    if (!Ctx) return;
    if (!this.ctx) {
      this.ctx = new Ctx();
      this.master = this.ctx.createGain();
      this.master.gain.value = this.muted ? 0 : 0.6;
      this.master.connect(this.ctx.destination);
      const len = this.ctx.sampleRate * 2;
      this.noise = this.ctx.createBuffer(1, len, this.ctx.sampleRate);
      const data = this.noise.getChannelData(0);
      for (let i = 0; i < len; i++) data[i] = Math.random() * 2 - 1;
      this.startBreeze();
    }
    if (this.ctx.state === 'suspended') this.ctx.resume();
  }

  setMuted(m) {
    this.muted = m;
    storage.set('keralaRunMuted', m ? '1' : '0');
    if (this.master) this.master.gain.setTargetAtTime(m ? 0 : 0.6, this.ctx.currentTime, 0.03);
  }

  startBreeze() {
    const src = this.ctx.createBufferSource();
    src.buffer = this.noise;
    src.loop = true;
    const filter = this.ctx.createBiquadFilter();
    filter.type = 'lowpass';
    filter.frequency.value = 420;
    const gain = this.ctx.createGain();
    gain.gain.value = 0.055;
    src.connect(filter).connect(gain).connect(this.master);
    src.start();
  }

  tone(type, from, to, duration, volume, delay = 0) {
    if (!this.ctx) return;
    const t = this.ctx.currentTime + delay;
    const osc = this.ctx.createOscillator();
    const gain = this.ctx.createGain();
    osc.type = type;
    osc.frequency.setValueAtTime(from, t);
    osc.frequency.exponentialRampToValueAtTime(to, t + duration);
    gain.gain.setValueAtTime(0.0001, t);
    gain.gain.exponentialRampToValueAtTime(volume, t + 0.012);
    gain.gain.exponentialRampToValueAtTime(0.0001, t + duration);
    osc.connect(gain).connect(this.master);
    osc.start(t);
    osc.stop(t + duration + 0.02);
  }

  hiss(type, from, to, duration, volume) {
    if (!this.ctx) return;
    const t = this.ctx.currentTime;
    const src = this.ctx.createBufferSource();
    src.buffer = this.noise;
    const filter = this.ctx.createBiquadFilter();
    filter.type = type;
    filter.frequency.setValueAtTime(from, t);
    filter.frequency.exponentialRampToValueAtTime(to, t + duration);
    const gain = this.ctx.createGain();
    gain.gain.setValueAtTime(volume, t);
    gain.gain.exponentialRampToValueAtTime(0.0001, t + duration);
    src.connect(filter).connect(gain).connect(this.master);
    src.start(t, Math.random());
    src.stop(t + duration + 0.02);
  }

  step() { this.hiss('lowpass', 900, 180, 0.07, 0.22); }
  coin() { this.tone('sine', 988, 990, 0.09, 0.22); this.tone('sine', 1319, 1325, 0.22, 0.22, 0.07); }
  jump() { this.tone('triangle', 260, 640, 0.22, 0.28); }
  slide() { this.hiss('bandpass', 2600, 300, 0.5, 0.45); }
  crash() {
    this.hiss('lowpass', 2400, 80, 0.6, 0.9);
    this.tone('sawtooth', 190, 40, 0.5, 0.4);
  }

  // Birds, frogs and a soft temple bell over the breeze.
  update(dt) {
    if (!this.ctx || this.muted) return;
    this.ambienceTimer -= dt;
    if (this.ambienceTimer > 0) return;
    this.ambienceTimer = rand(1.2, 3.8);
    const r = Math.random();
    if (r < 0.55) {
      const f = rand(2100, 3200);
      for (let i = 0; i < randInt(2, 4); i++) this.tone('sine', f, f * rand(1.15, 1.45), 0.09, 0.05, i * 0.13);
    } else if (r < 0.75) {
      // Koel-like rising call.
      for (let i = 0; i < 3; i++) this.tone('sine', 700 + i * 90, 1050 + i * 110, 0.28, 0.06, i * 0.42);
    } else if (r < 0.92) {
      for (let i = 0; i < 4; i++) this.tone('square', 210, 150, 0.06, 0.025, i * 0.09);
    } else {
      this.tone('sine', 880, 876, 1.6, 0.045);
      this.tone('sine', 2217, 2210, 1.1, 0.018);
    }
  }
}

/* =============================== Leaderboard =============================== */
class Leaderboard {
  // Scores kept on this device, used when the shared board cannot be reached.
  local() {
    try {
      const list = JSON.parse(storage.get('keralaRunBoard', '[]'));
      return Array.isArray(list) ? list : [];
    } catch (e) { return []; }
  }

  // Every player, best first, with one entry per name: that player's best score.
  rank(rows) {
    const best = new Map();
    for (const r of rows) {
      if (!r || typeof r.name !== 'string' || typeof r.score !== 'number') continue;
      if (!best.has(r.name) || r.score > best.get(r.name)) best.set(r.name, r.score);
    }
    return [...best].map(([name, score]) => ({ name, score })).sort((a, b) => b.score - a.score);
  }

  async submit(name, score) {
    if (score <= 0) return;
    storage.set('keralaRunBoard', JSON.stringify(this.rank([...this.local(), { name, score }]).slice(0, 500)));
    const res = await fetch(DB_URL + '/scores.json', { method: 'POST', body: JSON.stringify({ name, score }) });
    if (!res.ok) throw new Error('Could not save score: ' + res.status);
  }

  // Resolves to { rows, online }.
  async top() {
    try {
      const res = await fetch(DB_URL + '/scores.json', { cache: 'no-store' });
      if (!res.ok) throw new Error('Could not load scores: ' + res.status);
      return { rows: this.rank(Object.values((await res.json()) || {})), online: true };
    } catch (e) {
      return { rows: this.local(), online: false };
    }
  }
}

/* =============================== UI manager =============================== */
const $ = (id) => document.getElementById(id);

class UI {
  constructor() {
    this.screens = ['loading', 'menu', 'pause', 'over', 'board'].map($);
    this.hud = $('hud');
    this.touch = $('touch');
    this.score = $('hud-score');
    this.coconuts = $('hud-coconuts');
    this.distance = $('hud-distance');
    this.last = [-1, -1, -1];
  }

  show(name) {
    for (const s of this.screens) s.classList.toggle('show', s.id === name);
    const inGame = name === null || name === 'pause';
    this.hud.classList.toggle('hidden', !inGame);
    this.touch.classList.toggle('hidden', name !== null);
  }

  // Only touches the DOM when a number actually changes.
  setStats(score, coconuts, distance) {
    if (score !== this.last[0]) this.score.textContent = score;
    if (coconuts !== this.last[1]) this.coconuts.textContent = coconuts;
    if (distance !== this.last[2]) this.distance.textContent = distance + ' m';
    this.last[0] = score;
    this.last[1] = coconuts;
    this.last[2] = distance;
  }

  setBest(best) { $('menu-best').textContent = best; }

  setResults(score, distance, coconuts, best, isNew) {
    $('over-score').textContent = score;
    $('over-distance').textContent = distance + ' m';
    $('over-coconuts').textContent = coconuts;
    $('over-best').textContent = best;
    $('new-best').classList.toggle('hidden', !isNew);
  }

  setBoard(rows, me, note) {
    $('board-note').textContent = note;
    const list = $('board-list');
    const scrolled = list.scrollTop;
    list.textContent = '';
    for (const row of rows) {
      const li = document.createElement('li');
      const name = document.createElement('span');
      const score = document.createElement('strong');
      name.textContent = row.name;
      score.textContent = row.score;
      li.classList.toggle('me', row.name === me);
      li.append(name, score);
      list.append(li);
    }
    list.scrollTop = scrolled;
  }

  setMuted(m) {
    for (const b of document.querySelectorAll('.mute')) {
      b.textContent = m ? '🔇' : '🔊';
      b.setAttribute('aria-label', m ? 'Unmute sound' : 'Mute sound');
    }
  }
}

/* =============================== Game state management =============================== */
class Game {
  constructor() {
    buildSky();
    this.world = new World();
    this.player = new Player();
    this.obstacles = new ObstacleManager();
    this.coconutManager = new CollectibleManager();
    this.spawner = new Spawner(this.obstacles, this.coconutManager);
    this.cameraController = new CameraController();
    this.audio = new AudioManager();
    this.ui = new UI();
    this.board = new Leaderboard();
    this.boardOpen = false;
    this.showAll = false;
    this.boardTimer = 0;
    this.runId = 0;
    this.pending = Promise.resolve();
    $('player-name').value = storage.get('keralaRunName', '');
    this.best = parseInt(storage.get('keralaRunBest', '0'), 10) || 0;
    this.state = 'menu';
    this.frameTime = 0;
    this.frames = 0;
    this.resetRun();
    this.ui.setBest(this.best);
    this.ui.setMuted(this.audio.muted);
    this.ui.show('menu');
  }

  resetRun() {
    this.speed = START_SPEED;
    this.distance = 0;
    this.coconuts = 0;
    this.overTimer = 0;
    this.player.reset();
    this.obstacles.reset();
    this.coconutManager.reset();
    this.spawner.reset();
    this.ui.setStats(0, 0, 0);
  }

  get score() { return Math.floor(this.distance) + this.coconuts * 25; }

  get playerName() {
    return $('player-name').value.trim().slice(0, 16) || 'Player';
  }

  // Saves the finished run, then shows where the player stands.
  async saveScore(score) {
    const run = ++this.runId;
    const name = this.playerName;
    const rank = $('over-rank');
    rank.textContent = 'Saving score…';
    this.pending = this.board.submit(name, score).then(() => true, () => false);
    const saved = await this.pending;
    const { rows, online } = await this.board.top();
    if (run !== this.runId) return;
    const place = rows.findIndex((r) => r.name === name) + 1;
    if (!saved || !online) rank.textContent = 'Saved on this device only. Online leaderboard not reachable.';
    else rank.textContent = place ? `${name}, you are #${place} on the leaderboard` : `${name}, play again to get on the leaderboard!`;
  }

  // Reloads every 10 seconds while the leaderboard is on screen.
  async refreshBoard() {
    clearTimeout(this.boardTimer);
    await this.pending;
    const { rows, online } = await this.board.top();
    if (!this.boardOpen) return;
    const note = !online ? 'Offline: scores on this device'
      : rows.length ? 'Live: all players' : 'No scores yet. Be the first!';
    $('board-title').textContent = this.showAll ? `All gamers (${rows.length})` : 'Top 10';
    $('board-all').textContent = this.showAll ? 'Top 10' : 'All gamers';
    this.ui.setBoard(this.showAll ? rows : rows.slice(0, 10), this.playerName, note);
    clearTimeout(this.boardTimer);
    this.boardTimer = setTimeout(() => this.refreshBoard(), 10000);
  }

  toggleAll() {
    this.showAll = !this.showAll;
    $('board-list').scrollTop = 0;
    this.refreshBoard();
  }

  openBoard() {
    this.boardOpen = true;
    this.showAll = false;
    $('board-title').textContent = 'Top 10';
    $('board-all').textContent = 'All gamers';
    this.ui.setBoard([], '', 'Loading…');
    this.ui.show('board');
    this.refreshBoard();
  }

  closeBoard() {
    this.boardOpen = false;
    clearTimeout(this.boardTimer);
    this.ui.show(this.state === 'over' ? 'over' : 'menu');
  }

  start() {
    storage.set('keralaRunName', this.playerName);
    $('player-name').blur();
    this.runId++;
    this.audio.unlock();
    this.resetRun();
    this.state = 'playing';
    this.ui.show(null);
  }

  menu() {
    this.resetRun();
    this.state = 'menu';
    this.ui.setBest(this.best);
    this.ui.show('menu');
  }

  togglePause() {
    if (this.state === 'playing') {
      this.state = 'paused';
      this.ui.show('pause');
    } else if (this.state === 'paused') {
      this.audio.unlock();
      this.state = 'playing';
      this.ui.show(null);
    }
  }

  toggleMute() {
    this.audio.unlock();
    this.audio.setMuted(!this.audio.muted);
    this.ui.setMuted(this.audio.muted);
  }

  action(name) {
    if (this.state !== 'playing') return;
    if (name === 'left') this.player.move(-1);
    else if (name === 'right') this.player.move(1);
    else if (name === 'jump') { if (this.player.jump()) this.audio.jump(); }
    else if (name === 'slide') { if (this.player.slide()) this.audio.slide(); }
  }

  crash() {
    this.state = 'crashing';
    this.player.dead = true;
    this.overTimer = 1.0;
    this.cameraController.shake = 1;
    this.audio.crash();
    const score = this.score;
    const isNew = score > this.best;
    if (isNew) {
      this.best = score;
      storage.set('keralaRunBest', score);
    }
    this.ui.setResults(score, Math.floor(this.distance), this.coconuts, this.best, isNew);
    this.saveScore(score);
  }

  update(dt) {
    if (this.state === 'paused') return;
    let dz = 0;
    if (this.state === 'playing') {
      this.speed = Math.min(MAX_SPEED, START_SPEED + this.distance * 0.0095);
      dz = this.speed * dt;
      this.distance += dz;
    } else if (this.state === 'menu') {
      dz = 7 * dt;
    }

    this.world.update(dz);
    const stepped = this.player.update(dt, this.state === 'menu' ? 7 : this.speed);
    if (stepped && this.state === 'playing') this.audio.step();

    if (this.state === 'playing') {
      this.spawner.update(dz, this.speed, this.distance);
      this.obstacles.update(dz);
    }
    const got = this.coconutManager.update(dt, dz, this.player);
    if (got && this.state === 'playing') {
      this.coconuts += got;
      this.audio.coin();
    }

    if (this.state === 'playing') {
      if (this.hitSomething()) this.crash();
      else this.ui.setStats(this.score, this.coconuts, Math.floor(this.distance));
    } else if (this.state === 'crashing') {
      this.overTimer -= dt;
      if (this.overTimer <= 0) {
        this.state = 'over';
        this.ui.show('over');
      }
    }
    this.cameraController.update(dt, this.player, this.state);
    this.audio.update(dt);
  }

  hitSomething() {
    const active = this.obstacles.active;
    for (let i = 0; i < active.length; i++) {
      if (collides(this.player, active[i])) return true;
    }
    return false;
  }

  // Lower the render resolution if the device cannot keep up.
  adapt(dt) {
    this.frameTime += dt;
    if (++this.frames < 120) return;
    const average = this.frameTime / this.frames;
    this.frames = 0;
    this.frameTime = 0;
    if (average > 1 / 42 && pixelRatio > 0.8) {
      pixelRatio = Math.max(0.8, pixelRatio - 0.25);
      renderer.setPixelRatio(pixelRatio);
      resize();
    }
  }
}

/* =============================== Controls =============================== */
function bindControls(game) {
  const keys = {
    KeyW: 'jump', ArrowUp: 'jump', Space: 'jump',
    KeyS: 'slide', ArrowDown: 'slide',
    KeyA: 'left', ArrowLeft: 'left',
    KeyD: 'right', ArrowRight: 'right'
  };

  window.addEventListener('keydown', (e) => {
    if (e.ctrlKey || e.metaKey || e.altKey || game.boardOpen) return;
    if (e.code === 'Enter' || e.code === 'NumpadEnter') {
      // Let Enter activate whichever button has focus.
      if (document.activeElement && document.activeElement.tagName === 'BUTTON') return;
      if (game.state === 'menu' || game.state === 'over') game.start();
      else if (game.state === 'paused') game.togglePause();
      return;
    }
    if (e.code === 'KeyP' || e.code === 'Escape') {
      if (!e.repeat) game.togglePause();
      return;
    }
    const action = keys[e.code];
    if (action && game.state === 'playing') {
      e.preventDefault();
      if (!e.repeat) game.action(action);
    }
  });

  const click = (id, fn) => $(id).addEventListener('click', (e) => { e.currentTarget.blur(); fn(); });
  click('start-btn', () => game.start());
  click('board-btn', () => game.openBoard());
  click('over-board-btn', () => game.openBoard());
  click('board-back', () => game.closeBoard());
  click('board-all', () => game.toggleAll());
  click('restart-btn', () => game.start());
  click('home-btn', () => game.menu());
  click('quit-btn', () => game.menu());
  click('resume-btn', () => game.togglePause());
  click('pause-btn', () => game.togglePause());
  for (const b of document.querySelectorAll('.mute')) {
    b.addEventListener('click', () => { b.blur(); game.toggleMute(); });
  }

  for (const b of document.querySelectorAll('#touch button')) {
    b.addEventListener('pointerdown', (e) => {
      e.preventDefault();
      game.action(b.dataset.action);
    });
    b.addEventListener('contextmenu', (e) => e.preventDefault());
  }

  // Swipes act as soon as they pass the threshold, without waiting for the finger to lift.
  let swipe = null;
  canvas.addEventListener('pointerdown', (e) => { swipe = { id: e.pointerId, x: e.clientX, y: e.clientY }; });
  window.addEventListener('pointermove', (e) => {
    if (!swipe || e.pointerId !== swipe.id) return;
    const dx = e.clientX - swipe.x, dy = e.clientY - swipe.y;
    if (Math.max(Math.abs(dx), Math.abs(dy)) < 30) return;
    if (Math.abs(dx) > Math.abs(dy)) game.action(dx < 0 ? 'left' : 'right');
    else game.action(dy < 0 ? 'jump' : 'slide');
    swipe = null;
  });
  const end = () => { swipe = null; };
  window.addEventListener('pointerup', end);
  window.addEventListener('pointercancel', end);

  document.addEventListener('visibilitychange', () => {
    if (document.hidden && game.state === 'playing') game.togglePause();
  });
  window.addEventListener('blur', () => { if (game.state === 'playing') game.togglePause(); });
}

/* =============================== Game initialization =============================== */
function resize() {
  const w = window.innerWidth, h = window.innerHeight;
  renderer.setSize(w, h, false);
  if (game) game.cameraController.resize(w, h);
}

// Give the Malayalam font a moment to load before sign textures are painted.
if (document.fonts && document.fonts.load) {
  await Promise.race([
    Promise.all([
      document.fonts.load("800 40px 'Baloo Chettan 2'", 'ചായക്കട KERALA'),
      document.fonts.load("600 40px 'Baloo Chettan 2'", 'ബസ് TEA')
    ]).catch(() => {}),
    new Promise((resolve) => setTimeout(resolve, 2500))
  ]);
}

let game = null;
game = new Game();
bindControls(game);
window.addEventListener('resize', resize);
resize();
window.keralaRun = game;

let last = performance.now();
renderer.setAnimationLoop((now) => {
  const raw = Math.max(0, (now - last) / 1000);
  last = now;
  const dt = Math.min(raw, 0.05);
  game.update(dt);
  if (raw < 0.25) game.adapt(raw);
  renderer.render(scene, camera);
});
})();