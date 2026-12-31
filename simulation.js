/**
 * 高速セルラーオートマトン物理＆化学シミュレーションエンジン
 * TypedArray + Uint32Array ピクセル直書き + 飛散エフェクトパーティクルで60FPS動作を実現
 */
(function (global) {
  'use strict';

  const SandboxApp = (global.SandboxApp = global.SandboxApp || {});
  const { EL, ELEMENT_BY_ID, MONITOR_COLORS, RGB_FILTER_COLORS, BUZZER_NOTES } = SandboxApp;

  // 7セグメントLED (a,b,c,d,e,f,g) の16進ビットマップ (0..F)
  // bit0=上(a), bit1=右上(b), bit2=右下(c), bit3=下(d), bit4=左下(e), bit5=左上(f), bit6=中(g)
  const SEVEN_SEG_MAP = [
    0x3f, // 0
    0x06, // 1
    0x5b, // 2
    0x4f, // 3
    0x66, // 4
    0x6d, // 5
    0x7d, // 6
    0x07, // 7
    0x7f, // 8
    0x6f, // 9
    0x77, // A
    0x7c, // b
    0x39, // C
    0x5e, // d
    0x79, // E
    0x71, // F
  ];

  // RGB3ビット(0..7) -> [R, G, B]
  const RGB3_PALETTE = [
    [150, 238, 255], // 0: 無指定ON時はクールシアン白
    [255, 56, 88],   // 1: 赤 (R)
    [62, 255, 118],  // 2: 緑 (G)
    [255, 226, 60],  // 3: 黄 (R+G)
    [58, 136, 255],  // 4: 青 (B)
    [242, 78, 255],  // 5: マゼンタ (R+B)
    [40, 244, 255],  // 6: シアン (G+B)
    [246, 250, 255], // 7: 白 (R+G+B)
  ];

  // 電子回路4方向ベクトル (0:右, 1:下, 2:左, 3:上)
  const CDIRS = [
    [1, 0],
    [0, 1],
    [-1, 0],
    [0, -1],
  ];

  // 電子回路部品の判定ヘルパー
  function isCircuitGate(type) {
    return (
      type === EL.GATE_NOT ||
      type === EL.GATE_AND ||
      type === EL.GATE_OR ||
      type === EL.GATE_XOR ||
      type === EL.LATCH ||
      type === EL.DELAY
    );
  }

  function isDirectionalCircuit(type) {
    return type === EL.DIODE || isCircuitGate(type);
  }

  function isCircuitElement(type) {
    return (
      (type >= EL.WIRE && type <= EL.BUTTON) ||
      (type >= EL.TEXT_DISPLAY && type <= EL.DISPENSER)
    );
  }

  // ABGR (リトルエンディアン向け Uint32 ピクセルパック)
  function packRGBA(r, g, b, a = 255) {
    return ((a & 255) << 24) | ((b & 255) << 16) | ((g & 255) << 8) | (r & 255);
  }

  function clamp(v, min, max) {
    return v < min ? min : v > max ? max : v;
  }

  // HSV -> RGB (花火のカラフルな星用)
  function hsvToRgb(h, s, v) {
    const i = Math.floor(h * 6);
    const f = h * 6 - i;
    const p = v * (1 - s);
    const q = v * (1 - f * s);
    const t = v * (1 - (1 - f) * s);
    let r = 0, g = 0, b = 0;
    switch (i % 6) {
      case 0: r = v; g = t; b = p; break;
      case 1: r = q; g = v; b = p; break;
      case 2: r = p; g = v; b = t; break;
      case 3: r = p; g = q; b = v; break;
      case 4: r = t; g = p; b = v; break;
      case 5: r = v; g = p; b = q; break;
    }
    return [Math.round(r * 255), Math.round(g * 255), Math.round(b * 255)];
  }

  class SandboxSimulation {
    constructor(width, height, soundEngine) {
      this.width = width;
      this.height = height;
      this.size = width * height;
      this.sound = soundEngine;

      // グリッドデータ
      this.grid = new Uint8Array(this.size);
      this.life = new Int16Array(this.size);
      this.meta = new Uint8Array(this.size);      // クローンの記憶対象・特殊フラグなど
      this.colorSeed = new Uint8Array(this.size); // 色の個体差 (0..255)
      this.updated = new Uint8Array(this.size);   // 二重更新防止スタンプ

      // デジタル電子回路用の信号状態バッファ (二重バッファで1ティック遅延＋RGB3ビット混色)
      this.power = new Uint8Array(this.size);
      this.prevPower = new Uint8Array(this.size);
      this.rgbPower = new Uint8Array(this.size);
      this.prevRgbPower = new Uint8Array(this.size);
      this.circuitQueue = new Int32Array(this.size * 3); // [idx, dir, colorBits, ...]
      this.wirelessPower = new Uint8Array(16);
      this.prevWirelessPower = new Uint8Array(16);
      this.wirelessRgb = new Uint8Array(16);
      this.prevWirelessRgb = new Uint8Array(16);
      this.sevenSegPanels = [];
      this.textPanels = [];
      this.robotBeams = [];

      // 文字画面用メッセージスロット (0..7、自由編集＆セーブ対応)
      this.textMessages = ['HELLO', 'POWER', 'DEFEND!', 'PC OK', 'SOS', 'LOVE', 'ALCHEMIA', '1234'];
      this.textSlot = 0;

      this.stepStamp = 1;
      this.frameCount = 0;
      this.particleCount = 0;

      // 物理・回路設定
      this.gravity = 1;          // 1: 下, -1: 上, 0: 無重力
      this.openFloor = false;    // true: 画面端から落下して消滅, false: 壁で止まる
      this.circuitDir = 0;       // 論理ゲート・ダイオード・遅延器の向き (0:右, 1:下, 2:左, 3:上)
      this.monitorColor = 0;     // 通常モニター発光カラーID (0..5)
      this.rgbFilterBits = 1;    // RGBフィルター色 (1:R, 2:G, 4:B, 3:Y, 6:C, 5:M, 7:W)
      this.wirelessChannel = 1;  // 無線送受信＆RGB画面チャンネル (0:有線, 1..15:ch1..15)
      this.rgbScreenChannel = 0; // RGBカラー画面の受信チャンネル (0:有線, 1..15:ch1..15)
      this.buzzerNote = 0;       // ブザー音階 (0..7)

      // 飛散パーティクル＆衝撃波＆レーザー＆重力井戸エフェクト
      this.fxParticles = [];
      this.shockwaves = [];
      this.laserBeams = [];
      this.gravityWells = [];
      this.laserDir = 2; // レーザー発射方向 (0:右,1:右下,2:下,3:左下,4:左,5:左上,6:上,7:右上)

      // 描画用オフスクリーンバッファ
      this.pixelCanvas = document.createElement('canvas');
      this.pixelCanvas.width = width;
      this.pixelCanvas.height = height;
      this.pixelCtx = this.pixelCanvas.getContext('2d', { alpha: false });
      this.imageData = this.pixelCtx.createImageData(width, height);
      this.pixels32 = new Uint32Array(this.imageData.data.buffer);

      // 発光（グロー）用低解像度バッファ
      this.glowScale = 4;
      this.glowCanvas = document.createElement('canvas');
      this.glowCanvas.width = Math.ceil(width / this.glowScale);
      this.glowCanvas.height = Math.ceil(height / this.glowScale);
      this.glowCtx = this.glowCanvas.getContext('2d');
      this.glowImg = this.glowCtx.createImageData(this.glowCanvas.width, this.glowCanvas.height);
      this.glow32 = new Uint32Array(this.glowImg.data.buffer);

      // 背景色
      this.bgColor32 = packRGBA(12, 15, 24, 255);

      // 高速色テーブル（元素ID × 64バリエーション）
      this.colorLut = new Uint32Array(128 * 64);
      this._buildColorLut();
    }

    _buildColorLut() {
      for (const el of SandboxApp.ELEMENTS) {
        const base = el.id * 64;
        const [r, g, b] = el.color;
        const v = el.variance || 0;
        for (let i = 0; i < 64; i++) {
          // 決定的な疑似ばらつきで自然な質感を作る
          const t = ((i * 37) % 64) / 63 - 0.5;
          const dr = Math.round(t * v * 2);
          const dg = Math.round(t * v * 1.8);
          const db = Math.round(t * v * 1.6);
          this.colorLut[base + i] = packRGBA(
            clamp(r + dr, 0, 255),
            clamp(g + dg, 0, 255),
            clamp(b + db, 0, 255),
            255
          );
        }
      }
    }

    inBounds(x, y) {
      return x >= 0 && x < this.width && y >= 0 && y < this.height;
    }

    idx(x, y) {
      return y * this.width + x;
    }

    clear() {
      this.grid.fill(EL.EMPTY);
      this.life.fill(0);
      this.meta.fill(0);
      this.colorSeed.fill(0);
      this.updated.fill(0);
      this.power.fill(0);
      this.prevPower.fill(0);
      this.rgbPower.fill(0);
      this.prevRgbPower.fill(0);
      this.wirelessPower.fill(0);
      this.prevWirelessPower.fill(0);
      this.wirelessRgb.fill(0);
      this.prevWirelessRgb.fill(0);
      this.sevenSegPanels.length = 0;
      this.textPanels.length = 0;
      this.robotBeams.length = 0;
      this.fxParticles.length = 0;
      this.shockwaves.length = 0;
      this.laserBeams.length = 0;
      this.gravityWells.length = 0;
      this.particleCount = 0;
    }

    // 単一セルに元素を配置
    setCell(x, y, type, force = true) {
      if (!this.inBounds(x, y)) return;
      const i = y * this.width + x;
      if (!force && this.grid[i] !== EL.EMPTY && type !== EL.EMPTY) return;

      this.grid[i] = type;
      this.meta[i] = 0;
      this.colorSeed[i] = (Math.random() * 64) | 0;

      // 元素ごとの初期パラメータ設定
      switch (type) {
        case EL.FIRE:
          this.life[i] = 28 + ((Math.random() * 35) | 0);
          break;
        case EL.SMOKE:
          this.life[i] = 75 + ((Math.random() * 85) | 0);
          break;
        case EL.STEAM:
          this.life[i] = 160 + ((Math.random() * 140) | 0);
          break;
        case EL.SPARK:
          this.life[i] = 8 + ((Math.random() * 10) | 0);
          break;
        case EL.LN2:
          this.life[i] = 180 + ((Math.random() * 120) | 0);
          break;
        case EL.FIREWORK:
          this.life[i] = 34 + ((Math.random() * 36) | 0);
          this.meta[i] = (Math.random() * 255) | 0; // 爆発時の色相シード
          break;
        case EL.FUSE:
          this.life[i] = 0; // 0: 未点火, >0: 燃焼中
          break;
        case EL.PLANT:
          // 低確率で花の色フラグを立てる
          this.life[i] = 20;
          break;
        case EL.VIRUS:
          this.life[i] = 260 + ((Math.random() * 180) | 0);
          break;
        case EL.LASER:
          this.meta[i] = this.laserDir & 7;
          this.life[i] = 0;
          break;
        case EL.HUMAN:
          // meta: bit0=向き(0左,1右), bits1-3=服カラーID
          this.meta[i] = ((Math.random() * 16) | 0);
          this.life[i] = 0; // パニックタイマー
          break;
        case EL.CREATURE:
          // meta: bit0=向き, bits1-3=体色ID
          this.meta[i] = ((Math.random() * 16) | 0);
          this.life[i] = 40; // 満腹・繁殖エネルギー
          break;
        case EL.ZOMBIE:
          this.meta[i] = ((Math.random() * 16) | 0);
          this.life[i] = 0;
          break;
        case EL.DIODE:
        case EL.GATE_NOT:
        case EL.GATE_AND:
        case EL.GATE_OR:
        case EL.GATE_XOR:
        case EL.LATCH:
        case EL.DELAY:
          this.meta[i] = this.circuitDir & 3;
          this.life[i] = 0;
          break;
        case EL.SWITCH:
          this.meta[i] = 0; // 0: OFF, 1: ON
          this.life[i] = 0;
          break;
        case EL.BUTTON:
          this.meta[i] = 0;
          this.life[i] = 0; // 押された残フレーム
          break;
        case EL.CLOCK:
          this.meta[i] = 24; // 半周期(フレーム数)
          this.life[i] = 0;
          break;
        case EL.MONITOR:
          this.meta[i] = this.monitorColor & 7;
          this.life[i] = 0;
          break;
        case EL.RGB_MONITOR:
          this.meta[i] = this.rgbScreenChannel & 15; // 0:有線, 1..15:無線ch
          this.life[i] = 0;
          break;
        case EL.COLOR_FILTER:
          this.meta[i] = (this.rgbFilterBits & 7) || 1;
          this.life[i] = 0;
          break;
        case EL.WIRELESS_TX:
        case EL.WIRELESS_RX:
          this.meta[i] = Math.max(1, Math.min(15, this.wirelessChannel | 0));
          this.life[i] = 0;
          break;
        case EL.BUZZER:
          this.meta[i] = this.buzzerNote & 7;
          this.life[i] = 0;
          break;
        case EL.SEVEN_SEG:
        case EL.DOOR:
        case EL.GENERATOR:
        case EL.LIGHT_SENSOR:
        case EL.NUKE:
        case EL.RAINBOW:
        case EL.SPONGE:
          this.meta[i] = 0;
          this.life[i] = 0;
          break;
        case EL.TEXT_DISPLAY:
          this.meta[i] = this.textSlot & 7;
          this.life[i] = 0;
          break;
        case EL.PISTON:
        case EL.DISPENSER:
        case EL.FAN:
          this.meta[i] = this.circuitDir & 3;
          this.life[i] = 0;
          break;
        case EL.ROBOT:
          this.meta[i] = (Math.random() < 0.5 ? 0 : 1);
          this.life[i] = 0;
          break;
        default:
          this.life[i] = 0;
          break;
      }
    }

    // ブラシ描画（円・四角・スプレー）
    paint(cx, cy, radius, type, shape = 'circle') {
      // 論理ゲート・ダイオード・交差ブリッジは誤ショート防止のため1マス精密配置
      if (isDirectionalCircuit(type) || type === EL.CROSS) {
        if (this.inBounds(cx, cy)) {
          this.setCell(cx, cy, type, true);
        }
        return;
      }
      const r = Math.max(1, radius | 0);
      const r2 = r * r;
      const isEraser = type === EL.EMPTY;
      const isGasOrEnergy =
        type === EL.FIRE ||
        type === EL.SMOKE ||
        type === EL.STEAM ||
        type === EL.GAS ||
        type === EL.SPARK ||
        type === EL.SNOW;

      for (let dy = -r; dy <= r; dy++) {
        for (let dx = -r; dx <= r; dx++) {
          if (shape === 'circle' || shape === 'spray') {
            if (dx * dx + dy * dy > r2) continue;
          }
          if (shape === 'spray' && !isEraser) {
            if (Math.random() > 0.22) continue;
          } else if (isGasOrEnergy && r > 2) {
            if (Math.random() > 0.45) continue;
          } else if (type === EL.FIREWORK && r > 1) {
            // 花火はまばらに打つと見栄えが良い
            if (Math.random() > 0.08) continue;
          } else if ((type === EL.HUMAN || type === EL.CREATURE || type === EL.ZOMBIE || type === EL.ROBOT) && r > 1) {
            // 生命体・ロボットは過密にならないよう適度に配置
            if (Math.random() > 0.06) continue;
          }

          const x = cx + dx;
          const y = cy + dy;
          if (!this.inBounds(x, y)) continue;
          const i = y * this.width + x;

          // 消しゴムやエネルギー系は上書き、通常元素は空きセルまたは上書き可能条件で配置
          if (isEraser) {
            this.setCell(x, y, EL.EMPTY, true);
          } else if (type === EL.SPARK) {
            // 金属や水の上に雷を落とすと直接通電・点火する
            const cur = this.grid[i];
            if (cur === EL.EMPTY) {
              this.setCell(x, y, EL.SPARK, true);
            } else if (cur === EL.METAL || cur === EL.WATER || cur === EL.SALTWATER) {
              this.life[i] = 10; // 通電状態にする
              this.sound.playSpark();
            } else if (cur === EL.FUSE) {
              this.life[i] = 12;
            } else if (cur === EL.GUNPOWDER || cur === EL.C4) {
              this.explode(x, y, cur === EL.C4 ? 24 : 13);
            } else if (cur === EL.NUKE) {
              this.detonateNuke(x, y);
            } else if (cur === EL.SAND) {
              this.setCell(x, y, EL.GLASS, true);
            }
          } else {
            const cur = this.grid[i];
            if (
              cur === EL.EMPTY ||
              cur === EL.SMOKE ||
              cur === EL.STEAM ||
              cur === EL.FIRE ||
              (ELEMENT_BY_ID[type].state === 'solid' && ELEMENT_BY_ID[cur].state !== 'solid')
            ) {
              this.setCell(x, y, type, true);
            }
          }
        }
      }
    }

    // ドラッグ間を補間して線を途切れさせない
    paintLine(x0, y0, x1, y1, radius, type, shape = 'circle') {
      const dx = Math.abs(x1 - x0);
      const dy = Math.abs(y1 - y0);
      // レーザー砲をドラッグで設置したときはドラッグ方向を発射向きにする
      if (type === EL.LASER && (dx > 1 || dy > 1)) {
        const ang = Math.atan2(y1 - y0, x1 - x0);
        const oct = Math.round(ang / (Math.PI / 4));
        this.laserDir = ((oct % 8) + 8) % 8;
      }
      // 有向回路部品・ピストン・射出機・ファンはドラッグ方向から4方向を設定
      if (isDirectionalCircuit(type) || type === EL.PISTON || type === EL.DISPENSER || type === EL.FAN) {
        if (dx > 1 || dy > 1) {
          if (Math.abs(x1 - x0) >= Math.abs(y1 - y0)) {
            this.circuitDir = x1 >= x0 ? 0 : 2;
          } else {
            this.circuitDir = y1 >= y0 ? 1 : 3;
          }
        }
        if (isDirectionalCircuit(type)) {
          this.paint(x1, y1, 1, type, shape);
          return;
        }
      }
      const steps = Math.max(dx, dy, 1);
      const stepInc = Math.max(1, Math.floor(radius * 0.45));
      for (let s = 0; s <= steps; s += stepInc) {
        const t = s / steps;
        const x = Math.round(x0 + (x1 - x0) * t);
        const y = Math.round(y0 + (y1 - y0) * t);
        this.paint(x, y, radius, type, shape);
      }
      this.paint(x1, y1, radius, type, shape);
    }

    // 2セルを入れ替え
    swap(i1, i2) {
      const g = this.grid;
      const l = this.life;
      const m = this.meta;
      const c = this.colorSeed;

      const tg = g[i1]; g[i1] = g[i2]; g[i2] = tg;
      const tl = l[i1]; l[i1] = l[i2]; l[i2] = tl;
      const tm = m[i1]; m[i1] = m[i2]; m[i2] = tm;
      const tc = c[i1]; c[i1] = c[i2]; c[i2] = tc;

      this.updated[i1] = this.stepStamp;
      this.updated[i2] = this.stepStamp;
    }

    // 爆発処理（クレーター生成＋衝撃波＋飛散パーティクル）
    explode(cx, cy, radius) {
      const r2 = radius * radius;
      this.sound.playExplosion(radius / 12);

      // 衝撃波リングエフェクト追加
      this.shockwaves.push({
        x: cx,
        y: cy,
        r: 2,
        maxR: radius * 2.1,
        alpha: 0.9,
        color: radius >= 18 ? '255, 220, 120' : '255, 160, 70',
      });

      const minY = Math.max(0, cy - radius);
      const maxY = Math.min(this.height - 1, cy + radius);
      const minX = Math.max(0, cx - radius);
      const maxX = Math.min(this.width - 1, cx + radius);

      const chainQueue = [];

      for (let y = minY; y <= maxY; y++) {
        for (let x = minX; x <= maxX; x++) {
          const dx = x - cx;
          const dy = y - cy;
          const d2 = dx * dx + dy * dy;
          if (d2 > r2) continue;

          const i = y * this.width + x;
          const el = this.grid[i];
          if (el === EL.VOID || el === EL.CLONE || el === EL.GRAVITY_WELL) continue;

          // 連鎖爆発する物質は一旦消して後で起爆（無限再帰防止）
          if (el === EL.GUNPOWDER || el === EL.C4 || el === EL.GAS || el === EL.NUKE) {
            this.setCell(x, y, EL.FIRE, true);
            if (el === EL.NUKE) {
              chainQueue.push({ x, y, r: 42, nuke: true });
            } else if (Math.random() < (el === EL.C4 ? 0.35 : 0.14)) {
              chainQueue.push({ x, y, r: el === EL.C4 ? 22 : el === EL.GUNPOWDER ? 12 : 10 });
            }
            continue;
          }

          // 金属は爆発に強い
          if (el === EL.METAL && d2 > r2 * 0.25) continue;
          // 石は外周なら耐えることがある
          if (el === EL.STONE && d2 > r2 * 0.55 && Math.random() < 0.6) continue;

          // 外周の粒子は物理的に吹き飛ばす！
          if (el !== EL.EMPTY && el !== EL.FIRE && el !== EL.SMOKE && Math.random() < 0.18) {
            const dist = Math.sqrt(d2) || 1;
            const speed = (2.2 + Math.random() * 4.5) * (radius / 14);
            const col = ELEMENT_BY_ID[el].color;
            this._spawnFx(
              x,
              y,
              (dx / dist) * speed + (Math.random() - 0.5) * 1.4,
              (dy / dist) * speed - 1.5,
              col[0],
              col[1],
              col[2],
              22 + ((Math.random() * 26) | 0),
              el === EL.GLASS ? EL.SAND : el
            );
          }

          // 中心は炎、外縁は煙や空洞に
          if (d2 < r2 * 0.5) {
            this.setCell(x, y, Math.random() < 0.72 ? EL.FIRE : EL.SMOKE, true);
          } else {
            this.setCell(x, y, Math.random() < 0.35 ? EL.FIRE : EL.EMPTY, true);
          }
        }
      }

      // 爆炎の火花パーティクル
      const sparkCount = Math.min(48, radius * 2);
      for (let k = 0; k < sparkCount; k++) {
        const ang = Math.random() * Math.PI * 2;
        const spd = 1.5 + Math.random() * (radius * 0.35);
        this._spawnFx(
          cx,
          cy,
          Math.cos(ang) * spd,
          Math.sin(ang) * spd - 0.6,
          255,
          170 + ((Math.random() * 85) | 0),
          40,
          14 + ((Math.random() * 20) | 0),
          EL.FIRE
        );
      }

      // 連鎖起爆（最大件数制限あり）
      const limit = Math.min(chainQueue.length, 6);
      for (let c = 0; c < limit; c++) {
        const q = chainQueue[c];
        if (q.nuke) this.detonateNuke(q.x, q.y);
        else this.explode(q.x, q.y, q.r);
      }
    }

    // 核プラズマ爆弾の超大爆発（三重プラズマ衝撃波＆大クレーター）
    detonateNuke(cx, cy) {
      const radius = 42;
      const r2 = radius * radius;
      this.sound.playNuke();

      this.shockwaves.push(
        { x: cx, y: cy, r: 3, maxR: radius * 2.6, alpha: 1.0, color: '240, 255, 255' },
        { x: cx, y: cy, r: 2, maxR: radius * 2.0, alpha: 0.95, color: '90, 245, 255' },
        { x: cx, y: cy, r: 1, maxR: radius * 1.4, alpha: 0.9, color: '170, 255, 80' }
      );

      const minY = Math.max(0, cy - radius);
      const maxY = Math.min(this.height - 1, cy + radius);
      const minX = Math.max(0, cx - radius);
      const maxX = Math.min(this.width - 1, cx + radius);

      for (let y = minY; y <= maxY; y++) {
        for (let x = minX; x <= maxX; x++) {
          const dx = x - cx;
          const dy = y - cy;
          const d2 = dx * dx + dy * dy;
          if (d2 > r2) continue;
          const i = y * this.width + x;
          const el = this.grid[i];
          if (el === EL.VOID || el === EL.CLONE || el === EL.GRAVITY_WELL) continue;

          if (el !== EL.EMPTY && Math.random() < 0.08) {
            const dist = Math.sqrt(d2) || 1;
            const spd = 3.2 + Math.random() * 6.5;
            this._spawnFx(
              x,
              y,
              (dx / dist) * spd,
              (dy / dist) * spd - 1.2,
              180,
              255,
              120,
              30 + ((Math.random() * 25) | 0),
              EL.FIRE,
              true
            );
          }

          if (d2 < r2 * 0.42) {
            this.setCell(x, y, Math.random() < 0.55 ? EL.FIRE : EL.EMPTY, true);
          } else if (d2 < r2 * 0.78) {
            this.setCell(x, y, Math.random() < 0.35 ? EL.FIRE : EL.SMOKE, true);
          } else if (Math.random() < 0.65) {
            this.setCell(x, y, EL.EMPTY, true);
          }
        }
      }

      // プラズマ火花シャワー
      for (let k = 0; k < 80; k++) {
        const ang = Math.random() * Math.PI * 2;
        const spd = 2.0 + Math.random() * 7.5;
        this._spawnFx(
          cx,
          cy,
          Math.cos(ang) * spd,
          Math.sin(ang) * spd - 0.8,
          k % 2 === 0 ? 180 : 120,
          255,
          k % 2 === 0 ? 90 : 255,
          24 + ((Math.random() * 26) | 0),
          EL.EMPTY,
          true
        );
      }
    }

    // 花火の打ち上げ破裂演出
    burstFirework(cx, cy, hueSeed) {
      this.sound.playFirework();
      const baseHue = (hueSeed % 255) / 255;
      const dualTone = Math.random() < 0.5;
      const count = 42 + ((Math.random() * 26) | 0);

      this.shockwaves.push({
        x: cx,
        y: cy,
        r: 1,
        maxR: 22,
        alpha: 0.75,
        color: '255, 240, 200',
      });

      for (let k = 0; k < count; k++) {
        const ang = (k / count) * Math.PI * 2 + (Math.random() - 0.5) * 0.15;
        const ring = k % 2 === 0 ? 1.0 : 0.55;
        const spd = (1.8 + Math.random() * 2.2) * ring;
        const h = (baseHue + (dualTone && k % 2 === 0 ? 0.35 : (Math.random() - 0.5) * 0.08) + 1) % 1;
        const [r, g, b] = hsvToRgb(h, 0.92, 1.0);
        this._spawnFx(
          cx,
          cy,
          Math.cos(ang) * spd,
          Math.sin(ang) * spd - 0.4,
          r,
          g,
          b,
          28 + ((Math.random() * 24) | 0),
          Math.random() < 0.25 ? EL.FIRE : EL.EMPTY,
          true
        );
      }
    }

    _spawnFx(x, y, vx, vy, r, g, b, life, dropElement = EL.EMPTY, sparkle = false) {
      if (this.fxParticles.length > 1400) return;
      this.fxParticles.push({
        x, y, vx, vy, r, g, b,
        life,
        maxLife: life,
        dropElement,
        sparkle,
      });
    }

    // 1ステップ分のシミュレーション更新
    step() {
      this.frameCount++;
      this.stepStamp++;
      if (this.stepStamp >= 255) {
        this.updated.fill(0);
        this.stepStamp = 1;
      }

      const w = this.width;
      const h = this.height;
      const g = this.grid;
      const stamp = this.stepStamp;
      const grav = this.gravity;

      // 重力方向に応じてYスキャン順を切り替える
      const yStart = grav >= 0 ? h - 1 : 0;
      const yEnd = grav >= 0 ? -1 : h;
      const yDir = grav >= 0 ? -1 : 1;

      // 偏り防止のためXスキャン方向をフレームごとに反転
      const leftToRight = (this.frameCount & 1) === 0;

      // レーザー＆重力井戸＆ロボットビームリストを毎フレーム再収集
      this.laserBeams.length = 0;
      this.gravityWells.length = 0;
      this.robotBeams.length = 0;

      for (let y = yStart; y !== yEnd; y += yDir) {
        const row = y * w;
        const xStart = leftToRight ? 0 : w - 1;
        const xEnd = leftToRight ? w : -1;
        const xDir = leftToRight ? 1 : -1;

        for (let x = xStart; x !== xEnd; x += xDir) {
          const i = row + x;
          const type = g[i];
          if (type === EL.EMPTY || this.updated[i] === stamp) continue;

          this._updateCell(x, y, i, type);
        }
      }

      // 重力井戸の吸引処理を実行
      if (this.gravityWells.length > 0) {
        this._applyGravityWells();
      }

      // デジタル電子回路＆モニターの信号更新を実行
      this._stepCircuits();

      this._updateFx();
    }

    _updateCell(x, y, i, type) {
      const w = this.width;
      const h = this.height;
      const g = this.grid;
      const grav = this.gravity;
      const dirY = grav === 0 ? 0 : grav; // 1: 下, -1: 上

      // 境界の落下消滅モード
      if (this.openFloor && grav !== 0) {
        if ((grav > 0 && y === h - 1) || (grav < 0 && y === 0)) {
          if (ELEMENT_BY_ID[type].state !== 'solid') {
            this.setCell(x, y, EL.EMPTY, true);
            return;
          }
        }
      }

      switch (type) {
        // ---- 粉体 ----
        case EL.SAND:
        case EL.DIRT:
        case EL.MUD:
        case EL.GUNPOWDER:
        case EL.SNOW:
        case EL.SALT:
        case EL.ASH:
        case EL.RUST:
        case EL.NUKE:
        case EL.RAINBOW:
          this._stepPowder(x, y, i, type, dirY);
          break;

        // ---- 液体 ----
        case EL.WATER:
        case EL.SALTWATER:
        case EL.OIL:
        case EL.LAVA:
        case EL.ACID:
        case EL.LN2:
          this._stepLiquid(x, y, i, type, dirY);
          break;

        // ---- 気体・エネルギー ----
        case EL.FIRE:
          this._stepFire(x, y, i, dirY);
          break;
        case EL.SMOKE:
          this._stepSmoke(x, y, i, dirY);
          break;
        case EL.STEAM:
          this._stepSteam(x, y, i, dirY);
          break;
        case EL.GAS:
          this._stepGas(x, y, i, dirY);
          break;
        case EL.SPARK:
          this._stepSpark(x, y, i);
          break;

        // ---- 反応性のある固体・特殊 ----
        case EL.ICE:
          this._stepIce(x, y, i);
          break;
        case EL.PLANT:
          this._stepPlant(x, y, i);
          break;
        case EL.FUSE:
          this._stepFuse(x, y, i);
          break;
        case EL.METAL:
          this._stepMetal(x, y, i);
          break;
        case EL.CLONE:
          this._stepClone(x, y, i);
          break;
        case EL.VOID:
          this._stepVoid(x, y, i);
          break;
        case EL.FIREWORK:
          this._stepFirework(x, y, i);
          break;
        case EL.VIRUS:
          this._stepVirus(x, y, i, dirY);
          break;
        case EL.LASER:
          this._stepLaser(x, y, i);
          break;
        case EL.GRAVITY_WELL:
          this._collectGravityWell(x, y);
          break;
        case EL.HUMAN:
          this._stepHuman(x, y, i, dirY);
          break;
        case EL.CREATURE:
          this._stepCreature(x, y, i, dirY);
          break;
        case EL.ZOMBIE:
          this._stepZombie(x, y, i, dirY);
          break;
        case EL.ROBOT:
          this._stepRobot(x, y, i, dirY);
          break;
        case EL.FAN:
          this._stepFan(x, y, i);
          break;
        case EL.SPONGE:
          this._stepSponge(x, y, i);
          break;
        default:
          break;
      }
    }

    // 粉体の移動＆化学反応
    _stepPowder(x, y, i, type, dirY) {
      const w = this.width;
      const g = this.grid;

      // 雪・灰はひらひら落ちる
      if ((type === EL.SNOW || type === EL.ASH) && Math.random() < 0.35) {
        const drift = Math.random() < 0.5 ? -1 : 1;
        if (this.inBounds(x + drift, y) && g[i + drift] === EL.EMPTY) {
          this.swap(i, i + drift);
          return;
        }
      }

      // 塩＋水 -> 塩水、雪＋水 -> 水、土＋水 -> 泥
      if (type === EL.SALT || type === EL.DIRT || type === EL.SNOW) {
        const nx = x + ((Math.random() * 3) | 0) - 1;
        const ny = y + ((Math.random() * 3) | 0) - 1;
        if (this.inBounds(nx, ny)) {
          const ni = ny * w + nx;
          const neighbor = g[ni];
          if (type === EL.SALT && neighbor === EL.WATER && Math.random() < 0.25) {
            this.setCell(nx, ny, EL.SALTWATER, true);
            this.setCell(x, y, EL.EMPTY, true);
            return;
          }
          if (type === EL.SALT && (neighbor === EL.ICE || neighbor === EL.SNOW) && Math.random() < 0.08) {
            this.setCell(nx, ny, EL.WATER, true);
            if (Math.random() < 0.4) this.setCell(x, y, EL.EMPTY, true);
            return;
          }
          if (type === EL.DIRT && neighbor === EL.WATER && Math.random() < 0.14) {
            this.setCell(x, y, EL.MUD, true);
            this.setCell(nx, ny, EL.EMPTY, true);
            return;
          }
          if (type === EL.SNOW && (neighbor === EL.WATER || neighbor === EL.LAVA || neighbor === EL.FIRE) && Math.random() < 0.18) {
            this.setCell(x, y, EL.WATER, true);
            return;
          }
        }
      }

      // 無重力ならランダム微移動
      if (dirY === 0) {
        if (Math.random() < 0.12) {
          const dx = ((Math.random() * 3) | 0) - 1;
          const dy = ((Math.random() * 3) | 0) - 1;
          if (this.inBounds(x + dx, y + dy) && g[(y + dy) * w + (x + dx)] === EL.EMPTY) {
            this.swap(i, (y + dy) * w + (x + dx));
          }
        }
        return;
      }

      const ny = y + dirY;
      if (!this.inBounds(x, ny)) return;

      const myDensity = ELEMENT_BY_ID[type].density;
      const below = ny * w + x;
      const belowType = g[below];

      // 真下に落下（液体中なら沈む）
      if (belowType === EL.EMPTY || (ELEMENT_BY_ID[belowType].state !== 'solid' && ELEMENT_BY_ID[belowType].state !== 'powder' && myDensity > ELEMENT_BY_ID[belowType].density)) {
        // 泥や雪は水中での沈下がゆっくり
        if (belowType === EL.EMPTY || Math.random() < 0.65) {
          this.swap(i, below);
          return;
        }
      }

      // 斜め下に滑る（泥は粘り気があるので滑りにくい）
      if (type === EL.MUD && Math.random() < 0.55) return;

      const first = Math.random() < 0.5 ? -1 : 1;
      for (let k = 0; k < 2; k++) {
        const dx = k === 0 ? first : -first;
        const nx = x + dx;
        if (!this.inBounds(nx, ny)) continue;
        const diag = ny * w + nx;
        const diagType = g[diag];
        if (
          diagType === EL.EMPTY ||
          (ELEMENT_BY_ID[diagType].state === 'liquid' && myDensity > ELEMENT_BY_ID[diagType].density) ||
          ELEMENT_BY_ID[diagType].state === 'gas'
        ) {
          this.swap(i, diag);
          return;
        }
      }
    }

    // 液体の流動＆化学反応
    _stepLiquid(x, y, i, type, dirY) {
      const w = this.width;
      const g = this.grid;

      // 通電中の水・塩水は周囲へ電気を伝播
      if ((type === EL.WATER || type === EL.SALTWATER) && this.life[i] > 0) {
        this.life[i]--;
        if (this.life[i] > 4) {
          this._propagateElectricity(x, y, type === EL.SALTWATER ? 0.6 : 0.38);
        }
      }

      // 液体ごとの特殊化学反応（隣接4方向ランダムチェック）
      const dirs = [
        [0, 1], [0, -1], [1, 0], [-1, 0],
      ];
      for (let d = 0; d < 4; d++) {
        const nx = x + dirs[d][0];
        const ny = y + dirs[d][1];
        if (!this.inBounds(nx, ny)) continue;
        const ni = ny * w + nx;
        const nb = g[ni];

        // --- 溶岩の反応 ---
        if (type === EL.LAVA) {
          if (nb === EL.WATER || nb === EL.SALTWATER) {
            this.setCell(x, y, EL.STONE, true);
            this.setCell(nx, ny, EL.STEAM, true);
            this.sound.playFizz();
            return;
          }
          if (nb === EL.ICE || nb === EL.SNOW) {
            this.setCell(nx, ny, EL.WATER, true);
            this.sound.playFizz();
          } else if (nb === EL.SAND && Math.random() < 0.06) {
            this.setCell(nx, ny, EL.GLASS, true);
          } else if (nb === EL.MUD && Math.random() < 0.12) {
            this.setCell(nx, ny, EL.DIRT, true);
          } else if (nb === EL.GUNPOWDER || nb === EL.C4) {
            this.explode(nx, ny, nb === EL.C4 ? 24 : 13);
            return;
          } else if (nb === EL.NUKE) {
            this.detonateNuke(nx, ny);
            return;
          } else if (nb === EL.GAS) {
            this.explode(nx, ny, 10);
            return;
          } else if (nb === EL.FUSE) {
            this.life[ni] = 12;
          } else if (ELEMENT_BY_ID[nb].flammable && Math.random() < 0.12) {
            this.setCell(nx, ny, EL.FIRE, true);
            this.sound.playBurn();
          }
        }
        // --- 強酸の反応 ---
        else if (type === EL.ACID) {
          if (nb !== EL.EMPTY && nb !== EL.ACID && !ELEMENT_BY_ID[nb].acidProof && nb !== EL.FIRE && nb !== EL.SMOKE) {
            const dissolveChance = nb === EL.STONE || nb === EL.METAL ? 0.025 : 0.12;
            if (Math.random() < dissolveChance) {
              this.setCell(nx, ny, Math.random() < 0.45 ? EL.SMOKE : EL.EMPTY, true);
              this.sound.playFizz();
              // 酸自身も一定確率で消費される
              if (Math.random() < 0.55) {
                this.setCell(x, y, EL.SMOKE, true);
                return;
              }
            }
          }
        }
        // --- 液体窒素の反応 ---
        else if (type === EL.LN2) {
          if (nb === EL.WATER && Math.random() < 0.35) {
            this.setCell(nx, ny, EL.ICE, true);
            this.sound.playFizz();
          } else if (nb === EL.SALTWATER && Math.random() < 0.12) {
            this.setCell(nx, ny, EL.ICE, true);
          } else if (nb === EL.LAVA) {
            this.setCell(nx, ny, EL.STONE, true);
            this.setCell(x, y, EL.STEAM, true);
            this.sound.playFizz();
            return;
          } else if (nb === EL.FIRE) {
            this.setCell(nx, ny, EL.EMPTY, true);
          }
        }
        // --- 塩水による金属の腐食 ---
        else if (type === EL.SALTWATER && nb === EL.METAL && Math.random() < 0.004) {
          this.setCell(nx, ny, EL.RUST, true);
        }
      }

      // 液体窒素は時間経過で気化して冷気(蒸気)になる
      if (type === EL.LN2) {
        this.life[i]--;
        if (this.life[i] <= 0 && Math.random() < 0.25) {
          this.setCell(x, y, EL.STEAM, true);
          return;
        }
      }

      // 溶岩からたまに炎の粒が立つ
      if (type === EL.LAVA && Math.random() < 0.012 && this.inBounds(x, y - 1) && g[(y - 1) * w + x] === EL.EMPTY) {
        this.setCell(x, y - 1, EL.FIRE, true);
      }

      // 無重力ならふわふわ拡散
      if (dirY === 0) {
        if (Math.random() < 0.3) {
          const dx = ((Math.random() * 3) | 0) - 1;
          const dy = ((Math.random() * 3) | 0) - 1;
          if (this.inBounds(x + dx, y + dy) && g[(y + dy) * w + (x + dx)] === EL.EMPTY) {
            this.swap(i, (y + dy) * w + (x + dx));
          }
        }
        return;
      }

      // 溶岩は少しどろっと粘性がある
      if (type === EL.LAVA && Math.random() < 0.45) return;

      const myDensity = ELEMENT_BY_ID[type].density;
      const ny = y + dirY;

      // 1. 真下へ落下 or より軽い液体・気体と入れ替わる（水と油の分離！）
      if (this.inBounds(x, ny)) {
        const below = ny * w + x;
        const bt = g[below];
        if (
          bt === EL.EMPTY ||
          (ELEMENT_BY_ID[bt].state === 'liquid' && myDensity > ELEMENT_BY_ID[bt].density) ||
          ELEMENT_BY_ID[bt].state === 'gas'
        ) {
          this.swap(i, below);
          return;
        }

        // 2. 斜め下へ流れる
        const first = Math.random() < 0.5 ? -1 : 1;
        for (let k = 0; k < 2; k++) {
          const nx = x + (k === 0 ? first : -first);
          if (!this.inBounds(nx, ny)) continue;
          const diag = ny * w + nx;
          const dt = g[diag];
          if (
            dt === EL.EMPTY ||
            (ELEMENT_BY_ID[dt].state === 'liquid' && myDensity > ELEMENT_BY_ID[dt].density) ||
            ELEMENT_BY_ID[dt].state === 'gas'
          ) {
            this.swap(i, diag);
            return;
          }
        }
      }

      // 3. 横方向に広がる（分散率が高いほどサラサラ水平になる）
      const dispersion = type === EL.LAVA ? 2 : 5;
      const side = Math.random() < 0.5 ? -1 : 1;
      for (let d = 1; d <= dispersion; d++) {
        const nx = x + side * d;
        if (!this.inBounds(nx, y)) break;
        const si = y * w + nx;
        const st = g[si];
        if (st === EL.EMPTY) {
          this.swap(i, si);
          return;
        } else if (ELEMENT_BY_ID[st].state === 'liquid' && myDensity > ELEMENT_BY_ID[st].density && Math.random() < 0.35) {
          this.swap(i, si);
          return;
        } else if (st !== type) {
          break;
        }
      }
    }

    // 火のシミュレーション
    _stepFire(x, y, i, dirY) {
      const w = this.width;
      const g = this.grid;

      this.life[i] -= 1 + (Math.random() < 0.4 ? 1 : 0);
      if (this.life[i] <= 0) {
        this.setCell(x, y, Math.random() < 0.28 ? EL.SMOKE : EL.EMPTY, true);
        return;
      }

      // 周囲への延焼・反応
      for (let dy = -1; dy <= 1; dy++) {
        for (let dx = -1; dx <= 1; dx++) {
          if (dx === 0 && dy === 0) continue;
          const nx = x + dx;
          const ny = y + dy;
          if (!this.inBounds(nx, ny)) continue;
          const ni = ny * w + nx;
          const nb = g[ni];

          if (nb === EL.WATER || nb === EL.SALTWATER) {
            this.setCell(x, y, EL.STEAM, true);
            if (Math.random() < 0.35) this.setCell(nx, ny, EL.STEAM, true);
            this.sound.playFizz();
            return;
          }
          if (nb === EL.ICE || nb === EL.SNOW) {
            if (Math.random() < 0.2) this.setCell(nx, ny, EL.WATER, true);
            this.setCell(x, y, EL.STEAM, true);
            return;
          }
          if (nb === EL.GUNPOWDER || nb === EL.C4) {
            this.explode(nx, ny, nb === EL.C4 ? 24 : 13);
            return;
          }
          if (nb === EL.NUKE) {
            this.detonateNuke(nx, ny);
            return;
          }
          if (nb === EL.GAS) {
            this.explode(nx, ny, 9);
            return;
          }
          if (nb === EL.FUSE && this.life[ni] === 0) {
            this.life[ni] = 12;
          }
          if (nb === EL.OIL && Math.random() < 0.26) {
            this.setCell(nx, ny, EL.FIRE, true);
            this.life[ni] = 55;
            this.sound.playBurn();
          } else if (nb === EL.PLANT && Math.random() < 0.18) {
            this.setCell(nx, ny, EL.FIRE, true);
            this.sound.playBurn();
          } else if (nb === EL.WOOD && Math.random() < 0.045) {
            this.setCell(nx, ny, Math.random() < 0.18 ? EL.ASH : EL.FIRE, true);
            this.sound.playBurn();
          } else if (nb === EL.VIRUS && Math.random() < 0.45) {
            this.setCell(nx, ny, EL.FIRE, true);
            this.sound.playBurn();
          } else if ((nb === EL.HUMAN || nb === EL.CREATURE || nb === EL.ZOMBIE) && Math.random() < 0.28) {
            this.setCell(nx, ny, EL.FIRE, true);
            this.sound.playBurn();
          } else if (nb === EL.MUD && Math.random() < 0.08) {
            this.setCell(nx, ny, EL.DIRT, true);
          } else if (nb === EL.SAND && Math.random() < 0.004) {
            this.setCell(nx, ny, EL.GLASS, true);
          }
        }
      }

      // 炎はゆらめきながら上昇（無重力時は四方へ揺らぐ）
      const up = dirY === 0 ? (Math.random() < 0.5 ? -1 : 1) : -dirY;
      const dx = ((Math.random() * 3) | 0) - 1;
      const ny = y + (Math.random() < 0.78 ? up : 0);
      const nx = x + dx;
      if (this.inBounds(nx, ny)) {
        const ni = ny * w + nx;
        if (g[ni] === EL.EMPTY || g[ni] === EL.SMOKE) {
          this.swap(i, ni);
        }
      }
    }

    // 煙のシミュレーション
    _stepSmoke(x, y, i, dirY) {
      const w = this.width;
      const g = this.grid;
      this.life[i]--;
      if (this.life[i] <= 0) {
        this.setCell(x, y, EL.EMPTY, true);
        return;
      }

      const up = dirY === 0 ? (((Math.random() * 3) | 0) - 1) : -dirY;
      const dx = ((Math.random() * 3) | 0) - 1;
      const nx = x + dx;
      const ny = y + (Math.random() < 0.65 ? up : 0);
      if (this.inBounds(nx, ny) && g[ny * w + nx] === EL.EMPTY) {
        this.swap(i, ny * w + nx);
      }
    }

    // 蒸気（上空で冷えると水に戻る＝雨サイクル）
    _stepSteam(x, y, i, dirY) {
      const w = this.width;
      const g = this.grid;
      this.life[i]--;

      // 氷や液体窒素に触れるとすぐ凝結
      const up = dirY === 0 ? -1 : -dirY;
      const checkY = y + up;
      if (this.inBounds(x, checkY)) {
        const above = g[checkY * w + x];
        if (above === EL.ICE || above === EL.LN2) {
          this.setCell(x, y, EL.WATER, true);
          return;
        }
      }

      // 天井付近または寿命切れで雨粒として戻る
      if (this.life[i] <= 0 || (y <= 6 && Math.random() < 0.015)) {
        this.setCell(x, y, Math.random() < 0.65 ? EL.WATER : EL.EMPTY, true);
        return;
      }

      const dx = ((Math.random() * 3) | 0) - 1;
      const ny = y + (Math.random() < 0.72 ? up : 0);
      const nx = x + dx;
      if (this.inBounds(nx, ny)) {
        const ni = ny * w + nx;
        const nt = g[ni];
        if (nt === EL.EMPTY || nt === EL.WATER || nt === EL.OIL) {
          this.swap(i, ni);
        }
      }
    }

    // メタンガス（漂って空間に充満する可燃性ガス）
    _stepGas(x, y, i, dirY) {
      const w = this.width;
      const g = this.grid;
      const up = dirY === 0 ? (((Math.random() * 3) | 0) - 1) : -dirY;
      const dx = ((Math.random() * 3) | 0) - 1;
      const dy = Math.random() < 0.55 ? up : (Math.random() < 0.3 ? -up : 0);
      const nx = x + dx;
      const ny = y + dy;
      if (this.inBounds(nx, ny)) {
        const ni = ny * w + nx;
        if (g[ni] === EL.EMPTY) {
          this.swap(i, ni);
        }
      }
    }

    // 電気・雷のシミュレーション
    _stepSpark(x, y, i) {
      const w = this.width;
      const g = this.grid;

      this.life[i]--;
      if (this.life[i] <= 0) {
        this.setCell(x, y, EL.EMPTY, true);
        return;
      }

      // 周囲の物質への電撃効果
      this._propagateElectricity(x, y, 0.75);

      // 空気中ではジグザグに落ちる稲妻のように動く
      const dx = ((Math.random() * 3) | 0) - 1;
      const dy = Math.random() < 0.75 ? (this.gravity === 0 ? ((Math.random() * 3) | 0) - 1 : this.gravity) : 0;
      const nx = x + dx;
      const ny = y + dy;
      if (this.inBounds(nx, ny)) {
        const ni = ny * w + nx;
        const nt = g[ni];
        if (nt === EL.EMPTY) {
          this.swap(i, ni);
        } else if (nt === EL.SAND) {
          this.setCell(nx, ny, EL.GLASS, true);
          this.setCell(x, y, EL.EMPTY, true);
        }
      }
    }

    // 金属・水・爆薬・可燃物への電気伝播
    _propagateElectricity(x, y, chance) {
      const w = this.width;
      const g = this.grid;
      for (let dy = -1; dy <= 1; dy++) {
        for (let dx = -1; dx <= 1; dx++) {
          if (dx === 0 && dy === 0) continue;
          const nx = x + dx;
          const ny = y + dy;
          if (!this.inBounds(nx, ny)) continue;
          const ni = ny * w + nx;
          const nb = g[ni];

          if (nb === EL.METAL && this.life[ni] === 0 && Math.random() < chance) {
            this.life[ni] = 9; // 9フレーム帯電（1..4はクールダウン）
          } else if ((nb === EL.WATER || nb === EL.SALTWATER) && this.life[ni] === 0 && Math.random() < chance * 0.65) {
            this.life[ni] = 8;
          } else if (nb === EL.GUNPOWDER || nb === EL.C4) {
            this.explode(nx, ny, nb === EL.C4 ? 24 : 13);
          } else if (nb === EL.GAS) {
            this.explode(nx, ny, 10);
          } else if (nb === EL.FUSE && this.life[ni] === 0) {
            this.life[ni] = 12;
          } else if (nb === EL.OIL && Math.random() < 0.25) {
            this.setCell(nx, ny, EL.FIRE, true);
          } else if (nb === EL.SAND && Math.random() < 0.12) {
            this.setCell(nx, ny, EL.GLASS, true);
          }
        }
      }
    }

    // 金属の通電状態更新
    _stepMetal(x, y, i) {
      if (this.life[i] > 0) {
        if (this.life[i] >= 6) {
          this._propagateElectricity(x, y, 0.92);
        }
        this.life[i]--;
      }
    }

    // 氷（周囲の真水をゆっくり凍らせる）
    _stepIce(x, y, i) {
      if (Math.random() > 0.012) return;
      const w = this.width;
      const g = this.grid;
      const dx = ((Math.random() * 3) | 0) - 1;
      const dy = ((Math.random() * 3) | 0) - 1;
      const nx = x + dx;
      const ny = y + dy;
      if (this.inBounds(nx, ny) && g[ny * w + nx] === EL.WATER) {
        this.setCell(nx, ny, EL.ICE, true);
      }
    }

    // 植物（水・泥を吸って成長＆開花）
    _stepPlant(x, y, i) {
      if (Math.random() > 0.045) return;
      const w = this.width;
      const g = this.grid;

      // 隣接する水や泥を探して吸収成長
      for (let dy = -1; dy <= 1; dy++) {
        for (let dx = -1; dx <= 1; dx++) {
          if (dx === 0 && dy === 0) continue;
          const nx = x + dx;
          const ny = y + dy;
          if (!this.inBounds(nx, ny)) continue;
          const ni = ny * w + nx;
          const nb = g[ni];

          if (nb === EL.WATER) {
            this.setCell(nx, ny, EL.PLANT, true);
            // たまに花色（meta=1ピンク, 2黄）を咲かせる
            if (Math.random() < 0.14) {
              this.meta[ni] = Math.random() < 0.5 ? 1 : 2;
            }
            return;
          } else if (nb === EL.MUD && Math.random() < 0.25) {
            // 泥の上に向かって新芽を伸ばす
            const gx = x + (((Math.random() * 3) | 0) - 1);
            const gy = y - 1;
            if (this.inBounds(gx, gy) && g[gy * w + gx] === EL.EMPTY) {
              this.setCell(gx, gy, EL.PLANT, true);
              if (Math.random() < 0.18) {
                this.meta[gy * w + gx] = Math.random() < 0.5 ? 1 : 2;
              }
            }
            return;
          }
        }
      }
    }

    // 導火線の燃焼進行
    _stepFuse(x, y, i) {
      if (this.life[i] <= 0) return;
      const w = this.width;
      const g = this.grid;

      this.life[i]--;

      // 燃焼中の火花エフェクト
      if (Math.random() < 0.35) {
        this._spawnFx(
          x,
          y,
          (Math.random() - 0.5) * 1.8,
          -0.6 - Math.random() * 1.4,
          255,
          225,
          90,
          10 + ((Math.random() * 10) | 0),
          EL.EMPTY,
          true
        );
      }

      // 隣接する導火線や爆薬・花火に点火
      if (this.life[i] <= 8) {
        for (let dy = -1; dy <= 1; dy++) {
          for (let dx = -1; dx <= 1; dx++) {
            if (dx === 0 && dy === 0) continue;
            const nx = x + dx;
            const ny = y + dy;
            if (!this.inBounds(nx, ny)) continue;
            const ni = ny * w + nx;
            const nb = g[ni];
            if (nb === EL.FUSE && this.life[ni] === 0) {
              this.life[ni] = 12;
            } else if (nb === EL.GUNPOWDER || nb === EL.C4) {
              this.explode(nx, ny, nb === EL.C4 ? 24 : 13);
            } else if (nb === EL.GAS) {
              this.explode(nx, ny, 10);
            } else if (nb === EL.OIL) {
              this.setCell(nx, ny, EL.FIRE, true);
            }
          }
        }
      }

      if (this.life[i] <= 0) {
        this.setCell(x, y, Math.random() < 0.5 ? EL.FIRE : EL.SMOKE, true);
        this.sound.playBurn();
      }
    }

    // クローン（触れた元素を記憶し空きセルへ無限複製）
    _stepClone(x, y, i) {
      const w = this.width;
      const g = this.grid;
      let target = this.meta[i];

      // 未記憶なら周囲から最初に触れた元素を覚える
      if (target === EL.EMPTY) {
        for (let dy = -1; dy <= 1; dy++) {
          for (let dx = -1; dx <= 1; dx++) {
            if (dx === 0 && dy === 0) continue;
            const nx = x + dx;
            const ny = y + dy;
            if (!this.inBounds(nx, ny)) continue;
            const nb = g[ny * w + nx];
            if (nb !== EL.EMPTY && nb !== EL.CLONE && nb !== EL.VOID && nb !== EL.SMOKE) {
              this.meta[i] = nb;
              target = nb;
              break;
            }
          }
          if (target !== EL.EMPTY) break;
        }
        return;
      }

      // 記憶した元素を周囲の空きセルに出力（花火は控えめな頻度で発射）
      const rate = target === EL.FIREWORK ? 0.012 : 0.28;
      if (Math.random() > rate) return;

      const dirs = [
        [0, 1], [0, -1], [-1, 0], [1, 0],
      ];
      const d = dirs[(Math.random() * 4) | 0];
      const nx = x + d[0];
      const ny = y + d[1];
      if (this.inBounds(nx, ny) && g[ny * w + nx] === EL.EMPTY) {
        this.setCell(nx, ny, target, true);
        this.updated[ny * w + nx] = this.stepStamp;
      }
    }

    // ブラックホール（隣接する全粒子を吸収消滅）
    _stepVoid(x, y, i) {
      const w = this.width;
      const g = this.grid;
      for (let dy = -1; dy <= 1; dy++) {
        for (let dx = -1; dx <= 1; dx++) {
          if (dx === 0 && dy === 0) continue;
          const nx = x + dx;
          const ny = y + dy;
          if (!this.inBounds(nx, ny)) continue;
          const ni = ny * w + nx;
          const nb = g[ni];
          if (nb !== EL.EMPTY && nb !== EL.VOID) {
            this.setCell(nx, ny, EL.EMPTY, true);
          }
        }
      }
    }

    // 花火ロケット（上空へ加速し頂点でカラフル炸裂）
    _stepFirework(x, y, i) {
      const w = this.width;
      const g = this.grid;

      this.life[i]--;
      const hue = this.meta[i];

      // 尾を引く火花
      if (Math.random() < 0.7) {
        this._spawnFx(
          x,
          y + 1,
          (Math.random() - 0.5) * 0.6,
          0.6 + Math.random() * 0.8,
          255,
          210,
          120,
          10,
          EL.EMPTY,
          true
        );
      }

      // 寿命切れまたは天井付近で破裂！
      if (this.life[i] <= 0 || y <= 8) {
        this.setCell(x, y, EL.EMPTY, true);
        this.burstFirework(x, y, hue);
        return;
      }

      // 2ピクセルずつ勢いよく上昇
      const dx = Math.random() < 0.25 ? (Math.random() < 0.5 ? -1 : 1) : 0;
      const ny = y - 2;
      const nx = x + dx;
      if (this.inBounds(nx, ny) && g[ny * w + nx] === EL.EMPTY) {
        this.swap(i, ny * w + nx);
      } else if (this.inBounds(x, y - 1) && g[(y - 1) * w + x] === EL.EMPTY) {
        this.swap(i, (y - 1) * w + x);
      } else {
        // 障害物に当たったら即炸裂
        this.setCell(x, y, EL.EMPTY, true);
        this.burstFirework(x, y, hue);
      }
    }

    // --- ウイルス（周囲の有機物や物質を浸食増殖、火・強酸・レーザーで滅菌） ---
    _stepVirus(x, y, i, dirY) {
      const w = this.width;
      const g = this.grid;

      this.life[i]--;
      if (this.life[i] <= 0) {
        this.setCell(x, y, Math.random() < 0.2 ? EL.SMOKE : EL.EMPTY, true);
        return;
      }

      // ランダムな隣接セルへ感染チェック
      const dx = ((Math.random() * 3) | 0) - 1;
      const dy = ((Math.random() * 3) | 0) - 1;
      const nx = x + dx;
      const ny = y + dy;
      if ((dx !== 0 || dy !== 0) && this.inBounds(nx, ny)) {
        const ni = ny * w + nx;
        const nb = g[ni];

        // 弱点：炎・溶岩・強酸・液体窒素で滅菌される
        if (nb === EL.FIRE || nb === EL.LAVA || nb === EL.ACID || nb === EL.LN2) {
          this.setCell(x, y, EL.SMOKE, true);
          this.sound.playFizz();
          return;
        }

        // 感染可能な物質か判定（電子回路・ガラス・特殊ブロックは保護）
        if (
          nb !== EL.EMPTY &&
          nb !== EL.VIRUS &&
          nb !== EL.ZOMBIE &&
          nb !== EL.GLASS &&
          nb !== EL.CLONE &&
          nb !== EL.VOID &&
          nb !== EL.LASER &&
          nb !== EL.GRAVITY_WELL &&
          nb !== EL.SPARK &&
          nb !== EL.SMOKE &&
          nb !== EL.STEAM &&
          !isCircuitElement(nb)
        ) {
          const infectChance =
            nb === EL.HUMAN || nb === EL.CREATURE || nb === EL.PLANT
              ? 0.24
              : nb === EL.STONE || nb === EL.METAL
                ? 0.018
                : 0.08;
          if (Math.random() < infectChance) {
            // 人間・生き物は確率でゾンビになるかウイルスに侵食される
            if ((nb === EL.HUMAN || nb === EL.CREATURE) && Math.random() < 0.55) {
              this.setCell(nx, ny, EL.ZOMBIE, true);
              this.sound.playInfect();
            } else {
              this.setCell(nx, ny, EL.VIRUS, true);
              this.life[ni] = 220 + ((Math.random() * 140) | 0);
            }
            this.life[i] = Math.min(420, this.life[i] + 35);
            return;
          }
        }
      }

      // 軽く這い回る＆重力落下
      if (dirY !== 0 && Math.random() < 0.32) {
        const by = y + dirY;
        if (this.inBounds(x, by) && g[by * w + x] === EL.EMPTY) {
          this.swap(i, by * w + x);
          return;
        }
      }
      if (Math.random() < 0.14) {
        const mx = x + (((Math.random() * 3) | 0) - 1);
        const my = y + (((Math.random() * 3) | 0) - 1);
        if (this.inBounds(mx, my) && g[my * w + mx] === EL.EMPTY) {
          this.swap(i, my * w + mx);
        }
      }
    }

    // --- レーザー砲（8方向照射・ガラス貫通・金属反射・高熱破壊） ---
    _stepLaser(x, y, i) {
      if (this.laserBeams.length >= 42) return;
      const DIRS = [
        [1, 0], [1, 1], [0, 1], [-1, 1],
        [-1, 0], [-1, -1], [0, -1], [1, -1],
      ];
      const d = DIRS[this.meta[i] & 7];
      let dx = d[0];
      let dy = d[1];

      // 1マス先も同じレーザー砲ブロックなら重複発射を避けて先端だけ撃つ
      const sx = x + dx;
      const sy = y + dy;
      if (!this.inBounds(sx, sy) || this.grid[sy * this.width + sx] === EL.LASER) return;

      let cx = x;
      let cy = y;
      let segStartX = x + 0.5;
      let segStartY = y + 0.5;
      let bounces = 0;
      const w = this.width;
      const g = this.grid;

      for (let step = 0; step < 380; step++) {
        cx += dx;
        cy += dy;
        if (!this.inBounds(cx, cy)) {
          this.laserBeams.push({ x1: segStartX, y1: segStartY, x2: cx - dx + 0.5, y2: cy - dy + 0.5 });
          break;
        }

        const idx = cy * w + cx;
        const hit = g[idx];

        // 通過可能（空気・煙・蒸気・火・ガラス）
        if (hit === EL.EMPTY || hit === EL.SMOKE || hit === EL.STEAM || hit === EL.FIRE) {
          continue;
        }
        if (hit === EL.GLASS) {
          // ガラスを貫通してきらめく
          if (Math.random() < 0.04) {
            this._spawnFx(cx, cy, (Math.random() - 0.5) * 0.8, (Math.random() - 0.5) * 0.8, 255, 190, 220, 8, EL.EMPTY, true);
          }
          continue;
        }

        // 着弾セグメント確定
        this.laserBeams.push({ x1: segStartX, y1: segStartY, x2: cx + 0.5, y2: cy + 0.5 });

        // 金属に当たったらミラー反射！
        if (hit === EL.METAL && bounces < 3) {
          bounces++;
          const prevX = cx - dx;
          const prevY = cy - dy;
          const blockX = this.inBounds(prevX + dx, prevY) && g[prevY * w + (prevX + dx)] === EL.METAL;
          const blockY = this.inBounds(prevX, prevY + dy) && g[(prevY + dy) * w + prevX] === EL.METAL;
          if (dx !== 0 && dy !== 0) {
            if (blockX && !blockY) dx = -dx;
            else if (!blockX && blockY) dy = -dy;
            else { dx = -dx; dy = -dy; }
          } else {
            // 直角入射は90度斜め反射か跳ね返り（鏡面らしさ）
            const tmp = dx;
            dx = -dy;
            dy = tmp;
          }
          cx = prevX;
          cy = prevY;
          segStartX = cx + 0.5;
          segStartY = cy + 0.5;
          if (Math.random() < 0.15) {
            this._spawnFx(cx, cy, (Math.random() - 0.5) * 2, (Math.random() - 0.5) * 2, 255, 140, 160, 8, EL.EMPTY, true);
          }
          continue;
        }

        // 光センサーに当たったら光検知ON！
        if (hit === EL.LIGHT_SENSOR) {
          this.life[idx] = 8;
          break;
        }

        // ブラックホール・重力井戸・レーザー本体・クローンはそのまま吸収停止
        if (hit === EL.VOID || hit === EL.GRAVITY_WELL || hit === EL.LASER || hit === EL.CLONE) {
          break;
        }

        // 着弾時の高熱反応！
        if (hit === EL.GUNPOWDER || hit === EL.C4 || hit === EL.GAS) {
          this.explode(cx, cy, hit === EL.C4 ? 24 : 13);
        } else if (hit === EL.NUKE) {
          this.detonateNuke(cx, cy);
        } else if (hit === EL.FUSE) {
          this.life[idx] = 12;
        } else if (hit === EL.WATER || hit === EL.SALTWATER) {
          if (Math.random() < 0.55) {
            this.setCell(cx, cy, EL.STEAM, true);
            this.sound.playFizz();
          }
        } else if (hit === EL.ICE || hit === EL.SNOW) {
          if (Math.random() < 0.65) this.setCell(cx, cy, EL.WATER, true);
        } else if (hit === EL.SAND) {
          if (Math.random() < 0.25) this.setCell(cx, cy, EL.GLASS, true);
        } else if (
          hit === EL.WOOD ||
          hit === EL.PLANT ||
          hit === EL.OIL ||
          hit === EL.VIRUS ||
          hit === EL.HUMAN ||
          hit === EL.CREATURE ||
          hit === EL.ZOMBIE
        ) {
          if (Math.random() < 0.65) {
            this.setCell(cx, cy, EL.FIRE, true);
            this.sound.playLaser();
          }
        } else if (Math.random() < 0.14) {
          // 石・土・泥・錆・灰などもじわじわ焼き切る
          this.setCell(cx, cy, Math.random() < 0.5 ? EL.FIRE : EL.EMPTY, true);
          this.sound.playLaser();
        }

        // 着弾スパーク
        if (Math.random() < 0.45) {
          this._spawnFx(
            cx,
            cy,
            -dx * (0.8 + Math.random() * 1.4) + (Math.random() - 0.5) * 1.5,
            -dy * (0.8 + Math.random() * 1.4) + (Math.random() - 0.5) * 1.5,
            255,
            110,
            130,
            10,
            EL.EMPTY,
            true
          );
        }
        break;
      }
    }

    // --- 重力井戸（代表座標の収集＆周囲粒子の吸引） ---
    _collectGravityWell(x, y) {
      if (this.gravityWells.length >= 16) return;
      for (let k = 0; k < this.gravityWells.length; k++) {
        const gw = this.gravityWells[k];
        const dx = gw.x - x;
        const dy = gw.y - y;
        if (dx * dx + dy * dy < 64) return; // 半径8以内は同一井戸に統合
      }
      this.gravityWells.push({ x, y });
    }

    _applyGravityWells() {
      const w = this.width;
      const g = this.grid;
      const radius = 36;

      for (let k = 0; k < this.gravityWells.length; k++) {
        const well = this.gravityWells[k];
        // ランダムサンプリングで高速＆滑らかに引き寄せる
        for (let s = 0; s < 160; s++) {
          const ang = Math.random() * Math.PI * 2;
          const dist = 2 + Math.random() * radius;
          const px = Math.round(well.x + Math.cos(ang) * dist);
          const py = Math.round(well.y + Math.sin(ang) * dist);
          if (!this.inBounds(px, py)) continue;

          const pi = py * w + px;
          const pt = g[pi];
          if (pt === EL.EMPTY) continue;
          const st = ELEMENT_BY_ID[pt].state;
          if (st === 'solid') continue;

          // 中心方向＋わずかな渦巻き成分
          const toX = well.x - px;
          const toY = well.y - py;
          const len = Math.sqrt(toX * toX + toY * toY) || 1;
          // 吸引ベクトルと接線ベクトルを合成
          const swirl = 0.28;
          const vx = toX / len - (toY / len) * swirl;
          const vy = toY / len + (toX / len) * swirl;
          const nx = px + Math.round(vx);
          const ny = py + Math.round(vy);
          if (this.inBounds(nx, ny)) {
            const ni = ny * w + nx;
            if (g[ni] === EL.EMPTY) {
              this.swap(pi, ni);
            }
          }
        }
      }
    }

    // --- 生命体（人間・生き物・ゾンビ）の共通スキャン＆移動物理 ---
    _scanNearby(x, y, radius, targetSet) {
      const w = this.width;
      const g = this.grid;
      let bestDist2 = Infinity;
      let foundX = -1;
      let foundY = -1;
      let foundType = EL.EMPTY;

      const minY = Math.max(0, y - radius);
      const maxY = Math.min(this.height - 1, y + radius);
      const minX = Math.max(0, x - radius);
      const maxX = Math.min(w - 1, x + radius);

      for (let ny = minY; ny <= maxY; ny++) {
        const dy = ny - y;
        const row = ny * w;
        for (let nx = minX; nx <= maxX; nx++) {
          const dx = nx - x;
          if (dx === 0 && dy === 0) continue;
          const t = g[row + nx];
          if (t === EL.EMPTY) continue;
          if (targetSet.includes(t)) {
            const d2 = dx * dx + dy * dy;
            if (d2 < bestDist2) {
              bestDist2 = d2;
              foundX = nx;
              foundY = ny;
              foundType = t;
            }
          }
        }
      }
      return foundType === EL.EMPTY ? null : { x: foundX, y: foundY, type: foundType, dist2: bestDist2 };
    }

    // 生命体の環境ダメージ・重力・歩行・段差登り・水泳処理
    _stepLifePhysics(x, y, i, dirY, moveDir, jumpChance, isZombie = false) {
      const w = this.width;
      const g = this.grid;

      // 隣接する危険物チェック
      for (let dy = -1; dy <= 1; dy++) {
        for (let dx = -1; dx <= 1; dx++) {
          if (dx === 0 && dy === 0) continue;
          const nx = x + dx;
          const ny = y + dy;
          if (!this.inBounds(nx, ny)) continue;
          const nb = g[ny * w + nx];
          if (nb === EL.FIRE || nb === EL.LAVA) {
            this.setCell(x, y, EL.FIRE, true);
            this.sound.playBurn();
            return false;
          }
          if (nb === EL.ACID) {
            this.setCell(x, y, EL.SMOKE, true);
            this.sound.playFizz();
            return false;
          }
          if (nb === EL.LN2) {
            this.setCell(x, y, EL.ICE, true);
            return false;
          }
          if (!isZombie && nb === EL.VIRUS && Math.random() < 0.22) {
            this.setCell(x, y, EL.ZOMBIE, true);
            this.sound.playInfect();
            return false;
          }
        }
      }

      // 無重力ならふわふわ漂う
      if (dirY === 0) {
        if (Math.random() < 0.35) {
          const nx = x + (moveDir || (((Math.random() * 3) | 0) - 1));
          const ny = y + (((Math.random() * 3) | 0) - 1);
          if (this.inBounds(nx, ny) && g[ny * w + nx] === EL.EMPTY) {
            this.swap(i, ny * w + nx);
          }
        }
        return true;
      }

      // 足元チェック
      const belowY = y + dirY;
      let grounded = false;
      let inWater = false;
      if (this.inBounds(x, belowY)) {
        const bi = belowY * w + x;
        const bt = g[bi];
        if (bt === EL.EMPTY || bt === EL.SMOKE || bt === EL.STEAM || bt === EL.GAS) {
          // 落下
          this.swap(i, bi);
          return true;
        } else if (bt === EL.WATER || bt === EL.SALTWATER || bt === EL.OIL) {
          inWater = true;
          grounded = true;
          // 水中では浮かびながら泳ぐ
          if (Math.random() < 0.35 && this.inBounds(x, y - dirY) && g[(y - dirY) * w + x] === EL.EMPTY) {
            this.swap(i, (y - dirY) * w + x);
            return true;
          }
        } else {
          grounded = true;
        }
      } else {
        grounded = true;
      }

      if (!grounded) return true;

      // ジャンプ行動
      if (jumpChance > 0 && Math.random() < jumpChance) {
        const jy = y - dirY * 2;
        const jx = x + moveDir;
        if (this.inBounds(jx, jy) && g[jy * w + jx] === EL.EMPTY) {
          this.swap(i, jy * w + jx);
          return true;
        }
      }

      // 横移動＆段差登り（最大2セル）
      if (moveDir !== 0) {
        const nx = x + moveDir;
        if (this.inBounds(nx, y)) {
          const sideIdx = y * w + nx;
          const st = g[sideIdx];
          if (st === EL.EMPTY || st === EL.WATER || st === EL.SALTWATER) {
            this.swap(i, sideIdx);
            return true;
          }
          // 1段登る
          const up1Y = y - dirY;
          if (this.inBounds(nx, up1Y) && (g[up1Y * w + nx] === EL.EMPTY || g[up1Y * w + nx] === EL.WATER)) {
            this.swap(i, up1Y * w + nx);
            return true;
          }
          // 2段登る
          const up2Y = y - dirY * 2;
          if (this.inBounds(nx, up2Y) && g[up2Y * w + nx] === EL.EMPTY) {
            this.swap(i, up2Y * w + nx);
            return true;
          }
          // 登れなければ向きを反転
          this.meta[i] ^= 1;
        } else {
          this.meta[i] ^= 1;
        }
      }

      return !inWater || true;
    }

    // --- 人間 AI（探索・危険からパニック逃走・ゾンビ感染） ---
    _stepHuman(x, y, i, dirY) {
      let dir = (this.meta[i] & 1) ? 1 : -1;
      let moveChance = 0.42;
      let jumpChance = 0.015;

      // 数フレームごとに周囲の危険（ゾンビ・火・溶岩・強酸・ウイルス）を検知
      if (((this.frameCount + x) & 3) === 0) {
        const threat = this._scanNearby(x, y, 22, [EL.ZOMBIE, EL.FIRE, EL.LAVA, EL.ACID, EL.VIRUS]);
        if (threat) {
          dir = threat.x >= x ? -1 : 1;
          this.meta[i] = (this.meta[i] & ~1) | (dir > 0 ? 1 : 0);
          this.life[i] = 28; // パニックダッシュ状態
        } else if (Math.random() < 0.06) {
          dir = -dir;
          this.meta[i] = (this.meta[i] & ~1) | (dir > 0 ? 1 : 0);
        }
      }

      if (this.life[i] > 0) {
        this.life[i]--;
        moveChance = 0.68; // パニックダッシュで逃走
        jumpChance = 0.1;
      }

      if (Math.random() < moveChance) {
        this._stepLifePhysics(x, y, i, dirY, dir, jumpChance, false);
      } else {
        this._stepLifePhysics(x, y, i, dirY, 0, 0, false);
      }
    }

    // --- 生き物 AI（ぴょんぴょん移動・植物＆水を食べて繁殖） ---
    _stepCreature(x, y, i, dirY) {
      const w = this.width;
      const g = this.grid;
      let dir = (this.meta[i] & 1) ? 1 : -1;

      // 隣接する植物を食べて元気になり繁殖！
      for (let dy = -1; dy <= 1; dy++) {
        for (let dx = -1; dx <= 1; dx++) {
          if (dx === 0 && dy === 0) continue;
          const nx = x + dx;
          const ny = y + dy;
          if (!this.inBounds(nx, ny)) continue;
          const ni = ny * w + nx;
          if (g[ni] === EL.PLANT && Math.random() < 0.08) {
            this.setCell(nx, ny, EL.EMPTY, true);
            this.life[i] = Math.min(140, this.life[i] + 45);
            this._spawnFx(nx, ny, 0, -1, 120, 255, 160, 12, EL.EMPTY, true);
          } else if (g[ni] === EL.WATER && Math.random() < 0.02) {
            this.life[i] = Math.min(140, this.life[i] + 18);
          }
        }
      }

      // エネルギーが満タンなら分裂繁殖（過密防止つき）
      if (this.life[i] >= 120) {
        const upY = y - 1;
        if (this.inBounds(x, upY) && g[upY * w + x] === EL.EMPTY && Math.random() < 0.15) {
          this.setCell(x, upY, EL.CREATURE, true);
          this.life[i] = 35;
        }
      }

      // 危険回避 or エサ（植物）探し
      if (((this.frameCount + x) & 3) === 0) {
        const danger = this._scanNearby(x, y, 16, [EL.ZOMBIE, EL.FIRE, EL.LAVA, EL.ACID]);
        if (danger) {
          dir = danger.x >= x ? -1 : 1;
        } else {
          const food = this._scanNearby(x, y, 18, [EL.PLANT]);
          if (food) {
            dir = food.x >= x ? 1 : -1;
          } else if (Math.random() < 0.12) {
            dir = -dir;
          }
        }
        this.meta[i] = (this.meta[i] & ~1) | (dir > 0 ? 1 : 0);
      }

      if (Math.random() < 0.55) {
        this._stepLifePhysics(x, y, i, dirY, dir, 0.09, false);
      } else {
        this._stepLifePhysics(x, y, i, dirY, 0, 0, false);
      }
    }

    // --- ゾンビ AI（人間＆生き物を執拗に追跡して感染させる） ---
    _stepZombie(x, y, i, dirY) {
      const w = this.width;
      const g = this.grid;
      let dir = (this.meta[i] & 1) ? 1 : -1;

      // 隣接した人間・生き物を噛んでゾンビ化！
      for (let dy = -1; dy <= 1; dy++) {
        for (let dx = -1; dx <= 1; dx++) {
          if (dx === 0 && dy === 0) continue;
          const nx = x + dx;
          const ny = y + dy;
          if (!this.inBounds(nx, ny)) continue;
          const ni = ny * w + nx;
          const nb = g[ni];
          if (nb === EL.HUMAN || nb === EL.CREATURE) {
            this.setCell(nx, ny, EL.ZOMBIE, true);
            this.sound.playInfect();
            // 感染エフェクト
            for (let p = 0; p < 5; p++) {
              this._spawnFx(
                nx,
                ny,
                (Math.random() - 0.5) * 2.2,
                -0.8 - Math.random() * 1.2,
                145,
                255,
                90,
                16,
                EL.EMPTY,
                true
              );
            }
          }
        }
      }

      // 獲物（人間・生き物）を探索して追跡
      let chasing = false;
      if (((this.frameCount + x) & 3) === 0) {
        const prey = this._scanNearby(x, y, 32, [EL.HUMAN, EL.CREATURE]);
        if (prey) {
          dir = prey.x >= x ? 1 : -1;
          this.life[i] = 24;
          chasing = true;
        } else if (Math.random() < 0.05) {
          dir = -dir;
        }
        this.meta[i] = (this.meta[i] & ~1) | (dir > 0 ? 1 : 0);
      }

      if (this.life[i] > 0) {
        this.life[i]--;
        chasing = true;
      }

      const moveChance = chasing ? 0.66 : 0.3;
      if (Math.random() < moveChance) {
        this._stepLifePhysics(x, y, i, dirY, dir, chasing ? 0.07 : 0.01, true);
      } else {
        this._stepLifePhysics(x, y, i, dirY, 0, 0, true);
      }
    }

    // --- AIロボット（パトロール・青い防衛レーザーでゾンビ＆ウイルス撃退・自動消火） ---
    _stepRobot(x, y, i, dirY) {
      const w = this.width;
      const g = this.grid;
      let dir = (this.meta[i] & 1) ? 1 : -1;

      if (this.life[i] > 0) this.life[i]--;

      // 周囲の敵（ゾンビ・ウイルス）または火を検知して自動対応！
      if (((this.frameCount + x) & 3) === 0) {
        const enemy = this._scanNearby(x, y, 28, [EL.ZOMBIE, EL.VIRUS]);
        if (enemy) {
          dir = enemy.x >= x ? 1 : -1;
          this.meta[i] = (this.meta[i] & ~1) | (dir > 0 ? 1 : 0);
          // クールダウン完了なら青い防衛レーザーで狙撃！
          if (this.life[i] <= 0 && this.robotBeams.length < 24) {
            this.robotBeams.push({ x1: x + 0.5, y1: y - 1.2, x2: enemy.x + 0.5, y2: enemy.y + 0.5 });
            this.setCell(enemy.x, enemy.y, EL.FIRE, true);
            this.sound.playLaser();
            this._spawnFx(enemy.x, enemy.y, (Math.random() - 0.5) * 2, -1.2, 80, 225, 255, 14, EL.EMPTY, true);
            this.life[i] = 10; // 発射クールダウン
          }
        } else {
          // 近くに火があれば消火活動
          const fire = this._scanNearby(x, y, 12, [EL.FIRE]);
          if (fire) {
            dir = fire.x >= x ? 1 : -1;
            this.meta[i] = (this.meta[i] & ~1) | (dir > 0 ? 1 : 0);
            if (fire.dist2 <= 25) {
              this.setCell(fire.x, fire.y, EL.STEAM, true);
              this._spawnFx(fire.x, fire.y, 0, -0.8, 120, 210, 255, 12, EL.EMPTY, true);
            }
          } else if (Math.random() < 0.05) {
            dir = -dir;
            this.meta[i] = (this.meta[i] & ~1) | (dir > 0 ? 1 : 0);
          }
        }
      }

      if (Math.random() < 0.52) {
        this._stepLifePhysics(x, y, i, dirY, dir, 0.04, true);
      } else {
        this._stepLifePhysics(x, y, i, dirY, 0, 0, true);
      }
    }

    // --- 送風ファン（4方向へ強風を吹き飛ばす） ---
    _stepFan(x, y, i) {
      const d = CDIRS[this.meta[i] & 3];
      const dx = d[0];
      const dy = d[1];
      const w = this.width;
      const g = this.grid;

      // 風の筋パーティクルをさりげなく発生
      if (Math.random() < 0.045) {
        this._spawnFx(
          x + dx * 2,
          y + dy * 2,
          dx * (2.4 + Math.random() * 1.4) + (Math.random() - 0.5) * 0.4,
          dy * (2.4 + Math.random() * 1.4) + (Math.random() - 0.5) * 0.4,
          170,
          242,
          255,
          14,
          EL.EMPTY,
          false
        );
      }

      // 出力方向の風トンネル内の粒子を風下へ押し流す
      for (let dist = 1; dist <= 22; dist++) {
        const px = x + dx * dist;
        const py = y + dy * dist;
        if (!this.inBounds(px, py)) break;
        const pi = py * w + px;
        const pt = g[pi];
        if (pt === EL.EMPTY) continue;
        if (ELEMENT_BY_ID[pt].state === 'solid') break; // 壁で風が遮断される

        const pushStep = dist < 8 ? 2 : 1;
        const tx = px + dx * pushStep;
        const ty = py + dy * pushStep;
        if (this.inBounds(tx, ty) && g[ty * w + tx] === EL.EMPTY && Math.random() < 0.65) {
          this.swap(pi, ty * w + tx);
        } else {
          const tx1 = px + dx;
          const ty1 = py + dy;
          if (this.inBounds(tx1, ty1) && g[ty1 * w + tx1] === EL.EMPTY) {
            this.swap(pi, ty1 * w + tx1);
          }
        }
      }
    }

    // --- スポンジ（液体を吸収し、電気ONで絞り出す） ---
    _stepSponge(x, y, i) {
      const w = this.width;
      const g = this.grid;

      // 電気ONなら吸収していた液体を一気に絞り出す！
      if (this.power[i] > 0) {
        if (this.life[i] > 0 && this.meta[i] > 0) {
          const liq = this.meta[i];
          for (let d = 0; d < 4; d++) {
            const nx = x + CDIRS[d][0];
            const ny = y + CDIRS[d][1];
            if (this.inBounds(nx, ny) && g[ny * w + nx] === EL.EMPTY) {
              this.setCell(nx, ny, liq, true);
              this.life[i]--;
              if (this.life[i] <= 0) this.meta[i] = 0;
              return;
            }
          }
        }
        return;
      }

      // 通常時：周囲8方向の液体（水・塩水・油・強酸）を素早く吸収
      if (this.life[i] >= 24) return;
      for (let dy = -1; dy <= 1; dy++) {
        for (let dx = -1; dx <= 1; dx++) {
          if (dx === 0 && dy === 0) continue;
          const nx = x + dx;
          const ny = y + dy;
          if (!this.inBounds(nx, ny)) continue;
          const ni = ny * w + nx;
          const nb = g[ni];
          if (nb === EL.WATER || nb === EL.SALTWATER || nb === EL.OIL || nb === EL.ACID) {
            if (Math.random() < 0.78) {
              this.setCell(nx, ny, EL.EMPTY, true);
              this.meta[i] = nb;
              this.life[i]++;
              return;
            }
          }
        }
      }
    }

    // --- スイッチ / プッシュボタン塊の一括操作（クリック用） ---
    toggleSwitchAt(gx, gy) {
      const w = this.width;
      const g = this.grid;
      // クリック位置または半径2以内の最寄りSWITCHまたはBUTTONを探す
      let startIdx = -1;
      let targetType = EL.EMPTY;
      for (let r = 0; r <= 2 && startIdx < 0; r++) {
        for (let dy = -r; dy <= r && startIdx < 0; dy++) {
          for (let dx = -r; dx <= r && startIdx < 0; dx++) {
            const nx = gx + dx;
            const ny = gy + dy;
            if (!this.inBounds(nx, ny)) continue;
            const t = g[ny * w + nx];
            if (t === EL.SWITCH || t === EL.BUTTON) {
              startIdx = ny * w + nx;
              targetType = t;
            }
          }
        }
      }
      if (startIdx < 0) return null;

      const visited = new Set([startIdx]);
      const stack = [startIdx];

      if (targetType === EL.BUTTON) {
        while (stack.length > 0) {
          const cur = stack.pop();
          this.life[cur] = 16; // 16フレームのONパルス
          const cx = cur % w;
          const cy = (cur / w) | 0;
          for (let d = 0; d < 4; d++) {
            const nx = cx + CDIRS[d][0];
            const ny = cy + CDIRS[d][1];
            if (!this.inBounds(nx, ny)) continue;
            const ni = ny * w + nx;
            if (g[ni] === EL.BUTTON && !visited.has(ni)) {
              visited.add(ni);
              stack.push(ni);
            }
          }
        }
        this.sound.playSwitch(true);
        return 'pulse';
      }

      const newState = (this.meta[startIdx] & 1) ? 0 : 1;
      while (stack.length > 0) {
        const cur = stack.pop();
        this.meta[cur] = (this.meta[cur] & ~1) | newState;
        const cx = cur % w;
        const cy = (cur / w) | 0;
        for (let d = 0; d < 4; d++) {
          const nx = cx + CDIRS[d][0];
          const ny = cy + CDIRS[d][1];
          if (!this.inBounds(nx, ny)) continue;
          const ni = ny * w + nx;
          if (g[ni] === EL.SWITCH && !visited.has(ni)) {
            visited.add(ni);
            stack.push(ni);
          }
        }
      }
      this.sound.playSwitch(newState === 1);
      return newState === 1;
    }

    // --- デジタル電子回路＆RGBカラーモニター＆無線＆7セグ＆電子ドア計算エンジン ---
    _stepCircuits() {
      const w = this.width;
      const h = this.height;
      const size = this.size;
      const g = this.grid;
      const prev = this.prevPower;
      const curr = this.power;
      const prevRgb = this.prevRgbPower;
      const rgb = this.rgbPower;
      const meta = this.meta;
      const life = this.life;
      const queue = this.circuitQueue;

      prev.set(curr);
      curr.fill(0);
      prevRgb.set(rgb);
      rgb.fill(0);

      this.prevWirelessPower.set(this.wirelessPower);
      this.wirelessPower.fill(0);
      this.prevWirelessRgb.set(this.wirelessRgb);
      this.wirelessRgb.fill(0);

      let qHead = 0;
      let qTail = 0;
      const detonateList = [];
      let hasSevenSeg = false;
      let hasTextDisplay = false;
      const openDoors = [];
      const activePistons = [];
      const activeDispensers = [];

      // キューへ信号注入するヘルパー（idxへ方向fromDir・色colorBitsで信号を届ける）
      const pushSignal = (nx, ny, fromDir, colorBits = 0) => {
        if (nx < 0 || nx >= w || ny < 0 || ny >= h) return;
        const ni = ny * w + nx;
        const nt = g[ni];
        if (
          nt === EL.WIRE ||
          nt === EL.CROSS ||
          nt === EL.DIODE ||
          nt === EL.MONITOR ||
          nt === EL.RGB_MONITOR ||
          nt === EL.COLOR_FILTER ||
          nt === EL.WIRELESS_TX ||
          nt === EL.DOOR ||
          nt === EL.BUZZER ||
          nt === EL.PISTON ||
          nt === EL.DISPENSER ||
          nt === EL.SPONGE
        ) {
          if (qTail + 3 < queue.length) {
            queue[qTail++] = ni;
            queue[qTail++] = fromDir;
            queue[qTail++] = colorBits;
          }
        } else if (nt === EL.METAL && life[ni] < 6) {
          life[ni] = 8;
        } else if (nt === EL.FUSE && life[ni] === 0) {
          life[ni] = 12;
        } else if (nt === EL.GUNPOWDER || nt === EL.C4 || nt === EL.GAS || nt === EL.NUKE) {
          detonateList.push({
            x: nx,
            y: ny,
            r: nt === EL.C4 ? 24 : nt === EL.GUNPOWDER ? 13 : 10,
            nuke: nt === EL.NUKE,
          });
        }
      };

      // パス1：すべての電源・スイッチ・ボタン・クロック・センサー・発電・光センサー・無線受信・無線RGB画面・論理ゲート・メモリ・遅延器を評価
      for (let i = 0; i < size; i++) {
        const t = g[i];
        if (t < EL.WIRE && t !== EL.SPARK && t !== EL.METAL) continue;

        if (t === EL.SEVEN_SEG) {
          hasSevenSeg = true;
          continue;
        }
        if (t === EL.TEXT_DISPLAY) {
          hasTextDisplay = true;
          continue;
        }

        const x = i % w;
        const y = (i / w) | 0;

        if (t === EL.DISPENSER) {
          // 未記憶なら隣接する非回路の物質を記憶する
          if (life[i] === 0) {
            for (let d = 0; d < 4; d++) {
              const nx = x + CDIRS[d][0];
              const ny = y + CDIRS[d][1];
              if (nx < 0 || nx >= w || ny < 0 || ny >= h) continue;
              const nb = g[ny * w + nx];
              if (nb !== EL.EMPTY && !isCircuitElement(nb) && nb !== EL.CLONE && nb !== EL.VOID && nb !== EL.SMOKE) {
                life[i] = nb;
                break;
              }
            }
          }
          continue;
        }

        if (t === EL.BATTERY) {
          curr[i] = 1;
          for (let d = 0; d < 4; d++) pushSignal(x + CDIRS[d][0], y + CDIRS[d][1], d, 0);
        } else if (t === EL.GENERATOR) {
          // 水・塩水・蒸気・溶岩・油・ガスが触れると発電タービンが回ってON出力！
          let hitFlow = false;
          for (let dy = -1; dy <= 1 && !hitFlow; dy++) {
            const ny = y + dy;
            if (ny < 0 || ny >= h) continue;
            const row = ny * w;
            for (let dx = -1; dx <= 1; dx++) {
              const nx = x + dx;
              if (nx < 0 || nx >= w) continue;
              const nb = g[row + nx];
              if (nb === EL.WATER || nb === EL.SALTWATER || nb === EL.STEAM || nb === EL.LAVA || nb === EL.OIL || nb === EL.GAS) {
                hitFlow = true;
                break;
              }
            }
          }
          if (hitFlow) life[i] = 18;
          if (life[i] > 0) {
            life[i]--;
            curr[i] = 1;
            for (let d = 0; d < 4; d++) pushSignal(x + CDIRS[d][0], y + CDIRS[d][1], d, 0);
          }
        } else if (t === EL.LIGHT_SENSOR) {
          // レーザー被弾(life>0)または周囲の光源（火・溶岩・雷・花火・点灯モニター）でON！
          let lit = life[i] > 0;
          if (life[i] > 0) life[i]--;
          if (!lit) {
            for (let dy = -2; dy <= 2 && !lit; dy++) {
              const ny = y + dy;
              if (ny < 0 || ny >= h) continue;
              const row = ny * w;
              for (let dx = -2; dx <= 2; dx++) {
                const nx = x + dx;
                if (nx < 0 || nx >= w) continue;
                const ni = row + nx;
                const nb = g[ni];
                if (
                  nb === EL.FIRE ||
                  nb === EL.LAVA ||
                  nb === EL.SPARK ||
                  nb === EL.FIREWORK ||
                  ((nb === EL.MONITOR || nb === EL.RGB_MONITOR) && prev[ni] > 0)
                ) {
                  lit = true;
                  break;
                }
              }
            }
          }
          if (lit) {
            curr[i] = 1;
            for (let d = 0; d < 4; d++) pushSignal(x + CDIRS[d][0], y + CDIRS[d][1], d, 0);
          }
        } else if (t === EL.SWITCH) {
          if (meta[i] & 1) {
            curr[i] = 1;
            for (let d = 0; d < 4; d++) pushSignal(x + CDIRS[d][0], y + CDIRS[d][1], d, 0);
          }
        } else if (t === EL.BUTTON) {
          if (life[i] > 0) {
            life[i]--;
            curr[i] = 1;
            for (let d = 0; d < 4; d++) pushSignal(x + CDIRS[d][0], y + CDIRS[d][1], d, 0);
          }
        } else if (t === EL.CLOCK) {
          const halfPeriod = Math.max(8, meta[i] || 24);
          const isOn = ((this.frameCount / halfPeriod) | 0) % 2 === 0;
          if (isOn) {
            curr[i] = 1;
            for (let d = 0; d < 4; d++) pushSignal(x + CDIRS[d][0], y + CDIRS[d][1], d, 0);
          }
        } else if (t === EL.WIRELESS_RX) {
          const ch = meta[i] & 15;
          if (ch > 0 && this.prevWirelessPower[ch]) {
            const cBits = this.prevWirelessRgb[ch] & 7;
            curr[i] = 1;
            rgb[i] |= cBits;
            for (let d = 0; d < 4; d++) pushSignal(x + CDIRS[d][0], y + CDIRS[d][1], d, cBits);
          }
        } else if (t === EL.RGB_MONITOR) {
          // 無線チャンネル(1..15)設定のRGBモニターは直接そのチャンネルの色を受信！
          const ch = meta[i] & 15;
          if (ch > 0 && this.prevWirelessPower[ch]) {
            curr[i] = 1;
            rgb[i] |= this.prevWirelessRgb[ch] & 7;
          }
        } else if (t === EL.SENSOR) {
          let detected = false;
          for (let dy = -3; dy <= 3 && !detected; dy++) {
            const ny = y + dy;
            if (ny < 0 || ny >= h) continue;
            const row = ny * w;
            for (let dx = -3; dx <= 3; dx++) {
              const nx = x + dx;
              if (nx < 0 || nx >= w) continue;
              const nt = g[row + nx];
              if (
                nt !== EL.EMPTY &&
                nt !== EL.SENSOR &&
                !isCircuitElement(nt) &&
                ELEMENT_BY_ID[nt].state !== 'solid'
              ) {
                detected = true;
                break;
              }
            }
          }
          if (detected) {
            curr[i] = 1;
            for (let d = 0; d < 4; d++) pushSignal(x + CDIRS[d][0], y + CDIRS[d][1], d, 0);
          }
        } else if (t === EL.SPARK || (t === EL.METAL && life[i] > 4)) {
          for (let d = 0; d < 4; d++) {
            const nx = x + CDIRS[d][0];
            const ny = y + CDIRS[d][1];
            if (nx >= 0 && nx < w && ny >= 0 && ny < h) {
              const nt = g[ny * w + nx];
              if (nt >= EL.WIRE && nt <= EL.BUTTON) {
                pushSignal(nx, ny, d, 0);
              }
            }
          }
        } else if (isCircuitGate(t)) {
          // 有向論理ゲート・メモリ(T-FF)・遅延器(シフトレジスタ)の入力読み取り
          const outDir = meta[i] & 3;
          let connected = 0;
          let onCount = 0;
          let inColor = 0;

          for (let d = 0; d < 4; d++) {
            if (d === outDir) continue;
            const nx = x + CDIRS[d][0];
            const ny = y + CDIRS[d][1];
            if (nx < 0 || nx >= w || ny < 0 || ny >= h) continue;
            const ni = ny * w + nx;
            const nt = g[ni];

            if (
              nt === EL.WIRE ||
              nt === EL.BATTERY ||
              nt === EL.GENERATOR ||
              nt === EL.LIGHT_SENSOR ||
              nt === EL.SWITCH ||
              nt === EL.BUTTON ||
              nt === EL.CLOCK ||
              nt === EL.SENSOR ||
              nt === EL.WIRELESS_RX ||
              nt === EL.COLOR_FILTER ||
              nt === EL.METAL ||
              nt === EL.SPARK
            ) {
              connected++;
              if (prev[ni] > 0 || nt === EL.SPARK || (nt === EL.METAL && life[ni] > 4)) {
                onCount++;
                inColor |= prevRgb[ni] & 7;
              }
            } else if (nt === EL.CROSS) {
              connected++;
              const isHoriz = d === 0 || d === 2;
              const axisBit = isHoriz ? 1 : 2;
              if (prev[ni] & axisBit) {
                onCount++;
                inColor |= isHoriz ? (prevRgb[ni] & 7) : ((prevRgb[ni] >> 3) & 7);
              }
            } else if (isDirectionalCircuit(nt)) {
              const nbOutDir = meta[ni] & 3;
              if (((nbOutDir + 2) & 3) === d) {
                connected++;
                if (prev[ni] > 0) {
                  onCount++;
                  inColor |= prevRgb[ni] & 7;
                }
              }
            }
          }

          let outOn = false;
          if (t === EL.GATE_NOT) {
            outOn = onCount === 0;
          } else if (t === EL.GATE_AND) {
            outOn = connected > 0 && onCount === connected;
          } else if (t === EL.GATE_OR) {
            outOn = onCount > 0;
          } else if (t === EL.GATE_XOR) {
            outOn = (onCount & 1) === 1;
          } else if (t === EL.LATCH) {
            const inNow = onCount > 0;
            const inPrev = (meta[i] & 8) !== 0;
            if (inNow && !inPrev) meta[i] ^= 4;
            if (inNow) meta[i] |= 8;
            else meta[i] &= ~8;
            outOn = (meta[i] & 4) !== 0;
          } else if (t === EL.DELAY) {
            // 15ビットシフトレジスタ遅延器（約0.25秒遅延）
            const inBit = onCount > 0 ? 1 : 0;
            const nextReg = ((life[i] << 1) | inBit) & 0x7fff;
            life[i] = nextReg;
            outOn = (nextReg & 0x4000) !== 0;
          }

          if (outOn) {
            curr[i] = 1;
            rgb[i] |= inColor;
            pushSignal(x + CDIRS[outDir][0], y + CDIRS[outDir][1], outDir, inColor);
          }
        }
      }

      // パス2：導線・交差ブリッジ・ダイオード・RGBフィルター・無線送信・モニター・ドア・ブザーへBFS高速伝播
      while (qHead < qTail) {
        const ci = queue[qHead++];
        const fromDir = queue[qHead++];
        const colorBits = queue[qHead++];
        const ct = g[ci];
        const cx = ci % w;
        const cy = (ci / w) | 0;

        if (ct === EL.WIRE) {
          const already = curr[ci] !== 0;
          const merged = (rgb[ci] | colorBits) & 7;
          if (already && merged === (rgb[ci] & 7)) continue;
          curr[ci] = 1;
          rgb[ci] = merged;
          for (let d = 0; d < 4; d++) {
            pushSignal(cx + CDIRS[d][0], cy + CDIRS[d][1], d, merged);
          }
        } else if (ct === EL.COLOR_FILTER) {
          // フィルター自身の色ビットを電気に乗せて出力！
          const myColor = (meta[ci] & 7) || 1;
          if (curr[ci] !== 0) continue;
          curr[ci] = 1;
          rgb[ci] = myColor;
          for (let d = 0; d < 4; d++) {
            if (d === ((fromDir + 2) & 3)) continue; // 入力元へは逆流させない
            pushSignal(cx + CDIRS[d][0], cy + CDIRS[d][1], d, myColor);
          }
        } else if (ct === EL.CROSS) {
          const isHoriz = fromDir === 0 || fromDir === 2;
          const axisBit = isHoriz ? 1 : 2;
          const curAxisRgb = isHoriz ? (rgb[ci] & 7) : ((rgb[ci] >> 3) & 7);
          const merged = (curAxisRgb | colorBits) & 7;
          if ((curr[ci] & axisBit) && merged === curAxisRgb) continue;
          curr[ci] |= axisBit;
          if (isHoriz) rgb[ci] = (rgb[ci] & ~7) | merged;
          else rgb[ci] = (rgb[ci] & 7) | (merged << 3);
          pushSignal(cx + CDIRS[fromDir][0], cy + CDIRS[fromDir][1], fromDir, merged);
        } else if (ct === EL.DIODE) {
          const dDir = meta[ci] & 3;
          if (fromDir !== dDir) continue;
          const merged = (rgb[ci] | colorBits) & 7;
          if (curr[ci] !== 0 && merged === (rgb[ci] & 7)) continue;
          curr[ci] = 1;
          rgb[ci] = merged;
          pushSignal(cx + CDIRS[dDir][0], cy + CDIRS[dDir][1], dDir, merged);
        } else if (ct === EL.WIRELESS_TX) {
          const ch = meta[ci] & 15;
          const merged = (rgb[ci] | colorBits) & 7;
          if (curr[ci] !== 0 && merged === (rgb[ci] & 7)) continue;
          curr[ci] = 1;
          rgb[ci] = merged;
          if (ch > 0) {
            this.wirelessPower[ch] = 1;
            this.wirelessRgb[ch] |= merged;
          }
        } else if (ct === EL.MONITOR) {
          if (curr[ci] !== 0) continue;
          curr[ci] = 1;
          const myColor = meta[ci] & 7;
          for (let d = 0; d < 4; d++) {
            const nx = cx + CDIRS[d][0];
            const ny = cy + CDIRS[d][1];
            if (nx < 0 || nx >= w || ny < 0 || ny >= h) continue;
            const ni = ny * w + nx;
            if (g[ni] === EL.MONITOR && (meta[ni] & 7) === myColor && curr[ni] === 0) {
              if (qTail + 3 < queue.length) {
                queue[qTail++] = ni;
                queue[qTail++] = d;
                queue[qTail++] = 0;
              }
            }
          }
        } else if (ct === EL.RGB_MONITOR) {
          // 有線(ch 0)のRGB画面は隣接する同じch 0のRGB画面塊へRGB混色を伝播
          const myCh = meta[ci] & 15;
          const merged = (rgb[ci] | colorBits) & 7;
          if (curr[ci] !== 0 && merged === (rgb[ci] & 7)) continue;
          curr[ci] = 1;
          rgb[ci] = merged;
          if (myCh === 0) {
            for (let d = 0; d < 4; d++) {
              const nx = cx + CDIRS[d][0];
              const ny = cy + CDIRS[d][1];
              if (nx < 0 || nx >= w || ny < 0 || ny >= h) continue;
              const ni = ny * w + nx;
              if (g[ni] === EL.RGB_MONITOR && (meta[ni] & 15) === 0) {
                if (curr[ni] === 0 || (rgb[ni] | merged) !== rgb[ni]) {
                  if (qTail + 3 < queue.length) {
                    queue[qTail++] = ni;
                    queue[qTail++] = d;
                    queue[qTail++] = merged;
                  }
                }
              }
            }
          }
        } else if (ct === EL.DOOR) {
          if (curr[ci] !== 0) continue;
          curr[ci] = 1;
          openDoors.push(ci);
          for (let d = 0; d < 4; d++) {
            const nx = cx + CDIRS[d][0];
            const ny = cy + CDIRS[d][1];
            if (nx < 0 || nx >= w || ny < 0 || ny >= h) continue;
            const ni = ny * w + nx;
            if (g[ni] === EL.DOOR && curr[ni] === 0) {
              if (qTail + 3 < queue.length) {
                queue[qTail++] = ni;
                queue[qTail++] = d;
                queue[qTail++] = 0;
              }
            }
          }
        } else if (ct === EL.BUZZER) {
          if (curr[ci] !== 0) continue;
          curr[ci] = 1;
          // 立上りの瞬間に音階を鳴らす！
          if (prev[ci] === 0) {
            const note = BUZZER_NOTES[meta[ci] & 7];
            if (note) this.sound.playNote(note.freq);
            this._spawnFx(cx, cy - 1, (Math.random() - 0.5) * 0.8, -1.5, 255, 160, 235, 18, EL.EMPTY, true);
          }
        } else if (ct === EL.PISTON) {
          if (curr[ci] !== 0) continue;
          curr[ci] = 1;
          activePistons.push(ci);
          for (let d = 0; d < 4; d++) {
            const nx = cx + CDIRS[d][0];
            const ny = cy + CDIRS[d][1];
            if (nx < 0 || nx >= w || ny < 0 || ny >= h) continue;
            const ni = ny * w + nx;
            if (g[ni] === EL.PISTON && curr[ni] === 0 && qTail + 3 < queue.length) {
              queue[qTail++] = ni;
              queue[qTail++] = d;
              queue[qTail++] = 0;
            }
          }
        } else if (ct === EL.DISPENSER) {
          if (curr[ci] !== 0) continue;
          curr[ci] = 1;
          activeDispensers.push(ci);
          for (let d = 0; d < 4; d++) {
            const nx = cx + CDIRS[d][0];
            const ny = cy + CDIRS[d][1];
            if (nx < 0 || nx >= w || ny < 0 || ny >= h) continue;
            const ni = ny * w + nx;
            if (g[ni] === EL.DISPENSER && curr[ni] === 0 && qTail + 3 < queue.length) {
              queue[qTail++] = ni;
              queue[qTail++] = d;
              queue[qTail++] = 0;
            }
          }
        } else if (ct === EL.SPONGE) {
          if (curr[ci] !== 0) continue;
          curr[ci] = 1;
          for (let d = 0; d < 4; d++) {
            const nx = cx + CDIRS[d][0];
            const ny = cy + CDIRS[d][1];
            if (nx < 0 || nx >= w || ny < 0 || ny >= h) continue;
            const ni = ny * w + nx;
            if (g[ni] === EL.SPONGE && curr[ni] === 0 && qTail + 3 < queue.length) {
              queue[qTail++] = ni;
              queue[qTail++] = d;
              queue[qTail++] = 0;
            }
          }
        }
      }

      // パス3：開いている電子ドア・ピストン・電気射出機の動作
      if (openDoors.length > 0) {
        this._stepOpenDoors(openDoors);
      }
      if (activePistons.length > 0) {
        this._stepActivePistons(activePistons);
      }
      if (activeDispensers.length > 0) {
        this._stepActiveDispensers(activeDispensers);
      }

      // パス4：デジタル数字画面(SEVEN_SEG)＆文字画面(TEXT_DISPLAY)の更新
      this.sevenSegPanels.length = 0;
      if (hasSevenSeg) {
        this._updateSevenSegs();
      }
      this.textPanels.length = 0;
      if (hasTextDisplay) {
        this._updateTextPanels();
      }

      // 導線からの起爆キューを安全に実行
      const maxDet = Math.min(detonateList.length, 4);
      for (let k = 0; k < maxDet; k++) {
        const d = detonateList[k];
        if (d.nuke) this.detonateNuke(d.x, d.y);
        else this.explode(d.x, d.y, d.r);
      }
    }

    // ピストン（通電ON時に出力方向の粒子を勢いよく押し出す）
    _stepActivePistons(pistons) {
      const w = this.width;
      const g = this.grid;
      for (let k = 0; k < pistons.length; k++) {
        const pi = pistons[k];
        const px = pi % w;
        const py = (pi / w) | 0;
        const d = CDIRS[this.meta[pi] & 3];
        const dx = d[0];
        const dy = d[1];
        // 先端のピストンセルだけ押し出す
        if (this.inBounds(px + dx, py + dy) && g[(py + dy) * w + (px + dx)] === EL.PISTON) continue;

        for (let dist = 8; dist >= 1; dist--) {
          const cx = px + dx * dist;
          const cy = py + dy * dist;
          if (!this.inBounds(cx, cy)) continue;
          const ci = cy * w + cx;
          const ct = g[ci];
          if (ct === EL.EMPTY || ELEMENT_BY_ID[ct].state === 'solid') continue;
          const tx = cx + dx * 2;
          const ty = cy + dy * 2;
          if (this.inBounds(tx, ty) && g[ty * w + tx] === EL.EMPTY) {
            this.swap(ci, ty * w + tx);
          } else if (this.inBounds(cx + dx, cy + dy) && g[(cy + dy) * w + (cx + dx)] === EL.EMPTY) {
            this.swap(ci, (cy + dy) * w + (cx + dx));
          }
        }
      }
    }

    // 電気射出機（通電ON時に記憶した元素を矢印方向へ射出）
    _stepActiveDispensers(dispensers) {
      const w = this.width;
      const g = this.grid;
      for (let k = 0; k < dispensers.length; k++) {
        const di = dispensers[k];
        const mem = this.life[di];
        if (mem <= 0 || mem >= ELEMENT_BY_ID.length || !ELEMENT_BY_ID[mem]) continue;
        const rate = mem === EL.FIREWORK || mem === EL.HUMAN || mem === EL.ROBOT || mem === EL.ZOMBIE ? 0.04 : 0.35;
        if (Math.random() > rate) continue;

        const px = di % w;
        const py = (di / w) | 0;
        const d = CDIRS[this.meta[di] & 3];
        const nx = px + d[0];
        const ny = py + d[1];
        if (this.inBounds(nx, ny) && g[ny * w + nx] === EL.EMPTY) {
          this.setCell(nx, ny, mem, true);
          this.updated[ny * w + nx] = this.stepStamp;
        }
      }
    }

    // 文字ディスプレイ (TEXT_DISPLAY) の連結領域とON/OFF・RGB色を集約
    _updateTextPanels() {
      const w = this.width;
      const h = this.height;
      const g = this.grid;
      const curr = this.power;
      const rgb = this.rgbPower;
      const visited = new Uint8Array(this.size);

      for (let i = 0; i < this.size && this.textPanels.length < 12; i++) {
        if (g[i] !== EL.TEXT_DISPLAY || visited[i]) continue;
        const slot = this.meta[i] & 7;
        let minX = i % w, maxX = minX;
        let minY = (i / w) | 0, maxY = minY;
        const stack = [i];
        visited[i] = 1;
        let isOn = false;
        let colBits = 0;

        while (stack.length > 0) {
          const cur = stack.pop();
          const cx = cur % w;
          const cy = (cur / w) | 0;
          if (cx < minX) minX = cx;
          if (cx > maxX) maxX = cx;
          if (cy < minY) minY = cy;
          if (cy > maxY) maxY = cy;
          for (let d = 0; d < 4; d++) {
            const nx = cx + CDIRS[d][0];
            const ny = cy + CDIRS[d][1];
            if (nx < 0 || nx >= w || ny < 0 || ny >= h) continue;
            const ni = ny * w + nx;
            if (g[ni] === EL.TEXT_DISPLAY && (this.meta[ni] & 7) === slot && !visited[ni]) {
              visited[ni] = 1;
              stack.push(ni);
            } else if (g[ni] !== EL.TEXT_DISPLAY && curr[ni] > 0) {
              isOn = true;
              colBits |= rgb[ni] & 7;
            }
          }
        }

        this.textPanels.push({
          minX,
          minY,
          maxX,
          maxY,
          text: this.textMessages[slot] || 'HELLO',
          on: isOn,
          colorBits: colBits,
        });
      }
    }

    // 開いている電子ドアを通って砂・水・人間・ゾンビを反対側へスッと透過させる
    _stepOpenDoors(openDoors) {
      const w = this.width;
      const g = this.grid;
      const grav = this.gravity === 0 ? 1 : this.gravity;
      for (let k = 0; k < openDoors.length; k++) {
        const di = openDoors[k];
        const dx = di % w;
        const dy = (di / w) | 0;

        // 上側にある非固体粒子をドアの真下へ透過
        const aboveY = dy - grav;
        if (this.inBounds(dx, aboveY)) {
          const ai = aboveY * w + dx;
          const at = g[ai];
          if (at !== EL.EMPTY && ELEMENT_BY_ID[at].state !== 'solid') {
            for (let dist = 1; dist <= 5; dist++) {
              const ty = dy + grav * dist;
              if (!this.inBounds(dx, ty)) break;
              const ti = ty * w + dx;
              if (g[ti] === EL.DOOR && this.power[ti]) continue;
              if (g[ti] === EL.EMPTY) {
                this.swap(ai, ti);
              }
              break;
            }
          }
        }

        // 左右の生命体・液体を横方向ドアの反対側へ透過
        for (const side of [-1, 1]) {
          const sx = dx - side;
          if (!this.inBounds(sx, dy)) continue;
          const si = dy * w + sx;
          const st = g[si];
          if (st !== EL.EMPTY && (ELEMENT_BY_ID[st].state === 'life' || ELEMENT_BY_ID[st].state === 'liquid')) {
            for (let dist = 1; dist <= 5; dist++) {
              const tx = dx + side * dist;
              if (!this.inBounds(tx, dy)) break;
              const ti = dy * w + tx;
              if (g[ti] === EL.DOOR && this.power[ti]) continue;
              if (g[ti] === EL.EMPTY) {
                this.swap(si, ti);
              }
              break;
            }
          }
        }
      }
    }

    // デジタル数字画面(SEVEN_SEG)の連結領域を検出し、下辺/左辺の4ビット信号(8,4,2,1)を読む
    _updateSevenSegs() {
      const w = this.width;
      const h = this.height;
      const g = this.grid;
      const curr = this.power;
      const rgb = this.rgbPower;
      const visited = new Uint8Array(this.size);

      for (let i = 0; i < this.size && this.sevenSegPanels.length < 16; i++) {
        if (g[i] !== EL.SEVEN_SEG || visited[i]) continue;
        let minX = i % w, maxX = minX;
        let minY = (i / w) | 0, maxY = minY;
        const stack = [i];
        visited[i] = 1;

        while (stack.length > 0) {
          const cur = stack.pop();
          const cx = cur % w;
          const cy = (cur / w) | 0;
          if (cx < minX) minX = cx;
          if (cx > maxX) maxX = cx;
          if (cy < minY) minY = cy;
          if (cy > maxY) maxY = cy;
          for (let d = 0; d < 4; d++) {
            const nx = cx + CDIRS[d][0];
            const ny = cy + CDIRS[d][1];
            if (nx < 0 || nx >= w || ny < 0 || ny >= h) continue;
            const ni = ny * w + nx;
            if (g[ni] === EL.SEVEN_SEG && !visited[ni]) {
              visited[ni] = 1;
              stack.push(ni);
            }
          }
        }

        // 下辺 (y = maxY + 1) を左から4分割して bit3(8), bit2(4), bit1(2), bit0(1) を読む
        let val = 0;
        let colBits = 0;
        const pw = Math.max(1, maxX - minX + 1);
        const ph = Math.max(1, maxY - minY + 1);

        if (maxY + 1 < h) {
          for (let x = minX; x <= maxX; x++) {
            const ni = (maxY + 1) * w + x;
            if (curr[ni] > 0) {
              const seg = Math.min(3, Math.floor(((x - minX) / pw) * 4));
              val |= 1 << (3 - seg);
              colBits |= rgb[ni] & 7;
            }
          }
        }
        // 左辺 (x = minX - 1) からも上から4分割で読める
        if (minX - 1 >= 0) {
          for (let y = minY; y <= maxY; y++) {
            const ni = y * w + (minX - 1);
            if (curr[ni] > 0) {
              const seg = Math.min(3, Math.floor(((y - minY) / ph) * 4));
              val |= 1 << (3 - seg);
              colBits |= rgb[ni] & 7;
            }
          }
        }

        this.sevenSegPanels.push({ minX, minY, maxX, maxY, value: val & 15, colorBits: colBits });
      }
    }

    // 飛散エフェクトパーティクル＆衝撃波の更新
    _updateFx() {
      const grav = this.gravity * 0.11;
      const wells = this.gravityWells;
      for (let k = this.fxParticles.length - 1; k >= 0; k--) {
        const p = this.fxParticles[k];
        // 重力井戸による飛散パーティクルの軌道曲げ
        for (let gwi = 0; gwi < wells.length; gwi++) {
          const gw = wells[gwi];
          const dx = gw.x - p.x;
          const dy = gw.y - p.y;
          const d2 = dx * dx + dy * dy;
          if (d2 > 4 && d2 < 2400) {
            const d = Math.sqrt(d2);
            const pull = 0.26 / Math.max(1, d * 0.15);
            p.vx += (dx / d) * pull;
            p.vy += (dy / d) * pull;
          }
        }
        p.x += p.vx;
        p.y += p.vy;
        p.vy += grav;
        p.vx *= 0.975;
        p.vy *= 0.975;
        p.life--;

        const gx = Math.round(p.x);
        const gy = Math.round(p.y);

        if (p.life <= 0 || !this.inBounds(gx, gy)) {
          this.fxParticles.splice(k, 1);
          continue;
        }

        // 着弾時にグリッドへ粒子を戻す（爆発で吹き飛んだ砂や炎など）
        if (p.dropElement !== EL.EMPTY && p.life < p.maxLife - 4) {
          const idx = gy * this.width + gx;
          if (this.grid[idx] !== EL.EMPTY) {
            const px = Math.round(p.x - p.vx);
            const py = Math.round(p.y - p.vy);
            if (this.inBounds(px, py) && this.grid[py * this.width + px] === EL.EMPTY) {
              this.setCell(px, py, p.dropElement, false);
            }
            this.fxParticles.splice(k, 1);
          }
        }
      }

      for (let s = this.shockwaves.length - 1; s >= 0; s--) {
        const sw = this.shockwaves[s];
        sw.r += (sw.maxR - sw.r) * 0.28 + 0.8;
        sw.alpha *= 0.82;
        if (sw.alpha < 0.03 || sw.r >= sw.maxR) {
          this.shockwaves.splice(s, 1);
        }
      }
    }

    // メインキャンバスへのレンダリング（ピクセル＋発光グロー＋飛散エフェクト）
    render(displayCtx, displayW, displayH) {
      const w = this.width;
      const h = this.height;
      const g = this.grid;
      const l = this.life;
      const m = this.meta;
      const cs = this.colorSeed;
      const pixels = this.pixels32;
      const lut = this.colorLut;
      const bg = this.bgColor32;

      const glowW = this.glowCanvas.width;
      const glowScale = this.glowScale;
      this.glow32.fill(0);
      const glowBuf = this.glow32;

      let count = 0;
      const tick = this.frameCount;
      const lifeSprites = []; // 人間・ゾンビ・生き物のミニキャラ描画リスト
      const circuitChips = []; // 論理ゲート・ダイオード・メモリ・遅延器の記号オーバーレイ
      const pwr = this.power;
      const rgb = this.rgbPower;

      for (let y = 0; y < h; y++) {
        const row = y * w;
        const glowRow = ((y / glowScale) | 0) * glowW;

        for (let x = 0; x < w; x++) {
          const i = row + x;
          const type = g[i];
          if (type === EL.EMPTY) {
            pixels[i] = bg;
            continue;
          }
          count++;

          let col;
          if (type === EL.FIRE) {
            // 炎は寿命に応じて白黄 -> 橙 -> 深赤に変化
            const lf = l[i];
            if (lf > 42) col = packRGBA(255, 244, 150, 255);
            else if (lf > 24) col = packRGBA(255, 160, 32, 255);
            else col = packRGBA(215, 58, 16, 255);
            glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(255, 130, 30, 175);
          } else if (type === EL.LAVA) {
            // 溶岩の脈打つ灼熱表現
            const pulse = ((x + y + (tick >> 2)) & 7) === 0 ? 40 : 0;
            col = lut[(EL.LAVA << 6) | ((cs[i] + (tick >> 3)) & 63)];
            if (pulse) col = packRGBA(255, 175, 42, 255);
            glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(255, 76, 20, 165);
          } else if (type === EL.SPARK || ((type === EL.METAL || type === EL.WATER || type === EL.SALTWATER) && l[i] > 4)) {
            // 通電中の眩しい閃光
            col = packRGBA(255, 252, 168, 255);
            glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(140, 235, 255, 200);
          } else if (type === EL.FUSE && l[i] > 0) {
            col = packRGBA(255, 210, 80, 255);
            glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(255, 180, 50, 180);
          } else if (type === EL.ACID) {
            col = lut[(EL.ACID << 6) | ((cs[i] + (tick >> 3)) & 63)];
            glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(120, 255, 50, 95);
          } else if (type === EL.LN2) {
            col = lut[(EL.LN2 << 6) | cs[i]];
            glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(140, 235, 255, 90);
          } else if (type === EL.PLANT && m[i] > 0) {
            // 咲いた花の色
            col = m[i] === 1 ? packRGBA(255, 118, 172, 255) : packRGBA(255, 224, 88, 255);
          } else if (type === EL.VOID) {
            col = packRGBA(14, 6, 26, 255);
            glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(145, 55, 235, 130);
          } else if (type === EL.CLONE) {
            // 記憶中の元素の色をきらめかせる
            const mem = m[i];
            if (mem !== EL.EMPTY && ((x + y + (tick >> 2)) & 3) === 0) {
              col = lut[(mem << 6) | cs[i]];
            } else {
              col = lut[(EL.CLONE << 6) | cs[i]];
            }
          } else if (type === EL.WATER || type === EL.SALTWATER) {
            // 水面のさざ波シマー
            const shimmer = ((x * 3 + y + (tick >> 2)) & 31) === 0 ? 18 : 0;
            col = shimmer
              ? packRGBA(90, 190, 255, 255)
              : lut[(type << 6) | cs[i]];
          } else if (type === EL.FIREWORK) {
            col = packRGBA(255, 95, 125, 255);
            glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(255, 110, 150, 190);
          } else if (type === EL.VIRUS) {
            const pulse = ((x + y + (tick >> 2)) & 7) === 0;
            col = pulse ? packRGBA(238, 122, 255, 255) : lut[(EL.VIRUS << 6) | cs[i]];
            glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(190, 60, 255, 120);
          } else if (type === EL.LASER) {
            col = packRGBA(255, 58, 96, 255);
            glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(255, 40, 80, 190);
          } else if (type === EL.GRAVITY_WELL) {
            col = packRGBA(90, 195, 255, 255);
            glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(60, 150, 255, 200);
          } else if (type === EL.HUMAN || type === EL.CREATURE || type === EL.ZOMBIE || type === EL.ROBOT) {
            col = lut[(type << 6) | cs[i]];
            if (lifeSprites.length < 450) {
              lifeSprites.push({ x, y, type, meta: m[i], life: l[i] });
            }
          } else if (type === EL.RAINBOW) {
            const hue = (((tick * 0.004) + (x + y) * 0.004 + (cs[i] / 64) * 0.15) % 1 + 1) % 1;
            const [rr, rg, rb] = hsvToRgb(hue, 0.9, 1.0);
            col = packRGBA(rr, rg, rb, 255);
          } else if (type === EL.NUKE) {
            const pulse = ((tick >> 3) & 1) === 0;
            col = pulse ? packRGBA(182, 255, 68, 255) : packRGBA(120, 210, 48, 255);
            glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(155, 255, 60, 150);
          } else if (type === EL.SPONGE) {
            if (l[i] > 0) {
              // 液体を含むと濃い色になる
              col = pwr[i] ? packRGBA(255, 232, 110, 255) : packRGBA(146, 134, 48, 255);
            } else {
              col = lut[(EL.SPONGE << 6) | cs[i]];
            }
          } else if (type === EL.FAN) {
            const spin = ((x + y + (tick >> 1)) & 3) === 0;
            col = spin ? packRGBA(168, 246, 255, 255) : packRGBA(64, 158, 178, 255);
          } else if (type === EL.TEXT_DISPLAY) {
            col = packRGBA(13, 19, 31, 255);
          } else if (type === EL.GENERATOR) {
            if (pwr[i]) {
              const spin = ((x + y + (tick >> 1)) & 1) === 0;
              col = spin ? packRGBA(255, 236, 98, 255) : packRGBA(245, 168, 42, 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(255, 200, 60, 165);
            } else {
              col = lut[(EL.GENERATOR << 6) | cs[i]];
            }
          } else if (type === EL.LIGHT_SENSOR) {
            if (pwr[i]) {
              col = packRGBA(255, 248, 132, 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(255, 230, 90, 175);
            } else {
              col = packRGBA(134, 112, 46, 255);
            }
          } else if (type === EL.PISTON) {
            col = pwr[i] ? packRGBA(110, 224, 255, 255) : lut[(EL.PISTON << 6) | cs[i]];
          } else if (type === EL.DISPENSER) {
            if (pwr[i]) {
              col = packRGBA(238, 132, 255, 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(220, 100, 255, 155);
            } else {
              col = lut[(EL.DISPENSER << 6) | cs[i]];
            }
          } else if (type === EL.WIRE) {
            if (pwr[i]) {
              const cBits = rgb[i] & 7;
              if (cBits > 0) {
                const [rr, rg, rb] = RGB3_PALETTE[cBits];
                col = packRGBA(rr, rg, rb, 255);
                glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(rr, rg, rb, 150);
              } else {
                col = packRGBA(92, 245, 255, 255);
                glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(48, 220, 255, 145);
              }
            } else {
              col = lut[(EL.WIRE << 6) | cs[i]];
            }
          } else if (type === EL.CROSS) {
            if (pwr[i] === 3) {
              col = packRGBA(230, 255, 255, 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(120, 240, 255, 140);
            } else if (pwr[i] === 1) {
              const [rr, rg, rb] = RGB3_PALETTE[rgb[i] & 7];
              col = packRGBA(rr, rg, rb, 255);
            } else if (pwr[i] === 2) {
              const [rr, rg, rb] = RGB3_PALETTE[(rgb[i] >> 3) & 7];
              col = packRGBA(rr, rg, rb, 255);
            } else {
              col = lut[(EL.CROSS << 6) | cs[i]];
            }
          } else if (type === EL.MONITOR) {
            const mc = MONITOR_COLORS[m[i] % MONITOR_COLORS.length];
            if (pwr[i]) {
              const [mr, mg, mb] = mc.rgb;
              // 液晶ドット感をわずかに演出
              const scan = ((x & 1) === 0 && (y & 1) === 0) ? 16 : 0;
              col = packRGBA(clamp(mr + scan, 0, 255), clamp(mg + scan, 0, 255), clamp(mb + scan, 0, 255), 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(mr, mg, mb, 195);
            } else {
              // 消灯時はほんのり色がわかる暗い液晶パネル
              const [mr, mg, mb] = mc.rgb;
              const gridLine = ((x % 4 === 0) || (y % 4 === 0)) ? -4 : 0;
              col = packRGBA(
                clamp(16 + (mr >> 4) + gridLine, 8, 50),
                clamp(20 + (mg >> 4) + gridLine, 10, 55),
                clamp(30 + (mb >> 4) + gridLine, 14, 65),
                255
              );
            }
          } else if (type === EL.RGB_MONITOR) {
            if (pwr[i]) {
              const [rr, rg, rb] = RGB3_PALETTE[rgb[i] & 7];
              const scan = ((x & 1) === 0 && (y & 1) === 0) ? 14 : 0;
              col = packRGBA(clamp(rr + scan, 0, 255), clamp(rg + scan, 0, 255), clamp(rb + scan, 0, 255), 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(rr, rg, rb, 200);
            } else {
              // 消灯時のダーク液晶（ピクセルグリッド風）
              const sub = ((x % 4 === 0) || (y % 4 === 0)) ? -3 : 0;
              col = packRGBA(15 + sub, 20 + sub, 31 + sub, 255);
            }
          } else if (type === EL.COLOR_FILTER) {
            const [rr, rg, rb] = RGB3_PALETTE[(m[i] & 7) || 1];
            if (pwr[i]) {
              col = packRGBA(rr, rg, rb, 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(rr, rg, rb, 175);
            } else {
              col = packRGBA(rr >> 1, rg >> 1, rb >> 1, 255);
            }
          } else if (type === EL.WIRELESS_TX) {
            if (pwr[i]) {
              const [rr, rg, rb] = RGB3_PALETTE[rgb[i] & 7];
              col = packRGBA(rr, rg, rb, 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(rr, rg, rb, 175);
            } else {
              col = packRGBA(44, 112, 184, 255);
            }
          } else if (type === EL.WIRELESS_RX) {
            if (pwr[i]) {
              const [rr, rg, rb] = RGB3_PALETTE[rgb[i] & 7];
              col = packRGBA(rr, rg, rb, 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(rr, rg, rb, 175);
            } else {
              col = packRGBA(42, 138, 112, 255);
            }
          } else if (type === EL.SEVEN_SEG) {
            col = packRGBA(12, 17, 26, 255);
          } else if (type === EL.DOOR) {
            if (pwr[i]) {
              // 開いている状態：暗い透け格子
              const stripe = ((x + y) & 3) === 0;
              col = stripe ? packRGBA(46, 98, 138, 255) : packRGBA(16, 26, 40, 255);
            } else {
              // 閉じている状態：頑丈な金属シャッター
              const stripe = ((x + y) & 3) === 0 ? 18 : 0;
              col = packRGBA(92 + stripe, 108 + stripe, 130 + stripe, 255);
            }
          } else if (type === EL.BUZZER) {
            if (pwr[i]) {
              col = packRGBA(255, 134, 224, 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(255, 100, 215, 190);
            } else {
              col = packRGBA(132, 62, 116, 255);
            }
          } else if (type === EL.BUTTON) {
            if (l[i] > 0) {
              col = packRGBA(255, 128, 86, 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(255, 110, 60, 175);
            } else {
              col = packRGBA(162, 64, 52, 255);
            }
          } else if (type === EL.BATTERY) {
            col = packRGBA(255, 214, 62, 255);
            glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(255, 195, 40, 140);
          } else if (type === EL.SWITCH) {
            if (m[i] & 1) {
              col = packRGBA(72, 255, 154, 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(60, 240, 140, 150);
            } else {
              col = packRGBA(58, 76, 104, 255);
            }
          } else if (type === EL.CLOCK) {
            if (pwr[i]) {
              col = packRGBA(198, 134, 255, 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(170, 95, 255, 165);
            } else {
              col = packRGBA(72, 54, 118, 255);
            }
          } else if (type === EL.SENSOR) {
            if (pwr[i]) {
              col = packRGBA(80, 255, 240, 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(60, 240, 230, 160);
            } else {
              col = packRGBA(36, 98, 108, 255);
            }
          } else if (isDirectionalCircuit(type)) {
            if (pwr[i]) {
              col = packRGBA(255, 250, 175, 255);
              glowBuf[glowRow + ((x / glowScale) | 0)] = packRGBA(255, 220, 110, 155);
            } else {
              col = lut[(type << 6) | cs[i]];
            }
            if (circuitChips.length < 300) {
              circuitChips.push({ x, y, type, dir: m[i] & 3, on: pwr[i] > 0 });
            }
          } else {
            col = lut[(type << 6) | cs[i]];
          }

          pixels[i] = col;
        }
      }

      this.particleCount = count;

      // ピクセル画像をシャープに拡大描画
      this.pixelCtx.putImageData(this.imageData, 0, 0);
      displayCtx.imageSmoothingEnabled = false;
      displayCtx.drawImage(this.pixelCanvas, 0, 0, displayW, displayH);

      // 発光グロー層を滑らかに加算合成
      this.glowCtx.putImageData(this.glowImg, 0, 0);
      displayCtx.save();
      displayCtx.globalCompositeOperation = 'lighter';
      displayCtx.imageSmoothingEnabled = true;
      displayCtx.globalAlpha = 0.65;
      displayCtx.drawImage(this.glowCanvas, 0, 0, displayW, displayH);

      // 飛散パーティクル＆花火の星を描画
      const sx = displayW / w;
      const sy = displayH / h;
      for (let k = 0; k < this.fxParticles.length; k++) {
        const p = this.fxParticles[k];
        const a = clamp(p.life / p.maxLife, 0, 1);
        displayCtx.fillStyle = `rgba(${p.r},${p.g},${p.b},${a.toFixed(2)})`;
        const px = p.x * sx;
        const py = p.y * sy;
        const sz = p.sparkle ? Math.max(2.5, sx * 1.45) : Math.max(2, sx * 1.1);
        displayCtx.fillRect(px - sz * 0.5, py - sz * 0.5, sz, sz);
      }

      // 衝撃波リング描画
      for (let s = 0; s < this.shockwaves.length; s++) {
        const sw = this.shockwaves[s];
        displayCtx.beginPath();
        displayCtx.arc(sw.x * sx, sw.y * sy, sw.r * sx, 0, Math.PI * 2);
        displayCtx.strokeStyle = `rgba(${sw.color},${sw.alpha.toFixed(2)})`;
        displayCtx.lineWidth = Math.max(2, sx * 1.2);
        displayCtx.stroke();
      }

      // レーザー光線のオーバーレイ描画（外周グロー＋白熱コア）
      if (this.laserBeams.length > 0) {
        displayCtx.lineCap = 'round';
        for (let b = 0; b < this.laserBeams.length; b++) {
          const bm = this.laserBeams[b];
          displayCtx.beginPath();
          displayCtx.moveTo(bm.x1 * sx, bm.y1 * sy);
          displayCtx.lineTo(bm.x2 * sx, bm.y2 * sy);
          displayCtx.strokeStyle = 'rgba(255, 35, 78, 0.55)';
          displayCtx.lineWidth = Math.max(3.5, sx * 2.1);
          displayCtx.stroke();

          displayCtx.beginPath();
          displayCtx.moveTo(bm.x1 * sx, bm.y1 * sy);
          displayCtx.lineTo(bm.x2 * sx, bm.y2 * sy);
          displayCtx.strokeStyle = 'rgba(255, 230, 235, 0.95)';
          displayCtx.lineWidth = Math.max(1.2, sx * 0.7);
          displayCtx.stroke();
        }
      }

      // AIロボットの青い防衛レーザー描画
      if (this.robotBeams.length > 0) {
        displayCtx.lineCap = 'round';
        for (let b = 0; b < this.robotBeams.length; b++) {
          const bm = this.robotBeams[b];
          displayCtx.beginPath();
          displayCtx.moveTo(bm.x1 * sx, bm.y1 * sy);
          displayCtx.lineTo(bm.x2 * sx, bm.y2 * sy);
          displayCtx.strokeStyle = 'rgba(56, 210, 255, 0.75)';
          displayCtx.lineWidth = Math.max(3, sx * 1.6);
          displayCtx.stroke();

          displayCtx.beginPath();
          displayCtx.moveTo(bm.x1 * sx, bm.y1 * sy);
          displayCtx.lineTo(bm.x2 * sx, bm.y2 * sy);
          displayCtx.strokeStyle = 'rgba(230, 252, 255, 0.98)';
          displayCtx.lineWidth = Math.max(1, sx * 0.55);
          displayCtx.stroke();
        }
      }

      // 重力井戸の回転重力波リング描画
      if (this.gravityWells.length > 0) {
        const phase = (tick * 0.05) % (Math.PI * 2);
        for (let gwi = 0; gwi < this.gravityWells.length; gwi++) {
          const gw = this.gravityWells[gwi];
          const gx = (gw.x + 0.5) * sx;
          const gy = (gw.y + 0.5) * sy;
          for (let ring = 0; ring < 3; ring++) {
            const prog = ((tick * 0.025 + ring * 0.33) % 1);
            const rr = (1 - prog) * 32 * sx + 4;
            displayCtx.beginPath();
            displayCtx.arc(gx, gy, rr, phase + ring * 2, phase + ring * 2 + Math.PI * 1.3);
            displayCtx.strokeStyle = `rgba(92, 184, 255, ${(prog * 0.55).toFixed(2)})`;
            displayCtx.lineWidth = Math.max(1.2, sx * 0.6);
            displayCtx.stroke();
          }
        }
      }

      displayCtx.restore();

      // 人間・ゾンビ・生き物のミニドットキャラ表現（一目で動きがわかる可愛い描画）
      if (lifeSprites.length > 0) {
        const SHIRTS = ['#38bdf8', '#f97316', '#facc15', '#f43f5e', '#e2e8f0', '#a78bfa', '#34d399', '#fb7185'];
        const CREATURE_COLS = ['#4ee8c6', '#a3e635', '#fbbf24', '#f472b6', '#60a5fa', '#c084fc', '#fb923c', '#2dd4bf'];
        for (let k = 0; k < lifeSprites.length; k++) {
          const sp = lifeSprites[k];
          const cx = (sp.x + 0.5) * sx;
          const cy = (sp.y + 0.5) * sy;
          const facing = (sp.meta & 1) ? 1 : -1;
          const variant = (sp.meta >> 1) & 7;
          const bob = Math.sin(tick * 0.35 + sp.x) * sy * 0.35;

          if (sp.type === EL.HUMAN) {
            // 胴体（服）
            displayCtx.fillStyle = SHIRTS[variant];
            displayCtx.fillRect(cx - sx * 0.6, cy - sy * 1.4 + bob, sx * 1.2, sy * 1.5);
            // 頭（肌色）
            displayCtx.fillStyle = '#ffd2ac';
            displayCtx.fillRect(cx - sx * 0.55, cy - sy * 2.5 + bob, sx * 1.1, sy * 1.1);
            // パニック中は「!」アイコン風に赤い汗マーク
            if (sp.life > 0) {
              displayCtx.fillStyle = '#fde047';
              displayCtx.fillRect(cx - sx * 0.2, cy - sy * 3.8 + bob, sx * 0.45, sy * 0.85);
            }
          } else if (sp.type === EL.ZOMBIE) {
            // ゾンビの胴体（ぼろ服）
            displayCtx.fillStyle = '#3f5342';
            displayCtx.fillRect(cx - sx * 0.6, cy - sy * 1.4 + bob, sx * 1.2, sy * 1.5);
            // 伸ばした腕
            displayCtx.fillStyle = '#76c448';
            displayCtx.fillRect(cx + facing * sx * 0.5, cy - sy * 1.2 + bob, facing * sx * 0.85, sy * 0.5);
            // 緑の頭＋赤い目
            displayCtx.fillStyle = '#84cc16';
            displayCtx.fillRect(cx - sx * 0.55, cy - sy * 2.5 + bob, sx * 1.1, sy * 1.1);
            displayCtx.fillStyle = '#ff2a55';
            displayCtx.fillRect(cx + facing * sx * 0.15, cy - sy * 2.2 + bob, sx * 0.35, sy * 0.35);
          } else if (sp.type === EL.CREATURE) {
            // ぷっくりした生き物＋つぶらな目
            displayCtx.fillStyle = CREATURE_COLS[variant];
            displayCtx.fillRect(cx - sx * 0.85, cy - sy * 1.1 + bob, sx * 1.7, sy * 1.3);
            displayCtx.fillStyle = '#0f172a';
            displayCtx.fillRect(cx + facing * sx * 0.25, cy - sy * 0.85 + bob, sx * 0.35, sy * 0.35);
          } else if (sp.type === EL.ROBOT) {
            // メタリックボディ＋青い光るサイバーバイザー＋アンテナ
            displayCtx.fillStyle = '#94a3b8';
            displayCtx.fillRect(cx - sx * 0.75, cy - sy * 1.5 + bob, sx * 1.5, sy * 1.6);
            displayCtx.fillStyle = '#e2e8f0';
            displayCtx.fillRect(cx - sx * 0.65, cy - sy * 2.7 + bob, sx * 1.3, sy * 1.2);
            // サイバーバイザー（発光シアン）
            displayCtx.fillStyle = '#38f2ff';
            displayCtx.fillRect(cx + facing * sx * 0.05 - sx * 0.35, cy - sy * 2.35 + bob, sx * 0.9, sy * 0.45);
            // アンテナ
            displayCtx.fillStyle = '#38bdf8';
            displayCtx.fillRect(cx - sx * 0.15, cy - sy * 3.4 + bob, sx * 0.3, sy * 0.7);
          }
        }
      }

      // 論理ゲート・ダイオード・メモリ(FF)・遅延器のICチップ記号オーバーレイ描画
      if (circuitChips.length > 0) {
        const CHIP_META = {
          [EL.DIODE]: { sym: '▶', bg: '#7c4a12', border: '#f59e0b' },
          [EL.GATE_NOT]: { sym: '!', bg: '#7f1d2d', border: '#fb7185' },
          [EL.GATE_AND]: { sym: '&', bg: '#164e7a', border: '#38bdf8' },
          [EL.GATE_OR]: { sym: '≥', bg: '#145a3a', border: '#4ade80' },
          [EL.GATE_XOR]: { sym: '⊕', bg: '#7c3a12', border: '#fb923c' },
          [EL.LATCH]: { sym: 'M', bg: '#581c7a', border: '#e879f9' },
          [EL.DELAY]: { sym: 'D', bg: '#1e3a6e', border: '#818cf8' },
        };
        const chipR = Math.max(4.5, sx * 2.1);
        displayCtx.save();
        displayCtx.textAlign = 'center';
        displayCtx.textBaseline = 'middle';
        displayCtx.font = `bold ${Math.max(8, Math.round(chipR * 1.35))}px monospace`;

        for (let k = 0; k < circuitChips.length; k++) {
          const ch = circuitChips[k];
          const info = CHIP_META[ch.type];
          const cx = (ch.x + 0.5) * sx;
          const cy = (ch.y + 0.5) * sy;

          // チップ本体
          displayCtx.fillStyle = ch.on ? info.border : info.bg;
          displayCtx.fillRect(cx - chipR, cy - chipR, chipR * 2, chipR * 2);
          displayCtx.strokeStyle = ch.on ? '#ffffff' : info.border;
          displayCtx.lineWidth = 1.2;
          displayCtx.strokeRect(cx - chipR, cy - chipR, chipR * 2, chipR * 2);

          // 出力方向の小さな矢印インジケーター
          const dv = CDIRS[ch.dir];
          displayCtx.fillStyle = ch.on ? '#fef08a' : '#e2e8f0';
          displayCtx.beginPath();
          displayCtx.arc(cx + dv[0] * (chipR + 1.5), cy + dv[1] * (chipR + 1.5), Math.max(1.8, sx * 0.65), 0, Math.PI * 2);
          displayCtx.fill();

          // 記号テキスト
          displayCtx.fillStyle = ch.on ? '#08101c' : '#f8fafc';
          displayCtx.fillText(info.sym, cx, cy + 0.5);
        }
        displayCtx.restore();
      }

      // デジタル数字画面 (SEVEN_SEG) の7セグメントLEDベクター描画
      if (this.sevenSegPanels.length > 0) {
        displayCtx.save();
        for (let k = 0; k < this.sevenSegPanels.length; k++) {
          const sp = this.sevenSegPanels[k];
          const px = sp.minX * sx;
          const py = sp.minY * sy;
          const pw = (sp.maxX - sp.minX + 1) * sx;
          const ph = (sp.maxY - sp.minY + 1) * sy;

          // 外枠ベゼル
          displayCtx.strokeStyle = 'rgba(110, 185, 240, 0.45)';
          displayCtx.lineWidth = 1.5;
          displayCtx.strokeRect(px + 0.5, py + 0.5, pw - 1, ph - 1);

          // 7セグメントLEDジオメトリ
          const padX = pw * 0.2;
          const padY = ph * 0.14;
          const innerW = Math.max(4, pw - padX * 2);
          const innerH = Math.max(8, ph - padY * 2);
          const thick = Math.max(2.5, Math.min(innerW, innerH) * 0.14);
          const halfH = innerH * 0.5;
          const xL = px + padX;
          const xR = px + padX + innerW - thick;
          const yT = py + padY;
          const yM = py + padY + halfH - thick * 0.5;
          const yB = py + padY + innerH - thick;

          const segRects = [
            [xL + thick * 0.6, yT, innerW - thick * 1.2, thick],              // a (上)
            [xR, yT + thick * 0.6, thick, halfH - thick * 0.9],               // b (右上)
            [xR, yM + thick * 0.6, thick, halfH - thick * 0.9],               // c (右下)
            [xL + thick * 0.6, yB, innerW - thick * 1.2, thick],              // d (下)
            [xL, yM + thick * 0.6, thick, halfH - thick * 0.9],               // e (左下)
            [xL, yT + thick * 0.6, thick, halfH - thick * 0.9],               // f (左上)
            [xL + thick * 0.6, yM, innerW - thick * 1.2, thick],              // g (中央)
          ];

          const mask = SEVEN_SEG_MAP[sp.value & 15];
          const [lr, lg, lb] = sp.colorBits > 0 ? RGB3_PALETTE[sp.colorBits & 7] : [42, 242, 255];

          for (let s = 0; s < 7; s++) {
            const on = (mask & (1 << s)) !== 0;
            const [rx, ry, rw, rh] = segRects[s];
            if (on) {
              displayCtx.fillStyle = `rgb(${lr},${lg},${lb})`;
              displayCtx.fillRect(rx, ry, rw, rh);
              displayCtx.fillStyle = `rgba(${lr},${lg},${lb},0.28)`;
              displayCtx.fillRect(rx - 2, ry - 2, rw + 4, rh + 4);
            } else {
              displayCtx.fillStyle = 'rgba(46, 62, 86, 0.35)';
              displayCtx.fillRect(rx, ry, rw, rh);
            }
          }
        }
        displayCtx.restore();
      }

      // 文字ディスプレイ (TEXT_DISPLAY) のLEDドットテキスト描画
      if (this.textPanels.length > 0) {
        displayCtx.save();
        displayCtx.textAlign = 'center';
        displayCtx.textBaseline = 'middle';
        for (let k = 0; k < this.textPanels.length; k++) {
          const tp = this.textPanels[k];
          const px = tp.minX * sx;
          const py = tp.minY * sy;
          const pw = (tp.maxX - tp.minX + 1) * sx;
          const ph = (tp.maxY - tp.minY + 1) * sy;

          displayCtx.strokeStyle = tp.on ? 'rgba(120, 210, 255, 0.7)' : 'rgba(100, 125, 165, 0.35)';
          displayCtx.lineWidth = 1.5;
          displayCtx.strokeRect(px + 0.5, py + 0.5, pw - 1, ph - 1);

          const text = tp.text || '';
          const fontSize = Math.max(
            9,
            Math.floor(Math.min(ph * 0.62, (pw * 0.86) / Math.max(1, text.length * 0.64)))
          );
          displayCtx.font = `900 ${fontSize}px "Consolas", "Courier New", monospace`;

          const cx = px + pw * 0.5;
          const cy = py + ph * 0.52;
          if (tp.on) {
            const [tr, tg, tb] = tp.colorBits > 0 ? RGB3_PALETTE[tp.colorBits & 7] : [64, 245, 255];
            displayCtx.shadowColor = `rgb(${tr},${tg},${tb})`;
            displayCtx.shadowBlur = 10;
            displayCtx.fillStyle = `rgb(${tr},${tg},${tb})`;
            displayCtx.fillText(text, cx, cy, pw * 0.92);
          } else {
            displayCtx.shadowBlur = 0;
            displayCtx.fillStyle = 'rgba(70, 92, 126, 0.38)';
            displayCtx.fillText(text, cx, cy, pw * 0.92);
          }
        }
        displayCtx.restore();
      }
    }

    // --- RLE圧縮セーブ＆ロード ---
    _rleEncode(arr) {
      const out = [];
      let prev = arr[0];
      let run = 1;
      for (let i = 1; i < arr.length; i++) {
        if (arr[i] === prev && run < 32000) {
          run++;
        } else {
          out.push(prev, run);
          prev = arr[i];
          run = 1;
        }
      }
      out.push(prev, run);
      return out;
    }

    _rleDecode(rle, target) {
      let pos = 0;
      for (let k = 0; k < rle.length; k += 2) {
        const val = rle[k];
        const count = rle[k + 1];
        const end = Math.min(target.length, pos + count);
        for (let i = pos; i < end; i++) target[i] = val;
        pos = end;
      }
    }

    // ワールド状態をJSON互換オブジェクトへエクスポート
    exportState() {
      return {
        version: 3,
        width: this.width,
        height: this.height,
        gravity: this.gravity,
        openFloor: this.openFloor,
        laserDir: this.laserDir,
        textMessages: [...this.textMessages],
        grid: this._rleEncode(this.grid),
        life: this._rleEncode(this.life),
        meta: this._rleEncode(this.meta),
        colorSeed: this._rleEncode(this.colorSeed),
      };
    }

    // セーブデータからワールド状態を復元
    importState(data) {
      if (!data || !Array.isArray(data.grid) || data.width !== this.width || data.height !== this.height) {
        throw new Error('セーブデータの形式または解像度が一致しません');
      }
      this.clear();
      this._rleDecode(data.grid, this.grid);
      if (Array.isArray(data.life)) this._rleDecode(data.life, this.life);
      if (Array.isArray(data.meta)) this._rleDecode(data.meta, this.meta);
      if (Array.isArray(data.colorSeed)) this._rleDecode(data.colorSeed, this.colorSeed);
      if (typeof data.gravity === 'number') this.gravity = data.gravity;
      if (typeof data.openFloor === 'boolean') this.openFloor = data.openFloor;
      if (typeof data.laserDir === 'number') this.laserDir = data.laserDir;
      if (Array.isArray(data.textMessages)) {
        for (let k = 0; k < Math.min(8, data.textMessages.length); k++) {
          this.textMessages[k] = String(data.textMessages[k]);
        }
      }
    }

    // プリセットステージの読み込み
    loadPreset(presetId) {
      this.clear();
      this.gravity = 1;
      const w = this.width;
      const h = this.height;

      if (presetId === 'volcano') {
        // 火山と海ジオラマ
        for (let y = h - 1; y >= h - 115; y--) {
          const progress = (h - y) / 115;
          const half = Math.floor((1 - progress) * 85) + 12;
          const cx = Math.floor(w * 0.34);
          for (let x = cx - half; x <= cx + half; x++) {
            if (!this.inBounds(x, y)) continue;
            // 火口を空ける
            if (Math.abs(x - cx) < 7 && y < h - 30) continue;
            this.setCell(x, y, EL.STONE, true);
          }
        }
        // 火口底に溶岩クローンを配置
        const cx = Math.floor(w * 0.34);
        for (let x = cx - 4; x <= cx + 4; x++) {
          this.setCell(x, h - 32, EL.CLONE, true);
          this.meta[(h - 32) * w + x] = EL.LAVA;
          this.setCell(x, h - 36, EL.LAVA, true);
        }
        // 右側に海の器と砂浜・植物
        for (let x = Math.floor(w * 0.55); x < w; x++) {
          for (let y = h - 42; y < h; y++) {
            this.setCell(x, y, y > h - 12 ? EL.SAND : EL.WATER, true);
          }
        }
        // 左側に小さな森
        for (let x = 15; x < 75; x++) {
          for (let y = h - 22; y < h; y++) {
            this.setCell(x, y, EL.DIRT, true);
          }
          if (x % 6 === 0) {
            for (let ty = h - 46; ty < h - 22; ty++) this.setCell(x, ty, EL.WOOD, true);
            this.paint(x, h - 50, 7, EL.PLANT, 'circle');
          }
        }
      } else if (presetId === 'fireworks') {
        // 導火線で連鎖する花火＆爆破ショー
        const floorY = h - 18;
        for (let x = 20; x < w - 20; x++) {
          for (let y = floorY; y < floorY + 6; y++) {
            this.setCell(x, y, EL.STONE, true);
          }
          // 長い導火線
          this.setCell(x, floorY - 1, EL.FUSE, true);
          this.setCell(x, floorY - 2, EL.FUSE, true);
        }
        // 等間隔で花火クローンと火薬山を配置
        for (let k = 0; k < 5; k++) {
          const fx = 65 + k * 58;
          // 発射台（石）
          for (let y = floorY - 12; y < floorY; y++) {
            this.setCell(fx - 4, y, EL.STONE, true);
            this.setCell(fx + 4, y, EL.STONE, true);
          }
          this.setCell(fx, floorY - 3, EL.FIREWORK, true);
          this.setCell(fx, floorY - 6, EL.FIREWORK, true);
          this.setCell(fx, floorY - 9, EL.FIREWORK, true);
          // 少し火薬を添える
          this.paint(fx + 26, floorY - 6, 6, EL.GUNPOWDER, 'circle');
        }
        // 左端の導火線に自動点火！
        this.life[(floorY - 1) * w + 22] = 12;
        this.life[(floorY - 2) * w + 22] = 12;
      } else if (presetId === 'terrarium') {
        // ガラスの生態系テラリウム（水循環＆植物成長）
        const left = 55, right = w - 55, top = 26, bottom = h - 22;
        for (let x = left; x <= right; x++) {
          for (let t = 0; t < 4; t++) {
            this.setCell(x, top + t, EL.GLASS, true);
            this.setCell(x, bottom - t, EL.GLASS, true);
          }
        }
        for (let y = top; y <= bottom; y++) {
          for (let t = 0; t < 4; t++) {
            this.setCell(left + t, y, EL.GLASS, true);
            this.setCell(right - t, y, EL.GLASS, true);
          }
        }
        // 底に土・砂・水たまり
        for (let x = left + 5; x < right - 5; x++) {
          const hill = Math.floor(Math.sin(x * 0.04) * 14);
          for (let y = bottom - 34 + hill; y < bottom - 4; y++) {
            this.setCell(x, y, x < w * 0.5 ? EL.DIRT : EL.SAND, true);
          }
        }
        // 植物の種と雨雲用の蒸気
        this.paint(left + 45, bottom - 42, 6, EL.PLANT, 'circle');
        this.paint(left + 95, bottom - 36, 6, EL.PLANT, 'circle');
        this.paint(Math.floor(w * 0.62), bottom - 44, 18, EL.WATER, 'circle');
        this.paint(Math.floor(w * 0.48), top + 28, 22, EL.STEAM, 'spray');
        // 天井に冷やす用の氷バー
        for (let x = left + 30; x < right - 30; x += 2) {
          this.setCell(x, top + 5, EL.ICE, true);
        }
      } else if (presetId === 'acid_lab') {
        // 酸の実験室（ガラスビーカーと木・金属・石の多層テスト）
        const cx = Math.floor(w * 0.5);
        // 上部のガラス漏斗に強酸をためる
        for (let i = 0; i < 42; i++) {
          this.paint(cx - 50 + i, 24 + i, 2, EL.GLASS, 'circle');
          this.paint(cx + 50 - i, 24 + i, 2, EL.GLASS, 'circle');
        }
        // 漏斗の栓は木（すぐ溶け始める！）
        this.paintLine(cx - 9, 66, cx + 9, 66, 3, EL.WOOD, 'circle');
        // 強酸を注入
        this.paint(cx, 44, 18, EL.ACID, 'circle');
        // 下に3層の障害物（木 -> 金属 -> 石）＋最下層にガラス受け皿
        this.paintLine(cx - 85, 105, cx + 85, 105, 4, EL.WOOD, 'circle');
        this.paintLine(cx - 85, 142, cx + 85, 142, 4, EL.METAL, 'circle');
        this.paintLine(cx - 85, 178, cx + 85, 178, 4, EL.STONE, 'circle');
        // 受け皿ガラス
        this.paintLine(cx - 105, h - 14, cx + 105, h - 14, 3, EL.GLASS, 'circle');
        this.paintLine(cx - 105, h - 55, cx - 105, h - 14, 3, EL.GLASS, 'circle');
        this.paintLine(cx + 105, h - 55, cx + 105, h - 14, 3, EL.GLASS, 'circle');
      } else if (presetId === 'circuit') {
        // 電気回路と連鎖爆破ギミック
        // 金属のメイン導線をジグザグに引く
        const pts = [
          [40, 45], [140, 45], [140, 110], [70, 110], [70, 175], [290, 175], [290, 90], [210, 90],
        ];
        for (let p = 0; p < pts.length - 1; p++) {
          this.paintLine(pts[p][0], pts[p][1], pts[p + 1][0], pts[p + 1][1], 2, EL.METAL, 'circle');
        }
        // 各分岐にC4・火薬・メタンガス部屋を配置
        this.paint(140, 110, 8, EL.GUNPOWDER, 'circle');
        this.paint(70, 175, 10, EL.C4, 'circle');
        this.paint(290, 175, 11, EL.C4, 'circle');
        // ガラス室にメタンガスを封入
        for (let x = 180; x <= 245; x++) {
          this.setCell(x, 60, EL.GLASS, true);
          this.setCell(x, 120, EL.GLASS, true);
        }
        for (let y = 60; y <= 120; y++) {
          this.setCell(180, y, EL.GLASS, true);
          this.setCell(245, y, EL.GLASS, true);
        }
        this.paint(212, 90, 18, EL.GAS, 'circle');
        // 始点に雷を落とすガイドとして少し火花を置く準備（ユーザーが見てすぐ落とせる位置＋初回電撃）
        this.paint(40, 32, 4, EL.SPARK, 'circle');
      } else if (presetId === 'zombie_outbreak') {
        // 🧟 ゾンビ黙示録（村の砦に暮らす人間＆生き物 vs 迫りくるゾンビ＆ウイルス）
        // 地面（土＋草）
        for (let x = 0; x < w; x++) {
          const hill = Math.floor(Math.sin(x * 0.03) * 6);
          for (let y = h - 22 + hill; y < h; y++) {
            this.setCell(x, y, y < h - 18 + hill ? EL.PLANT : EL.DIRT, true);
          }
        }
        // 右側に木の家＆石の防壁
        const wallX = Math.floor(w * 0.56);
        for (let y = h - 62; y < h - 18; y++) {
          this.setCell(wallX, y, EL.WOOD, true);
          this.setCell(wallX + 1, y, EL.WOOD, true);
        }
        // 屋根＆2階足場
        this.paintLine(wallX + 12, h - 55, w - 25, h - 55, 2, EL.WOOD, 'circle');
        this.paintLine(wallX + 20, h - 92, w - 30, h - 92, 2, EL.STONE, 'circle');
        // 砦の中に人間と生き物を配置
        for (let k = 0; k < 14; k++) {
          this.setCell(wallX + 22 + k * 8, h - 30, EL.HUMAN, true);
          if (k % 2 === 0) this.setCell(wallX + 26 + k * 8, h - 62, EL.HUMAN, true);
        }
        for (let k = 0; k < 8; k++) {
          this.setCell(wallX + 16 + k * 14, h - 28, EL.CREATURE, true);
        }
        // 左側からゾンビの群れ＆ウイルスが出現！
        for (let k = 0; k < 12; k++) {
          this.setCell(24 + k * 10, h - 34, EL.ZOMBIE, true);
        }
        this.paint(30, h - 26, 6, EL.VIRUS, 'circle');
        // 防衛用のC4と導火線を壁際に少し設置
        this.paint(wallX - 18, h - 24, 5, EL.GUNPOWDER, 'circle');
      } else if (presetId === 'gravity_laser') {
        // ☄️ 重力井戸＆レーザー反射研究所
        this.gravity = 0; // 無重力で宇宙空間のように！
        // 2つの重力井戸コアを配置
        this.paint(Math.floor(w * 0.36), Math.floor(h * 0.5), 3, EL.GRAVITY_WELL, 'circle');
        this.paint(Math.floor(w * 0.66), Math.floor(h * 0.5), 3, EL.GRAVITY_WELL, 'circle');
        // 周りに砂・水・溶岩・雪を漂わせる
        this.paint(Math.floor(w * 0.36), Math.floor(h * 0.25), 14, EL.WATER, 'spray');
        this.paint(Math.floor(w * 0.36), Math.floor(h * 0.76), 14, EL.SAND, 'spray');
        this.paint(Math.floor(w * 0.66), Math.floor(h * 0.24), 12, EL.LAVA, 'spray');
        this.paint(Math.floor(w * 0.66), Math.floor(h * 0.77), 14, EL.SNOW, 'spray');
        // 左上から斜め右下へレーザー砲を設置
        this.laserDir = 1; // 右下
        this.paint(18, 18, 2, EL.LASER, 'circle');
        // 途中にガラスプリズムと金属ミラーを配置（貫通＆反射ショー！）
        this.paintLine(56, 36, 56, 95, 2, EL.GLASS, 'circle');
        this.paintLine(105, 130, 145, 130, 3, EL.METAL, 'circle');
        this.paintLine(190, 26, 235, 26, 3, EL.METAL, 'circle');
      } else if (presetId === 'pc_calculator') {
        // 🖥️ ミニPC：上部＝4bit 2進アップカウンタ＆LEDモニター / 下部＝操作できる半加算器計算機(A+B)
        const drawWire = (x0, y0, x1, y1) => {
          const sx = x0 <= x1 ? 1 : -1;
          const sy = y0 <= y1 ? 1 : -1;
          for (let x = x0; x !== x1 + sx; x += sx) this.setCell(x, y0, EL.WIRE, true);
          for (let y = y0; y !== y1 + sy; y += sy) this.setCell(x1, y, EL.WIRE, true);
        };
        const drawMonitorBox = (x0, y0, bw, bh, colorId) => {
          this.monitorColor = colorId;
          // ガラスの枠でディスプレイらしく囲う
          for (let x = x0 - 2; x <= x0 + bw + 1; x++) {
            this.setCell(x, y0 - 2, EL.GLASS, true);
            this.setCell(x, y0 + bh + 1, EL.GLASS, true);
          }
          for (let y = y0 - 2; y <= y0 + bh + 1; y++) {
            this.setCell(x0 - 2, y, EL.GLASS, true);
            this.setCell(x0 + bw + 1, y, EL.GLASS, true);
          }
          for (let y = y0; y < y0 + bh; y++) {
            for (let x = x0; x < x0 + bw; x++) {
              this.setCell(x, y, EL.MONITOR, true);
            }
          }
        };

        // --- 上部：4ビット2進アップカウンタ (左から 8, 4, 2, 1 のLEDモニター) ---
        // クロック発振器（右端）
        for (let dy = -2; dy <= 2; dy++) {
          for (let dx = -2; dx <= 2; dx++) {
            this.setCell(306 + dx, 76 + dy, EL.CLOCK, true);
            this.meta[this.idx(306 + dx, 76 + dy)] = 18;
          }
        }
        drawWire(303, 76, 271, 76);

        const bitXs = [270, 214, 158, 102]; // 1, 2, 4, 8 の位
        const bitColors = [0, 1, 3, 4];     // シアン, 緑, アンバー, マゼンタ
        for (let b = 0; b < 4; b++) {
          const bx = bitXs[b];
          // T-FFメモリ（左向き dir=2）
          this.circuitDir = 2;
          this.setCell(bx, 76, EL.LATCH, true);
          // 出力導線 → 上の大型モニターへ接続
          drawWire(bx - 1, 76, bx - 10, 76);
          drawWire(bx - 10, 75, bx - 10, 50);
          drawMonitorBox(bx - 24, 20, 28, 28, bitColors[b]);
          // 下の接続口だけガラスを開けて導線を通す
          this.setCell(bx - 10, 48, EL.WIRE, true);
          this.setCell(bx - 10, 49, EL.WIRE, true);
          this.setCell(bx - 10, 47, EL.MONITOR, true);
          this.meta[this.idx(bx - 10, 47)] = bitColors[b];

          // 次段へはNOTゲート経由でアップカウント動作にする
          if (b < 3) {
            drawWire(bx - 11, 76, bx - 26, 76);
            this.circuitDir = 2;
            this.setCell(bx - 27, 76, EL.GATE_NOT, true);
            drawWire(bx - 28, 76, bitXs[b + 1] + 1, 76);
          }
        }

        // --- 下部：クリック操作できる半加算器 (スイッチA ＋ スイッチB ＝ 桁上がりCARRY & 和SUM) ---
        // スイッチA (初期ON) & スイッチB (初期OFF)
        for (let y = 128; y <= 140; y++) {
          for (let x = 56; x <= 70; x++) {
            this.setCell(x, y, EL.SWITCH, true);
            this.meta[this.idx(x, y)] = 1; // A = ON
          }
        }
        for (let y = 168; y <= 180; y++) {
          for (let x = 56; x <= 70; x++) {
            this.setCell(x, y, EL.SWITCH, true);
            this.meta[this.idx(x, y)] = 0; // B = OFF
          }
        }
        // 入力状態を表示する左側の小型シアンモニター
        drawMonitorBox(26, 128, 18, 13, 0);
        drawWire(44, 134, 55, 134);
        this.setCell(44, 134, EL.WIRE, true);
        this.setCell(45, 134, EL.WIRE, true);

        drawMonitorBox(26, 168, 18, 13, 0);
        drawWire(44, 174, 55, 174);
        this.setCell(44, 174, EL.WIRE, true);
        this.setCell(45, 174, EL.WIRE, true);

        // スイッチA(y=134) -> XOR(174,134) の左入力
        drawWire(71, 134, 173, 134);
        // スイッチB(y=174) -> AND(174,174) の左入力
        drawWire(71, 174, 173, 174);

        // Aの分岐(x=118) -> 下がってy=156を右へ -> AND(174,174)の上入力(174,173)
        drawWire(118, 135, 118, 156);
        drawWire(118, 156, 174, 156);
        drawWire(174, 156, 174, 173);

        // Bの分岐(x=142) -> 上がって交差点(142,156)をCROSSで通過 -> XOR(174,134)の下入力(174,135)
        drawWire(142, 173, 142, 157);
        this.setCell(142, 156, EL.CROSS, true); // 立体交差！
        drawWire(142, 155, 142, 144);
        drawWire(142, 144, 174, 144);
        drawWire(174, 144, 174, 135);

        // XORゲート (1の位: SUM) と ANDゲート (2の位: CARRY) を右向き(dir=0)で設置
        this.circuitDir = 0;
        this.setCell(174, 134, EL.GATE_XOR, true);
        this.setCell(174, 174, EL.GATE_AND, true);

        // 計算結果を表示する右側の大型モニター（上=SUM 緑 / 下=CARRY アンバー）
        drawMonitorBox(214, 120, 44, 28, 1);
        drawWire(175, 134, 213, 134);
        this.setCell(212, 134, EL.WIRE, true);
        this.setCell(213, 134, EL.WIRE, true);

        drawMonitorBox(214, 160, 44, 28, 3);
        drawWire(175, 174, 213, 174);
        this.setCell(212, 174, EL.WIRE, true);
        this.setCell(213, 174, EL.WIRE, true);

        // さらに右端に「全ビット表示用のミニLEDバー」装飾
        this.monitorColor = 0;
      } else if (presetId === 'smart_defense') {
        // 🤖 電子センサー＆自動防衛基地（ゾンビ検知で赤い「！」警告モニター点灯＆トラップ発動）
        for (let x = 0; x < w; x++) {
          for (let y = h - 18; y < h; y++) this.setCell(x, y, EL.STONE, true);
        }
        // 侵入検知センサーを地面に埋め込み（ゾンビが上を通れる！）
        for (let x = 136; x <= 146; x++) {
          this.setCell(x, h - 18, EL.SENSOR, true);
        }
        // センサーの地下から安全に防壁内側(x=203)へ導線を配線
        for (let x = 141; x <= 203; x++) this.setCell(x, h - 17, EL.WIRE, true);
        for (let y = h - 17; y >= 50; y--) this.setCell(203, y, EL.WIRE, true);
        this.setCell(204, 50, EL.WIRE, true);
        this.setCell(205, 50, EL.WIRE, true);
        this.setCell(204, 79, EL.WIRE, true);
        this.setCell(205, 79, EL.WIRE, true);

        // 巨大な「！」型の赤い警告モニター（防壁の上空に表示）
        this.monitorColor = 2; // レッド
        for (let y = 30; y <= 66; y++) {
          for (let x = 206; x <= 216; x++) this.setCell(x, y, EL.MONITOR, true);
        }
        for (let y = 74; y <= 84; y++) {
          for (let x = 206; x <= 216; x++) this.setCell(x, y, EL.MONITOR, true);
        }

        // センサー連動の遅延導火線＆火薬防衛トラップ（防壁の外側に設置）
        for (let x = 160; x <= 176; x++) this.setCell(x, h - 19, EL.FUSE, true);
        this.setCell(176, h - 18, EL.WIRE, true); // 地下導線から導火線右端へ給電
        this.paint(160, h - 24, 5, EL.GUNPOWDER, 'circle');

        // 右側に安全な人間の拠点（金属防壁の内側）
        for (let y = h - 58; y < h - 18; y++) {
          this.setCell(196, y, EL.METAL, true);
          this.setCell(197, y, EL.METAL, true);
        }
        for (let k = 0; k < 8; k++) {
          this.setCell(212 + k * 10, h - 26, EL.HUMAN, true);
        }
        // センサーのすぐ左からゾンビが右向きに進行！（すぐ警報モニター＆トラップが作動）
        for (let k = 0; k < 6; k++) {
          const zx = 98 + k * 7;
          this.setCell(zx, h - 24, EL.ZOMBIE, true);
          this.meta[this.idx(zx, h - 24)] = 1; // 右向き
        }
        this.monitorColor = 0;
      } else if (presetId === 'rgb_tv') {
        // 🎨 RGBカラーテレビ＆画面色変更コントローラー（1枚の大画面の中でエリア別に8色リアルタイム変色！）
        const drawWire = (x0, y0, x1, y1) => {
          const sx = x0 <= x1 ? 1 : -1;
          const sy = y0 <= y1 ? 1 : -1;
          for (let x = x0; x !== x1 + sx; x += sx) this.setCell(x, y0, EL.WIRE, true);
          for (let y = y0; y !== y1 + sy; y += sy) this.setCell(x1, y, EL.WIRE, true);
        };

        // --- 右側：1枚のシームレス大型RGBモニターテレビ（5つの独立エリア: ch1〜ch5） ---
        const tvL = 178, tvR = 332, tvT = 22, tvB = 186;
        // 金属フレーム＋ガラスベゼル
        for (let x = tvL - 4; x <= tvR + 4; x++) {
          for (let t = 0; t < 3; t++) {
            this.setCell(x, tvT - 4 + t, EL.METAL, true);
            this.setCell(x, tvB + 2 + t, EL.METAL, true);
          }
        }
        for (let y = tvT - 4; y <= tvB + 4; y++) {
          for (let t = 0; t < 3; t++) {
            this.setCell(tvL - 4 + t, y, EL.METAL, true);
            this.setCell(tvR + 2 + t, y, EL.METAL, true);
          }
        }
        const midX = Math.floor((tvL + tvR) / 2);
        const midY = Math.floor((tvT + tvB) / 2);
        for (let y = tvT; y <= tvB; y++) {
          for (let x = tvL; x <= tvR; x++) {
            let ch;
            if (x >= midX - 28 && x <= midX + 28 && y >= midY - 28 && y <= midY + 28) {
              ch = 5; // 中央スクエア (自動レインボー！)
            } else if (x < midX && y < midY) {
              ch = 1; // 左上エリア (手動RGBスイッチ1)
            } else if (x >= midX && y < midY) {
              ch = 2; // 右上エリア (自動変色)
            } else if (x < midX && y >= midY) {
              ch = 3; // 左下エリア (手動RGBスイッチ2)
            } else {
              ch = 4; // 右下エリア (自動変色)
            }
            this.rgbScreenChannel = ch;
            this.setCell(x, y, EL.RGB_MONITOR, true);
          }
        }

        // --- 左上：画面「左上(ch1)」を手動で8色変えられる R / G / B スイッチ ---
        const buildRgbController = (baseY, targetCh, initR, initG, initB) => {
          const cols = [1, 2, 4]; // R, G, B
          const inits = [initR, initG, initB];
          for (let k = 0; k < 3; k++) {
            const sy = baseY + k * 20;
            // 押しやすい大きめスイッチ
            for (let dy = -4; dy <= 4; dy++) {
              for (let dx = -5; dx <= 5; dx++) {
                this.setCell(30 + dx, sy + dy, EL.SWITCH, true);
                this.meta[this.idx(30 + dx, sy + dy)] = inits[k];
              }
            }
            // スイッチ -> 導線 -> RGBフィルター -> 導線 -> 無線送信機(targetCh)
            drawWire(36, sy, 52, sy);
            this.rgbFilterBits = cols[k];
            for (let dy = -2; dy <= 2; dy++) {
              for (let dx = -2; dx <= 2; dx++) {
                this.setCell(55 + dx, sy + dy, EL.COLOR_FILTER, true);
              }
            }
            drawWire(58, sy, 76, sy);
            this.wirelessChannel = targetCh;
            for (let dy = -2; dy <= 2; dy++) {
              for (let dx = -2; dx <= 2; dx++) {
                this.setCell(79 + dx, sy + dy, EL.WIRELESS_TX, true);
              }
            }
          }
        };
        // 左上エリア(ch1): 初期 赤+青=マゼンタ / 左下エリア(ch3): 初期 緑+青=シアン
        buildRgbController(32, 1, 1, 0, 1);
        buildRgbController(112, 3, 0, 1, 1);

        // --- 中央左：自動レインボー＆エリア自動変色コントローラー (ch5:中央, ch2:右上, ch4:右下) ---
        // クロック(16) -> 赤フィルター(ch5/ch2) -> 遅延器 -> 緑フィルター(ch5/ch4) -> 遅延器 -> 青フィルター(ch5/ch2/ch4)
        for (let dy = -2; dy <= 2; dy++) {
          for (let dx = -2; dx <= 2; dx++) {
            this.setCell(116 + dx, 36 + dy, EL.CLOCK, true);
            this.meta[this.idx(116 + dx, 36 + dy)] = 20;
          }
        }
        drawWire(116, 39, 116, 152);
        // 1段目：赤 (R) -> ch5 & ch2
        this.rgbFilterBits = 1;
        this.setCell(126, 48, EL.COLOR_FILTER, true);
        drawWire(117, 48, 125, 48);
        drawWire(127, 48, 138, 48);
        this.wirelessChannel = 5;
        this.setCell(139, 48, EL.WIRELESS_TX, true);
        this.wirelessChannel = 2;
        this.setCell(139, 49, EL.WIRELESS_TX, true);

        // 2段目：遅延器経由で 緑 (G) -> ch5 & ch4
        this.circuitDir = 0;
        drawWire(117, 92, 122, 92);
        this.setCell(123, 92, EL.DELAY, true);
        drawWire(124, 92, 130, 92);
        this.rgbFilterBits = 2;
        this.setCell(131, 92, EL.COLOR_FILTER, true);
        drawWire(132, 92, 142, 92);
        this.wirelessChannel = 5;
        this.setCell(143, 92, EL.WIRELESS_TX, true);
        this.wirelessChannel = 4;
        this.setCell(143, 93, EL.WIRELESS_TX, true);

        // 3段目：遅延器2段経由で 青 (B) -> ch5 & ch2 & ch4
        drawWire(117, 138, 121, 138);
        this.setCell(122, 138, EL.DELAY, true);
        drawWire(123, 138, 127, 138);
        this.setCell(128, 138, EL.DELAY, true);
        drawWire(129, 138, 134, 138);
        this.rgbFilterBits = 4;
        this.setCell(135, 138, EL.COLOR_FILTER, true);
        drawWire(136, 138, 146, 138);
        this.wirelessChannel = 5;
        this.setCell(147, 138, EL.WIRELESS_TX, true);
        this.wirelessChannel = 2;
        this.setCell(147, 139, EL.WIRELESS_TX, true);
        this.wirelessChannel = 4;
        this.setCell(147, 137, EL.WIRELESS_TX, true);

        this.rgbScreenChannel = 0;
        this.wirelessChannel = 1;
        this.rgbFilterBits = 1;
      } else if (presetId === 'digital_pc') {
        // 🖥️ 16進デジタル数値PC＆自動演奏シーケンサー＆電子ドア砂時計
        const drawWire = (x0, y0, x1, y1) => {
          const sx = x0 <= x1 ? 1 : -1;
          const sy = y0 <= y1 ? 1 : -1;
          for (let x = x0; x !== x1 + sx; x += sx) this.setCell(x, y0, EL.WIRE, true);
          for (let y = y0; y !== y1 + sy; y += sy) this.setCell(x1, y, EL.WIRE, true);
        };

        // --- 上部：4ビット2進カウンタ -> 巨大7セグ16進デジタル数字画面 (0..9, A..F) ---
        const segL = 140, segR = 203, segT = 14, segB = 82;
        for (let y = segT; y <= segB; y++) {
          for (let x = segL; x <= segR; x++) {
            this.setCell(x, y, EL.SEVEN_SEG, true);
          }
        }

        // カウンタクロック (右端)
        for (let dy = -2; dy <= 2; dy++) {
          for (let dx = -2; dx <= 2; dx++) {
            this.setCell(306 + dx, 108 + dy, EL.CLOCK, true);
            this.meta[this.idx(306 + dx, 108 + dy)] = 18;
          }
        }
        drawWire(303, 108, 275, 108);

        // 4段のT-FFメモリ (1, 2, 4, 8 の位) と 7セグ画面下辺(4分割ゾーン)への配線
        const bitXs = [274, 232, 190, 148];
        // 7セグ画面下辺 (140..203 = 幅64 -> 各ゾーン16px: [8:148], [4:164], [2:180], [1:196])
        const targetXs = [196, 180, 164, 148];
        for (let b = 0; b < 4; b++) {
          const bx = bitXs[b];
          this.circuitDir = 2; // 左出力
          this.setCell(bx, 108, EL.LATCH, true);
          drawWire(bx - 1, 108, bx - 7, 108);
          // 上の7セグ下辺へ非交差ルーティングで綺麗に配線
          const routeY = 88 + b * 4;
          drawWire(bx - 7, 107, bx - 7, routeY);
          drawWire(bx - 7, routeY, targetXs[b], routeY);
          drawWire(targetXs[b], routeY, targetXs[b], segB + 1);

          if (b < 3) {
            drawWire(bx - 8, 108, bx - 18, 108);
            this.circuitDir = 2;
            this.setCell(bx - 19, 108, EL.GATE_NOT, true);
            drawWire(bx - 20, 108, bitXs[b + 1] + 1, 108);
          }
        }

        // --- 下部右側：遅延器リレー自動演奏シーケンサー (ド・ミ・ソ・高ド♪ + RGBライト) ---
        for (let dy = -2; dy <= 2; dy++) {
          for (let dx = -2; dx <= 2; dx++) {
            this.setCell(140 + dx, 164 + dy, EL.CLOCK, true);
            this.meta[this.idx(140 + dx, 164 + dy)] = 30;
          }
        }
        const notes = [0, 2, 4, 7]; // ド, ミ, ソ, 高ド
        const noteColors = [1, 3, 2, 6]; // 赤, 黄, 緑, シアン
        let curX = 143;
        for (let n = 0; n < 4; n++) {
          const nextX = curX + 26;
          drawWire(curX, 164, nextX - 1, 164);
          // 上にブザー＆RGBカラーライト
          drawWire(nextX - 10, 163, nextX - 10, 148);
          this.buzzerNote = notes[n];
          this.setCell(nextX - 10, 147, EL.BUZZER, true);

          this.rgbFilterBits = noteColors[n];
          this.setCell(nextX - 10, 166, EL.COLOR_FILTER, true);
          drawWire(nextX - 10, 165, nextX - 10, 165);
          this.rgbScreenChannel = 0;
          for (let ry = 172; ry <= 186; ry++) {
            for (let rx = nextX - 17; rx <= nextX - 3; rx++) {
              this.setCell(rx, ry, EL.RGB_MONITOR, true);
            }
          }
          drawWire(nextX - 10, 167, nextX - 10, 171);

          if (n < 3) {
            this.circuitDir = 0;
            this.setCell(nextX, 164, EL.DELAY, true);
            curX = nextX + 1;
          }
        }

        // --- 左側：電子ドアの自動砂時計ディスペンサー ---
        // ガラス漏斗
        for (let y = 26; y <= 90; y++) {
          this.setCell(30, y, EL.GLASS, true);
          this.setCell(74, y, EL.GLASS, true);
        }
        for (let x = 30; x <= 74; x++) {
          this.setCell(x, 90, x >= 44 && x <= 60 ? EL.DOOR : EL.GLASS, true);
        }
        // 中に砂と砂クローン
        this.paint(52, 62, 14, EL.SAND, 'circle');
        this.setCell(52, 34, EL.CLONE, true);
        this.meta[this.idx(52, 34)] = EL.SAND;
        // 下に受け皿とブラックホール排水口
        for (let x = 26; x <= 78; x++) this.setCell(x, 198, EL.GLASS, true);
        for (let y = 170; y <= 198; y++) {
          this.setCell(26, y, EL.GLASS, true);
          this.setCell(78, y, EL.GLASS, true);
        }
        for (let x = 48; x <= 56; x++) this.setCell(x, 197, EL.VOID, true);
        // クロックで電子ドアを自動開閉！
        for (let dy = -2; dy <= 2; dy++) {
          for (let dx = -2; dx <= 2; dx++) {
            this.setCell(92 + dx, 90 + dy, EL.CLOCK, true);
            this.meta[this.idx(92 + dx, 90 + dy)] = 36;
          }
        }
        drawWire(89, 90, 61, 90);
      } else if (presetId === 'robot_battle') {
        // 🤖 AIロボット防衛隊 vs ゾンビ＆ウイルス軍団（文字画面＋光センサーレーザー防犯網！）
        for (let x = 0; x < w; x++) {
          for (let y = h - 18; y < h; y++) this.setCell(x, y, EL.STONE, true);
        }
        // 上空の赤い文字ディスプレイ「DEFEND!」
        this.textSlot = 2; // 'DEFEND!'
        for (let y = 18; y <= 50; y++) {
          for (let x = 115; x <= 245; x++) this.setCell(x, y, EL.TEXT_DISPLAY, true);
        }
        // レーザー砲(左) -> 光センサー(右) の光通信で文字画面を赤点灯！
        this.laserDir = 0; // 右向き
        this.setCell(34, 34, EL.LASER, true);
        this.setCell(96, 34, EL.LIGHT_SENSOR, true);
        this.rgbFilterBits = 1; // 赤
        this.setCell(102, 34, EL.COLOR_FILTER, true);
        for (let x = 97; x <= 101; x++) this.setCell(x, 34, EL.WIRE, true);
        for (let x = 103; x <= 114; x++) this.setCell(x, 34, EL.WIRE, true);

        // 右側に人間＆AIロボット防衛隊
        for (let k = 0; k < 6; k++) {
          this.setCell(215 + k * 11, h - 26, EL.ROBOT, true);
        }
        for (let k = 0; k < 10; k++) {
          this.setCell(285 + k * 6, h - 26, EL.HUMAN, true);
        }
        // 左側からゾンビ＆ウイルス軍団が進軍！
        for (let k = 0; k < 14; k++) {
          const zx = 22 + k * 10;
          this.setCell(zx, h - 26, EL.ZOMBIE, true);
          this.meta[this.idx(zx, h - 26)] = 1;
        }
        this.paint(30, h - 22, 6, EL.VIRUS, 'circle');

        // 基地上の自動花火祝い射出機（クロック連動）
        for (let dy = -1; dy <= 1; dy++) {
          for (let dx = -1; dx <= 1; dx++) {
            this.setCell(310 + dx, 84 + dy, EL.CLOCK, true);
            this.meta[this.idx(310 + dx, 84 + dy)] = 45;
          }
        }
        for (let x = 312; x <= 324; x++) this.setCell(x, 84, EL.WIRE, true);
        this.circuitDir = 3; // 上向き発射
        this.setCell(325, 84, EL.DISPENSER, true);
        this.life[this.idx(325, 84)] = EL.FIREWORK;
        this.textSlot = 0;
      } else if (presetId === 'hydro_factory') {
        // ⚙️ 水力発電ファクトリー＆ピストン＆ファン＆虹の砂工場
        // 左上：水クローンで滝を作り、発電タービンを回す！
        for (let x = 22; x <= 56; x++) this.setCell(x, 22, EL.STONE, true);
        for (let x = 34; x <= 44; x++) {
          this.setCell(x, 24, EL.CLONE, true);
          this.meta[this.idx(x, 24)] = EL.WATER;
        }
        // 発電タービン群 (滝が当たる位置)
        for (let y = 78; y <= 88; y++) {
          for (let x = 30; x <= 48; x++) this.setCell(x, y, EL.GENERATOR, true);
        }
        // 排水ブラックホール
        for (let x = 18; x <= 64; x++) this.setCell(x, h - 10, EL.VOID, true);

        // 発電タービンからの導線 -> 緑フィルター -> 文字画面「POWER」
        for (let x = 49; x <= 112; x++) this.setCell(x, 83, EL.WIRE, true);
        this.rgbFilterBits = 2; // 緑
        this.setCell(113, 83, EL.COLOR_FILTER, true);
        for (let x = 114; x <= 135; x++) this.setCell(x, 83, EL.WIRE, true);

        this.textSlot = 1; // 'POWER'
        for (let y = 26; y <= 62; y++) {
          for (let x = 136; x <= 258; x++) this.setCell(x, y, EL.TEXT_DISPLAY, true);
        }
        for (let y = 83; y >= 63; y--) this.setCell(136, y, EL.WIRE, true);

        // 発電された電気で動く虹の砂ディスペンサー＆ピストン＆上向き送風ファン！
        for (let x = 113; x <= 178; x++) this.setCell(x, 118, EL.WIRE, true);
        for (let y = 84; y <= 118; y++) this.setCell(112, y, EL.WIRE, true);
        this.circuitDir = 1; // 下向き射出
        for (let x = 179; x <= 185; x++) {
          this.setCell(x, 118, EL.DISPENSER, true);
          this.life[this.idx(x, 118)] = EL.RAINBOW;
        }
        // 虹の砂を受け止めるガラスのスライダー＋右向きピストン＋上向きファン！
        for (let x = 155; x <= 315; x++) this.setCell(x, 196, EL.GLASS, true);
        this.circuitDir = 0; // 右向きピストン
        for (let y = 186; y <= 194; y++) this.setCell(160, y, EL.PISTON, true);
        for (let x = 112; x <= 159; x++) this.setCell(x, 190, EL.WIRE, true);
        for (let y = 118; y <= 190; y++) this.setCell(112, y, EL.WIRE, true);

        // 右下に上向き送風ファン（虹の砂を宙に舞い上げる！）
        this.circuitDir = 3; // 上向き
        for (let x = 250; x <= 300; x++) this.setCell(x, 195, EL.FAN, true);
        this.textSlot = 0;
      }
    }
  }

  SandboxApp.SandboxSimulation = SandboxSimulation;
})(window);
