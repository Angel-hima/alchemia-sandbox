/**
 * UIコントロール・入力ハンドリング・メインゲームループ
 */
(function (global) {
  'use strict';

  const {
    EL,
    CATEGORIES,
    ELEMENTS,
    ELEMENT_BY_ID,
    RECIPES,
    MONITOR_COLORS,
    RGB_FILTER_COLORS,
    BUZZER_NOTES,
    SandboxSimulation,
    SoundEngine,
  } = global.SandboxApp;

  // シミュレーション内部解像度 (16:10)
  const GRID_W = 360;
  const GRID_H = 225;

  // DOM参照
  const canvasFrame = document.getElementById('canvas-frame');
  const canvas = document.getElementById('sandbox-canvas');
  const ctx = canvas.getContext('2d', { alpha: false });
  const cursorCanvas = document.getElementById('cursor-canvas');
  const cursorCtx = cursorCanvas.getContext('2d');

  const btnPause = document.getElementById('btn-pause');
  const pauseIcon = document.getElementById('pause-icon');
  const pauseLabel = document.getElementById('pause-label');
  const btnStep = document.getElementById('btn-step');
  const btnSpeed = document.getElementById('btn-speed');
  const btnGravity = document.getElementById('btn-gravity');
  const btnBorder = document.getElementById('btn-border');
  const presetSelect = document.getElementById('preset-select');
  const btnSaveLoad = document.getElementById('btn-saveload');
  const btnSound = document.getElementById('btn-sound');
  const btnRecipes = document.getElementById('btn-recipes');
  const btnSave = document.getElementById('btn-save');
  const btnClear = document.getElementById('btn-clear');

  const selectedSwatch = document.getElementById('selected-swatch');
  const selectedName = document.getElementById('selected-name');
  const selectedState = document.getElementById('selected-state');
  const selectedDesc = document.getElementById('selected-desc');
  const btnEraserQuick = document.getElementById('btn-eraser-quick');
  const btnInteract = document.getElementById('btn-interact');
  const btnEyedropper = document.getElementById('btn-eyedropper');

  const brushSizeInput = document.getElementById('brush-size');
  const brushSizeVal = document.getElementById('brush-size-val');
  const shapeBtns = document.querySelectorAll('.shape-btn');
  const laserDirPanel = document.getElementById('laser-dir-panel');
  const laserDirBtns = document.querySelectorAll('.dir-btn');
  const circuitDirPanel = document.getElementById('circuit-dir-panel');
  const circuitDirBtns = document.querySelectorAll('.cdir-btn');
  const monitorColorPanel = document.getElementById('monitor-color-panel');
  const monitorColorRow = document.getElementById('monitor-color-row');
  const rgbFilterPanel = document.getElementById('rgb-filter-panel');
  const rgbFilterRow = document.getElementById('rgb-filter-row');
  const channelPanel = document.getElementById('channel-panel');
  const channelPanelLabel = document.getElementById('channel-panel-label');
  const channelVal = document.getElementById('channel-val');
  const channelGrid = document.getElementById('channel-grid');
  const buzzerPanel = document.getElementById('buzzer-panel');
  const noteGrid = document.getElementById('note-grid');
  const textPanel = document.getElementById('text-panel');
  const textCustomInput = document.getElementById('text-custom-input');
  const textSlotGrid = document.getElementById('text-slot-grid');
  const categoryTabsEl = document.getElementById('category-tabs');
  const elementGridEl = document.getElementById('element-grid');

  const statFps = document.getElementById('stat-fps');
  const statParticles = document.getElementById('stat-particles');
  const statHover = document.getElementById('stat-hover');
  const toastEl = document.getElementById('toast');

  const recipeModal = document.getElementById('recipe-modal');
  const modalBackdrop = document.getElementById('modal-backdrop');
  const btnCloseModal = document.getElementById('btn-close-modal');
  const recipeListEl = document.getElementById('recipe-list');

  const saveLoadModal = document.getElementById('saveload-modal');
  const saveLoadBackdrop = document.getElementById('saveload-backdrop');
  const btnCloseSaveLoad = document.getElementById('btn-close-saveload');
  const saveSlotsEl = document.getElementById('save-slots');
  const btnExportJson = document.getElementById('btn-export-json');
  const btnImportJson = document.getElementById('btn-import-json');
  const fileImportInput = document.getElementById('file-import-input');

  // エンジン初期化
  const sound = new SoundEngine();
  const sim = new SandboxSimulation(GRID_W, GRID_H, sound);

  // アプリ状態
  let selectedElement = EL.SAND;
  let lastNonEraserElement = EL.SAND;
  let activeCategory = 'all';
  let brushRadius = 5;
  let brushShape = 'circle';
  let eyedropperMode = false;
  let interactMode = false;

  let paused = false;
  const SPEEDS = [
    { label: '⚡ 0.5x', mult: 0.5 },
    { label: '⚡ 1x', mult: 1 },
    { label: '⚡ 2x', mult: 2 },
  ];
  let speedIdx = 1;
  let stepAccumulator = 0;

  // ポインター状態（スマホマルチタッチ誤描画防止のためアクティブpointerIdを追跡）
  let isDrawing = false;
  let activePointerId = null;
  let drawButton = 0; // 0: 左クリック/タッチ, 2: 右クリック(消しゴム)
  let pointerGridX = -1;
  let pointerGridY = -1;
  let prevGridX = -1;
  let prevGridY = -1;

  // トースト通知タイマー
  let toastTimer = null;
  function showToast(msg) {
    toastEl.textContent = msg;
    toastEl.classList.add('show');
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => toastEl.classList.remove('show'), 2100);
  }

  // カテゴリ名取得
  const CATEGORY_NAMES = {
    powder: '粉体',
    solid: '固体',
    liquid: '液体',
    energy: '気体・エネルギー',
    circuit: '電子回路・PC部品',
    life: '生命・感染',
    special: '特殊ツール',
  };

  function isDirectionalCircuitId(id) {
    return (
      id === EL.DIODE ||
      id === EL.GATE_NOT ||
      id === EL.GATE_AND ||
      id === EL.GATE_OR ||
      id === EL.GATE_XOR ||
      id === EL.LATCH ||
      id === EL.DELAY
    );
  }

  function needs4DirUI(id) {
    return isDirectionalCircuitId(id) || id === EL.PISTON || id === EL.DISPENSER || id === EL.FAN;
  }

  // レーザー方向のUI表示同期
  function syncLaserDirUI() {
    laserDirBtns.forEach((b) => {
      b.classList.toggle('active', Number(b.dataset.dir) === sim.laserDir);
    });
  }

  // 回路4方向のUI表示同期
  function syncCircuitDirUI() {
    circuitDirBtns.forEach((b) => {
      b.classList.toggle('active', Number(b.dataset.cdir) === sim.circuitDir);
    });
  }

  // モニター発光色UI構築＆同期
  function buildMonitorColorPalette() {
    monitorColorRow.innerHTML = '';
    for (const mc of MONITOR_COLORS) {
      const btn = document.createElement('button');
      btn.className = 'mcolor-btn' + (mc.id === sim.monitorColor ? ' active' : '');
      btn.dataset.mc = String(mc.id);
      btn.style.background = mc.hex;
      btn.style.color = mc.hex;
      btn.title = `モニター色: ${mc.name}`;
      btn.addEventListener('click', () => {
        sim.monitorColor = mc.id;
        syncMonitorColorUI();
      });
      monitorColorRow.appendChild(btn);
    }
  }

  function syncMonitorColorUI() {
    monitorColorRow.querySelectorAll('.mcolor-btn').forEach((b) => {
      b.classList.toggle('active', Number(b.dataset.mc) === sim.monitorColor);
    });
    if (selectedElement === EL.MONITOR) {
      const mc = MONITOR_COLORS[sim.monitorColor % MONITOR_COLORS.length];
      selectedSwatch.style.background = mc.hex;
      selectedSwatch.style.boxShadow = `0 0 14px ${mc.hex}`;
    }
  }

  // RGBフィルター7色パレット構築＆同期
  function buildRgbFilterPalette() {
    rgbFilterRow.innerHTML = '';
    for (const fc of RGB_FILTER_COLORS) {
      const btn = document.createElement('button');
      btn.className = 'mcolor-btn' + (fc.bits === sim.rgbFilterBits ? ' active' : '');
      btn.dataset.bits = String(fc.bits);
      btn.style.background = fc.hex;
      btn.style.color = fc.hex;
      btn.title = fc.name;
      btn.addEventListener('click', () => {
        sim.rgbFilterBits = fc.bits;
        syncRgbFilterUI();
      });
      rgbFilterRow.appendChild(btn);
    }
  }

  function syncRgbFilterUI() {
    rgbFilterRow.querySelectorAll('.mcolor-btn').forEach((b) => {
      b.classList.toggle('active', Number(b.dataset.bits) === sim.rgbFilterBits);
    });
    if (selectedElement === EL.COLOR_FILTER) {
      const fc = RGB_FILTER_COLORS.find((c) => c.bits === sim.rgbFilterBits) || RGB_FILTER_COLORS[0];
      selectedSwatch.style.background = fc.hex;
      selectedSwatch.style.boxShadow = `0 0 14px ${fc.hex}`;
    }
  }

  // 無線＆RGBカラー画面チャンネルUI構築＆同期
  function buildChannelGrid(allowWiredZero) {
    channelGrid.innerHTML = '';
    const start = allowWiredZero ? 0 : 1;
    const currentCh = allowWiredZero ? sim.rgbScreenChannel : sim.wirelessChannel;
    channelVal.textContent = currentCh === 0 ? '有線' : `ch${currentCh}`;

    for (let ch = start; ch <= 15; ch++) {
      const btn = document.createElement('button');
      btn.className = 'ch-btn' + (ch === currentCh ? ' active' : '');
      btn.textContent = ch === 0 ? '有線' : `ch${ch}`;
      btn.addEventListener('click', () => {
        if (allowWiredZero) {
          sim.rgbScreenChannel = ch;
        } else {
          sim.wirelessChannel = ch;
        }
        buildChannelGrid(allowWiredZero);
      });
      channelGrid.appendChild(btn);
    }
  }

  // ブザー音階パレット構築＆同期
  function buildBuzzerNotes() {
    noteGrid.innerHTML = '';
    for (const n of BUZZER_NOTES) {
      const btn = document.createElement('button');
      btn.className = 'note-btn' + (n.id === sim.buzzerNote ? ' active' : '');
      btn.textContent = `♪ ${n.name}`;
      btn.addEventListener('click', () => {
        sim.buzzerNote = n.id;
        sound.unlock();
        sound.playNote(n.freq);
        noteGrid.querySelectorAll('.note-btn').forEach((b, idx) => {
          b.classList.toggle('active', idx === sim.buzzerNote);
        });
      });
      noteGrid.appendChild(btn);
    }
  }

  // 文字ディスプレイ用スロット＆自由入力UI
  function buildTextSlotUI() {
    textSlotGrid.innerHTML = '';
    for (let s = 0; s < sim.textMessages.length; s++) {
      const btn = document.createElement('button');
      btn.className = 'ch-btn' + (s === sim.textSlot ? ' active' : '');
      btn.textContent = sim.textMessages[s];
      btn.title = `スロット${s + 1}: ${sim.textMessages[s]}`;
      btn.addEventListener('click', () => {
        sim.textSlot = s;
        textCustomInput.value = sim.textMessages[s];
        buildTextSlotUI();
      });
      textSlotGrid.appendChild(btn);
    }
    textCustomInput.value = sim.textMessages[sim.textSlot] || '';
  }

  textCustomInput.addEventListener('input', () => {
    sim.textMessages[sim.textSlot] = textCustomInput.value || ' ';
    const btns = textSlotGrid.querySelectorAll('.ch-btn');
    if (btns[sim.textSlot]) btns[sim.textSlot].textContent = sim.textMessages[sim.textSlot];
  });

  // 元素選択更新
  function selectElement(id) {
    selectedElement = id;
    if (id !== EL.EMPTY) lastNonEraserElement = id;
    eyedropperMode = false;
    interactMode = false;
    btnEyedropper.classList.remove('active');
    btnInteract.classList.remove('active');
    btnEraserQuick.classList.toggle('active', id === EL.EMPTY);
    canvas.style.cursor = 'crosshair';

    const el = ELEMENT_BY_ID[id];
    selectedSwatch.style.background = el.swatch;
    selectedSwatch.style.boxShadow = el.glow ? `0 0 14px ${el.swatch}` : 'none';
    selectedName.textContent = el.name;
    selectedState.textContent = CATEGORY_NAMES[el.category] || el.category;
    selectedDesc.textContent = el.desc;

    // 各部品専用のサブ設定パネル切替
    laserDirPanel.classList.toggle('hidden', id !== EL.LASER);
    circuitDirPanel.classList.toggle('hidden', !needs4DirUI(id));
    monitorColorPanel.classList.toggle('hidden', id !== EL.MONITOR);
    rgbFilterPanel.classList.toggle('hidden', id !== EL.COLOR_FILTER);
    buzzerPanel.classList.toggle('hidden', id !== EL.BUZZER);
    textPanel.classList.toggle('hidden', id !== EL.TEXT_DISPLAY);
    if (id === EL.TEXT_DISPLAY) buildTextSlotUI();

    const needsChannel = id === EL.RGB_MONITOR || id === EL.WIRELESS_TX || id === EL.WIRELESS_RX;
    channelPanel.classList.toggle('hidden', !needsChannel);
    if (needsChannel) {
      if (id === EL.RGB_MONITOR) {
        channelPanelLabel.textContent = '画面エリア受信 (別chで一部だけ変色!)';
        buildChannelGrid(true);
      } else {
        channelPanelLabel.textContent = '無線チャンネル (同じch同士で送受信)';
        buildChannelGrid(false);
      }
    }

    if (id === EL.LASER) syncLaserDirUI();
    if (needs4DirUI(id)) syncCircuitDirUI();
    if (id === EL.MONITOR) syncMonitorColorUI();
    if (id === EL.COLOR_FILTER) syncRgbFilterUI();

    // グリッドボタンのアクティブ切替
    const buttons = elementGridEl.querySelectorAll('.el-btn');
    buttons.forEach((b) => {
      b.classList.toggle('selected', Number(b.dataset.id) === id);
    });
  }

  // カテゴリタブ構築
  function buildCategoryTabs() {
    const tabs = [{ id: 'all', name: 'すべて', icon: '✦' }, ...CATEGORIES];
    categoryTabsEl.innerHTML = '';
    for (const tab of tabs) {
      const btn = document.createElement('button');
      btn.className = 'cat-tab' + (tab.id === activeCategory ? ' active' : '');
      btn.textContent = `${tab.icon} ${tab.name}`;
      btn.addEventListener('click', () => {
        activeCategory = tab.id;
        categoryTabsEl.querySelectorAll('.cat-tab').forEach((t) => t.classList.remove('active'));
        btn.classList.add('active');
        buildElementGrid();
      });
      categoryTabsEl.appendChild(btn);
    }
  }

  // 元素グリッド構築
  function buildElementGrid() {
    elementGridEl.innerHTML = '';
    // 消しゴムは最後に配置して見やすくする
    const ordered = [
      ...ELEMENTS.filter((e) => e.id !== EL.EMPTY),
      ELEMENT_BY_ID[EL.EMPTY],
    ];

    for (const el of ordered) {
      if (activeCategory !== 'all' && el.category !== activeCategory) continue;
      const btn = document.createElement('button');
      btn.className = 'el-btn' + (el.id === selectedElement ? ' selected' : '');
      btn.dataset.id = String(el.id);
      btn.title = el.desc;

      const dot = document.createElement('span');
      dot.className = 'el-dot' + (el.glow ? ' glow' : '');
      dot.style.background = el.swatch;
      dot.style.color = el.swatch;

      const label = document.createElement('span');
      label.className = 'el-label';
      label.textContent = el.name;

      btn.appendChild(dot);
      btn.appendChild(label);
      btn.addEventListener('click', () => selectElement(el.id));
      elementGridEl.appendChild(btn);
    }
  }

  // レシピ図鑑構築
  function buildRecipes() {
    recipeListEl.innerHTML = '';
    for (const r of RECIPES) {
      const card = document.createElement('div');
      card.className = 'recipe-card';
      card.innerHTML = `
        <div class="recipe-eq">${r.a}<span class="op">＋</span>${r.b}<span class="op">＝</span>${r.result}</div>
        <div class="recipe-note">${r.note}</div>
      `;
      recipeListEl.appendChild(card);
    }
  }

  // キャンバスサイズをコンテナ内に16:10でフィットさせる
  function resizeCanvas() {
    const rect = canvasFrame.getBoundingClientRect();
    const pad = 12;
    const availW = Math.max(200, rect.width - pad);
    const availH = Math.max(150, rect.height - pad);
    const aspect = GRID_W / GRID_H;

    let displayW = availW;
    let displayH = availW / aspect;
    if (displayH > availH) {
      displayH = availH;
      displayW = availH * aspect;
    }

    displayW = Math.floor(displayW);
    displayH = Math.floor(displayH);

    canvas.width = displayW;
    canvas.height = displayH;
    canvas.style.width = `${displayW}px`;
    canvas.style.height = `${displayH}px`;

    cursorCanvas.width = displayW;
    cursorCanvas.height = displayH;
    cursorCanvas.style.width = `${displayW}px`;
    cursorCanvas.style.height = `${displayH}px`;
  }

  // ポインター座標 -> グリッド座標変換
  function clientToGrid(clientX, clientY) {
    const rect = canvas.getBoundingClientRect();
    const gx = Math.floor(((clientX - rect.left) / rect.width) * GRID_W);
    const gy = Math.floor(((clientY - rect.top) / rect.height) * GRID_H);
    return {
      x: Math.max(0, Math.min(GRID_W - 1, gx)),
      y: Math.max(0, Math.min(GRID_H - 1, gy)),
    };
  }

  // ブラシプレビュー描画
  function renderCursorOverlay() {
    cursorCtx.clearRect(0, 0, cursorCanvas.width, cursorCanvas.height);
    if (pointerGridX < 0 || pointerGridY < 0) return;

    const sx = cursorCanvas.width / GRID_W;
    const sy = cursorCanvas.height / GRID_H;
    const cx = (pointerGridX + 0.5) * sx;
    const cy = (pointerGridY + 0.5) * sy;

    cursorCtx.save();
    if (interactMode) {
      // スイッチ操作モード用リング
      cursorCtx.strokeStyle = '#4ade80';
      cursorCtx.lineWidth = 1.8;
      cursorCtx.beginPath();
      cursorCtx.arc(cx, cy, 9, 0, Math.PI * 2);
      cursorCtx.stroke();
      cursorCtx.restore();
      return;
    }
    if (eyedropperMode) {
      // スポイト用クロスヘア
      cursorCtx.strokeStyle = '#38bdf8';
      cursorCtx.lineWidth = 1.5;
      cursorCtx.beginPath();
      cursorCtx.arc(cx, cy, 8, 0, Math.PI * 2);
      cursorCtx.moveTo(cx - 12, cy);
      cursorCtx.lineTo(cx + 12, cy);
      cursorCtx.moveTo(cx, cy - 12);
      cursorCtx.lineTo(cx, cy + 12);
      cursorCtx.stroke();
      cursorCtx.restore();
      return;
    }

    const activeEl = drawButton === 2 && isDrawing ? EL.EMPTY : selectedElement;
    const elInfo = ELEMENT_BY_ID[activeEl];
    cursorCtx.strokeStyle = activeEl === EL.EMPTY ? 'rgba(244, 63, 94, 0.9)' : elInfo.swatch;
    cursorCtx.lineWidth = 1.6;
    cursorCtx.setLineDash(brushShape === 'spray' ? [3, 3] : []);

    // 1マス精密配置の部品は1セル枠でプレビュー
    const effectiveR =
      (isDirectionalCircuitId(activeEl) || activeEl === EL.CROSS) && activeEl !== EL.EMPTY
        ? 0.6
        : brushRadius + 0.5;
    const rx = effectiveR * sx;
    const ry = effectiveR * sy;

    if (brushShape === 'square') {
      cursorCtx.strokeRect(cx - rx, cy - ry, rx * 2, ry * 2);
    } else {
      cursorCtx.beginPath();
      cursorCtx.ellipse(cx, cy, rx, ry, 0, 0, Math.PI * 2);
      cursorCtx.stroke();
    }
    cursorCtx.restore();
  }

  // スポイト取得処理
  function pickElementAt(gx, gy) {
    if (!sim.inBounds(gx, gy)) return;
    const id = sim.grid[sim.idx(gx, gy)];
    selectElement(id);
    showToast(`スポイト: ${ELEMENT_BY_ID[id].name} を選択`);
  }

  // ポインターイベント（マウス＆スマホタッチ両対応・マルチタッチ誤描画防止）
  canvas.addEventListener('contextmenu', (e) => e.preventDefault());
  canvas.addEventListener('touchstart', (e) => e.preventDefault(), { passive: false });
  canvas.addEventListener('touchmove', (e) => e.preventDefault(), { passive: false });

  canvas.addEventListener('pointerdown', (e) => {
    sound.unlock();
    // すでに別の指で描画中ならマルチタッチを無視
    if (isDrawing && activePointerId !== null && activePointerId !== e.pointerId) return;

    try {
      canvas.setPointerCapture(e.pointerId);
    } catch {}
    const pos = clientToGrid(e.clientX, e.clientY);
    pointerGridX = pos.x;
    pointerGridY = pos.y;
    prevGridX = pos.x;
    prevGridY = pos.y;

    // 中クリックまたはスポイトモードなら元素を吸い取る
    if (e.button === 1 || eyedropperMode) {
      e.preventDefault();
      pickElementAt(pos.x, pos.y);
      return;
    }

    // 操作モード または Shift+左クリック でスイッチ・ボタンを切り替え
    if (e.button === 0 && (interactMode || e.shiftKey)) {
      const toggled = sim.toggleSwitchAt(pos.x, pos.y);
      if (toggled !== null) {
        if (toggled === 'pulse') {
          showToast('プッシュボタンをONパルス送信！');
        } else {
          showToast(`スイッチを ${toggled ? 'ON ⚡' : 'OFF'} に切り替えました`);
        }
        return;
      }
      if (interactMode) {
        showToast('スイッチやプッシュボタンの上をクリックして操作してね');
        return;
      }
    }

    isDrawing = true;
    activePointerId = e.pointerId;
    drawButton = e.button;
    const el = drawButton === 2 ? EL.EMPTY : selectedElement;
    sim.paint(pos.x, pos.y, brushRadius, el, brushShape);
  });

  canvas.addEventListener('pointermove', (e) => {
    if (isDrawing && activePointerId !== null && e.pointerId !== activePointerId) return;
    const pos = clientToGrid(e.clientX, e.clientY);
    pointerGridX = pos.x;
    pointerGridY = pos.y;

    if (isDrawing) {
      const el = drawButton === 2 ? EL.EMPTY : selectedElement;
      sim.paintLine(prevGridX, prevGridY, pos.x, pos.y, brushRadius, el, brushShape);
      if (el === EL.LASER) syncLaserDirUI();
      if (needs4DirUI(el)) syncCircuitDirUI();
      prevGridX = pos.x;
      prevGridY = pos.y;
    }
  });

  function stopDrawing(e) {
    if (e && activePointerId !== null && e.pointerId !== activePointerId) return;
    isDrawing = false;
    activePointerId = null;
    if (e && e.pointerType === 'touch') {
      pointerGridX = -1;
      pointerGridY = -1;
    }
  }

  canvas.addEventListener('pointerup', stopDrawing);
  canvas.addEventListener('pointercancel', stopDrawing);
  canvas.addEventListener('pointerleave', () => {
    pointerGridX = -1;
    pointerGridY = -1;
    statHover.textContent = '—';
  });

  // マウスホイールでブラシサイズ変更
  canvas.addEventListener(
    'wheel',
    (e) => {
      e.preventDefault();
      const delta = e.deltaY < 0 ? 1 : -1;
      setBrushSize(brushRadius + delta);
    },
    { passive: false }
  );

  function setBrushSize(val) {
    brushRadius = Math.max(1, Math.min(24, val | 0));
    brushSizeInput.value = String(brushRadius);
    brushSizeVal.textContent = String(brushRadius);
  }

  brushSizeInput.addEventListener('input', () => {
    setBrushSize(Number(brushSizeInput.value));
  });

  shapeBtns.forEach((btn) => {
    btn.addEventListener('click', () => {
      brushShape = btn.dataset.shape;
      shapeBtns.forEach((b) => b.classList.remove('active'));
      btn.classList.add('active');
    });
  });

  // レーザー方向ボタン
  laserDirBtns.forEach((btn) => {
    btn.addEventListener('click', () => {
      sim.laserDir = Number(btn.dataset.dir);
      syncLaserDirUI();
    });
  });

  // 回路4方向ボタン
  circuitDirBtns.forEach((btn) => {
    btn.addEventListener('click', () => {
      sim.circuitDir = Number(btn.dataset.cdir);
      syncCircuitDirUI();
    });
  });

  // ツールバーボタン操作
  function togglePause() {
    paused = !paused;
    pauseIcon.textContent = paused ? '▶' : '⏸';
    pauseLabel.textContent = paused ? '再開' : '一時停止';
    btnPause.classList.toggle('paused', paused);
  }
  btnPause.addEventListener('click', togglePause);

  btnStep.addEventListener('click', () => {
    if (!paused) togglePause();
    sim.step();
    showToast('1ステップ進めました');
  });

  btnSpeed.addEventListener('click', () => {
    speedIdx = (speedIdx + 1) % SPEEDS.length;
    btnSpeed.textContent = SPEEDS[speedIdx].label;
  });

  // 重力切替（下 -> 無重力 -> 上）
  const GRAVITY_MODES = [
    { val: 1, label: '⬇ 重力: 下' },
    { val: 0, label: '◎ 無重力' },
    { val: -1, label: '⬆ 重力: 上' },
  ];
  let gravityIdx = 0;
  function cycleGravity() {
    gravityIdx = (gravityIdx + 1) % GRAVITY_MODES.length;
    sim.gravity = GRAVITY_MODES[gravityIdx].val;
    btnGravity.textContent = GRAVITY_MODES[gravityIdx].label;
    showToast(GRAVITY_MODES[gravityIdx].label);
  }
  btnGravity.addEventListener('click', cycleGravity);

  // 境界モード切替
  btnBorder.addEventListener('click', () => {
    sim.openFloor = !sim.openFloor;
    btnBorder.textContent = sim.openFloor ? '🕳 壁: 落下消滅' : '🧱 壁: あり';
    showToast(sim.openFloor ? '画面端から粒子が落ちて消えます' : '画面端の壁で粒子が止まります');
  });

  // 重力・壁ボタン表示をエンジン状態と同期
  function syncEnvUI() {
    const found = GRAVITY_MODES.findIndex((m) => m.val === sim.gravity);
    gravityIdx = found >= 0 ? found : 0;
    btnGravity.textContent = GRAVITY_MODES[gravityIdx].label;
    btnBorder.textContent = sim.openFloor ? '🕳 壁: 落下消滅' : '🧱 壁: あり';
    syncLaserDirUI();
  }

  // プリセット読み込み
  presetSelect.addEventListener('change', () => {
    const val = presetSelect.value;
    if (!val) return;
    sound.unlock();
    sim.loadPreset(val);
    syncEnvUI();
    const label = presetSelect.options[presetSelect.selectedIndex].textContent;
    if (val === 'rgb_tv') {
      showToast('🎨 RGBカラーテレビ読込！👆操作(E) か Shift+クリックで左のR/G/Bスイッチを押すと画面の一部の色が変わるよ！');
    } else if (val === 'digital_pc') {
      showToast('🖥️ 16進デジタル数値PC＆自動演奏機を読み込みました！');
    } else if (val === 'pc_calculator') {
      showToast('🧮 ミニPC読込！👆操作(E) か Shift+クリックで左下のスイッチを動かそう');
    } else {
      showToast(`ステージ読込: ${label}`);
    }
    presetSelect.value = '';
  });

  // 効果音切替
  btnSound.addEventListener('click', () => {
    sound.setEnabled(!sound.enabled);
    btnSound.textContent = sound.enabled ? '🔊 音: ON' : '🔇 音: OFF';
    btnSound.classList.toggle('active', sound.enabled);
  });

  // クイック消しゴムトグル（スマホでも1タップで消しゴム⇔直前の元素を切替）
  btnEraserQuick.addEventListener('click', () => {
    if (selectedElement === EL.EMPTY) {
      selectElement(lastNonEraserElement);
    } else {
      selectElement(EL.EMPTY);
    }
  });

  // 操作モードトグル（スイッチ切替用）
  btnInteract.addEventListener('click', () => {
    interactMode = !interactMode;
    if (interactMode) {
      eyedropperMode = false;
      btnEyedropper.classList.remove('active');
    }
    btnInteract.classList.toggle('active', interactMode);
    canvas.style.cursor = interactMode ? 'pointer' : 'crosshair';
    if (interactMode) showToast('👆 操作モード: スイッチをクリックでON/OFF切替');
  });

  // スポイトトグル
  btnEyedropper.addEventListener('click', () => {
    eyedropperMode = !eyedropperMode;
    if (eyedropperMode) {
      interactMode = false;
      btnInteract.classList.remove('active');
    }
    btnEyedropper.classList.toggle('active', eyedropperMode);
    canvas.style.cursor = eyedropperMode ? 'cell' : 'crosshair';
  });

  // PNG保存
  btnSave.addEventListener('click', () => {
    const link = document.createElement('a');
    link.download = `alchemia-sandbox-${Date.now()}.png`;
    link.href = canvas.toDataURL('image/png');
    link.click();
    showToast('スクリーンショットを保存しました！');
  });

  // 全消去
  btnClear.addEventListener('click', () => {
    sim.clear();
    showToast('キャンバスをクリアしました');
  });

  // 図鑑モーダル
  function openModal() {
    recipeModal.classList.remove('hidden');
  }
  function closeModal() {
    recipeModal.classList.add('hidden');
  }
  btnRecipes.addEventListener('click', openModal);
  btnCloseModal.addEventListener('click', closeModal);
  modalBackdrop.addEventListener('click', closeModal);

  // --- セーブ / ロード機能（localStorage 4スロット + JSONファイル入出力） ---
  const SLOT_PREFIX = 'alchemia_sandbox_slot_v2_';
  const SLOT_COUNT = 4;

  // サムネイル用小型DataURLを生成
  function captureThumbnail() {
    const thumb = document.createElement('canvas');
    thumb.width = 180;
    thumb.height = 112;
    const tctx = thumb.getContext('2d');
    tctx.imageSmoothingEnabled = false;
    tctx.drawImage(canvas, 0, 0, thumb.width, thumb.height);
    try {
      return thumb.toDataURL('image/jpeg', 0.72);
    } catch {
      return '';
    }
  }

  function formatDate(ts) {
    const d = new Date(ts);
    const pad = (n) => String(n).padStart(2, '0');
    return `${d.getMonth() + 1}/${d.getDate()} ${pad(d.getHours())}:${pad(d.getMinutes())}`;
  }

  function renderSaveSlots() {
    saveSlotsEl.innerHTML = '';
    for (let s = 1; s <= SLOT_COUNT; s++) {
      let record = null;
      try {
        const raw = localStorage.getItem(SLOT_PREFIX + s);
        if (raw) record = JSON.parse(raw);
      } catch {
        record = null;
      }

      const card = document.createElement('div');
      card.className = 'slot-card';

      const thumbBox = document.createElement('div');
      thumbBox.className = 'slot-thumb';
      if (record && record.thumb) {
        const img = document.createElement('img');
        img.src = record.thumb;
        img.alt = `スロット ${s}`;
        thumbBox.appendChild(img);
      } else {
        thumbBox.textContent = '空きスロット';
      }

      const info = document.createElement('div');
      info.className = 'slot-info';
      const title = document.createElement('span');
      title.className = 'slot-title';
      title.textContent = `スロット ${s}`;
      const meta = document.createElement('span');
      meta.className = 'slot-meta';
      meta.textContent = record
        ? `${formatDate(record.savedAt)} / ${Number(record.particles || 0).toLocaleString()}粒子`
        : '未保存';
      info.append(title, meta);

      const actions = document.createElement('div');
      actions.className = 'slot-actions';

      const btnSaveSlot = document.createElement('button');
      btnSaveSlot.className = 'tool-btn accent';
      btnSaveSlot.textContent = '💾 保存';
      btnSaveSlot.addEventListener('click', () => {
        try {
          const payload = {
            savedAt: Date.now(),
            particles: sim.particleCount,
            thumb: captureThumbnail(),
            state: sim.exportState(),
          };
          localStorage.setItem(SLOT_PREFIX + s, JSON.stringify(payload));
          sound.unlock();
          sound.playSave();
          renderSaveSlots();
          showToast(`スロット ${s} にセーブしました！`);
        } catch (err) {
          showToast('保存容量が不足しています（ファイル書き出しを使ってね）');
        }
      });

      const btnLoadSlot = document.createElement('button');
      btnLoadSlot.className = 'tool-btn';
      btnLoadSlot.textContent = '📂 読込';
      btnLoadSlot.disabled = !record;
      btnLoadSlot.style.opacity = record ? '1' : '0.45';
      btnLoadSlot.addEventListener('click', () => {
        if (!record || !record.state) return;
        try {
          sim.importState(record.state);
          syncEnvUI();
          sound.unlock();
          sound.playSave();
          closeSaveLoadModal();
          showToast(`スロット ${s} をロードしました！`);
        } catch (err) {
          showToast('セーブデータの読み込みに失敗しました');
        }
      });

      const btnDelSlot = document.createElement('button');
      btnDelSlot.className = 'tool-btn danger';
      btnDelSlot.textContent = '🗑';
      btnDelSlot.title = 'スロット削除';
      btnDelSlot.disabled = !record;
      btnDelSlot.style.flex = '0 0 34px';
      btnDelSlot.style.opacity = record ? '1' : '0.4';
      btnDelSlot.addEventListener('click', () => {
        localStorage.removeItem(SLOT_PREFIX + s);
        renderSaveSlots();
        showToast(`スロット ${s} を削除しました`);
      });

      actions.append(btnSaveSlot, btnLoadSlot, btnDelSlot);
      card.append(thumbBox, info, actions);
      saveSlotsEl.appendChild(card);
    }
  }

  function openSaveLoadModal() {
    renderSaveSlots();
    saveLoadModal.classList.remove('hidden');
  }
  function closeSaveLoadModal() {
    saveLoadModal.classList.add('hidden');
  }

  btnSaveLoad.addEventListener('click', openSaveLoadModal);
  btnCloseSaveLoad.addEventListener('click', closeSaveLoadModal);
  saveLoadBackdrop.addEventListener('click', closeSaveLoadModal);

  // JSONファイルへ書き出し
  btnExportJson.addEventListener('click', () => {
    const payload = {
      app: 'ALCHEMIA_SANDBOX',
      savedAt: Date.now(),
      state: sim.exportState(),
    };
    const blob = new Blob([JSON.stringify(payload)], { type: 'application/json' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = `alchemia-world-${Date.now()}.json`;
    a.click();
    URL.revokeObjectURL(url);
    sound.unlock();
    sound.playSave();
    showToast('ワールドをJSONファイルに書き出しました！');
  });

  // JSONファイルから読み込み
  btnImportJson.addEventListener('click', () => {
    fileImportInput.value = '';
    fileImportInput.click();
  });

  fileImportInput.addEventListener('change', (e) => {
    const file = e.target.files && e.target.files[0];
    if (!file) return;
    const reader = new FileReader();
    reader.onload = () => {
      try {
        const parsed = JSON.parse(String(reader.result));
        const state = parsed.state || parsed;
        sim.importState(state);
        syncEnvUI();
        sound.unlock();
        sound.playSave();
        closeSaveLoadModal();
        showToast(`ファイル "${file.name}" を読み込みました！`);
      } catch {
        showToast('無効なワールドファイルです');
      }
    };
    reader.readAsText(file);
  });

  // キーボードショートカット
  window.addEventListener('keydown', (e) => {
    if (e.target && (e.target.tagName === 'INPUT' || e.target.tagName === 'SELECT')) return;
    if (e.code === 'Space') {
      e.preventDefault();
      togglePause();
    } else if (e.key === '.') {
      if (!paused) togglePause();
      sim.step();
    } else if (e.key === 'g' || e.key === 'G') {
      cycleGravity();
    } else if (e.key === 'c' || e.key === 'C') {
      sim.clear();
      showToast('キャンバスをクリアしました');
    } else if (e.key === 'i' || e.key === 'I') {
      btnEyedropper.click();
    } else if (e.key === 'e' || e.key === 'E') {
      btnInteract.click();
    } else if (e.key === 'x' || e.key === 'X') {
      btnEraserQuick.click();
    } else if (e.key === 'm' || e.key === 'M') {
      btnSound.click();
    } else if (e.key === 's' || e.key === 'S') {
      saveLoadModal.classList.contains('hidden') ? openSaveLoadModal() : closeSaveLoadModal();
    } else if (e.key === 'h' || e.key === 'H') {
      recipeModal.classList.contains('hidden') ? openModal() : closeModal();
    } else if (e.key === 'Escape') {
      closeModal();
      closeSaveLoadModal();
    } else if (e.key === '[') {
      setBrushSize(brushRadius - 1);
    } else if (e.key === ']') {
      setBrushSize(brushRadius + 1);
    }
  });

  // メインループ (60FPS)
  let fpsFrames = 0;
  let fpsLastTime = performance.now();

  function tick(now) {
    // ドラッグし続けている間は静止カーソルでも粒子を出し続ける（雨や滝が作りやすい）
    if (isDrawing && pointerGridX >= 0 && pointerGridY >= 0) {
      const el = drawButton === 2 ? EL.EMPTY : selectedElement;
      sim.paint(pointerGridX, pointerGridY, brushRadius, el, brushShape);
    }

    if (!paused) {
      stepAccumulator += SPEEDS[speedIdx].mult;
      while (stepAccumulator >= 1) {
        sim.step();
        stepAccumulator -= 1;
      }
    }

    sim.render(ctx, canvas.width, canvas.height);
    renderCursorOverlay();

    // カーソル下の元素名表示（電子回路はON/OFFもリアルタイム表示）
    if (pointerGridX >= 0 && pointerGridY >= 0) {
      const cIdx = sim.idx(pointerGridX, pointerGridY);
      const cellId = sim.grid[cIdx];
      if (cellId === EL.EMPTY) {
        statHover.textContent = '空気';
      } else if (cellId === EL.CLONE) {
        const mem = sim.meta[cIdx];
        statHover.textContent =
          mem !== EL.EMPTY ? `クローン (${ELEMENT_BY_ID[mem].name})` : 'クローン (未記憶)';
      } else if (cellId === EL.MONITOR) {
        const mc = MONITOR_COLORS[sim.meta[cIdx] % MONITOR_COLORS.length];
        statHover.textContent = `モニター (${mc.name} / ${sim.power[cIdx] ? 'ON' : 'OFF'})`;
      } else if (cellId === EL.RGB_MONITOR) {
        const ch = sim.meta[cIdx] & 15;
        const RGB_NAMES = ['ON', '赤', '緑', '黄', '青', 'マゼンタ', 'シアン', '白'];
        const colLabel = sim.power[cIdx] ? RGB_NAMES[sim.rgbPower[cIdx] & 7] : 'OFF';
        statHover.textContent = `RGB画面 (${ch === 0 ? '有線' : 'ch' + ch} / ${colLabel})`;
      } else if (cellId === EL.COLOR_FILTER) {
        const fc = RGB_FILTER_COLORS.find((c) => c.bits === (sim.meta[cIdx] & 7));
        statHover.textContent = `RGBフィルター (${fc ? fc.name : 'R'} / ${sim.power[cIdx] ? 'ON' : 'OFF'})`;
      } else if (cellId === EL.WIRELESS_TX || cellId === EL.WIRELESS_RX) {
        const ch = sim.meta[cIdx] & 15;
        statHover.textContent = `${ELEMENT_BY_ID[cellId].name} (ch${ch} / ${sim.power[cIdx] ? 'ON' : 'OFF'})`;
      } else if (cellId === EL.DOOR) {
        statHover.textContent = `電子ドア (${sim.power[cIdx] ? '開' : '閉'})`;
      } else if (cellId === EL.BUZZER) {
        const n = BUZZER_NOTES[sim.meta[cIdx] & 7];
        statHover.textContent = `音階ブザー (♪${n ? n.name : 'ド'})`;
      } else if (cellId === EL.SWITCH) {
        statHover.textContent = `スイッチ (${(sim.meta[cIdx] & 1) ? 'ON ⚡' : 'OFF'})`;
      } else if (cellId === EL.BUTTON) {
        statHover.textContent = `プッシュボタン (${sim.life[cIdx] > 0 ? 'ON ⚡' : 'OFF'})`;
      } else if (cellId === EL.TEXT_DISPLAY) {
        const msg = sim.textMessages[sim.meta[cIdx] & 7] || '';
        statHover.textContent = `文字画面 ("${msg}")`;
      } else if (cellId === EL.DISPENSER) {
        const mem = sim.life[cIdx];
        const mName = mem > 0 && ELEMENT_BY_ID[mem] ? ELEMENT_BY_ID[mem].name : '未記憶';
        statHover.textContent = `電気射出機 (${mName} / ${sim.power[cIdx] ? 'ON' : 'OFF'})`;
      } else if (cellId === EL.SPONGE) {
        statHover.textContent = `スポンジ (吸収量: ${sim.life[cIdx]})`;
      } else if ((cellId >= EL.WIRE && cellId <= EL.BUTTON) || (cellId >= EL.GENERATOR && cellId <= EL.PISTON)) {
        statHover.textContent = `${ELEMENT_BY_ID[cellId].name} (${sim.power[cIdx] ? 'ON' : 'OFF'})`;
      } else {
        statHover.textContent = ELEMENT_BY_ID[cellId].name;
      }
    }

    // FPS＆粒子数更新 (0.4秒ごと)
    fpsFrames++;
    if (now - fpsLastTime >= 400) {
      const fps = Math.round((fpsFrames * 1000) / (now - fpsLastTime));
      statFps.textContent = String(fps);
      statParticles.textContent = sim.particleCount.toLocaleString();
      fpsFrames = 0;
      fpsLastTime = now;
    }

    requestAnimationFrame(tick);
  }

  // 初期化実行
  buildCategoryTabs();
  buildElementGrid();
  buildMonitorColorPalette();
  buildRgbFilterPalette();
  buildBuzzerNotes();
  buildTextSlotUI();
  buildRecipes();
  selectElement(EL.SAND);
  resizeCanvas();
  window.addEventListener('resize', resizeCanvas);
  window.addEventListener('orientationchange', () => setTimeout(resizeCanvas, 150));
  if (typeof ResizeObserver !== 'undefined') {
    new ResizeObserver(resizeCanvas).observe(canvasFrame);
  }

  // 最初から動きがあってワクワクするように「火山と海」プリセットをロード
  sim.loadPreset('volcano');
  showToast('🌋 火山と海のジオラマを読み込みました！自由に描いて遊ぼう');
  requestAnimationFrame(tick);
})(window);
