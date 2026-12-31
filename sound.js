/**
 * プロシージャル効果音エンジン (Web Audio API)
 * 外部音声ファイル不要で爆発・燃焼・蒸発・雷・花火の音を軽量生成する
 */
(function (global) {
  'use strict';

  const SandboxApp = (global.SandboxApp = global.SandboxApp || {});

  class SoundEngine {
    constructor() {
      this.ctx = null;
      this.enabled = true;
      this.lastPlayed = {
        explosion: 0,
        fizz: 0,
        spark: 0,
        firework: 0,
        burn: 0,
        laser: 0,
        infect: 0,
        save: 0,
        click: 0,
        note: 0,
      };
      this.noiseBuffer = null;
    }

    // ユーザー操作後にAudioContextを初期化・再開する
    unlock() {
      if (!this.enabled) return;
      if (!this.ctx) {
        const AudioCtx = global.AudioContext || global.webkitAudioContext;
        if (!AudioCtx) return;
        this.ctx = new AudioCtx();
        this.noiseBuffer = this._createNoiseBuffer(this.ctx);
      }
      if (this.ctx.state === 'suspended') {
        this.ctx.resume().catch(() => {});
      }
    }

    setEnabled(flag) {
      this.enabled = !!flag;
      if (this.enabled) {
        this.unlock();
      }
    }

    _createNoiseBuffer(ctx) {
      const length = ctx.sampleRate * 1.2;
      const buffer = ctx.createBuffer(1, length, ctx.sampleRate);
      const data = buffer.getChannelData(0);
      for (let i = 0; i < length; i++) {
        data[i] = Math.random() * 2 - 1;
      }
      return buffer;
    }

    _canPlay(type, minGapMs) {
      if (!this.enabled || !this.ctx || this.ctx.state !== 'running') return false;
      const now = performance.now();
      if (now - this.lastPlayed[type] < minGapMs) return false;
      this.lastPlayed[type] = now;
      return true;
    }

    // 核プラズマ超爆発サウンド
    playNuke() {
      if (!this._canPlay('explosion', 120)) return;
      const t = this.ctx.currentTime;
      const dur = 1.05;
      const src = this.ctx.createBufferSource();
      src.buffer = this.noiseBuffer;

      const filter = this.ctx.createBiquadFilter();
      filter.type = 'lowpass';
      filter.frequency.setValueAtTime(680, t);
      filter.frequency.exponentialRampToValueAtTime(32, t + dur);

      const gain = this.ctx.createGain();
      gain.gain.setValueAtTime(0.32, t);
      gain.gain.exponentialRampToValueAtTime(0.001, t + dur);

      src.connect(filter);
      filter.connect(gain);
      gain.connect(this.ctx.destination);
      src.start(t);
      src.stop(t + dur);

      const osc = this.ctx.createOscillator();
      osc.type = 'sawtooth';
      osc.frequency.setValueAtTime(140, t);
      osc.frequency.exponentialRampToValueAtTime(22, t + dur);
      const og = this.ctx.createGain();
      og.gain.setValueAtTime(0.24, t);
      og.gain.exponentialRampToValueAtTime(0.001, t + dur);
      osc.connect(og);
      og.connect(this.ctx.destination);
      osc.start(t);
      osc.stop(t + dur);
    }

    // 爆発音（火薬・C4・メタンガス）
    playExplosion(strength = 1) {
      if (!this._canPlay('explosion', 75)) return;
      const t = this.ctx.currentTime;
      const dur = 0.25 + Math.min(strength, 2) * 0.22;

      // ノイズバースト
      const src = this.ctx.createBufferSource();
      src.buffer = this.noiseBuffer;

      const filter = this.ctx.createBiquadFilter();
      filter.type = 'lowpass';
      filter.frequency.setValueAtTime(320 + strength * 140, t);
      filter.frequency.exponentialRampToValueAtTime(45, t + dur);

      const gain = this.ctx.createGain();
      const vol = Math.min(0.28, 0.12 * strength);
      gain.gain.setValueAtTime(vol, t);
      gain.gain.exponentialRampToValueAtTime(0.001, t + dur);

      src.connect(filter);
      filter.connect(gain);
      gain.connect(this.ctx.destination);
      src.start(t);
      src.stop(t + dur);

      // 低音インパクト
      const osc = this.ctx.createOscillator();
      osc.type = 'triangle';
      osc.frequency.setValueAtTime(110, t);
      osc.frequency.exponentialRampToValueAtTime(28, t + dur * 0.7);
      const og = this.ctx.createGain();
      og.gain.setValueAtTime(vol * 0.9, t);
      og.gain.exponentialRampToValueAtTime(0.001, t + dur * 0.7);
      osc.connect(og);
      og.connect(this.ctx.destination);
      osc.start(t);
      osc.stop(t + dur * 0.7);
    }

    // シューッという蒸発・酸溶解音
    playFizz() {
      if (!this._canPlay('fizz', 90)) return;
      const t = this.ctx.currentTime;
      const dur = 0.12;
      const src = this.ctx.createBufferSource();
      src.buffer = this.noiseBuffer;

      const filter = this.ctx.createBiquadFilter();
      filter.type = 'bandpass';
      filter.frequency.setValueAtTime(2800 + Math.random() * 1400, t);
      filter.Q.value = 1.6;

      const gain = this.ctx.createGain();
      gain.gain.setValueAtTime(0.035, t);
      gain.gain.exponentialRampToValueAtTime(0.001, t + dur);

      src.connect(filter);
      filter.connect(gain);
      gain.connect(this.ctx.destination);
      src.start(t, Math.random() * 0.5, dur);
    }

    // バチッという電気・雷音
    playSpark() {
      if (!this._canPlay('spark', 60)) return;
      const t = this.ctx.currentTime;
      const osc = this.ctx.createOscillator();
      osc.type = 'sawtooth';
      osc.frequency.setValueAtTime(900 + Math.random() * 800, t);
      osc.frequency.exponentialRampToValueAtTime(180, t + 0.06);

      const gain = this.ctx.createGain();
      gain.gain.setValueAtTime(0.055, t);
      gain.gain.exponentialRampToValueAtTime(0.001, t + 0.06);

      osc.connect(gain);
      gain.connect(this.ctx.destination);
      osc.start(t);
      osc.stop(t + 0.06);
    }

    // 花火の破裂音
    playFirework() {
      if (!this._canPlay('firework', 65)) return;
      const t = this.ctx.currentTime;
      const dur = 0.24;
      const src = this.ctx.createBufferSource();
      src.buffer = this.noiseBuffer;

      const filter = this.ctx.createBiquadFilter();
      filter.type = 'highpass';
      filter.frequency.setValueAtTime(1100, t);
      filter.frequency.exponentialRampToValueAtTime(280, t + dur);

      const gain = this.ctx.createGain();
      gain.gain.setValueAtTime(0.11, t);
      gain.gain.exponentialRampToValueAtTime(0.001, t + dur);

      src.connect(filter);
      filter.connect(gain);
      gain.connect(this.ctx.destination);
      src.start(t);
      src.stop(t + dur);
    }

    // パチパチ燃焼音
    playBurn() {
      if (!this._canPlay('burn', 130)) return;
      const t = this.ctx.currentTime;
      const osc = this.ctx.createOscillator();
      osc.type = 'square';
      osc.frequency.setValueAtTime(180 + Math.random() * 240, t);
      const gain = this.ctx.createGain();
      gain.gain.setValueAtTime(0.015, t);
      gain.gain.exponentialRampToValueAtTime(0.001, t + 0.03);
      osc.connect(gain);
      gain.connect(this.ctx.destination);
      osc.start(t);
      osc.stop(t + 0.03);
    }

    // SFレーザー照射音
    playLaser() {
      if (!this._canPlay('laser', 140)) return;
      const t = this.ctx.currentTime;
      const osc = this.ctx.createOscillator();
      osc.type = 'sawtooth';
      osc.frequency.setValueAtTime(1400, t);
      osc.frequency.exponentialRampToValueAtTime(420, t + 0.07);
      const gain = this.ctx.createGain();
      gain.gain.setValueAtTime(0.025, t);
      gain.gain.exponentialRampToValueAtTime(0.001, t + 0.07);
      osc.connect(gain);
      gain.connect(this.ctx.destination);
      osc.start(t);
      osc.stop(t + 0.07);
    }

    // 感染・ゾンビ化音
    playInfect() {
      if (!this._canPlay('infect', 110)) return;
      const t = this.ctx.currentTime;
      const osc = this.ctx.createOscillator();
      osc.type = 'triangle';
      osc.frequency.setValueAtTime(240, t);
      osc.frequency.exponentialRampToValueAtTime(95, t + 0.14);
      const gain = this.ctx.createGain();
      gain.gain.setValueAtTime(0.055, t);
      gain.gain.exponentialRampToValueAtTime(0.001, t + 0.14);
      osc.connect(gain);
      gain.connect(this.ctx.destination);
      osc.start(t);
      osc.stop(t + 0.14);
    }

    // スイッチのクリック音（ONは高め、OFFは低め）
    playSwitch(isOn) {
      if (!this._canPlay('click', 40)) return;
      const t = this.ctx.currentTime;
      const osc = this.ctx.createOscillator();
      osc.type = 'triangle';
      osc.frequency.setValueAtTime(isOn ? 780 : 420, t);
      osc.frequency.exponentialRampToValueAtTime(isOn ? 1120 : 240, t + 0.045);
      const gain = this.ctx.createGain();
      gain.gain.setValueAtTime(0.08, t);
      gain.gain.exponentialRampToValueAtTime(0.001, t + 0.045);
      osc.connect(gain);
      gain.connect(this.ctx.destination);
      osc.start(t);
      osc.stop(t + 0.045);
    }

    // チップチューン音階ブザー（ドレミファソラシド♪）
    playNote(freq) {
      if (!this.enabled || !this.ctx || this.ctx.state !== 'running') return;
      const now = performance.now();
      if (now - this.lastPlayed.note < 35) return;
      this.lastPlayed.note = now;

      const t = this.ctx.currentTime;
      const osc = this.ctx.createOscillator();
      osc.type = 'square';
      osc.frequency.setValueAtTime(freq, t);

      const filter = this.ctx.createBiquadFilter();
      filter.type = 'lowpass';
      filter.frequency.setValueAtTime(2400, t);

      const gain = this.ctx.createGain();
      gain.gain.setValueAtTime(0.055, t);
      gain.gain.exponentialRampToValueAtTime(0.001, t + 0.19);

      osc.connect(filter);
      filter.connect(gain);
      gain.connect(this.ctx.destination);
      osc.start(t);
      osc.stop(t + 0.19);
    }

    // セーブ・ロード完了チャイム
    playSave() {
      if (!this._canPlay('save', 100)) return;
      const t = this.ctx.currentTime;
      [523.25, 659.25, 783.99].forEach((freq, idx) => {
        const osc = this.ctx.createOscillator();
        osc.type = 'sine';
        osc.frequency.setValueAtTime(freq, t + idx * 0.055);
        const gain = this.ctx.createGain();
        gain.gain.setValueAtTime(0.05, t + idx * 0.055);
        gain.gain.exponentialRampToValueAtTime(0.001, t + idx * 0.055 + 0.16);
        osc.connect(gain);
        gain.connect(this.ctx.destination);
        osc.start(t + idx * 0.055);
        osc.stop(t + idx * 0.055 + 0.16);
      });
    }
  }

  SandboxApp.SoundEngine = SoundEngine;
})(window);
