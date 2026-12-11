/*!
 * Offline QR Code encoder (byte mode, ECC L/M/Q/H, versions 1-10).
 * Self-contained, no external dependencies, no network access.
 * Usage:  var qr = QRCode.create("hello", "M");   // qr.size, qr.get(x, y) -> true if dark
 *         var svg = QRCode.toSvg("hello", "M");   // <svg viewBox="0 0 N N">...</svg>
 */
(function (root) {
  'use strict';

  // Reed-Solomon / capacity tables (index = version 1..10, index 0 unused)
  var ECC_PER_BLOCK = {
    L: [-1, 7, 10, 15, 20, 26, 18, 20, 24, 30, 18],
    M: [-1, 10, 16, 26, 18, 24, 16, 18, 22, 22, 26],
    Q: [-1, 13, 22, 18, 26, 18, 24, 18, 22, 20, 24],
    H: [-1, 17, 28, 22, 16, 22, 28, 26, 26, 24, 28]
  };
  var NUM_BLOCKS = {
    L: [-1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 4],
    M: [-1, 1, 1, 1, 2, 2, 4, 4, 4, 5, 5],
    Q: [-1, 1, 1, 2, 2, 4, 4, 6, 6, 8, 8],
    H: [-1, 1, 1, 2, 4, 4, 4, 5, 6, 8, 8]
  };
  var FORMAT_BITS = { L: 1, M: 0, Q: 3, H: 2 };
  var MAX_VERSION = 10;

  function getBit(x, i) { return ((x >>> i) & 1) !== 0; }

  function numRawDataModules(ver) {
    var r = (16 * ver + 128) * ver + 64;
    if (ver >= 2) {
      var na = Math.floor(ver / 7) + 2;
      r -= (25 * na - 10) * na - 55;
      if (ver >= 7) r -= 36;
    }
    return r;
  }
  function numDataCodewords(ver, ecl) {
    return Math.floor(numRawDataModules(ver) / 8) - ECC_PER_BLOCK[ecl][ver] * NUM_BLOCKS[ecl][ver];
  }

  // ---- Reed-Solomon over GF(256) (poly 0x11D) ----
  function rsMultiply(x, y) {
    var z = 0;
    for (var i = 7; i >= 0; i--) {
      z = (z << 1) ^ ((z >>> 7) * 0x11D);
      z ^= ((y >>> i) & 1) * x;
    }
    return z;
  }
  function rsDivisor(degree) {
    var result = [];
    for (var i = 0; i < degree - 1; i++) result.push(0);
    result.push(1);
    var root = 1;
    for (var i2 = 0; i2 < degree; i2++) {
      for (var j = 0; j < result.length; j++) {
        result[j] = rsMultiply(result[j], root);
        if (j + 1 < result.length) result[j] ^= result[j + 1];
      }
      root = rsMultiply(root, 0x02);
    }
    return result;
  }
  function rsRemainder(data, divisor) {
    var result = divisor.map(function () { return 0; });
    data.forEach(function (b) {
      var factor = b ^ result.shift();
      result.push(0);
      divisor.forEach(function (coef, i) { result[i] ^= rsMultiply(coef, factor); });
    });
    return result;
  }

  function utf8Bytes(text) {
    var s = unescape(encodeURIComponent(text)), out = [];
    for (var i = 0; i < s.length; i++) out.push(s.charCodeAt(i));
    return out;
  }

  // ---- Build data codewords (byte mode) ----
  function buildCodewords(bytes, ecl) {
    var ver, bits = [];
    function append(val, len) { for (var i = len - 1; i >= 0; i--) bits.push((val >>> i) & 1); }
    for (ver = 1; ver <= MAX_VERSION; ver++) {
      var ccBits = ver <= 9 ? 8 : 16;
      var need = 4 + ccBits + bytes.length * 8;
      if (need <= numDataCodewords(ver, ecl) * 8) break;
    }
    if (ver > MAX_VERSION) throw new Error('QR data too long (' + bytes.length + ' bytes)');
    append(0x4, 4);
    append(bytes.length, ver <= 9 ? 8 : 16);
    bytes.forEach(function (b) { append(b, 8); });
    var cap = numDataCodewords(ver, ecl) * 8;
    append(0, Math.min(4, cap - bits.length));
    append(0, (8 - bits.length % 8) % 8);
    for (var pad = 0xEC; bits.length < cap; pad ^= 0xEC ^ 0x11) append(pad, 8);
    var data = [];
    for (var i = 0; i < bits.length; i += 8) {
      var v = 0;
      for (var k = 0; k < 8; k++) v = (v << 1) | bits[i + k];
      data.push(v);
    }
    return { ver: ver, data: data };
  }

  function addEccAndInterleave(data, ver, ecl) {
    var numBlocks = NUM_BLOCKS[ecl][ver], blockEccLen = ECC_PER_BLOCK[ecl][ver];
    var rawCodewords = Math.floor(numRawDataModules(ver) / 8);
    var numShort = numBlocks - rawCodewords % numBlocks;
    var shortLen = Math.floor(rawCodewords / numBlocks);
    var blocks = [], div = rsDivisor(blockEccLen);
    for (var i = 0, k = 0; i < numBlocks; i++) {
      var dat = data.slice(k, k + shortLen - blockEccLen + (i < numShort ? 0 : 1));
      k += dat.length;
      var ecc = rsRemainder(dat, div);
      if (i < numShort) dat.push(0);
      blocks.push(dat.concat(ecc));
    }
    var result = [];
    for (var c = 0; c < blocks[0].length; c++) {
      for (var j = 0; j < blocks.length; j++) {
        if (c !== shortLen - blockEccLen || j >= numShort) result.push(blocks[j][c]);
      }
    }
    return result;
  }

  // ---- Matrix construction ----
  function Matrix(ver, ecl) {
    this.ver = ver; this.ecl = ecl;
    this.size = ver * 4 + 17;
    this.m = []; this.fn = [];
    for (var y = 0; y < this.size; y++) {
      var r = [], f = [];
      for (var x = 0; x < this.size; x++) { r.push(false); f.push(false); }
      this.m.push(r); this.fn.push(f);
    }
  }
  Matrix.prototype.setFn = function (x, y, dark) {
    this.m[y][x] = dark; this.fn[y][x] = true;
  };
  Matrix.prototype.drawFunctionPatterns = function () {
    var size = this.size, i;
    for (i = 0; i < size; i++) { this.setFn(6, i, i % 2 === 0); this.setFn(i, 6, i % 2 === 0); }
    this.drawFinder(3, 3); this.drawFinder(size - 4, 3); this.drawFinder(3, size - 4);
    var pos = this.alignPositions(), n = pos.length;
    for (i = 0; i < n; i++) {
      for (var j = 0; j < n; j++) {
        if (!((i === 0 && j === 0) || (i === 0 && j === n - 1) || (i === n - 1 && j === 0)))
          this.drawAlign(pos[i], pos[j]);
      }
    }
    this.drawFormat(0);
    this.drawVersion();
  };
  Matrix.prototype.alignPositions = function () {
    var ver = this.ver;
    if (ver === 1) return [];
    var n = Math.floor(ver / 7) + 2;
    var step = (ver === 32) ? 26 : Math.ceil((ver * 4 + 4) / (n * 2 - 2)) * 2;
    var res = [6];
    for (var pos = this.size - 7; res.length < n; pos -= step) res.splice(1, 0, pos);
    return res;
  };
  Matrix.prototype.drawFinder = function (cx, cy) {
    for (var dy = -4; dy <= 4; dy++) {
      for (var dx = -4; dx <= 4; dx++) {
        var dist = Math.max(Math.abs(dx), Math.abs(dy)), x = cx + dx, y = cy + dy;
        if (x >= 0 && x < this.size && y >= 0 && y < this.size) this.setFn(x, y, dist !== 2 && dist !== 4);
      }
    }
  };
  Matrix.prototype.drawAlign = function (cx, cy) {
    for (var dy = -2; dy <= 2; dy++)
      for (var dx = -2; dx <= 2; dx++)
        this.setFn(cx + dx, cy + dy, Math.max(Math.abs(dx), Math.abs(dy)) !== 1);
  };
  Matrix.prototype.drawFormat = function (mask) {
    var data = (FORMAT_BITS[this.ecl] << 3) | mask, rem = data, i;
    for (i = 0; i < 10; i++) rem = (rem << 1) ^ ((rem >>> 9) * 0x537);
    var bits = ((data << 10) | rem) ^ 0x5412, size = this.size;
    for (i = 0; i <= 5; i++) this.setFn(8, i, getBit(bits, i));
    this.setFn(8, 7, getBit(bits, 6)); this.setFn(8, 8, getBit(bits, 7)); this.setFn(7, 8, getBit(bits, 8));
    for (i = 9; i < 15; i++) this.setFn(14 - i, 8, getBit(bits, i));
    for (i = 0; i < 8; i++) this.setFn(size - 1 - i, 8, getBit(bits, i));
    for (i = 8; i < 15; i++) this.setFn(8, size - 15 + i, getBit(bits, i));
    this.setFn(8, size - 8, true);
  };
  Matrix.prototype.drawVersion = function () {
    if (this.ver < 7) return;
    var rem = this.ver, i;
    for (i = 0; i < 12; i++) rem = (rem << 1) ^ ((rem >>> 11) * 0x1F25);
    var bits = (this.ver << 12) | rem;
    for (i = 0; i < 18; i++) {
      var bit = getBit(bits, i), a = this.size - 11 + i % 3, b = Math.floor(i / 3);
      this.setFn(a, b, bit); this.setFn(b, a, bit);
    }
  };
  Matrix.prototype.drawCodewords = function (data) {
    var size = this.size, i = 0;
    for (var right = size - 1; right >= 1; right -= 2) {
      if (right === 6) right = 5;
      for (var vert = 0; vert < size; vert++) {
        for (var j = 0; j < 2; j++) {
          var x = right - j, upward = ((right + 1) & 2) === 0, y = upward ? size - 1 - vert : vert;
          if (!this.fn[y][x] && i < data.length * 8) { this.m[y][x] = getBit(data[i >>> 3], 7 - (i & 7)); i++; }
        }
      }
    }
  };
  Matrix.prototype.applyMask = function (mask) {
    for (var y = 0; y < this.size; y++) {
      for (var x = 0; x < this.size; x++) {
        var inv;
        switch (mask) {
          case 0: inv = (x + y) % 2 === 0; break;
          case 1: inv = y % 2 === 0; break;
          case 2: inv = x % 3 === 0; break;
          case 3: inv = (x + y) % 3 === 0; break;
          case 4: inv = (Math.floor(x / 3) + Math.floor(y / 2)) % 2 === 0; break;
          case 5: inv = x * y % 2 + x * y % 3 === 0; break;
          case 6: inv = (x * y % 2 + x * y % 3) % 2 === 0; break;
          default: inv = ((x + y) % 2 + x * y % 3) % 2 === 0;
        }
        if (!this.fn[y][x] && inv) this.m[y][x] = !this.m[y][x];
      }
    }
  };
  // Penalty score (rules N1..N4 of the QR specification)
  Matrix.prototype.penalty = function () {
    var size = this.size, m = this.m, score = 0, x, y, k;
    function lineScore(line) {
      var s = 0, run = 1;
      for (var i = 1; i <= line.length; i++) {
        if (i < line.length && line[i] === line[i - 1]) run++;
        else { if (run >= 5) s += 3 + (run - 5); run = 1; }
      }
      var str = line.map(function (b) { return b ? '1' : '0'; }).join('');
      var p1 = '10111010000', p2 = '00001011101', idx = -1;
      while ((idx = str.indexOf(p1, idx + 1)) !== -1) s += 40;
      idx = -1;
      while ((idx = str.indexOf(p2, idx + 1)) !== -1) s += 40;
      return s;
    }
    for (y = 0; y < size; y++) score += lineScore(m[y]);
    for (x = 0; x < size; x++) { var col = []; for (y = 0; y < size; y++) col.push(m[y][x]); score += lineScore(col); }
    for (y = 0; y < size - 1; y++)
      for (x = 0; x < size - 1; x++)
        if (m[y][x] === m[y][x + 1] && m[y][x] === m[y + 1][x] && m[y][x] === m[y + 1][x + 1]) score += 3;
    var dark = 0;
    for (y = 0; y < size; y++) for (x = 0; x < size; x++) if (m[y][x]) dark++;
    var total = size * size;
    k = Math.ceil(Math.abs(dark * 20 - total * 10) / total) - 1;
    score += Math.max(0, k) * 10;
    return score;
  };

  function create(text, ecl) {
    ecl = ecl || 'M';
    if (!ECC_PER_BLOCK[ecl]) throw new Error('Bad ECC level');
    var cw = buildCodewords(utf8Bytes(String(text)), ecl);
    var all = addEccAndInterleave(cw.data, cw.ver, ecl);
    var mx = new Matrix(cw.ver, ecl);
    mx.drawFunctionPatterns();
    mx.drawCodewords(all);
    var best = 0, bestScore = Infinity;
    for (var mask = 0; mask < 8; mask++) {
      mx.applyMask(mask); mx.drawFormat(mask);
      var p = mx.penalty();
      if (p < bestScore) { bestScore = p; best = mask; }
      mx.applyMask(mask);
    }
    mx.applyMask(best); mx.drawFormat(best);
    return {
      version: cw.ver, size: mx.size, mask: best,
      get: function (x, y) { return mx.m[y][x]; },
      matrix: mx.m
    };
  }

  // Vector output: one <path> with every dark module as a 1x1 square (crisp when printed).
  function toSvg(text, ecl, opts) {
    opts = opts || {};
    var qr = create(text, ecl), n = qr.size, d = [];
    for (var y = 0; y < n; y++) {
      var x = 0;
      while (x < n) {
        if (qr.get(x, y)) {
          var x0 = x;
          while (x < n && qr.get(x, y)) x++;
          d.push('M' + x0 + ' ' + y + 'h' + (x - x0) + 'v1h-' + (x - x0) + 'z');
        } else x++;
      }
    }
    return '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ' + n + ' ' + n + '"' +
      ' width="' + (opts.width || '100%') + '" height="' + (opts.height || '100%') + '"' +
      ' shape-rendering="crispEdges" preserveAspectRatio="xMidYMid meet">' +
      '<rect width="' + n + '" height="' + n + '" fill="#fff"/>' +
      '<path d="' + d.join('') + '" fill="#000"/></svg>';
  }

  var api = { create: create, toSvg: toSvg };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.QRCode = api;
})(typeof window !== 'undefined' ? window : this);
