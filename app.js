'use strict';

(function () {
  /* =========================================================
     1. CẤU HÌNH DẠNG BÀI & YÊU CẦU TÍNH TOÁN
     ========================================================= */
  const CIPHER_CONFIG = {
    rsa: {
      tasks: [
        { id: 'find_d', label: 'Tìm khóa bí mật d' },
        { id: 'find_n', label: 'Tìm n' },
        { id: 'find_phi', label: 'Tìm φ(n)' },
        { id: 'find_public_key', label: 'Tìm khóa công khai (e, n)' },
        { id: 'encrypt', label: 'Mã hóa bản rõ' },
        { id: 'decrypt', label: 'Giải mã bản mã' }
      ],
      hint: 'Nhập các dữ liệu đề bài đã cho. Hệ thống tự động suy ra các đại lượng còn thiếu nếu đủ thông tin.'
    },
    hill: {
      tasks: [
        { id: 'encrypt', label: 'Mã hóa' },
        { id: 'decrypt', label: 'Giải mã' }
      ],
      hint: 'Nhập đủ 9 số nguyên cho ma trận khóa K (3×3) và văn bản tiếng Anh không dấu (A–Z).'
    },
    playfair: {
      tasks: [
        { id: 'encrypt', label: 'Mã hóa' },
        { id: 'decrypt', label: 'Giải mã' }
      ],
      hint: 'Bảng chữ cái 5×5 gộp I và J. Tự chèn X khi gặp cặp trùng hoặc số ký tự lẻ khi mã hóa.'
    },
    vigenere: {
      tasks: [
        { id: 'encrypt', label: 'Mã hóa' },
        { id: 'decrypt', label: 'Giải mã' }
      ],
      hint: 'Bỏ qua dấu cách và ký tự không phải chữ cái. Khóa được lặp lại tuần hoàn theo modulo 26.'
    },
    caesar: {
      tasks: [
        { id: 'encrypt', label: 'Mã hóa' },
        { id: 'decrypt', label: 'Giải mã' }
      ],
      hint: 'Hỗ trợ khóa dịch chuyển âm hoặc lớn hơn 26 (tự động chuẩn hóa theo modulo 26).'
    }
  };

  /* =========================================================
     2. KHỐI TOÁN HỌC RSA (CHỈ SỬ DỤNG BIGINT)
     ========================================================= */
  function modBigInt(a, m) {
    return ((a % m) + m) % m;
  }

  function gcdBigInt(a, b) {
    let x = a < 0n ? -a : a;
    let y = b < 0n ? -b : b;
    while (y !== 0n) {
      const temp = x % y;
      x = y;
      y = temp;
    }
    return x;
  }

  function extendedGcdBigInt(a, b) {
    let oldR = a;
    let r = b;
    let oldS = 1n;
    let s = 0n;
    let oldT = 0n;
    let t = 1n;

    while (r !== 0n) {
      const quotient = oldR / r;
      const nextR = oldR - quotient * r;
      oldR = r;
      r = nextR;

      const nextS = oldS - quotient * s;
      oldS = s;
      s = nextS;

      const nextT = oldT - quotient * t;
      oldT = t;
      t = nextT;
    }

    return { gcd: oldR, x: oldS, y: oldT };
  }

  function modInverseBigInt(a, m) {
    if (m <= 1n) {
      return null;
    }
    const normalizedA = modBigInt(a, m);
    const res = extendedGcdBigInt(normalizedA, m);
    if (res.gcd !== 1n) {
      return null;
    }
    return modBigInt(res.x, m);
  }

  function modPowBigInt(base, exp, mod) {
    if (mod === 1n) {
      return 0n;
    }
    let result = 1n;
    let b = modBigInt(base, mod);
    let e = exp;
    while (e > 0n) {
      if ((e & 1n) === 1n) {
        result = (result * b) % mod;
      }
      e >>= 1n;
      b = (b * b) % mod;
    }
    return result;
  }

  function isqrtBigInt(value) {
    if (value < 0n) {
      return null;
    }
    if (value < 2n) {
      return value;
    }
    let x0 = value;
    let x1 = (x0 + value / x0) >> 1n;
    while (x1 < x0) {
      x0 = x1;
      x1 = (x0 + value / x0) >> 1n;
    }
    return x0;
  }

  function isPrimeBigInt(n) {
    if (n < 2n) {
      return false;
    }
    const smallPrimes = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n];
    for (let i = 0; i < smallPrimes.length; i += 1) {
      const sp = smallPrimes[i];
      if (n === sp) {
        return true;
      }
      if (n % sp === 0n) {
        return false;
      }
    }

    let d = n - 1n;
    let s = 0n;
    while ((d & 1n) === 0n) {
      d >>= 1n;
      s += 1n;
    }

    for (let i = 0; i < smallPrimes.length; i += 1) {
      const a = smallPrimes[i];
      if (a >= n) {
        continue;
      }
      let x = modPowBigInt(a, d, n);
      if (x === 1n || x === n - 1n) {
        continue;
      }
      let composite = true;
      for (let r = 1n; r < s; r += 1n) {
        x = (x * x) % n;
        if (x === n - 1n) {
          composite = false;
          break;
        }
      }
      if (composite) {
        return false;
      }
    }
    return true;
  }

  function parseOptionalNonNegBigInt(raw, fieldName) {
    const trimmed = String(raw || '').trim();
    if (trimmed === '') {
      return null;
    }
    if (!/^\d+$/.test(trimmed)) {
      throw new Error('Giá trị ' + fieldName + ' phải là số nguyên không âm hợp lệ.');
    }
    return BigInt(trimmed);
  }

  function solveRSA(task, rawInputs) {
    let p = parseOptionalNonNegBigInt(rawInputs.p, 'p');
    let q = parseOptionalNonNegBigInt(rawInputs.q, 'q');
    let e = parseOptionalNonNegBigInt(rawInputs.e, 'e');
    let phi = parseOptionalNonNegBigInt(rawInputs.phi, 'φ(n)');
    let n = parseOptionalNonNegBigInt(rawInputs.n, 'n');
    let d = parseOptionalNonNegBigInt(rawInputs.d, 'd');
    const m = parseOptionalNonNegBigInt(rawInputs.m, 'bản rõ M');
    const c = parseOptionalNonNegBigInt(rawInputs.c, 'bản mã C');

    if (p !== null && !isPrimeBigInt(p)) {
      throw new Error('Giá trị p = ' + p.toString() + ' không phải là số nguyên tố.');
    }
    if (q !== null && !isPrimeBigInt(q)) {
      throw new Error('Giá trị q = ' + q.toString() + ' không phải là số nguyên tố.');
    }
    if (n !== null && n <= 1n) {
      throw new Error('Giá trị n phải lớn hơn 1.');
    }
    if (phi !== null && phi <= 0n) {
      throw new Error('Giá trị φ(n) phải là số nguyên dương.');
    }
    if (e !== null && e <= 0n) {
      throw new Error('Giá trị e phải là số nguyên dương.');
    }
    if (d !== null && d <= 0n) {
      throw new Error('Giá trị d phải là số nguyên dương.');
    }

    // Tự động suy luận các đại lượng còn thiếu & kiểm tra mâu thuẫn
    for (let iter = 0; iter < 5; iter += 1) {
      if (p !== null && q === null && n !== null) {
        if (n % p !== 0n) {
          throw new Error('Dữ liệu mâu thuẫn: n không chia hết cho p.');
        }
        const candQ = n / p;
        if (!isPrimeBigInt(candQ)) {
          throw new Error('Giá trị q = n / p không phải là số nguyên tố hợp lệ.');
        }
        q = candQ;
      }

      if (q !== null && p === null && n !== null) {
        if (n % q !== 0n) {
          throw new Error('Dữ liệu mâu thuẫn: n không chia hết cho q.');
        }
        const candP = n / q;
        if (!isPrimeBigInt(candP)) {
          throw new Error('Giá trị p = n / q không phải là số nguyên tố hợp lệ.');
        }
        p = candP;
      }

      if (p !== null && q === null && phi !== null) {
        const pm1 = p - 1n;
        if (phi % pm1 !== 0n) {
          throw new Error('Dữ liệu mâu thuẫn: φ(n) không chia hết cho (p − 1).');
        }
        const candQ = phi / pm1 + 1n;
        if (!isPrimeBigInt(candQ)) {
          throw new Error('Không tìm được số nguyên tố q hợp lệ từ p và φ(n).');
        }
        q = candQ;
      }

      if (q !== null && p === null && phi !== null) {
        const qm1 = q - 1n;
        if (phi % qm1 !== 0n) {
          throw new Error('Dữ liệu mâu thuẫn: φ(n) không chia hết cho (q − 1).');
        }
        const candP = phi / qm1 + 1n;
        if (!isPrimeBigInt(candP)) {
          throw new Error('Không tìm được số nguyên tố p hợp lệ từ q và φ(n).');
        }
        p = candP;
      }

      if (p === null && q === null && n !== null && phi !== null) {
        if (phi >= n) {
          throw new Error('Dữ liệu không hợp lệ: φ(n) phải nhỏ hơn n.');
        }
        const sumPQ = n - phi + 1n;
        const disc = sumPQ * sumPQ - 4n * n;
        if (disc > 0n) {
          const root = isqrtBigInt(disc);
          if (root !== null && root * root === disc && (sumPQ + root) % 2n === 0n) {
            const candP = (sumPQ - root) / 2n;
            const candQ = (sumPQ + root) / 2n;
            if (isPrimeBigInt(candP) && isPrimeBigInt(candQ) && candP !== candQ) {
              p = candP;
              q = candQ;
            }
          }
        }
      }

      if (p !== null && q !== null) {
        if (p === q) {
          throw new Error('Hai số nguyên tố p và q phải khác nhau.');
        }
        const calcN = p * q;
        const calcPhi = (p - 1n) * (q - 1n);

        if (n !== null && n !== calcN) {
          throw new Error('Dữ liệu mâu thuẫn: n đã nhập (' + n.toString() + ') không bằng p × q (' + calcN.toString() + ').');
        }
        if (phi !== null && phi !== calcPhi) {
          throw new Error('Dữ liệu mâu thuẫn: φ(n) đã nhập (' + phi.toString() + ') không bằng (p − 1) × (q − 1) (' + calcPhi.toString() + ').');
        }
        n = calcN;
        phi = calcPhi;
      }
    }

    if (n !== null && phi !== null && phi >= n) {
      throw new Error('Dữ liệu không hợp lệ: φ(n) phải nhỏ hơn n.');
    }

    if (e !== null && phi !== null) {
      if (e <= 1n || e >= phi) {
        throw new Error('Khóa công khai e phải thỏa mãn điều kiện 1 < e < φ(n).');
      }
      if (gcdBigInt(e, phi) !== 1n) {
        throw new Error('Không tồn tại nghịch đảo modulo d vì gcd(e, φ(n)) ≠ 1.');
      }
      const calcD = modInverseBigInt(e, phi);
      if (calcD === null) {
        throw new Error('Không tồn tại nghịch đảo modulo của e theo φ(n).');
      }
      if (d !== null && modBigInt(e * d, phi) !== 1n) {
        throw new Error('Dữ liệu mâu thuẫn: e × d mod φ(n) phải bằng 1.');
      }
      if (d === null) {
        d = calcD;
      }
    } else if (d !== null && phi !== null && e === null) {
      if (gcdBigInt(d, phi) !== 1n) {
        throw new Error('Không tồn tại khóa e vì gcd(d, φ(n)) ≠ 1.');
      }
      e = modInverseBigInt(d, phi);
    }

    switch (task) {
      case 'find_n':
        if (n === null) {
          throw new Error('Thiếu dữ liệu để tính n. Vui lòng nhập p và q (hoặc p và φ(n)).');
        }
        return 'n = ' + n.toString();

      case 'find_phi':
        if (phi === null) {
          throw new Error('Thiếu dữ liệu để tính φ(n). Vui lòng nhập p và q (hoặc p và n).');
        }
        return 'φ(n) = ' + phi.toString();

      case 'find_d':
        if (d === null) {
          throw new Error('Thiếu dữ liệu để tìm d. Vui lòng nhập e cùng với φ(n) (hoặc nhập p, q và e).');
        }
        return 'd = ' + d.toString();

      case 'find_public_key':
        if (e === null || n === null) {
          throw new Error('Thiếu dữ liệu để xác định khóa công khai (e, n). Vui lòng nhập e và n (hoặc p, q).');
        }
        if (e <= 1n) {
          throw new Error('Giá trị e phải lớn hơn 1.');
        }
        return '(e, n) = (' + e.toString() + ', ' + n.toString() + ')';

      case 'encrypt':
        if (m === null) {
          throw new Error('Vui lòng nhập bản rõ M (số nguyên không âm).');
        }
        if (e === null || n === null) {
          throw new Error('Thiếu dữ liệu để mã hóa RSA. Cần có M, e và n (hoặc p, q).');
        }
        if (m >= n) {
          throw new Error('Bản rõ M phải nhỏ hơn n (0 ≤ M < n).');
        }
        return 'C = ' + modPowBigInt(m, e, n).toString();

      case 'decrypt':
        if (c === null) {
          throw new Error('Vui lòng nhập bản mã C (số nguyên không âm).');
        }
        if (d === null || n === null) {
          throw new Error('Thiếu dữ liệu để giải mã RSA. Cần có C, d (hoặc e và p, q / φ(n)) và n.');
        }
        if (c >= n) {
          throw new Error('Bản mã C phải nhỏ hơn n (0 ≤ C < n).');
        }
        return 'M = ' + modPowBigInt(c, d, n).toString();

      default:
        throw new Error('Yêu cầu tính toán RSA không hợp lệ.');
    }
  }

  /* =========================================================
     3. KHỐI MẬT MÃ CỔ ĐIỂN (CHỈ SỬ DỤNG NUMBER — KHÔNG BIGINT)
     ========================================================= */
  function mod26(num) {
    const n = Number(num);
    return ((n % 26) + 26) % 26;
  }

  function modInverse26(value) {
    const a = mod26(value);
    for (let x = 1; x < 26; x += 1) {
      if ((a * x) % 26 === 1) {
        return x;
      }
    }
    return null;
  }

  function assertNoVietnameseDiacritics(str, fieldName) {
    if (/[À-ỹĐđ]/u.test(str)) {
      throw new Error(fieldName + ' chứa ký tự có dấu tiếng Việt. Vui lòng nhập chữ cái tiếng Anh không dấu (A–Z).');
    }
  }

  function extractEnglishLetters(raw, fieldName) {
    const text = String(raw || '').trim();
    if (text === '') {
      throw new Error('Vui lòng nhập ' + fieldName.toLowerCase() + '.');
    }
    assertNoVietnameseDiacritics(text, fieldName);
    const cleaned = text.toUpperCase().replace(/[^A-Z]/g, '');
    if (cleaned.length === 0) {
      throw new Error(fieldName + ' phải chứa ít nhất một chữ cái tiếng Anh (A–Z).');
    }
    return cleaned;
  }

  /* ----- B. HILL 3x3 ----- */
  function solveHill(task, matrixStrings, rawText) {
    const k = [
      [0, 0, 0],
      [0, 0, 0],
      [0, 0, 0]
    ];

    for (let r = 0; r < 3; r += 1) {
      for (let c = 0; c < 3; c += 1) {
        const idx = r * 3 + c;
        const valStr = String(matrixStrings[idx] || '').trim();
        const cellName = 'k' + (r + 1) + (c + 1);
        if (valStr === '') {
          throw new Error('Vui lòng nhập đầy đủ 9 phần tử của ma trận K (thiếu ' + cellName + ').');
        }
        if (!/^-?\d+$/.test(valStr)) {
          throw new Error('Phần tử ' + cellName + ' của ma trận K phải là số nguyên.');
        }
        const parsed = Number.parseInt(valStr, 10);
        if (!Number.isSafeInteger(parsed)) {
          throw new Error('Phần tử ' + cellName + ' quá lớn. Vui lòng nhập số nguyên hợp lệ.');
        }
        k[r][c] = parsed;
      }
    }

    const label = task === 'encrypt' ? 'Bản rõ' : 'Bản mã';
    let text = extractEnglishLetters(rawText, label);

    let activeMatrix = k;

    if (task === 'encrypt') {
      const rem = text.length % 3;
      if (rem !== 0) {
        text += 'X'.repeat(3 - rem);
      }
    } else if (task === 'decrypt') {
      if (text.length % 3 !== 0) {
        throw new Error('Độ dài bản mã Hill 3×3 phải chia hết cho 3 (hiện có ' + text.length + ' chữ cái).');
      }

      const det =
        k[0][0] * (k[1][1] * k[2][2] - k[1][2] * k[2][1]) -
        k[0][1] * (k[1][0] * k[2][2] - k[1][2] * k[2][0]) +
        k[0][2] * (k[1][0] * k[2][1] - k[1][1] * k[2][0]);

      const detMod = mod26(det);
      const detInv = modInverse26(detMod);

      if (detInv === null) {
        throw new Error('Định thức ma trận K theo modulo 26 bằng ' + detMod + ', không có nghịch đảo modulo 26 nên không thể giải mã.');
      }

      // Ma trận phụ hợp (chuyển vị của ma trận phần bù đại số)
      const c00 = +(k[1][1] * k[2][2] - k[1][2] * k[2][1]);
      const c01 = -(k[1][0] * k[2][2] - k[1][2] * k[2][0]);
      const c02 = +(k[1][0] * k[2][1] - k[1][1] * k[2][0]);

      const c10 = -(k[0][1] * k[2][2] - k[0][2] * k[2][1]);
      const c11 = +(k[0][0] * k[2][2] - k[0][2] * k[2][0]);
      const c12 = -(k[0][0] * k[2][1] - k[0][1] * k[2][0]);

      const c20 = +(k[0][1] * k[1][2] - k[0][2] * k[1][1]);
      const c21 = -(k[0][0] * k[1][2] - k[0][2] * k[1][0]);
      const c22 = +(k[0][0] * k[1][1] - k[0][1] * k[1][0]);

      const adj = [
        [c00, c10, c20],
        [c01, c11, c21],
        [c02, c12, c22]
      ];

      activeMatrix = [
        [mod26(detInv * adj[0][0]), mod26(detInv * adj[0][1]), mod26(detInv * adj[0][2])],
        [mod26(detInv * adj[1][0]), mod26(detInv * adj[1][1]), mod26(detInv * adj[1][2])],
        [mod26(detInv * adj[2][0]), mod26(detInv * adj[2][1]), mod26(detInv * adj[2][2])]
      ];
    } else {
      throw new Error('Yêu cầu Hill không hợp lệ.');
    }

    // Nhân vector cột: Y = M × X mod 26
    let output = '';
    for (let i = 0; i < text.length; i += 3) {
      const v0 = text.charCodeAt(i) - 65;
      const v1 = text.charCodeAt(i + 1) - 65;
      const v2 = text.charCodeAt(i + 2) - 65;

      const r0 = mod26(activeMatrix[0][0] * v0 + activeMatrix[0][1] * v1 + activeMatrix[0][2] * v2);
      const r1 = mod26(activeMatrix[1][0] * v0 + activeMatrix[1][1] * v1 + activeMatrix[1][2] * v2);
      const r2 = mod26(activeMatrix[2][0] * v0 + activeMatrix[2][1] * v1 + activeMatrix[2][2] * v2);

      output += String.fromCharCode(65 + r0, 65 + r1, 65 + r2);
    }

    return output;
  }

  /* ----- C. PLAYFAIR ----- */
  function buildPlayfairMatrix(rawKey) {
    const cleanKey = extractEnglishLetters(rawKey, 'Từ khóa').replace(/J/g, 'I');
    const alphabet = 'ABCDEFGHIKLMNOPQRSTUVWXYZ';
    const seen = Object.create(null);
    const flat = [];

    const combined = cleanKey + alphabet;
    for (let i = 0; i < combined.length; i += 1) {
      const ch = combined[i];
      if (!seen[ch]) {
        seen[ch] = true;
        flat.push(ch);
      }
    }

    const grid = [];
    const pos = Object.create(null);
    for (let r = 0; r < 5; r += 1) {
      const row = [];
      for (let c = 0; c < 5; c += 1) {
        const ch = flat[r * 5 + c];
        row.push(ch);
        pos[ch] = { r: r, c: c };
      }
      grid.push(row);
    }
    return { grid: grid, pos: pos };
  }

  function solvePlayfair(task, rawKey, rawText) {
    const table = buildPlayfairMatrix(rawKey);
    const label = task === 'encrypt' ? 'Bản rõ' : 'Bản mã';
    const text = extractEnglishLetters(rawText, label).replace(/J/g, 'I');
    const pairs = [];

    if (task === 'encrypt') {
      let i = 0;
      while (i < text.length) {
        const a = text[i];
        if (i + 1 >= text.length) {
          pairs.push([a, a === 'X' ? 'Q' : 'X']);
          i += 1;
        } else {
          const b = text[i + 1];
          if (a === b) {
            pairs.push([a, a === 'X' ? 'Q' : 'X']);
            i += 1;
          } else {
            pairs.push([a, b]);
            i += 2;
          }
        }
      }
    } else if (task === 'decrypt') {
      if (text.length % 2 !== 0) {
        throw new Error('Bản mã Playfair phải có số lượng chữ cái chẵn (hiện có ' + text.length + ' chữ cái).');
      }
      for (let i = 0; i < text.length; i += 2) {
        const a = text[i];
        const b = text[i + 1];
        if (a === b) {
          throw new Error('Bản mã Playfair không hợp lệ: tồn tại cặp hai chữ cái giống nhau (' + a + b + ').');
        }
        pairs.push([a, b]);
      }
    } else {
      throw new Error('Yêu cầu Playfair không hợp lệ.');
    }

    const step = task === 'encrypt' ? 1 : 4; // +1 hoặc -1 theo mod 5
    let output = '';

    for (let i = 0; i < pairs.length; i += 1) {
      const p1 = table.pos[pairs[i][0]];
      const p2 = table.pos[pairs[i][1]];

      if (p1.r === p2.r) {
        output += table.grid[p1.r][(p1.c + step) % 5];
        output += table.grid[p2.r][(p2.c + step) % 5];
      } else if (p1.c === p2.c) {
        output += table.grid[(p1.r + step) % 5][p1.c];
        output += table.grid[(p2.r + step) % 5][p2.c];
      } else {
        output += table.grid[p1.r][p2.c];
        output += table.grid[p2.r][p1.c];
      }
    }

    return output;
  }

  /* ----- D. VIGENÈRE (THUẦN KIỂU NUMBER) ----- */
  function solveVigenere(task, rawKey, rawText) {
    const cleanKey = extractEnglishLetters(rawKey, 'Từ khóa');
    const label = task === 'encrypt' ? 'Bản rõ' : 'Bản mã';
    const cleanText = extractEnglishLetters(rawText, label);

    let output = '';
    const keyLength = cleanKey.length;

    for (let i = 0; i < cleanText.length; i += 1) {
      const textVal = Number(cleanText.charCodeAt(i) - 65);
      const keyVal = Number(cleanKey.charCodeAt(i % keyLength) - 65);
      const resultVal = task === 'encrypt'
        ? mod26(textVal + keyVal)
        : mod26(textVal - keyVal);

      output += String.fromCharCode(65 + resultVal);
    }

    return output;
  }

  /* ----- E. CAESAR ----- */
  function normalizeCaesarKey(rawKey) {
    const trimmed = String(rawKey || '').trim();
    if (trimmed === '') {
      throw new Error('Vui lòng nhập khóa dịch chuyển k.');
    }
    if (!/^-?\d+$/.test(trimmed)) {
      throw new Error('Khóa dịch chuyển k phải là số nguyên (VD: 3, -5, 29).');
    }
    // Hỗ trợ cả số âm và số cực lớn nhưng trả về thuần kiểu Number trong [0..25]
    const reduced = ((BigInt(trimmed) % 26n) + 26n) % 26n;
    return Number(reduced);
  }

  function solveCaesar(task, rawKey, rawText) {
    const shift = normalizeCaesarKey(rawKey);
    const label = task === 'encrypt' ? 'Bản rõ' : 'Bản mã';
    const raw = String(rawText || '').trim();
    if (raw === '') {
      throw new Error('Vui lòng nhập ' + label.toLowerCase() + '.');
    }
    assertNoVietnameseDiacritics(raw, label);

    const upper = raw.toUpperCase();
    let letterCount = 0;
    let output = '';

    for (let i = 0; i < upper.length; i += 1) {
      const code = upper.charCodeAt(i);
      if (code >= 65 && code <= 90) {
        letterCount += 1;
        const val = code - 65;
        const outVal = task === 'encrypt'
          ? mod26(val + shift)
          : mod26(val - shift);
        output += String.fromCharCode(65 + outVal);
      } else {
        output += upper[i];
      }
    }

    if (letterCount === 0) {
      throw new Error(label + ' phải chứa ít nhất một chữ cái tiếng Anh (A–Z).');
    }

    return output;
  }

  /* =========================================================
     4. ĐIỀU KHIỂN GIAO DIỆN & TƯƠNG TÁC NGƯỜI DÙNG
     ========================================================= */
  const state = {
    cipher: 'rsa',
    task: 'find_d',
    lastAnswer: ''
  };

  const form = document.getElementById('crypto-form');
  const cipherSelector = document.getElementById('cipher-selector');
  const taskSelector = document.getElementById('task-selector');
  const inputHint = document.getElementById('input-hint');
  const resetBtn = document.getElementById('reset-btn');
  const copyBtn = document.getElementById('copy-btn');
  const resultBox = document.getElementById('result-box');
  const resultSection = document.getElementById('result-section');
  const offlineBadge = document.getElementById('offline-badge');

  const panels = {
    rsa: document.getElementById('panel-rsa'),
    hill: document.getElementById('panel-hill'),
    playfair: document.getElementById('panel-playfair'),
    vigenere: document.getElementById('panel-vigenere'),
    caesar: document.getElementById('panel-caesar')
  };

  const rsaMWrap = document.getElementById('rsa-m-wrap');
  const rsaCWrap = document.getElementById('rsa-c-wrap');

  function clearResult() {
    state.lastAnswer = '';
    copyBtn.classList.add('hidden');
    copyBtn.textContent = 'Sao chép';
    resultBox.className = 'result-box is-empty';
    resultBox.innerHTML = '<span class="result-placeholder">Nhập dữ liệu và nhấn CHẠY TÍNH TOÁN để xem đáp án.</span>';
  }

  function showAnswer(text) {
    state.lastAnswer = text;
    resultBox.className = 'result-box is-success';
    resultBox.textContent = text;
    copyBtn.textContent = 'Sao chép';
    copyBtn.classList.remove('hidden');
  }

  function showError(message) {
    state.lastAnswer = '';
    copyBtn.classList.add('hidden');
    resultBox.className = 'result-box is-error';
    resultBox.textContent = 'Lỗi: ' + message;
  }

  function updateDynamicLabels() {
    if (state.cipher === 'rsa') {
      rsaMWrap.classList.toggle('hidden', state.task !== 'encrypt');
      rsaCWrap.classList.toggle('hidden', state.task !== 'decrypt');
      return;
    }

    const isEncrypt = state.task === 'encrypt';
    const textLabel = isEncrypt ? 'Bản rõ' : 'Bản mã';

    if (state.cipher === 'hill') {
      document.getElementById('hill-text-label').textContent = textLabel;
      document.getElementById('hill-text').placeholder = isEncrypt ? 'VD: ACT' : 'VD: POH';
    } else if (state.cipher === 'playfair') {
      document.getElementById('playfair-text-label').textContent = textLabel;
      document.getElementById('playfair-text').placeholder = isEncrypt ? 'VD: INSTRUMENTS' : 'VD: GATLMZCLRQXA';
    } else if (state.cipher === 'vigenere') {
      document.getElementById('vigenere-text-label').textContent = textLabel;
      document.getElementById('vigenere-text').placeholder = isEncrypt ? 'VD: HELLO WORLD' : 'VD: HQLXOIODLP';
    } else if (state.cipher === 'caesar') {
      document.getElementById('caesar-text-label').textContent = textLabel;
      document.getElementById('caesar-text').placeholder = isEncrypt ? 'VD: ABC' : 'VD: DEF';
    }
  }

  function renderTasks() {
    const config = CIPHER_CONFIG[state.cipher];
    taskSelector.innerHTML = '';

    for (let i = 0; i < config.tasks.length; i += 1) {
      const taskItem = config.tasks[i];
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'task-btn' + (taskItem.id === state.task ? ' active' : '');
      btn.dataset.task = taskItem.id;
      btn.setAttribute('role', 'radio');
      btn.setAttribute('aria-checked', taskItem.id === state.task ? 'true' : 'false');
      btn.textContent = taskItem.label;
      taskSelector.appendChild(btn);
    }

    inputHint.textContent = config.hint;
    updateDynamicLabels();
  }

  function selectCipher(cipherId) {
    if (!CIPHER_CONFIG[cipherId]) {
      return;
    }
    state.cipher = cipherId;
    state.task = CIPHER_CONFIG[cipherId].tasks[0].id;

    const cipherButtons = cipherSelector.querySelectorAll('.choice-btn');
    for (let i = 0; i < cipherButtons.length; i += 1) {
      const btn = cipherButtons[i];
      const active = btn.dataset.cipher === cipherId;
      btn.classList.toggle('active', active);
      btn.setAttribute('aria-checked', active ? 'true' : 'false');
    }

    const panelKeys = Object.keys(panels);
    for (let i = 0; i < panelKeys.length; i += 1) {
      const key = panelKeys[i];
      panels[key].classList.toggle('hidden', key !== cipherId);
    }

    renderTasks();
    clearResult();
  }

  function selectTask(taskId) {
    state.task = taskId;
    const taskButtons = taskSelector.querySelectorAll('.task-btn');
    for (let i = 0; i < taskButtons.length; i += 1) {
      const btn = taskButtons[i];
      const active = btn.dataset.task === taskId;
      btn.classList.toggle('active', active);
      btn.setAttribute('aria-checked', active ? 'true' : 'false');
    }
    updateDynamicLabels();
    clearResult();
  }

  function runCalculation() {
    try {
      let answer = '';

      if (state.cipher === 'rsa') {
        answer = solveRSA(state.task, {
          p: document.getElementById('rsa-p').value,
          q: document.getElementById('rsa-q').value,
          e: document.getElementById('rsa-e').value,
          phi: document.getElementById('rsa-phi').value,
          n: document.getElementById('rsa-n').value,
          d: document.getElementById('rsa-d').value,
          m: document.getElementById('rsa-m').value,
          c: document.getElementById('rsa-c').value
        });
      } else if (state.cipher === 'hill') {
        const ids = [
          'hill-k11', 'hill-k12', 'hill-k13',
          'hill-k21', 'hill-k22', 'hill-k23',
          'hill-k31', 'hill-k32', 'hill-k33'
        ];
        const matrixValues = ids.map(function (id) {
          return document.getElementById(id).value;
        });
        answer = solveHill(state.task, matrixValues, document.getElementById('hill-text').value);
      } else if (state.cipher === 'playfair') {
        answer = solvePlayfair(
          state.task,
          document.getElementById('playfair-key').value,
          document.getElementById('playfair-text').value
        );
      } else if (state.cipher === 'vigenere') {
        answer = solveVigenere(
          state.task,
          document.getElementById('vigenere-key').value,
          document.getElementById('vigenere-text').value
        );
      } else if (state.cipher === 'caesar') {
        answer = solveCaesar(
          state.task,
          document.getElementById('caesar-key').value,
          document.getElementById('caesar-text').value
        );
      }

      showAnswer(answer);
      resultSection.scrollIntoView({ behavior: 'smooth', block: 'nearest' });
    } catch (err) {
      showError(err && err.message ? err.message : 'Đã xảy ra lỗi không xác định. Vui lòng kiểm tra lại dữ liệu.');
      resultSection.scrollIntoView({ behavior: 'smooth', block: 'nearest' });
    }
  }

  cipherSelector.addEventListener('click', function (event) {
    const btn = event.target.closest('.choice-btn');
    if (btn && btn.dataset.cipher) {
      selectCipher(btn.dataset.cipher);
    }
  });

  taskSelector.addEventListener('click', function (event) {
    const btn = event.target.closest('.task-btn');
    if (btn && btn.dataset.task) {
      selectTask(btn.dataset.task);
    }
  });

  form.addEventListener('submit', function (event) {
    event.preventDefault();
    runCalculation();
  });

  resetBtn.addEventListener('click', function () {
    const activePanel = panels[state.cipher];
    const inputs = activePanel.querySelectorAll('input, textarea');
    for (let i = 0; i < inputs.length; i += 1) {
      inputs[i].value = '';
    }
    clearResult();
  });

  copyBtn.addEventListener('click', function () {
    if (!state.lastAnswer) {
      return;
    }
    if (navigator.clipboard && typeof navigator.clipboard.writeText === 'function') {
      navigator.clipboard.writeText(state.lastAnswer).then(function () {
        copyBtn.textContent = 'Đã chép';
        setTimeout(function () {
          copyBtn.textContent = 'Sao chép';
        }, 1600);
      }).catch(function () {
        fallbackCopy(state.lastAnswer);
      });
    } else {
      fallbackCopy(state.lastAnswer);
    }
  });

  function fallbackCopy(text) {
    const ta = document.createElement('textarea');
    ta.value = text;
    ta.style.position = 'fixed';
    ta.style.opacity = '0';
    document.body.appendChild(ta);
    ta.focus();
    ta.select();
    try {
      document.execCommand('copy');
      copyBtn.textContent = 'Đã chép';
      setTimeout(function () {
        copyBtn.textContent = 'Sao chép';
      }, 1600);
    } catch (e) {
      // Bỏ qua nếu trình duyệt chặn copy tự động
    }
    document.body.removeChild(ta);
  }

  /* =========================================================
     5. HỖ TRỢ OFFLINE & ĐĂNG KÝ SERVICE WORKER
     ========================================================= */
  function updateConnectionStatus() {
    if (navigator.onLine) {
      offlineBadge.textContent = 'Sẵn sàng';
      offlineBadge.classList.remove('is-offline');
    } else {
      offlineBadge.textContent = 'Offline';
      offlineBadge.classList.add('is-offline');
    }
  }

  window.addEventListener('online', updateConnectionStatus);
  window.addEventListener('offline', updateConnectionStatus);
  updateConnectionStatus();

  if ('serviceWorker' in navigator) {
    window.addEventListener('load', function () {
      navigator.serviceWorker.register('./sw.js').then(function () {
        if (navigator.onLine) {
          offlineBadge.textContent = 'Hỗ trợ Offline';
          offlineBadge.classList.add('is-offline');
        }
      }).catch(function () {
        // Không làm gián đoạn ứng dụng nếu mở trực tiếp bằng file://
      });
    });
  }

  // Khởi tạo trạng thái mặc định
  selectCipher('rsa');
})();
