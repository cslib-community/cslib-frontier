#!/usr/bin/env python3
"""Reference model for the test bench of `ctr_drbg8.sv`: AES-256 (FIPS 197) and CTR_DRBG with
AES-256, no derivation function, no additional input (NIST SP 800-90A Rev. 1, Sec. 10.2.1).

The AES code checks itself against FIPS 197 (2001), Appendix A.3 (the expansion of the key
603deb10...) and Appendix C.3 (the AES-256 example), before printing anything.

Usage: ref_ctr_drbg.py  -- prints the expected outputs of the test bench's CTR_DRBG test as
Verilog `localparam`s.
"""

SBOX = []


def _xtime(a):
    a <<= 1
    return (a ^ 0x11B) if a & 0x100 else a


def _mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a = _xtime(a)
        b >>= 1
    return r


def _sbox():
    inv = [0] * 256
    for a in range(1, 256):
        for b in range(1, 256):
            if _mul(a, b) == 1:
                inv[a] = b
                break
    out = []
    for a in range(256):
        x = inv[a]
        y = x
        for k in range(1, 5):
            y ^= ((x << k) | (x >> (8 - k))) & 0xFF
        out.append(y ^ 0x63)
    return out


SBOX = _sbox()


def expand_key(key):
    """FIPS 197, KeyExpansion for Nk = 8: the words w[0..59] as 4-byte lists."""
    w = [list(key[4 * i:4 * i + 4]) for i in range(8)]
    rcon = 1
    for i in range(8, 60):
        temp = list(w[i - 1])
        if i % 8 == 0:
            temp = [SBOX[b] for b in temp[1:] + temp[:1]]
            temp[0] ^= rcon
            rcon = _xtime(rcon)
        elif i % 8 == 4:
            temp = [SBOX[b] for b in temp]
        w.append([a ^ b for a, b in zip(w[i - 8], temp)])
    return w


def encrypt(key, block):
    w = expand_key(key)
    s = [b ^ k for b, k in zip(block, sum(w[0:4], []))]
    for r in range(1, 15):
        s = [SBOX[b] for b in s]
        s = [s[(q % 4) + 4 * ((q // 4 + q % 4) % 4)] for q in range(16)]
        if r < 14:
            t = []
            for c in range(4):
                a = s[4 * c:4 * c + 4]
                t += [_mul(a[0], 2) ^ _mul(a[1], 3) ^ a[2] ^ a[3],
                      a[0] ^ _mul(a[1], 2) ^ _mul(a[2], 3) ^ a[3],
                      a[0] ^ a[1] ^ _mul(a[2], 2) ^ _mul(a[3], 3),
                      _mul(a[0], 3) ^ a[1] ^ a[2] ^ _mul(a[3], 2)]
            s = t
        s = [b ^ k for b, k in zip(s, sum(w[4 * r:4 * r + 4], []))]
    return s


def _selftest():
    key = bytes.fromhex("603deb1015ca71be2b73aef0857d7781"
                        "1f352c073b6108d72d9810a30914dff4")
    w = expand_key(key)
    assert bytes(w[8]).hex() == "9ba35411"
    assert bytes(w[59]).hex() == "706c631e"
    key = bytes(range(32))
    pt = bytes.fromhex("00112233445566778899aabbccddeeff")
    assert bytes(encrypt(key, pt)).hex() == "8ea2b7ca516745bfeafc49904b496089"


class CtrDrbg:
    """CTR_DRBG with AES-256, no derivation function (SP 800-90A Rev. 1, 10.2.1)."""

    def __init__(self, seed):
        self.key = bytes(32)
        self.v = bytes(16)
        self.update(seed)

    def _inc(self):
        self.v = ((int.from_bytes(self.v, "big") + 1) % (1 << 128)).to_bytes(16, "big")

    def update(self, provided):
        temp = b""
        for _ in range(3):
            self._inc()
            temp += bytes(encrypt(self.key, self.v))
        temp = bytes(a ^ b for a, b in zip(temp, provided))
        self.key, self.v = temp[:32], temp[32:]

    def generate(self):
        self._inc()
        out = bytes(encrypt(self.key, self.v))
        self.update(bytes(48))
        return out


def main():
    _selftest()
    d = CtrDrbg(bytes(range(48)))
    print("localparam [127:0] GEN1 = 128'h%s;" % d.generate().hex())
    print("localparam [127:0] GEN2 = 128'h%s;" % d.generate().hex())
    d.update(bytes(range(0x80, 0xB0)))
    print("localparam [127:0] GEN3 = 128'h%s;" % d.generate().hex())


if __name__ == "__main__":
    main()
