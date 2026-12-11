#!/usr/bin/env python3
"""Kreyvium, the 128-bit variant of Trivium of A. Canteaut, S. Carpov, C. Fontaine, T. Lepoint,
M. Naya-Plasencia, P. Paillier and R. Sirdey, "Stream ciphers: a practical solution for efficient
homomorphic-ciphertext compression", FSE 2016, LNCS 9783, pp. 313-333; IACR ePrint 2015/113,
Sec. 3.2 (the pseudo-code on p. 8 of the ePrint version).

The state is s[1..288] of the paper (s[0] unused); key and IV are the bit lists K_0..K_127 and
IV_0..IV_127. The key and IV registers K* and IV* follow the authors' reference implementation
(https://github.com/renaud1239/Kreyvium, commit fd6828f68711276c25f55e605935028f5e843f43,
kreyvium-ref.cpp): the bit K*_0 used in round i is K_{(i-1) mod 128}, and IV*_0 is
IV_{(i-1) mod 128}. Read literally, the ePrint pseudo-code loads K* in the opposite order
(K*_0 = K_127); with that order the reference test vector below does not match, so the order of
the reference implementation, which produced the published vector, is used.
"""

# The test vector of the reference implementation (kreyvium.dat, kreyvium.out at that commit):
# key 0101...01, IV 00010001...0001, the first 46 key-stream bits.
REF_KEY = [0, 1] * 64
REF_IV = [0, 0, 0, 1] * 32
REF_Z = [int(c) for c in "1000100110100011101101110000000011011001010001"]


def key_stream(key, iv, n):
    """The first n key-stream bits after the 4 * 288 initialisation rounds."""
    assert len(key) == 128 and len(iv) == 128
    s = [0] * 289
    s[1:94] = key[0:93]
    s[94:178] = iv[0:84]
    s[178:222] = iv[84:128]
    s[222:288] = [1] * 66
    s[288] = 0
    ks, ivs = list(key), list(iv)  # ks[0] = K*_0
    out = []
    for i in range(1, 4 * 288 + n + 1):
        t1 = s[66] ^ s[93]
        t2 = s[162] ^ s[177]
        t3 = s[243] ^ s[288] ^ ks[0]
        if i > 4 * 288:
            out.append(t1 ^ t2 ^ t3)
        t1 ^= (s[91] & s[92]) ^ s[171] ^ ivs[0]
        t2 ^= (s[175] & s[176]) ^ s[264]
        t3 ^= (s[286] & s[287]) ^ s[69]
        s[1:94] = [t3] + s[1:93]
        s[94:178] = [t1] + s[94:177]
        s[178:289] = [t2] + s[178:288]
        ks = ks[1:] + ks[:1]
        ivs = ivs[1:] + ivs[:1]
    return out


def _selftest():
    assert key_stream(REF_KEY, REF_IV, 46) == REF_Z
