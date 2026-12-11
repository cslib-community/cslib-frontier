#!/usr/bin/env python3
"""Expected values for the test benches of ctr_drbg8_dom (written as Verilog to stdout).

- GEN1..GEN3 and the AES-256 model: tools/hw/ctr-drbg8/ref_ctr_drbg.py (which checks itself
  against FIPS 197 A.3 and C.3 before anything is printed).
- The NIST CAVP vectors of cavp_aes256.vh are checked against that model here.
- XK/XV/XC: AES-256(K, V + 1) for V with long carries (including the 2^128 wrap) and random V.
- Kreyvium: kreyvium_ref.py (checked against the reference implementation's test vector);
  KB[32 j + k] are the key (k < 16) and IV (k >= 16) bytes of pair j (byte k bit b is key bit
  8k+b, IV bit 8(k-16)+b), KZ[j] bit 8c+b is the key-stream bit z_{8c+b+1}. Pair 0 is the
  reference implementation's test vector, pair 1 random.
Usage: gen_expected.py  (run from any directory; reads its siblings)
"""
import random
import re
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "ctr-drbg8"))
sys.path.insert(0, str(here))
import ref_ctr_drbg as R  # noqa: E402
import kreyvium_ref as K  # noqa: E402

R._selftest()
K._selftest()

# NIST CAVP vectors: the include file must agree with the model
cavp = re.findall(r"CK\[\d+\] = 256'h([0-9a-f]+); CP\[\d+\] = 128'h([0-9a-f]+); "
                  r"CC\[\d+\] = 128'h([0-9a-f]+);", (here / "cavp_aes256.vh").read_text())
assert len(cavp) == 37
for k, p, c in cavp:
    assert bytes(R.encrypt(bytes.fromhex(k), bytes.fromhex(p))).hex() == c, (k, p)

d = R.CtrDrbg(bytes(range(48)))
print("localparam [127:0] GEN1 = 128'h%s;" % d.generate().hex())
print("localparam [127:0] GEN2 = 128'h%s;" % d.generate().hex())
d.update(bytes(range(0x80, 0xB0)))
print("localparam [127:0] GEN3 = 128'h%s;" % d.generate().hex())

rng = random.Random(10769)
vs = [bytes(16 * [0xff]), bytes(8 * [0x12] + 8 * [0xff]), bytes(15 * [0x00] + [0xff]),
      bytes(12 * [0x5a] + [0x7f, 0xff, 0xff, 0xff])]
vs += [bytes(rng.randrange(256) for _ in range(16)) for _ in range(4)]
print("localparam integer NX = %d;" % len(vs))
print("reg [255:0] XK [0:%d]; reg [127:0] XV [0:%d]; reg [127:0] XC [0:%d];"
      % ((len(vs) - 1,) * 3))
print("initial begin")
for i, v in enumerate(vs):
    k = bytes(rng.randrange(256) for _ in range(32))
    v1 = ((int.from_bytes(v, "big") + 1) % (1 << 128)).to_bytes(16, "big")
    print("  XK[%d] = 256'h%s; XV[%d] = 128'h%s; XC[%d] = 128'h%s;"
          % (i, k.hex(), i, v.hex(), i, bytes(R.encrypt(k, v1)).hex()))
print("end")

pairs = [(K.REF_KEY, K.REF_IV),
         ([rng.randrange(2) for _ in range(128)], [rng.randrange(2) for _ in range(128)])]
NZ = 512
print("localparam integer NK = %d, NZ = %d;" % (len(pairs), NZ))
print("reg [7:0] KB [0:%d]; reg [%d:0] KZ [0:%d];" % (32 * len(pairs) - 1, NZ - 1, len(pairs) - 1))
print("initial begin")
for j, (key, iv) in enumerate(pairs):
    bits = key + iv
    for k in range(32):
        print("  KB[%d] = 8'h%02x;" % (32 * j + k, sum(bits[8 * k + i] << i for i in range(8))))
    z = K.key_stream(key, iv, NZ)
    assert j or z[:46] == K.REF_Z
    print("  KZ[%d] = %d'h%x;" % (j, NZ, sum(bit << i for i, bit in enumerate(z))))
print("end")
