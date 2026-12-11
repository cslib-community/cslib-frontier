# nextpnr-ice40 pre-place script (untrusted): put the two rails of every dual-rail pair on
# adjacent logic cells (lc 2i, 2i+1) of one PLB, near where an unconstrained placement put the
# true rail (BASE_BELS: a JSON map from cell names to the BELs of that placement).
import json, re, os
base = json.load(open(os.environ.get("BASE_BELS", "base_bels.json")))
def xyz(b):
    m = re.fullmatch(r"X(\d+)/Y(\d+)/lc(\d)", b); return int(m[1]), int(m[2]), int(m[3])
tiles = {}
for b in ctx.getBels():
    if ctx.getBelType(b) == "ICESTORM_LC":
        x, y, z = xyz(b); tiles.setdefault((x, y), set()).add(z)
cells = {n: c for n, c in ctx.cells if c.type == "ICESTORM_LC"}
pairs, single = [], []
seen = set()
for n in sorted(cells):
    m = re.fullmatch(r"g(\d+)_0_LC", n) or re.fullmatch(r"r(\d*[02468])_DFFLC", n)
    if m:
        mate = ("g%s_1_LC" % m[1]) if n.startswith("g") else ("r%d_DFFLC" % (int(m[1]) + 1))
        if mate in cells:
            pairs.append((n, mate)); seen |= {n, mate}; continue
for n in cells:
    if n not in seen: single.append(n)
free = {t: set(z) for t, z in tiles.items()}
def near(x, y, need_pair):
    best = None
    for (tx, ty), zs in free.items():
        ok = [z for z in range(0, 8, 2) if z in zs and z + 1 in zs] if need_pair else sorted(zs)
        if ok:
            d = abs(tx - x) + abs(ty - y)
            if best is None or d < best[0]: best = (d, (tx, ty), ok[0])
    return best
def anchor(n):
    if n in base: return xyz(base[n])[:2]
    return (16, 16)
for t, f in sorted(pairs, key=lambda p: anchor(p[0])):
    _, (x, y), z = near(*anchor(t), True)
    for name, zz in ((t, z), (f, z + 1)):
        ctx.bindBel("X%d/Y%d/lc%d" % (x, y, zz), cells[name], STRENGTH_USER)
        free[(x, y)].discard(zz)
for n in single:
    _, (x, y), z = near(*anchor(n), False)
    ctx.bindBel("X%d/Y%d/lc%d" % (x, y, z), cells[n], STRENGTH_USER)
    free[(x, y)].discard(z)
print("pair_place: %d pairs, %d single cells" % (len(pairs), len(single)))
