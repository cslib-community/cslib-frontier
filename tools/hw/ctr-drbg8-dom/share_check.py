#!/usr/bin/env python3
"""Share-separation check of the synthesized iCE40 netlist of ctr_drbg8_dom.

Untrusted and structural: it reports which lookup tables can see both shares, it does not prove
anything about leakage. Input: the two Yosys JSON files that build.sh writes after `synth_ice40`
with `keep_hierarchy` on every module: `hier.json` (before flattening: the instance tree) and
`flat.json` (the same cells, flattened; cell and net names keep the instance path).

Sources (flip-flop outputs and input bits) get a share:
- flip-flops of a `prim_flop_en` instance (S-box, DOM AND): by the bit of its `q_o` they drive.
  OpenTitan concatenates `{share a, share b}` in every such instance of `aes_sbox_dom.sv` and
  `prim_dom_and_2share.sv`, so the upper half is A, the lower half B;
- other flip-flops in the share instances `u_sa` / `u_sb`: A / B; the carry shares `c_a` / `c_b`;
- the inputs `seed_a_i` / `seed_b_i` and `ent_a_i` / `ent_b_i`: A / B;
- everything else (control, the Kreyvium state, `rnd_i`): neither.
Each source also has a partner (`u_sa.X[i]` / `u_sb.X[i]`, `q_o[j]` / `q_o[j - W/2]`, `c_a` /
`c_b`, `seed_a_i[i]` / `seed_b_i[i]`, `ent_a_i[i]` / `ent_b_i[i]`): the other share of the same
register bit.

For every SB_LUT4 the glitch-extended cone (the sources reachable backwards through lookup tables
and carry cells) is computed. abc maps every kept module on its own, so a lookup table belongs to
exactly one instance. The check fails (exit 1) if
- a cone holds an A and a B source outside the DOM gadgets (`u_sbox`, `u_inc_and`, where the
  cross-domain products are the design) and the two recombinations: the output block
  (`u_unmask`) and the Kreyvium key and IV, which are combined when loaded (`u_prng`), or
- a cone holds both shares of the same register bit outside these two recombinations, or
- a `prim_flop_en` flip-flop cannot be assigned a share.
Usage: share_check.py <hier.json> <flat.json> <top>
"""
import collections
import json
import sys

GADGETS = ("u_sbox.", "u_inc_and.", "u_unmask.", "u_prng.")
RECOMBINE = ("u_unmask.", "u_prng.")
SHARE_PORTS = {"seed_a_i": ("A", "seed"), "seed_b_i": ("B", "seed"),
               "ent_a_i": ("A", "ent"), "ent_b_i": ("B", "ent")}


def instance_tree(hier, top):
    """Flat name prefix (`a.b.`) -> module type, for every instance under top."""
    mods = hier["modules"]
    out = {"": top}
    stack = [("", top)]
    while stack:
        pre, mt = stack.pop()
        for cn, c in mods[mt]["cells"].items():
            if c["type"] in mods:
                out[pre + cn + "."] = c["type"]
                stack.append((pre + cn + ".", c["type"]))
    return out


def inside(path, names):
    return any(("." + path).find("." + n) >= 0 for n in names)


def main():
    if len(sys.argv) != 4:
        raise SystemExit(__doc__)
    hier = json.load(open(sys.argv[1]))
    m = json.load(open(sys.argv[2]))["modules"][sys.argv[3]]
    tree = instance_tree(hier, sys.argv[3])
    prefixes = sorted(tree, key=len, reverse=True)
    cells = {k: c for k, c in m["cells"].items() if c["type"] != "$scopeinfo"}

    def owner(name):
        return next(p for p in prefixes if name.startswith(p))

    names = collections.defaultdict(list)  # net bit -> [(net name, index, width)]
    for nn, n in m["netnames"].items():
        for i, b in enumerate(n["bits"]):
            if isinstance(b, int):
                names[b].append((nn, i, len(n["bits"])))

    tag = {}  # net bit -> (share, partner id)
    unknown = []
    for k, c in cells.items():
        if not c["type"].startswith("SB_DFF"):
            continue
        q = c["connections"]["Q"][0]
        p = owner(k)
        last = [nn.split(".")[-1] for nn, _, _ in names[q]]
        if "prim_flop_en" in tree[p]:
            hit = [(i, w) for nn, i, w in names[q] if nn == p + "q_o"]
            if not hit or hit[0][1] % 2:
                unknown.append(k)
                continue
            i, w = hit[0]
            tag[q] = ("A", (p, i - w // 2)) if i >= w // 2 else ("B", (p, i))
        elif inside(p, ("u_sa.", "u_sb.")):
            s = "A" if inside(p, ("u_sa.",)) else "B"
            j = ("." + p).find(".u_s" + s.lower() + ".")
            inst = p[:j + 5]
            nn, i = min(((nn, i) for nn, i, _ in names[q] if nn.startswith(inst)),
                        key=lambda x: len(x[0]))
            tag[q] = (s, (p[:j], nn[len(inst):], i))
        elif "c_a" in last or "c_b" in last:
            tag[q] = ("A" if "c_a" in last else "B", ("carry", p))
    for pn, port in m["ports"].items():
        if port["direction"] == "input" and pn in SHARE_PORTS:
            sh, name = SHARE_PORTS[pn]
            for i, b in enumerate(port["bits"]):
                tag[b] = (sh, (name, i))

    driver = {}
    for k, c in cells.items():
        if c["type"] == "SB_LUT4":
            driver[c["connections"]["O"][0]] = (k, ("I0", "I1", "I2", "I3"))
        elif c["type"] == "SB_CARRY":
            driver[c["connections"]["CO"][0]] = (k, ("I0", "I1", "CI"))
        elif not c["type"].startswith("SB_DFF"):
            raise SystemExit("unexpected cell type " + c["type"])
    stops = {c["connections"]["Q"][0] for c in cells.values() if c["type"].startswith("SB_DFF")}
    stops |= {b for p in m["ports"].values() if p["direction"] == "input" for b in p["bits"]}

    memo = {}

    def cone(b):
        """The tagged sources behind net bit b (iteratively, deepest first)."""
        todo = [b]
        while todo:
            x = todo[-1]
            if x in memo or not isinstance(x, int):
                todo.pop()
                continue
            if x in stops:
                memo[x] = frozenset([tag[x]]) if x in tag else frozenset()
                todo.pop()
                continue
            k, pins = driver[x]
            ins = [cells[k]["connections"][pn][0] for pn in pins]
            new = [y for y in ins if isinstance(y, int) and y not in memo]
            if new:
                todo.extend(new)
                continue
            memo[x] = frozenset().union(*(memo.get(y, frozenset()) for y in ins))
            todo.pop()
        return memo.get(b, frozenset())

    per = collections.defaultdict(lambda: [0, 0, 0])  # instance -> [LUTs, mixed, same pair]
    bad = []
    for k, c in cells.items():
        if c["type"] != "SB_LUT4":
            continue
        p = owner(k)
        cn = cone(c["connections"]["O"][0])
        a = {x for s, x in cn if s == "A"}
        b = {x for s, x in cn if s == "B"}
        per[p][0] += 1
        if a and b:
            per[p][1] += 1
            if not inside(p, GADGETS):
                bad.append(("mixed", k))
        if a & b:
            per[p][2] += 1
            if not inside(p, RECOMBINE):
                bad.append(("same pair", k))
    tags = collections.Counter(s for s, _ in tag.values())
    print("lookup tables: %d; sources: %d A, %d B" % (sum(v[0] for v in per.values()),
                                                     tags["A"], tags["B"]))
    print("lookup tables seeing both shares: %d; both shares of one register bit: %d"
          % (sum(v[1] for v in per.values()), sum(v[2] for v in per.values())))
    print("%-6s %-6s %-6s %s" % ("LUTs", "mixed", "same", "instance (module)"))
    for p in sorted(per):
        if per[p][1]:
            print("%-6d %-6d %-6d %s (%s)" % (*per[p], p or "(top)",
                                              tree[p].split("\\")[-1].split("$")[0]))
    print("instances with no mixing: %d, %d lookup tables" %
          (sum(1 for v in per.values() if not v[1]), sum(v[0] for v in per.values() if not v[1])))
    for why, k in bad[:20]:
        print("FAIL (%s): %s" % (why, k))
    for k in unknown[:20]:
        print("FAIL (no share for prim_flop_en flip-flop): %s" % k)
    if bad or unknown:
        raise SystemExit(1)
    print("share separation: ok")


if __name__ == "__main__":
    main()
