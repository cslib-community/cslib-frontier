# nextpnr-ice40 pre-route script (untrusted): route, then make the two rails of every dual-rail
# pair use the same multiset of routing resource types. For a pair whose routes differ, rip up
# one rail and rebuild it as a copy of the other rail's routing tree, wire type by wire type, in
# the same tiles where possible (backtracking search), keeping the original route if no copy
# exists; then rip up the pairs that still differ, route them again and repeat. The routing is
# locked at the end, so nextpnr's own routing step keeps it. The rails of gate `g` are the nets on
# the `O` pins of the logic cells `g<g>_0_LC` and `g<g>_1_LC` (see routing_sig.py): a rail that is
# also an output port carries the port's name, not `s[...]`, and a cell whose flip-flop is enabled
# has no routed rail.
# Environment: PAIRS = "npairs,first register pair,first gate pair"; MIRROR_ROUNDS (default 12).
ctx.route()
import re, os, collections
NPAIRS, REG_LO, REG_HI = (int(x) for x in os.environ["PAIRS"].split(","))
# is_lut and rtype as in routing_sig.py
def is_lut(w): return w.endswith("_lut")
def rtype(w):
    base = w.split("/", 2)[2] if w.count("/") >= 2 else w
    base = re.sub(r"lutff_\d+", "lutff", base)
    base = re.sub(r"io_\d+", "io", base)
    base = re.sub(r"local_g\d", "local_g", base)
    return re.sub(r"_\d+$", "", base)
nets = {k: v for k, v in ctx.nets}
cells = {k: v for k, v in ctx.cells}
def rail_net(name):
    c = cells[name]
    if int(str({k: v for k, v in c.params}["DFF_ENABLE"]), 2) == 1: return None
    port = {k: v for k, v in c.ports}["O"]
    return port.net.name if port.net is not None else None
PAIR_NETS = [("s[%d]" % (2 * k), "s[%d]" % (2 * k + 1)) for k in range(REG_LO)] + \
    [(rail_net("g%d_0_LC" % g), rail_net("g%d_1_LC" % g)) for g in range(NPAIRS - REG_HI)]
def wires_of(net): return {w: pm.pip for w, pm in net.wires}
def sig(net):
    return collections.Counter(rtype(w) for w in wires_of(net) if not is_lut(w))
def tile(w): return w.split("/", 2)[0] + "/" + w.split("/", 2)[1]
def users_by_bel(net):
    return {u.cell.bel: ctx.getBelPinWire(u.cell.bel, u.port) for u in net.users}
def io_sink(net):
    ws = [ctx.getBelPinWire(u.cell.bel, u.port) for u in net.users if u.cell.type == "SB_IO"]
    return ws[0] if len(ws) == 1 else None
def bel_of_lutwire(w):
    m = re.fullmatch(r"(X\d+/Y\d+)/lutff_(\d):in_\d_lut", w)
    return "%s/lc%s" % (m[1], m[2]) if m else None
def copy_route(a, b):
    wa = wires_of(a)
    children = collections.defaultdict(list)
    root_a = None
    for w, pip in wa.items():
        if pip is None: root_a = w
        else: children[ctx.getPipSrcWire(pip)].append(w)
    root_b = ctx.getBelPinWire(b.driver.cell.bel, b.driver.port)
    want = users_by_bel(b)
    # an output port: the two rails drive different pads, so a's pad pin maps to b's
    io_a, io_b = io_sink(a), io_sink(b)
    saved = [(w, pip) for w, pip in wires_of(b).items()]
    ctx.ripupNet(b.name)
    ctx.bindWire(root_b, b, STRENGTH_WEAK)
    bound = []
    budget = [20000]
    def assign(xa, xb):
        kids = children.get(xa, [])
        return place_kids(kids, 0, xb)
    def place_kids(kids, i, xb):
        if i == len(kids): return True
        ca = kids[i]
        target = None
        if is_lut(ca):
            bel = bel_of_lutwire(ca)
            target = want.get(bel)
            if target is None: return False
        elif ca == io_a:
            target = io_b
            if target is None: return False
        cands = []
        for pip in ctx.getPipsDownhill(xb):
            dst = ctx.getPipDstWire(pip)
            if target is not None:
                if dst != target: continue
            elif rtype(dst) != rtype(ca) or is_lut(dst): continue
            if not ctx.checkPipAvail(pip) or not ctx.checkWireAvail(dst): continue
            cands.append((0 if tile(dst) == tile(ca) else 1, pip, dst))
        cands.sort()
        for _, pip, dst in cands:
            budget[0] -= 1
            if budget[0] < 0: return False
            ctx.bindPip(pip, b, STRENGTH_WEAK); bound.append(pip)
            if assign(ca, dst) and place_kids(kids, i + 1, xb): return True
            # undo everything bound since this pip
            while bound and bound[-1] != pip:
                ctx.unbindPip(bound.pop())
            ctx.unbindPip(bound.pop())
        return False
    ok = assign(root_a, root_b) and set(want.values()) <= set(wires_of(b))
    if not ok:
        ctx.ripupNet(b.name)
        for w, pip in saved:
            if pip is None: ctx.bindWire(w, b, STRENGTH_WEAK)
        for w, pip in saved:
            if pip is not None: ctx.bindPip(pip, b, STRENGTH_WEAK)
    return ok
def mismatched():
    out = []
    for nt, nf in PAIR_NETS:
        t, f = nets.get(nt), nets.get(nf)
        if t is not None and f is not None and sig(t) != sig(f): out.append((t, f))
    return out
for rnd in range(int(os.environ.get("MIRROR_ROUNDS", "12"))):
    todo = mismatched()
    fixed = sum(1 for t, f in todo if copy_route(t, f) or copy_route(f, t))
    print("mirror round %d: %d mismatched, %d copied" % (rnd, len(todo), fixed))
    rest = mismatched()
    if not rest: break
    # rip up both rails of the pairs that still differ and let the router try again
    for t, f in rest:
        ctx.ripupNet(t.name); ctx.ripupNet(f.name)
    ctx.route()
left = len(mismatched())
print("mirror: %d pairs still mismatched" % left)
for name, _ in list(ctx.nets):
    ctx.lockNetRouting(name)
