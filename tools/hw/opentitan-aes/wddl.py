#!/usr/bin/env python3
"""Convert a Yosys JSON netlist of two-input gates into a WDDL netlist of lookup tables.

Untrusted generator: nothing here is trusted by the Lean side, which reads the generated data and
checks it in the kernel (`Cslib.Digital.Netlist.wddlCheck`, `Cslib.Digital.gatesCheck_append`).

Input: the JSON written by `synth.ys` (a flattened module of `$_DFF_P_` flip-flops and the
two-input gates `$_AND_`, `$_NAND_`, `$_OR_`, `$_NOR_`, `$_XOR_`, `$_XNOR_`, `$_ANDNOT_`,
`$_ORNOT_`, plus `$_NOT_` and `$_BUF_`).

The WDDL substitution (Tiri and Verbauwhede): every single-rail signal becomes a rail pair; an
inverter or buffer is a rail swap or an alias (no cell); a two-input gate `h (a, b)` becomes two
four-input lookup tables reading the rails `a_t, a_f, b_t, b_f` (pins `I0` to `I3`): the true
rail is the positive disjunctive normal form of `h` and the false rail that of `!h`, so both are
monotone and `0` on the precharge; a flip-flop becomes a differential register. Constants are
folded away; a gate whose operands are one pair is reduced to a function of that pair.

Output: Lean modules in the canonical numbering of `Cslib.Digital.Netlist.canonicalDualRail`
(pair `k` is the signals `2 k`, `2 k + 1`): the input pairs (one per input bit, in port order,
without the clock), the register pairs, then the gate pairs in topological order: the cones of the
flip-flop inputs, then those of the output ports, so a combinational output that feeds no
flip-flop is in the netlist too. Constant net bits other than `0` and `1`, more than one clock,
`inout` ports, nets with two drivers and combinational loops are rejected. The gates are
written in chunks of at most `CHUNK` entries (`CHUNK / 2` gate pairs), each checked by
`decide +kernel` in its own declaration, `MODULE_CHUNKS` chunks per module, and joined by
`gatesCheck_append` in the last module.

Usage: wddl.py <netlist.json> <top> <out-dir> <lean-module-prefix> <header-file>
              [--precharge] [--verilog <file>]

With `--precharge`, a precharge input pair `pc` is added and every register pair is read through
a gating pair of lookup tables (`GATE_T`, `GATE_F`): the Tiri-Verbauwhede register gating, inside
the checked netlist; the raw register outputs stay in the netlist. With `--verilog`, the dual-rail
netlist is also written as iCE40 primitives for place and route.
"""

import json
import sys
from pathlib import Path

CHUNK = 500
MODULE_CHUNKS = 10

# Two-input gates as truth tables `h (a, b)`.
GATES = {
    "$_AND_": lambda a, b: a & b,
    "$_NAND_": lambda a, b: 1 - (a & b),
    "$_OR_": lambda a, b: a | b,
    "$_NOR_": lambda a, b: 1 - (a | b),
    "$_XOR_": lambda a, b: a ^ b,
    "$_XNOR_": lambda a, b: 1 - (a ^ b),
    "$_ANDNOT_": lambda a, b: a & (1 - b),
    "$_ORNOT_": lambda a, b: a | (1 - b),
}


def tables(h):
    """The true-rail and false-rail tables of `h` on the pins `a_t, a_f, b_t, b_f`."""
    t = f = 0
    for i in range(16):
        bit = [(i >> j) & 1 for j in range(4)]
        for u in (0, 1):
            for v in (0, 1):
                on = bit[0 if u else 1] & bit[2 if v else 3]
                if on and h(u, v):
                    t |= 1 << i
                if on and not h(u, v):
                    f |= 1 << i
    return t, f


# The precharge gating of a register pair `q`, with the precharge input pair `pc` (pins `q_t, q_f,
# pc_t, pc_f`): true rail `q_t & pc_t`, false rail `(q_f & pc_t) | pc_f`. On every valid value of
# the two pairs the false rail is the complement of the true rail; in the hardware `pc_f` is tied
# low, so both rails are 0 while `pc_t` is 0 (the precharge phase) and follow `q` while it is 1.
GATE_T = sum(1 << i for i in range(16) if (i & 1) and (i >> 2) & 1)
GATE_F = sum(1 << i for i in range(16) if ((i >> 1) & 1 and (i >> 2) & 1) or (i >> 3) & 1)


class Converter:
    def __init__(self, module, precharge=False):
        self.module = module
        self.precharge = precharge
        self.handle = {}  # net bit -> ("pair", p, swap) or ("const", value)
        self.in_ports = []  # (port name, number of bits, first pair)
        self.npairs = 0
        self.gates = []  # (table_t, table_f, pins)
        self.next = []

    def new_pair(self):
        self.npairs += 1
        return self.npairs - 1

    def rails(self, h):
        """The signals carrying the value of handle `h` and its complement."""
        _, p, s = h
        return (2 * p + s, 2 * p + 1 - s)

    def run(self):
        ports = self.module["ports"]
        cells = self.module["cells"]
        clocks = {c["connections"]["C"][0] for c in cells.values() if c["type"] == "$_DFF_P_"}
        if len(clocks) > 1:
            raise SystemExit("more than one clock")
        for name, port in ports.items():
            if port["direction"] not in ("input", "output"):
                raise SystemExit("unsupported port direction %r" % (port["direction"],))
            if port["direction"] != "input":
                continue
            bits = [b for b in port["bits"] if b not in clocks]
            if not bits:
                continue
            first = self.npairs
            for b in bits:
                self.handle[b] = ("pair", self.new_pair(), 0)
            self.in_ports.append((name, len(bits), first))
        if self.precharge:
            self.pc = ("pair", self.new_pair(), 0)
            self.in_ports.append(("pc", 1, self.pc[1]))
        self.ninputs = self.npairs
        dffs = sorted((c for c in cells.values() if c["type"] == "$_DFF_P_"),
                      key=lambda c: c["connections"]["Q"][0])
        raw = [("pair", self.new_pair(), 0) for _ in dffs]
        self.nregs = len(dffs)
        for c, q in zip(dffs, raw):
            if self.precharge:
                # every use of the register sees its gated output
                pins = list(self.rails(q)) + list(self.rails(self.pc))
                self.gates.append((GATE_T, GATE_F, pins))
                self.handle[c["connections"]["Q"][0]] = ("pair", self.new_pair(), 0)
            else:
                self.handle[c["connections"]["Q"][0]] = q
        driver = {}
        for c in cells.values():
            if c["type"] in GATES or c["type"] in ("$_NOT_", "$_BUF_"):
                if any(len(v) != 1 for v in c["connections"].values()):
                    raise SystemExit("multi-bit pin on cell " + c["type"])
                y = c["connections"]["Y"][0]
                if y in driver or y in self.handle:
                    raise SystemExit("net %r has more than one driver" % (y,))
                driver[y] = c
            elif c["type"] not in ("$_DFF_P_", "$scopeinfo"):
                raise SystemExit("unsupported cell " + c["type"])
        for c in dffs:
            d = self.resolve(c["connections"]["D"][0], driver)
            if d[0] == "const":
                raise SystemExit("constant flip-flop input")
            self.next.extend(self.rails(d))
        self.outputs = []
        for name, port in ports.items():
            if port["direction"] == "output":
                self.outputs.append((name, [self.resolve(b, driver) for b in port["bits"]]))

    def resolve(self, bit, driver):
        """The handle of a net bit, converting its cone first (iteratively). A net met again
        while its own cone is being converted is a combinational loop."""
        stack = [bit]
        expanded = set()
        while stack:
            b = stack[-1]
            if b in self.handle:
                stack.pop()
                continue
            if isinstance(b, str):
                if b not in ("0", "1"):
                    raise SystemExit("unsupported constant net bit %r" % (b,))
                self.handle[b] = ("const", 1 if b == "1" else 0)
                stack.pop()
                continue
            c = driver.get(b)
            if c is None:
                raise SystemExit("undriven net %r" % (b,))
            ins = [c["connections"][k][0] for k in ("A", "B") if k in c["connections"]]
            todo = [i for i in ins if i not in self.handle]
            if todo:
                if b in expanded:
                    raise SystemExit("combinational loop through net %r" % (b,))
                expanded.add(b)
                stack.extend(todo)
                continue
            stack.pop()
            self.handle[b] = self.cell(c, [self.handle[i] for i in ins])
        return self.handle[bit]

    def cell(self, c, hs):
        if c["type"] == "$_BUF_":
            return hs[0]
        if c["type"] == "$_NOT_":
            return self.negate(hs[0])
        h = GATES[c["type"]]
        a, b = hs
        if a[0] == "const":
            return self.unary(lambda v: h(a[1], v), b)
        if b[0] == "const":
            return self.unary(lambda v: h(v, b[1]), a)
        if a[1] == b[1]:
            sa, sb = a[2], b[2]
            return self.unary(lambda v: h(v ^ sa, v ^ sb), ("pair", a[1], 0))
        t, f = tables(h)
        pins = list(self.rails(a)) + list(self.rails(b))
        p = self.new_pair()
        self.gates.append((t, f, pins))
        assert p == self.ninputs + self.nregs + len(self.gates) - 1
        return ("pair", p, 0)

    def negate(self, h):
        return ("const", 1 - h[1]) if h[0] == "const" else ("pair", h[1], 1 - h[2])

    def unary(self, g, h):
        if h[0] == "const":
            return ("const", g(h[1]))
        g0, g1 = g(0), g(1)
        if g0 == g1:
            return ("const", g0)
        return h if (g0, g1) == (0, 1) else self.negate(h)


def wrap(tokens, start, end, width=98):
    """Lines of `tokens` separated by commas, opened by `start` and closed by `end`."""
    lines, cur = [], start
    for i, tok in enumerate(tokens):
        piece = tok + ("," if i + 1 < len(tokens) else end)
        if len(cur) + len(piece) + 1 > width:
            lines.append(cur.rstrip())
            cur = " " * len(start)
        cur += piece + " "
    lines.append(cur.rstrip())
    return lines


def entry(t, pins):
    return "(.lut4 0x%04X#16, [%s])" % (t, ", ".join(str(x) for x in pins))


def write_verilog(conv, top, path):
    """The dual-rail netlist as iCE40 primitives (`SB_LUT4`, `SB_DFF`), for place and route.
    Ports: `clk`, every input port as rails `<name>_t`, `<name>_f` (the precharge input as `pc`,
    its false rail tied low), every output port as rails `<name>_t`, `<name>_f`."""
    n = 2 * conv.npairs
    lines = ["// Generated by tools/hw/opentitan-aes/wddl.py; do not edit.",
             "module %s_wddl (" % top, "  input wire clk,"]
    ports = []
    for name, w, p in conv.in_ports:
        if conv.precharge and name == "pc":
            ports.append("  input wire pc")
        else:
            ports.append("  input wire [%d:0] %s_t, %s_f" % (w - 1, name, name))
    for name, hs in conv.outputs:
        ports.append("  output wire [%d:0] %s_t, %s_f" % (len(hs) - 1, name, name))
    lines += [",\n".join(ports), ");", "  wire [%d:0] s;" % (n - 1)]
    for name, w, p in conv.in_ports:
        if conv.precharge and name == "pc":
            lines += ["  assign s[%d] = pc;" % (2 * p), "  assign s[%d] = 1'b0;" % (2 * p + 1)]
            continue
        for j in range(w):
            lines += ["  assign s[%d] = %s_t[%d];" % (2 * (p + j), name, j),
                      "  assign s[%d] = %s_f[%d];" % (2 * (p + j) + 1, name, j)]
    for name, hs in conv.outputs:
        for j, h in enumerate(hs):
            if h[0] == "const":
                rt, rf = ("1'b%d" % h[1], "1'b%d" % (1 - h[1]))
            else:
                rt, rf = ("s[%d]" % r for r in conv.rails(h))
            lines += ["  assign %s_t[%d] = %s;" % (name, j, rt),
                      "  assign %s_f[%d] = %s;" % (name, j, rf)]
    base = 2 * conv.ninputs
    for k, d in enumerate(conv.next):
        lines.append("  SB_DFF r%d (.C(clk), .D(s[%d]), .Q(s[%d]));" % (k, d, base + k))
    base = 2 * (conv.ninputs + conv.nregs)
    for g, (t, f, pins) in enumerate(conv.gates):
        for rail, table in ((0, t), (1, f)):
            lines.append("  SB_LUT4 #(.LUT_INIT(16'h%04X)) g%d_%d (.O(s[%d]), .I0(s[%d]), "
                         ".I1(s[%d]), .I2(s[%d]), .I3(s[%d]));"
                         % (table, g, rail, base + 2 * g + rail, *pins))
    lines += ["endmodule", ""]
    Path(path).write_text("\n".join(lines))


def main():
    if len(sys.argv) < 6:
        raise SystemExit(__doc__)
    src, top, out, prefix, header_file = sys.argv[1:6]
    opts = sys.argv[6:]
    module = json.load(open(src))["modules"][top]
    conv = Converter(module, precharge="--precharge" in opts)
    conv.run()
    if not conv.gates:
        raise SystemExit("no gates")
    if "--verilog" in opts:
        write_verilog(conv, top, opts[opts.index("--verilog") + 1])
    header = Path(header_file).read_text().rstrip("\n")
    entries = []
    for t, f, pins in conv.gates:
        entries += [entry(t, pins), entry(f, pins)]
    npairs = conv.npairs
    s = 2 * (conv.ninputs + conv.nregs)
    chunks = [entries[i:i + CHUNK] for i in range(0, len(entries), CHUNK)]
    offsets = []
    k = 0
    for ch in chunks:
        offsets.append(k)
        k += len(ch) // 2
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    mods = [list(range(i, min(i + MODULE_CHUNKS, len(chunks))))
            for i in range(0, len(chunks), MODULE_CHUNKS)]
    name = prefix.split(".")[-1]
    for m, idx in enumerate(mods):
        lines = [header, "", "module", "-- upstream: local-only (tests)", "",
                 "import CslibFrontier.Languages.Digital.DualRailCheck", "",
                 "/-! # Generated WDDL netlist data, part %d of %d" % (m + 1, len(mods)), "",
                 "Gate chunks %d to %d of `%s`, each with its kernel check" % (idx[0], idx[-1],
                                                                                prefix),
                 "(see the last part).", "-/", "",
                 "set_option linter.privateModule false", "",
                 "namespace %s" % prefix, "", "open Cslib Cslib.Digital", ""]
        for j in idx:
            lines.append("/-- Gate chunk %d: gate pairs %d to %d. -/"
                         % (j, offsets[j], offsets[j] + len(chunks[j]) // 2 - 1))
            lines.append("def chunk%d : List (Op × List ℕ) := [" % j)
            lines += ["  " + e + "," for e in chunks[j][:-1]] + ["  " + chunks[j][-1] + "]", ""]
            lines.append("theorem chunk%d_check : gatesCheck %d %d %d chunk%d = true := by"
                         % (j, npairs, s, offsets[j], j))
            lines += ["  decide +kernel", ""]
        lines += ["end %s" % prefix, ""]
        (out / ("Gates%d.lean" % m)).write_text("\n".join(lines))
    # the netlist and its check
    gates_lines = ["    chunk%d ++ (" % j for j in range(len(chunks) - 1)]
    gates_lines.append("    chunk%d" % (len(chunks) - 1) + ")" * (len(chunks) - 1))
    last = len(chunks) - 1
    proof = ["  have h%d := chunk%d_check" % (last, last)]
    for j in range(last - 1, -1, -1):
        proof.append("  have h%d := gatesCheck_append chunk%d_check h%d (by decide +kernel)"
                     % (j, j, j + 1))
    proof.append("  exact h0")
    ports = "\n".join("* `%s`: %d bit(s), pairs `%d` to `%d`." % (n, w, p, p + w - 1)
                      for n, w, p in conv.in_ports)
    lines = [header, "", "module", "-- upstream: local-only (tests)", ""]
    lines += ["import CslibFrontier.Languages.Digital.DualRailCheck",
              "-- `import all` reads the gate chunks, which the data modules keep private."]
    lines += ["import all %s.Gates%d" % (prefix, m) for m in range(len(mods))]
    lines += ["", "/-! # The WDDL netlist of `%s`" % top, "",
              "Generated by the scripts under `tools/hw/` named in the header.",
              "The netlist has %d input pairs (one per input bit, clock excluded), %d register"
              % (conv.ninputs, conv.nregs),
              "pairs and %d gate pairs (%d lookup tables), %d pairs in all, in the canonical"
              % (len(conv.gates), 2 * len(conv.gates), npairs),
              "numbering: pair `k` is the signals `2 k` and `2 k + 1`.", "",
              "The input pairs, by port:", "", ports, "", "-/", "",
              "set_option linter.privateModule false", "",
              "namespace %s" % prefix, "", "open Cslib Cslib.Digital", "",
              "/-- The WDDL netlist of `%s`. -/" % top]
    nl = name[0].lower() + name[1:]
    nexts = [conv.next[i:i + CHUNK] for i in range(0, len(conv.next), CHUNK)] or [[]]
    defs = []
    for j, ch in enumerate(nexts):
        defs += ["/-- Flip-flop inputs, part %d. -/" % j,
                 "def nextChunk%d : List ℕ :=" % j] + wrap([str(x) for x in ch], "  [", "]")
        defs.append("")
    next_lines = ["    nextChunk%d ++ (" % j for j in range(len(nexts) - 1)]
    next_lines.append("    nextChunk%d" % (len(nexts) - 1) + ")" * (len(nexts) - 1))
    lines = lines[:-1] + defs + lines[-1:]
    lines.append("def %s : Netlist where" % nl)
    lines += ["  inputs := %d" % (2 * conv.ninputs),
              "  next :="] + next_lines + [
              "  gates :="] + gates_lines + ["",
              "/-- The number of signals. -/",
              "theorem %s_signalCount : %s.signalCount = %d := by decide +kernel"
              % (nl, nl, 2 * npairs), "",
              "/-- The number of inputs and flip-flops. -/",
              "theorem %s_inputs_add_regs : %s.inputs + %s.regs = %d := by decide +kernel"
              % (nl, nl, nl, s), "",
              "/-- The gates pass `gatesCheck`, chunk by chunk. -/",
              "theorem %s_gatesCheck : gatesCheck %d %d 0 %s.gates = true := by"
              % (nl, npairs, s, nl)] + proof + ["",
              "/-- **The check accepts the netlist.** -/",
              "theorem %s_wddlCheck : %s.wddlCheck = true := by" % (nl, nl),
              "  simp only [Netlist.wddlCheck, %s_signalCount, %s_inputs_add_regs, Bool.and_eq_true]"
              % (nl, nl),
              "  exact ⟨⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩,",
              "    %s_gatesCheck⟩" % nl, "",
              "/-- **The netlist is a WDDL netlist**, with its canonical pairs. -/",
              "theorem %s_isWDDL : %s.canonicalDualRail.isWDDL = true :=" % (nl, nl),
              "  Netlist.isWDDL_of_wddlCheck %s_wddlCheck" % nl, "",
              "end %s" % prefix, ""]
    (out / "Netlist.lean").write_text("\n".join(lines))
    print("input pairs %d, register pairs %d, gate pairs %d, tables %d, pairs %d, chunks %d, "
          "modules %d" % (conv.ninputs, conv.nregs, len(conv.gates), 2 * len(conv.gates), npairs,
                          len(chunks), len(mods)))


if __name__ == "__main__":
    main()
