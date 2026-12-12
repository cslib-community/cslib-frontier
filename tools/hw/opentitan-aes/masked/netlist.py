#!/usr/bin/env python3
"""Convert a Yosys JSON netlist of gates and flip-flops into a `Cslib.Digital.Netlist` as Lean data.

Untrusted generator: the Lean side checks what it reads (`Cslib.Digital.Netlist.WellFormed` and
the support certificate `Cslib.Digital.Netlist.supportCheck`, by `decide +kernel`); this script
only has to produce data that passes.

Input: the JSON written by `sbox.ys` or `core.ys`: one flattened module of `$_DFF_P_` flip-flops
on one clock and the gates `$_AND_`, `$_OR_`, `$_XOR_`, `$_XNOR_`, `$_NOT_` (and `$_BUF_`).

Numbering (that of `Cslib.Digital.Netlist`): the input bits in port order (the clock excluded),
then the flip-flop outputs, then the gates in a topological order. Buffers are aliases; constant
nets are folded into the gates reading them (a gate with a constant operand becomes an alias, a
negation or a constant); a constant that is still needed (a flip-flop input) is the gate
`xor` or `xnor` of input `0` with itself, made once.

Every gate of the input is kept, also one that no flip-flop or output reads: each is a place
that leaks. The register and cone boundaries are kept: every flip-flop is listed with the RTL
instance it belongs to (the hierarchy is kept by the synthesis script until the gates are mapped)
and the named net it drives, and so are the input ports with their signal ranges, in the module
documentation of the generated Lean module.

Usage: netlist.py <netlist.json> <top> <out.lean> <lean-namespace> <lean-name> <header-file>
"""

import json
import re
import sys
from pathlib import Path

CHUNK = 400

OPS = {"$_AND_": "and", "$_OR_": "or", "$_XOR_": "xor", "$_XNOR_": "xnor"}
EVAL = {"and": lambda a, b: a & b, "or": lambda a, b: a | b,
        "xor": lambda a, b: a ^ b, "xnor": lambda a, b: 1 - (a ^ b)}


def instance_path(cell_name):
    """The RTL instance of a flattened cell: `$flatten\\u_a.\\u_b.$auto...` -> `u_a.u_b`."""
    if not cell_name.startswith("$flatten"):
        return "(top)"
    path = cell_name[len("$flatten"):].split(".$")[0]
    return path.replace("\\", "") or "(top)"


class Converter:
    def __init__(self, module):
        self.module = module
        self.num = {}  # net bit -> ("sig", n) or ("const", v)
        self.gates = []  # (op, [operands])
        self.const_gate = {}

    def run(self):
        cells = {k: c for k, c in self.module["cells"].items() if c["type"] != "$scopeinfo"}
        dffs = sorted(((k, c) for k, c in cells.items() if c["type"] == "$_DFF_P_"),
                      key=lambda kc: kc[1]["connections"]["Q"][0])
        clocks = {c["connections"]["C"][0] for _, c in dffs}
        if len(clocks) > 1:
            raise SystemExit("more than one clock")
        for name, port in self.module["ports"].items():
            if port["direction"] not in ("input", "output"):
                raise SystemExit("unsupported port direction %s of %s" % (port["direction"], name))
        self.ports = []
        n = 0
        for name, port in self.module["ports"].items():
            if port["direction"] != "input":
                continue
            bits = [b for b in port["bits"] if b not in clocks]
            if not bits:
                continue
            self.ports.append((name, n, len(bits)))
            for b in bits:
                self.num[b] = ("sig", n)
                n += 1
        self.inputs = n
        for _, c in dffs:
            self.num[c["connections"]["Q"][0]] = ("sig", n)
            n += 1
        self.dffs = dffs
        self.driver = {}
        for k, c in cells.items():
            if c["type"] in OPS or c["type"] in ("$_NOT_", "$_BUF_"):
                self.driver[c["connections"]["Y"][0]] = c
            elif c["type"] != "$_DFF_P_":
                raise SystemExit("unsupported cell " + c["type"])
        self.next = [self.signal(self.resolve(c["connections"]["D"][0])) for _, c in dffs]
        # then the output ports and every other gate (each gate is a place that leaks), in a
        # deterministic order
        for port in self.module["ports"].values():
            if port["direction"] == "output":
                for b in port["bits"]:
                    self.resolve(b)
        for b in sorted(self.driver):
            self.resolve(b)
        # the signal of every port bit, least significant first (the clock excluded)
        self.port_signals = []
        for name, port in self.module["ports"].items():
            bits = [b for b in port["bits"] if b not in clocks]
            if bits:
                self.port_signals.append((name, [self.signal(self.resolve(b)) for b in bits]))

    def base(self):
        return self.inputs + len(self.dffs)

    def emit(self, op, args):
        self.gates.append((op, args))
        return ("sig", self.base() + len(self.gates) - 1)

    def signal(self, h):
        """A signal number for handle `h`, making a constant gate if needed."""
        if h[0] == "sig":
            return h[1]
        if self.inputs == 0:
            raise SystemExit("a constant is needed but the netlist has no input")
        # a constant is `xor`/`xnor` of input 0 with itself: its value is constant, and its
        # certified support (input 0) only over-approximates, which is the safe direction
        if h[1] not in self.const_gate:
            self.const_gate[h[1]] = self.emit("xnor" if h[1] else "xor", [0, 0])[1]
        return self.const_gate[h[1]]

    def resolve(self, bit):
        stack = [bit]
        pending = set()  # nets on the current path: seeing one again is a combinational loop
        while stack:
            b = stack[-1]
            if b in self.num:
                stack.pop()
                pending.discard(b)
                continue
            if isinstance(b, str):
                if b not in ("0", "1"):
                    raise SystemExit("undefined constant %r" % b)
                self.num[b] = ("const", int(b))
                stack.pop()
                continue
            c = self.driver.get(b)
            if c is None:
                raise SystemExit("undriven net %r" % (b,))
            ins = [c["connections"][k][0] for k in ("A", "B") if k in c["connections"]]
            todo = [i for i in ins if i not in self.num]
            if todo:
                if b in pending:
                    raise SystemExit("combinational loop through net %r" % (b,))
                pending.add(b)
                stack.extend(todo)
                continue
            stack.pop()
            pending.discard(b)
            self.num[b] = self.cell(c["type"], [self.num[i] for i in ins])
        return self.num[bit]

    def cell(self, typ, hs):
        if typ == "$_BUF_":
            return hs[0]
        if typ == "$_NOT_":
            a = hs[0]
            return ("const", 1 - a[1]) if a[0] == "const" else self.emit("not", [a[1]])
        op = OPS[typ]
        a, b = hs
        if a[0] == "const" and b[0] == "const":
            return ("const", EVAL[op](a[1], b[1]))
        if a[0] == "const" or b[0] == "const":
            v, x = (a[1], b) if a[0] == "const" else (b[1], a)
            g0, g1 = EVAL[op](v, 0), EVAL[op](v, 1)
            if g0 == g1:
                return ("const", g0)
            return x if (g0, g1) == (0, 1) else self.emit("not", [x[1]])
        return self.emit(op, [a[1], b[1]])

    def register_names(self):
        """For each flip-flop: its RTL instance and the named nets it drives (directly, or through
        the reset gating that `async2sync` adds)."""
        named = {}
        for name, v in self.module["netnames"].items():
            if v.get("hide_name"):
                continue
            for i, b in enumerate(v["bits"]):
                named.setdefault(b, []).append("%s[%d]" % (name, i) if len(v["bits"]) > 1
                                               else name)
        readers = {}
        for y, c in self.driver.items():
            for k in ("A", "B"):
                if k in c["connections"]:
                    readers.setdefault(c["connections"][k][0], []).append(y)
        out = []
        for k, c in self.dffs:
            q = c["connections"]["Q"][0]
            names = list(named.get(q, []))
            if not names:
                near = [x for y in readers.get(q, []) for x in named.get(y, [])]
                names = [x for x in near if x.split(".")[-1].startswith("q")] or near
            names = sorted(set(names), key=lambda s: (len(s), s))[:1]
            src = c.get("attributes", {}).get("src", "")
            out.append((instance_path(k), names[0] if names else "src " + src))
        return out


def register_lines(regs, first):
    """Documentation lines for the flip-flops: runs of consecutive flip-flops of one instance."""
    runs = []
    for i, (inst, net) in enumerate(regs):
        local = net[len(inst) + 1:] if net.startswith(inst + ".") else net
        if runs and runs[-1][0] == inst and runs[-1][2] == i - 1:
            runs[-1][2] = i
            runs[-1][4] = local
        else:
            runs.append([inst, i, i, local, local])
    lines = []
    for inst, a, b, n0, n1 in runs:
        nets = "`%s`" % n0 if n0 == n1 else "`%s` to `%s`" % (n0, n1)
        sig = "`%d`" % (first + a) if a == b else "`%d` to `%d`" % (first + a, first + b)
        lines.append("* signals %s: %s of" % (sig, nets))
        while len(inst) > 94 and "." in inst[:94]:
            cut = inst.rindex(".", 0, 94) + 1
            lines.append("  `%s`" % inst[:cut])
            inst = inst[cut:]
        lines.append("  `%s`" % inst)
    for line in lines:
        if len(line) > 100:
            raise SystemExit("documentation line too long: " + line)
    return lines


def support_limbs(conv, base):
    """The supports of all signals packed into one number (`base` bits per signal), as 64-digit
    hexadecimal limbs, the least significant first."""
    sup = [1 << i for i in range(base)]
    for _, args in conv.gates:
        s = 0
        for a in args:
            s |= sup[a]
        sup.append(s)
    packed = 0
    for i, s in enumerate(sup):
        packed |= s << (base * i)
    limbs = []
    while True:
        limbs.append("%064X" % (packed & ((1 << 256) - 1)))
        packed >>= 256
        if packed == 0:
            return limbs


def wrap_list(start, items, end, width=96):
    """Lines of `items` separated by commas, opened by `start` and closed by `end`."""
    lines, cur = [], start
    for i, x in enumerate(items):
        piece = x + (", " if i + 1 < len(items) else end)
        if len(cur) + len(piece) > width:
            lines.append(cur.rstrip())
            cur = "  "
        cur += piece
    lines.append(cur)
    return [lines]


def join_items(groups):
    """The lines of the list entries `groups`, separated by commas, the list closed."""
    out = []
    for i, g in enumerate(groups):
        g = list(g)
        g[-1] += "," if i + 1 < len(groups) else "]"
        out += g
    return out


def wrap_terms(start, terms, width=100):
    """`start` followed by `terms` joined by `++`, broken into lines of at most `width` columns."""
    lines, cur = [], start + terms[0]
    for x in terms[1:]:
        if len(cur) + len(" ++ " + x) > width:
            lines.append(cur + " ++")
            cur = "    " + x
        else:
            cur += " ++ " + x
    lines.append(cur)
    return lines


def register_groups(conv, control):
    """The flip-flops grouped by the variables of their inputs: the stable signals in the support of
    the input `D` that are not `control`. Each group: (variables, the gates of the union of the
    inputs' cones in topological order, the inputs)."""
    base = conv.base()
    sup = [{i} for i in range(base)]
    for _, args in conv.gates:
        sup.append(set().union(*[sup[a] for a in args]))

    def cone(s):
        seen, stack = set(), [s]
        while stack:
            x = stack.pop()
            if x in seen or x < base:
                continue
            seen.add(x)
            stack += conv.gates[x - base][1]
        return seen

    groups = {}
    for d in conv.next:
        key = tuple(sorted(sup[d] - control))
        groups.setdefault(key, []).append(d)
    out = []
    for key, ds in groups.items():
        c = sorted(set().union(*[cone(d) for d in ds]))
        out.append((list(key), c, sorted(set(ds))))
    return out


def register_map(conv):
    """The flip-flops by RTL instance: for each instance whose flip-flops all drive a named
    `q_o[k]`, the signals of bits `0, 1, …`."""
    regs = conv.register_names()
    first = conv.base() - len(regs)
    by_inst = {}
    for i, (inst, net) in enumerate(regs):
        m = re.fullmatch(re.escape(inst) + r"\.q_o\[(\d+)\]", net)
        if m:
            by_inst.setdefault(inst, {})[int(m.group(1))] = first + i
    out = []
    for inst in sorted(by_inst):
        bits = by_inst[inst]
        if sorted(bits) == list(range(len(bits))):
            out.append((inst, [bits[k] for k in range(len(bits))]))
    return out


def write_model_checks(conv, control, prefix, namespace, name, header, modules=4):
    """Modules `prefix0.lean`, … with one kernel check per register group of the register model
    against the netlist (`groupModelCheck`, in every cycle `c < 5`), the groups spread over the
    modules by the size `2 ^ (variables)` of their tables."""
    groups = register_groups(conv, control)
    bins = [[] for _ in range(modules)]
    load = [0] * modules
    for i in sorted(range(len(groups)), key=lambda i: -(2 ** len(groups[i][0]))):
        k = load.index(min(load))
        bins[k].append(i)
        load[k] += 2 ** len(groups[i][0]) + 1
    base = prefix.split("/")[-1]
    for k, idx in enumerate(bins):
        L = [header, "", "module", "-- upstream: local-only (tests)", "",
             "public import %s.SBoxModel" % namespace, "",
             "/-! # The register model against the netlist: groups, part %d of %d" % (k + 1, modules),
             "",
             "For each register group of `%s`, in each cycle `c < 5` of the protocol, every" % name,
             "flip-flop input has the truth table of the model's input (`groupModelCheck`),",
             "checked by `decide +kernel`, one declaration per group.",
             "-/", "", "public section", "", "namespace %s" % namespace, ""]
        for i in sorted(idx):
            g = "%sGroup%d" % (name, i)
            L += ["/-- Register group %d (%d variables): the model in every cycle. -/"
                  % (i, len(groups[i][0])),
                  "theorem %s_model :" % g,
                  "    (List.range 5).all (fun c => groupModelCheck c %s) = true := by" % g,
                  "  decide +kernel", ""]
        L += ["end %s" % namespace, ""]
        text = "\n".join(L)
        for line in text.split("\n"):
            if len(line) > 100:
                raise SystemExit("generated line too long: " + line[:60])
        Path("%s%d.lean" % (prefix, k)).write_text(text)
    print("model checks %d groups in %d modules" % (len(groups), modules))


def write_cones(conv, control, outf, namespace, name, header):
    """The Lean module of the register groups of the netlist `name`, with their closure checks."""
    groups = register_groups(conv, control)
    L = [header, "", "module", "-- upstream: local-only (tests)", "",
         "public import %s.SBox" % namespace,
         "public import CslibFrontier.Languages.Digital.TruthTable",
         "",
         "/-! # The register groups of `%s`, for truth tables" % name, "",
         ("Generated by `tools/hw/opentitan-aes/masked/generate.sh`. The flip-flops of `%s` are"
          % name),
         "grouped by the variables of their inputs `D`: the stable signals in the support of `D`",
         "(`Cslib.Digital.Netlist.support`) other than the control signals `%sControl`." % name,
         "Each group is its variables, the gates of the union of the inputs' cones in topological",
         ("order (closed: `Cslib.Digital.Netlist.coneClosed`, checked per group), and the "
          "inputs; the"),
         "support check says that the inputs read nothing beyond the variables and the control",
         "signals, so their truth tables over the variables (`Cslib.Digital.Netlist.truthTable`)",
         "under a valuation of the control signals determine them. %d groups." % len(groups), "-/",
         "", "@[expose] public section", "", "namespace %s" % namespace, "",
         "open Cslib.Digital Cslib.Digital.Netlist", "",
         "/-- The control signals of `%s`: stable signals fixed by the protocol. -/" % name]
    L += wrap_list("def %sControl : List ℕ := [" % name, [str(x) for x in sorted(control)], "]")[0]
    L += [""]
    names = []
    for i, (vs, c, ds) in enumerate(groups):
        g = "%sGroup%d" % (name, i)
        names.append(g)
        L += ["/-- Register group %d: %d variable(s), %d gate(s), %d input(s). -/"
              % (i, len(vs), len(c), len(ds)),
              "def %s : List ℕ × List ℕ × List ℕ :=" % g]
        for start, items, end in (("  ([", vs, "],"), ("   [", c, "],"), ("   [", ds, "])")):
            if items:
                L += wrap_list(start, [str(x) for x in items], end)[0]
            else:
                L.append(start + end)
        L += ["",
              "theorem %s_closed : %s.coneClosed [] %s.2.1 = true := by" % (g, name, g),
              "  decide +kernel",
              ""]
    L += ["/-- The flip-flops by RTL instance (below the top module), with the signals of their",
          "bits `0, 1, …` (`q_o[k]`). -/",
          "def %sRegisterMap : List (String × List ℕ) := [" % name]
    rm = register_map(conv)
    for i, (inst, sigs) in enumerate(rm):
        parts, rest = [], inst
        while len(rest) > 80 and "." in rest[:80]:
            cut = rest.rindex(".", 0, 80)
            parts.append(rest[:cut])
            rest = rest[cut:]
        parts.append(rest)
        L.append("  (\"%s\"" % parts[0] + ("," if len(parts) == 1 else " ++"))
        for j, part in enumerate(parts[1:]):
            L.append("    \"%s\"" % part + ("," if j + 2 == len(parts) else " ++"))
        L += wrap_list("    [", [str(s) for s in sigs], "])" + ("," if i + 1 < len(rm) else "]"))[0]
    L += [""]
    L += ["/-- All register groups. -/",
          "def %sGroups : List (List ℕ × List ℕ × List ℕ) :=" % name]
    L += wrap_list("  [", names, "]")[0]
    L += ["", "end %s" % namespace, ""]
    text = "\n".join(L)
    for line in text.split("\n"):
        if len(line) > 100:
            raise SystemExit("generated line too long: " + line[:60])
    Path(outf).write_text(text)
    print("register groups %d" % len(groups))


def lean_name_ok(s):
    return re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", s) is not None


def main():
    src, top, outf, namespace, name, header_file = sys.argv[1:7]
    # optional: a cones module, with the control ports and the instances of control flip-flops
    cones_out = sys.argv[7] if len(sys.argv) > 7 else None
    control_ports = sys.argv[8].split(",") if len(sys.argv) > 8 else []
    control_insts = sys.argv[9].split(",") if len(sys.argv) > 9 else []
    checks_prefix = sys.argv[10] if len(sys.argv) > 10 else None
    if not lean_name_ok(name):
        raise SystemExit("bad Lean name")
    module = json.load(open(src))["modules"][top]
    conv = Converter(module)
    conv.run()
    header = Path(header_file).read_text().rstrip("\n")
    base = conv.base()
    entries = ["(.%s, [%s])" % (op, ", ".join(map(str, args))) for op, args in conv.gates]
    chunks = [entries[i:i + CHUNK] for i in range(0, len(entries), CHUNK)]
    regs = conv.register_names()
    ports = ["* `%s`: %d bit(s), signals `%d` to `%d`." % (n, w, s, s + w - 1)
             for n, s, w in conv.ports]
    regtab = register_lines(regs, base - len(regs))
    L = [header, "", "module", "-- upstream: local-only (tests)", "",
         "public import CslibFrontier.Languages.Digital.GlitchCone", "",
         "/-! # The netlist of OpenTitan's `%s`" % top, "",
         "Generated by `tools/hw/opentitan-aes/masked/generate.sh`; see that directory's README.",
         ("The netlist has %d inputs, %d flip-flops and %d gates (signals `0` to `%d`), "
          "numbered as in") % (conv.inputs, len(conv.dffs), len(conv.gates),
                               base + len(conv.gates) - 1),
         "`Cslib.Digital.Netlist`: the inputs, the flip-flop outputs, the gates.", "",
         "## Inputs, by port (the clock excluded)", ""] + ports + [
         "", "## Flip-flops: the register boundaries", "",
         "Runs of flip-flops of one RTL instance, with the nets they drive (or the source location",
         "of their process in the Verilog written by sv2v when the synthesis kept no name).", ""
         ] + regtab + [
         "-/", "", "@[expose] public section", "", "namespace %s" % namespace, "",
         "open Cslib.Digital", ""]
    for j, ch in enumerate(chunks):
        L.append("/-- Gates %d to %d. -/" % (j * CHUNK, j * CHUNK + len(ch) - 1))
        L.append("def %sGates%d : List (Op × List ℕ) := [" % (name, j))
        L += ["  " + e + "," for e in ch[:-1]] + ["  " + ch[-1] + "]", ""]
    L += ["/-- The ports of `%s` (the clock excluded), each with the signals of its bits, the least"
          % top, "significant first. -/",
          "def %sPorts : List (String × List ℕ) := [" % name]
    pl = []
    for pname, sigs in conv.port_signals:
        pl += wrap_list("(\"%s\", [" % pname, [str(s) for s in sigs], "])")
    L += ["  " + x for x in join_items(pl)] + [""]
    L += ["/-- The netlist of `%s`. -/" % top,
          "def %s : Netlist where" % name,
          "  inputs := %d" % conv.inputs,
          "  next :="]
    cur, lines = "    [", []
    for i, x in enumerate(conv.next):
        piece = str(x) + ("," if i + 1 < len(conv.next) else "]")
        if len(cur) + len(piece) + 1 > 100:
            lines.append(cur.rstrip())
            cur = "     "
        cur += piece + " "
    lines.append(cur.rstrip())
    L += lines
    L += wrap_terms("  gates := ", ["%sGates%d" % (name, j) for j in range(len(chunks))])
    L += [""]
    L += ["/-- The supports of all signals of `%s` (`Cslib.Digital.Netlist.support`): %d bits"
          % (name, base),
          "per signal, packed, as 256-bit limbs, the least significant first. -/",
          "def %sSupports : ℕ := Netlist.ofLimbs [" % name]
    limbs = support_limbs(conv, base)
    L += ["  0x%s," % l for l in limbs[:-1]] + ["  0x%s]" % limbs[-1], "",
          "/-- **The support certificate is valid** (`Cslib.Digital.Netlist.supportCheck`). -/",
          "theorem %s_supportCheck : %s.supportCheck %sSupports = true := by"
          % (name, name, name),
          "  decide +kernel", "",
          "/-- The netlist is well formed: the gates are in topological order. -/",
          "theorem %s_wellFormed : %s.WellFormed = true := by" % (name, name),
          "  decide +kernel", "",
          "/-- The numbers of inputs, flip-flops and gates. -/",
          "theorem %s_size :" % name,
          "    %s.inputs = %d ∧ %s.regs = %d ∧ %s.gates.length = %d := by"
          % (name, conv.inputs, name, len(conv.dffs), name, len(conv.gates)),
          "  decide +kernel", "", "end %s" % namespace, ""]
    text = "\n".join(L)
    for line in text.split("\n"):
        if len(line) > 100:
            raise SystemExit("generated line too long: " + line[:60])
    Path(outf).write_text(text)
    if cones_out:
        control = set()
        for pname, sigs in [(n, list(range(s, s + w))) for n, s, w in conv.ports]:
            if pname in control_ports:
                control |= set(sigs)
        first = base - len(regs)
        control |= {first + i for i, (inst, _) in enumerate(regs) if inst in control_insts}
        write_cones(conv, control, cones_out, namespace, name, header)
        if checks_prefix:
            write_model_checks(conv, control, checks_prefix, namespace, name, header)
    print("inputs %d, flip-flops %d, gates %d, chunks %d"
          % (conv.inputs, len(conv.dffs), len(conv.gates), len(chunks)))


if __name__ == "__main__":
    main()
