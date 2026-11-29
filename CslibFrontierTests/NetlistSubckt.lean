/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.NetlistSubckt
import CslibFrontier.Languages.Electrical.NetlistCertificate

/-! # Tests for hierarchical netlist text

Every check below is evaluated by the kernel (`decide +kernel`).

* **Two RC stages from KiCad** (`rc2Text`): the SPICE export, by KiCad 10.0.8
  (`kicad-cli sch export netlist --format spice`), of the schematic
  `CslibFrontierTests/Data/KiCad/rc2/rc2.kicad_sch`: a voltage source driving two instances of
  the subcircuit `RCSTAGE` (`R = 1 kΩ`, `C = 1 µF`) of the model file `rcstage.lib`, in cascade.
  The export was run with the project directory mounted at `/srv/rc2` (`bwrap --dev-bind / /
  --tmpfs /srv --bind <dir> /srv/rc2 --chdir /srv/rc2 kicad-cli sch export netlist --format
  spice -o rc2.cir rc2.kicad_sch`), so the `.include` line names `/srv/rc2/rcstage.lib`; the
  files are in `CslibFrontierTests/Data/KiCad/rc2/` and the strings below are their contents
  (the export `rc2.cir` has SHA-256
  `d6244c04fbfdde39f1fbb2f8af35ab0eb730f635f4b365176c119d2249d2453e`). The text flattens to the
  explicit netlist `rc2Parsed`, and a stability certificate is accepted for it, so every
  trajectory of the circuit described by the exported text with zero input converges
  exponentially to its operating point.
* **A KiCad export with hierarchical sheets** (`tinyText`): the export
  `CslibFrontierTests/Data/KiCad/tiny/tiny.spice` (KiCad 10.0.8, SHA-256
  `fbc1c45f7ee36217de4737b8fd1a395df2582a6a4f82895854a8470a961b9ca4`, kept verbatim with the
  absolute `.include` path of the machine it was exported on): KiCad flattens the two instances
  of the sheet `stage.kicad_sch` itself (nets `/stage1/x`, `/stage2/x`, elements `R101`,
  `R201`), and leaves the op-amp symbol as a subcircuit call `XU1 … myop` of `opamp.lib`.
* **ngspice's names**: the nested example of §13.8.3 of the ngspice manual flattens to the
  names ngspice 45 lists for it (`listing e`), up to case, in the same order.
* **Agreement** with `parse` on a flat text, and the ground `GND` read as `0`.
* **Rejections**, with messages: a recursive subcircuit, an undefined subcircuit, a call with
  the wrong number of nodes, a recursive and a missing included file, a `.end` in an included
  file, nested definitions, a missing `.ends`, a `.ends` of another name, a `.probe` inside a
  definition, a `.` in a name, subcircuit parameters, a port `0`, duplicate ports and duplicate
  subcircuit names.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.NetlistSubckt

open Cslib.Electrical Cslib.Electrical.Text

/-- The netlist read from a text, if it is accepted (kernel-decidable). -/
def okOf : Except String ParsedNetlist → Option ParsedNetlist
  | .ok P => some P
  | .error _ => none

/-- The message of a rejected text. -/
def errorOf : Except String ParsedNetlist → Option String
  | .ok _ => none
  | .error e => some e

theorem eq_ok_of_okOf {e : Except String ParsedNetlist} {P : ParsedNetlist}
    (h : okOf e = some P) : e = .ok P := by
  cases e <;> simp_all [okOf]

/-! ### Two RC stages exported by KiCad -/

/-- The SPICE export of `rc2.kicad_sch` by KiCad 10.0.8 (`rc2.cir`; the two blanks at the end of
the `V1` line are KiCad's). -/
def rc2Text : String := ".title KiCad schematic
.include \"/srv/rc2/rcstage.lib\"
V1 /in 0 DC 0 AC 1\x20\x20
XU1 /in /mid 0 RCSTAGE
XU2 /mid /out 0 RCSTAGE
.end
"

/-- The model file `rcstage.lib`, under the name the export includes it by. -/
def rc2Files : List (List Char × String) := [("/srv/rc2/rcstage.lib".toList,
  "* RC low-pass stage: 1 kOhm, 1 uF
.subckt RCSTAGE in out ref
R1 in out 1k
C1 out ref 1u
.ends RCSTAGE
")]

/-- The flat netlist that `rc2Text` describes: the subcircuit's elements renamed as ngspice
does (`R.XU1.R1`, …), its ports connected to the instances' nodes. -/
abbrev rc2Parsed : ParsedNetlist where
  netlist := { nodes := 3, inputs := 1
               branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1000⟩,
                 ⟨2, 0, .capacitor (1/1000000)⟩, ⟨2, 3, .resistor 1000⟩,
                 ⟨3, 0, .capacitor (1/1000000)⟩] }
  probes := []
  nodeNames := ["/in".toList, "/mid".toList, "/out".toList]
  branchNames := ["V1".toList, "R.XU1.R1".toList, "C.XU1.C1".toList, "R.XU2.R1".toList,
    "C.XU2.C1".toList]

/-- **The reading of the exported text**, with its subcircuits flattened. -/
theorem rc2Text_parse : parseHier rc2Files rc2Text = .ok rc2Parsed :=
  eq_ok_of_okOf (by decide +kernel)

/-- The certificate of the flattened `rc2Text` (from an untrusted exact generator). -/
def rc2Cert : NetlistCert where
  dec := {
    k := 2
    r := 6
    T := [[(5, 1)], [(7, 1)], [(6, 1)], [(0, 1)], [(1, 1)], [(4, 1)], [(2, 1)], [(3, 1)]]
    Tᵢ := [[(3, 1)], [(4, 1)], [(6, 1)], [(7, 1)], [(5, 1)], [(0, 1)], [(2, 1)], [(1, 1)]]
    U := [[(7, 1)], [(0, 1)], [(1, 1)], [(3, 1)], [(5, 1)], [(4, 1)], [(2, 1)], [(6, 1)]]
    Uᵢ := [[(1, 1)], [(2, 1)], [(6, 1)], [(3, 1)], [(5, 1)], [(4, 1)], [(7, 1)], [(0, 1)]]
    LE := [[(0, 1)], [(1, 1)]]
    UE := [[(0, (1/1000000 : ℚ))], [(1, (1/1000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(0, (1/1000 : ℚ)), (2, 1)], [(3, 1)], [(0, (-1/1000 : ℚ)),
      (4, 1)], [(5, 1)]]
    UF := [[(0, (-1000))], [(1, (-1)), (3, (-1))], [(2, (-1)), (3, 1)], [(3, (-1000)), (5, 1)],
      [(4, (-1))], [(5, (-1))]]
    K := [[(0, (-1/1000 : ℚ)), (1, (1/1000 : ℚ))], [(0, (-1/1000 : ℚ))], [(0, (1/500 : ℚ)),
      (1, (-1/1000 : ℚ))], [(0, (1/1000 : ℚ))], [(0, (-1/1000 : ℚ)), (1, (1/1000 : ℚ))], []]
    A := [[-2000, 1000], [1000, -1000]] }
  real := { W := [[], [(0, (1/1000 : ℚ))], [(0, (-1/1000 : ℚ))], [(0, (-1/1000 : ℚ))], [],
              [(0, (-1))]]
            B := [[(0, 1000)], []] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(8589935/17179869184 : ℚ), (8589935/17179869184 : ℚ)], [(8589935/17179869184 : ℚ),
    (8589935/8589934592 : ℚ)]]
  lyap := ⟨⟨[[1], [1, 1]], [(8589935/17179869184 : ℚ), (8589935/17179869184 : ℚ)]⟩,
    ⟨[[1], [0, 1]], [(1073741875/1073741824 : ℚ), (1073741875/1073741824 : ℚ)]⟩⟩

/-- **The certificate is accepted** for the circuit described by the exported text. -/
theorem rc2Cert_check : rc2Cert.check rc2Parsed.netlist = true := by decide +kernel

/-- **The guarantee for the circuit described by the KiCad export**: `rc2Text` flattens to a
netlist whose operating point is exponentially stable (`NetlistCert.Guarantee`). -/
theorem rc2Text_guarantee : ∃ P, parseHier rc2Files rc2Text = .ok P ∧ rc2Cert.Guarantee P :=
  ⟨_, rc2Text_parse, NetlistCert.guarantee_of_check rc2Cert_check⟩

/-- Another model file under the same name: the certificate is no longer accepted. -/
example : (match parseHier [("/srv/rc2/rcstage.lib".toList,
    ".subckt RCSTAGE in out ref\nR1 in out 2k\nC1 out ref 1u\n.ends\n")] rc2Text with
    | .ok P => rc2Cert.check P.netlist
    | .error _ => false) = false := by
  decide +kernel

/-- Without the model file, the text is rejected. -/
example : errorOf (parseHier [] rc2Text) = some "unknown file: /srv/rc2/rcstage.lib" := by
  decide +kernel

/-! ### A KiCad export with hierarchical sheets -/

/-- The SPICE export `tiny.spice` by KiCad 10.0.8 (the blank at the end of the `V1` line is
KiCad's). -/
def tinyText : String := ".title KiCad schematic
.include \"/tmp/claude-1000/-home-mpwd-Documents-math-cslib-frontier/10b99b78-f9f3-4dfa-a9\
10-8a95258b8065/scratchpad/r88/decomp/exp-tiny/opamp.lib\"
V1 /in 0 DC 1\x20
R1 /in /mid 1k
XU1 /out1 /fb /vp /vn /fb myop
R2 /out2 0 10k
R101 /mid /stage1/x 1k
C101 /out1 0 100n
R102 /stage1/x /out1 2k
R201 /fb /stage2/x 1k
C201 /out2 0 100n
R202 /stage2/x /out2 2k
.end
"

/-- The model file `opamp.lib`, under the name the export includes it by. -/
def tinyFiles : List (List Char × String) := [("/tmp/claude-1000/-home-mpwd-Documents-math-\
cslib-frontier/10b99b78-f9f3-4dfa-a910-8a95258b8065/scratchpad/r88/decomp/exp-tiny/\
opamp.lib".toList,
  "* single-pole op-amp macromodel, linear
.subckt myop inp inn vp vn out
Rin inp inn 1meg
G1 0 n1 inp inn 1m
R1 n1 0 100meg
C1 n1 0 15.9n
E1 out 0 n1 0 1
.ends myop
")]

/-- The export is accepted: the op-amp's internal node is `XU1.n1`, its elements are qualified
by `XU1`, and the unused ports `vp`, `vn` leave the nodes `/vp`, `/vn` out of the netlist. -/
example : (okOf (parseHier tinyFiles tinyText)).map (fun P => (P.nodeNames, P.branchNames)) =
    some (["/in", "/mid", "/out1", "/fb", "XU1.n1", "/out2", "/stage1/x", "/stage2/x"].map
      String.toList,
      ["V1", "R1", "R.XU1.Rin", "G.XU1.G1", "R.XU1.R1", "C.XU1.C1", "E.XU1.E1", "R2", "R101",
        "C101", "R102", "R201", "C201", "R202"].map String.toList) := by
  decide +kernel

/-! ### ngspice's names -/

/-- The nested example of §13.8.3 of the ngspice manual, with a load and a probe of the inner
internal node. -/
def nestedText : String := "* test node names from subcircuits
V1 a 0 dc 1
Xsub1 a b sub1
R9 b 0 1k
.subckt sub1 n11 n12
Xsub2 n11 n12 sub2
R11 n11 int1 1k
R12 n12 int1 1k
.ends sub1
.subckt sub2 n21 n22
R21 n21 int2 1k
R22 n22 int2 1k
.ends
.probe v Xsub1.Xsub2.int2
.end
"

/-- The flattened elements, with ngspice's names and in ngspice's order (ngspice 45,
`listing e`: `v1 a 0 dc 1`, `r.xsub1.xsub2.r21 a xsub1.xsub2.int2 1k`, …, `r9 b 0 1k`). -/
example : (flatCards [] nestedText).toOption.map (fun cs => cs.filterMap fun
      | .element n ns _ _ => some (n, ns)
      | _ => none) =
    some ([("V1", ["a", "0"]), ("R.Xsub1.Xsub2.R21", ["a", "Xsub1.Xsub2.int2"]),
      ("R.Xsub1.Xsub2.R22", ["b", "Xsub1.Xsub2.int2"]), ("R.Xsub1.R11", ["a", "Xsub1.int1"]),
      ("R.Xsub1.R12", ["b", "Xsub1.int1"]), ("R9", ["b", "0"])].map
        fun (n, ns) => (n.toList, ns.map String.toList)) := by
  decide +kernel

/-- The probe of the internal node is resolved. -/
example : (okOf (parseHier [] nestedText)).map (·.probes) = some [.voltage 2 0] := by
  decide +kernel

/-! ### Agreement with the flat reader, and the ground `GND` -/

/-- An RC filter without subcircuits: read as `parse` reads it. -/
def rcText : String := ".title RC low-pass filter
V1 /in 0 dc 0 ac 1
R1 /in /out 1k
C1 /out 0 1u
.probe v /out
.end
"

example : parseHier [] rcText = parse rcText :=
  parseHier_eq_parse _ _ (by decide +kernel)

/-- `GND`, in any case, is the ground (as in ngspice); `parse` rejects it. -/
example : okOf (parseHier [] ".title RC\nV1 /in GND dc 0 ac 1\nR1 /in /out 1k\nC1 /out gnd 1u\n\
    .probe v /out Gnd\n.end\n") = okOf (parse rcText) := by
  decide +kernel
example : errorOf (parse ".title RC\nV1 /in GND dc 0 ac 1\n.end\n") = some "malformed nodes" := by
  decide +kernel

/-! ### Rejections -/

example : errorOf (parseHier [] "t\nX1 a 0 s\n.subckt s p q\nX2 p q s\n.ends\n.end\n") =
    some "recursive subcircuit call: s" := by
  decide +kernel
example : errorOf (parseHier []
    "t\nX1 a 0 s\n.subckt s p q\nX2 p q u\n.ends\n.subckt u p q\nX3 q p S\n.ends\n.end\n") =
    some "recursive subcircuit call: S" := by
  decide +kernel
example : errorOf (parseHier [] "t\nX1 a 0 t\n.end\n") = some "undefined subcircuit: t" := by
  decide +kernel
example : errorOf (parseHier [] "t\nX1 a 0 b s\n.subckt s p q\nR1 p q 1k\n.ends\n.end\n") =
    some "wrong number of nodes in X1" := by
  decide +kernel
example : errorOf (parseHier [("a".toList, ".include b\n"), ("b".toList, ".include a\n")]
    "t\n.include a\n.end\n") = some "recursive .include: a" := by
  decide +kernel
example : errorOf (parseHier [("a".toList, "R1 x 0 1k\n.end\n")] "t\n.include a\n.end\n") =
    some "`.end` in included file a" := by
  decide +kernel
example : errorOf (parseHier [] "t\n.subckt s p\n.subckt u q\n.ends\n.ends\n.end\n") =
    some "nested .subckt definition" := by
  decide +kernel
example : errorOf (parseHier [] "t\n.subckt s p\nR1 p 0 1k\n.end\n") =
    some "missing .ends for s" := by
  decide +kernel
example : errorOf (parseHier [] "t\n.subckt s p\nR1 p 0 1k\n.ends u\n.end\n") =
    some ".ends name does not match .subckt" := by
  decide +kernel
example : errorOf (parseHier [] "t\n.ends\n.end\n") = some ".ends without .subckt" := by
  decide +kernel
example : errorOf (parseHier [] "t\n.subckt s p\n.probe v p\n.ends\n.end\n") =
    some ".probe inside .subckt" := by
  decide +kernel
example : errorOf (parseHier [] "t\nX1 a 0 s\n.subckt s p q\nR1 p n.1 1k\n.ends\n.end\n") =
    some "`.` in a name in .subckt s" := by
  decide +kernel
example : errorOf (parseHier [] "t\nX1 a.b 0 s\n.subckt s p q\nR1 p q 1k\n.ends\n.end\n") =
    some "`.` in a name of a netlist with subcircuit calls" := by
  decide +kernel
example : errorOf (parseHier [] "t\nX1 a 0 s r=1k\n.subckt s p q\nR1 p q 1k\n.ends\n.end\n") =
    some "malformed subcircuit call: X1" := by
  decide +kernel
example : errorOf (parseHier [] "t\n.subckt s p r=1k\n.ends\n.end\n") =
    some "malformed .subckt" := by
  decide +kernel
example : errorOf (parseHier [] "t\n.subckt s p 0\n.ends\n.end\n") = some "malformed .subckt" := by
  decide +kernel
example : errorOf (parseHier [] "t\n.subckt s p P\n.ends\n.end\n") =
    some "duplicate ports in .subckt s" := by
  decide +kernel
example : errorOf (parseHier [] "t\n.subckt s p\n.ends\n.subckt S q\n.ends\n.end\n") =
    some "duplicate subcircuit names" := by
  decide +kernel
example : errorOf (parseHier [] "t\nX1 a 0 s\nx1 b 0 s\n.subckt s p q\nR1 p q 1k\n.ends\n.end\n")
    = some "duplicate element names" := by
  decide +kernel

end CslibFrontierTests.NetlistSubckt
