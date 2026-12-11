/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.NetlistSubckt
import all CslibFrontierTests.NetlistText

/-! # Tests for hierarchical netlist text

Every check below is evaluated by the kernel (`decide +kernel`). The regressions on KiCad exports,
which read committed files with `include_str`, are in `CslibFrontierTests.KiCad.NetlistSubckt`.

* **ngspice's names**: the nested example of §13.8.3 of the ngspice manual flattens to the
  names ngspice 45 lists for it (`listing e`), up to case, in the same order.
* **Agreement** with `parse` on a flat text, and the ground `GND` read as `0` in node positions
  only: a value `gnd` is rejected, and an element or a subcircuit named `gnd` is not renamed.
* **Rejections**, with messages: a recursive subcircuit, an undefined subcircuit, a call with
  the wrong number of nodes, a recursive and a missing included file, a `.end` in an included
  file, nested definitions, a missing `.ends`, a `.ends` of another name, a `.probe` inside a
  definition, a `.` in a name, subcircuit parameters, a port `0`, duplicate ports and duplicate
  subcircuit names.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.NetlistSubckt

open Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.NetlistText (errorOf)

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
example : (parseHier [] nestedText).toOption.map (·.probes) = some [.voltage 2 0] := by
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
example : (parseHier [] ".title RC\nV1 /in GND dc 0 ac 1\nR1 /in /out 1k\nC1 /out gnd 1u\n\
    .probe v /out Gnd\n.end\n").toOption = (parse rcText).toOption := by
  decide +kernel
example : errorOf (parse ".title RC\nV1 /in GND dc 0 ac 1\n.end\n") = some "malformed nodes" := by
  decide +kernel

/-- `gnd` is the ground only in node positions: a value `gnd` is still rejected. -/
example : errorOf (parseHier [] "t\nR1 a b gnd\n.end\n") = some "malformed value: gnd" := by
  decide +kernel
example : errorOf (parseHier [] "t\nV1 a 0 dc gnd\n.end\n") = some "malformed source" := by
  decide +kernel

/-- An element named `Gnd` can be probed by its current, as by `parse`. -/
example : (parseHier [] "t\nGnd a 0 a 0 1m\nR1 a 0 1k\n.probe i Gnd\n.end\n").toOption =
      (parse "t\nGnd a 0 a 0 1m\nR1 a 0 1k\n.probe i Gnd\n.end\n").toOption ∧
    (parse "t\nGnd a 0 a 0 1m\nR1 a 0 1k\n.probe i Gnd\n.end\n").toOption.isSome := by
  decide +kernel

/-- A subcircuit named `gnd` can be called. -/
example : (parseHier [] "t\nX1 a b gnd\n.subckt gnd p q\nR1 p q 1k\n.ends\n.end\n").toOption.map
    (·.branchNames) = some ["R.X1.R1".toList] := by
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
