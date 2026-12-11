/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.PhasorCircuit

/-! # Phasor solutions of a series R–L one-port

`rl`: a `3 Ω` resistor from node 1 to node 2 and a `2 H` inductor from node 2 to ground, driven
at the port `(1, 0)`.

* `rl_phasor`: at every `s` and port current `I` there is a phasor solution, with port voltage
  `(3 + 2 s) I` (so the definitions are not vacuous).
-/

open Complex Cslib.Electrical

set_option linter.privateModule false

namespace CslibFrontierTests.PhasorCircuit

/-- A series R–L one-port. -/
def rl : Netlist := ⟨2, 0, [⟨1, 2, .resistor 3⟩, ⟨2, 0, .inductor 2⟩]⟩

/-- The port across the one-port. -/
def port : Port := ⟨1, 0⟩

/-- The phasor solution of the driven one-port at `s` with port current `I`. -/
noncomputable def sol (s I : ℂ) :
    (Fin (rl.withPorts fun _ : Fin 1 => port).nodes → ℂ) ×
      (Fin (rl.withPorts fun _ : Fin 1 => port).branches.length → ℂ) :=
  (![(3 + 2 * s) * I, 2 * s * I, I], ![I, I, I])

theorem sol_isPhasor (s I : ℂ) :
    (rl.withPorts fun _ : Fin 1 => port).IsPhasor s 0 (sol s I).1 (sol s I).2 := by
  refine ⟨fun k => ?_, fun b => ?_⟩
  · fin_cases k <;> erw [Fin.sum_univ_three] <;>
      simp +decide [sol, rl, port, Netlist.withPorts, Branch.incidence, Netlist.portNode]
  · fin_cases b
    · change (3 + 2 * s) * I - 2 * s * I = ((3 : ℚ) : ℂ) * I
      push_cast; ring
    · change 2 * s * I - 0 = s * ((2 : ℚ) : ℂ) * I
      push_cast; ring
    · change I = ((1 : ℚ) : ℂ) * (I - 0)
      push_cast; ring

/-- **A phasor solution exists** at every `s` and port current `I`; its port voltage is
`(3 + 2 s) I`. -/
theorem rl_phasor (s I : ℂ) :
    rl.PhasorPortBehavior (fun _ : Fin 1 => port) s (fun _ => (3 + 2 * s) * I) (fun _ => I) :=
  ⟨_, _, sol_isPhasor s I, fun _ => by
    simp [sol, potential, port, rl, Netlist.portNode, Netlist.withPorts]⟩

end CslibFrontierTests.PhasorCircuit
