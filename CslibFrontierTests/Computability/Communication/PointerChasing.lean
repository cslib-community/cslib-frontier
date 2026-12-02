/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

import CslibFrontier.Computability.Communication.PointerChasing
import CslibFrontier.Computability.Communication.Protocol.Alternating

/-! # Tests for alternating round simulation and deterministic pointer-chasing lower bounds -/

set_option linter.privateModule false

open Cslib.Communication

namespace CslibFrontierTests.Computability.Communication.PointerChasing

/-- Bridge example exercising the initial-Bob branch of `AlternatingProtocol.exists_ofProtocol`:
a Bob-first `Protocol` of depth `1` embeds into a `1`-round Alice-first `AlternatingProtocol` via a
leading zero-bit Alice round with `P.comm ≤ 1`, strictly below the `2`-bit depth produced by
`Protocol.alternate true` (which prepends a constant dummy Alice bit). -/
example :
    let p : Protocol Bool Bool Bool := .bob id (.output false) (.output true)
    (p.alternate true).depth = 2 ∧
      ∃ P : AlternatingProtocol Bool Bool Bool 1,
        P.comm ≤ 1 ∧ P.comm < (p.alternate true).depth ∧ ∀ x y, P.run x y = y := by
  intro p
  have halt : (p.alternate true).depth = 2 := rfl
  obtain ⟨P, hcomm, hrun⟩ := AlternatingProtocol.exists_ofProtocol 1 p (by simp [p])
  refine ⟨halt, P, by simpa [p] using hcomm, by simp [p, halt] at hcomm ⊢; omega, fun x y ↦ ?_⟩
  rw [hrun]
  cases y <;> rfl

/-- Two-round initial-Bob bridge example where Bob sends a bit and Alice replies: embeds into a
`2`-round Alice-first `AlternatingProtocol` without increasing the `2`-bit communication budget. -/
example :
    ∃ P : AlternatingProtocol Bool Bool Bool 2,
      P.comm ≤ 2 ∧ ∀ x y, P.run x y = (x && y) := by
  let p : Protocol Bool Bool Bool :=
    .bob id (.output false) (.alice id (.output false) (.output true))
  obtain ⟨P, hcomm, hrun⟩ := AlternatingProtocol.exists_ofProtocol 2 p (by simp [p])
  refine ⟨P, by simpa [p] using hcomm, fun x y ↦ ?_⟩
  rw [hrun]
  cases x <;> cases y <;> rfl

/-- Concrete alternating pointer chase on `Fin 4`: `a` shifts by `+ 1` and `b` shifts by `+ 2`,
visiting `a 0 = 1`, `b (a 0) = 3`, and `a (b (a 0)) = 0`. -/
example :
    let a : Fin 4 → Fin 4 := fun i ↦ i + 1
    let b : Fin 4 → Fin 4 := fun i ↦ i + 2
    chaseFrom (0 : Fin 4) 0 a b = 1 ∧
      chaseFrom (0 : Fin 4) 1 a b = 3 ∧
      chaseFrom (0 : Fin 4) 2 a b = 0 := by
  decide

/-- Concrete unrestricted deterministic communication complexity of `⌊16 / 8⌋ = 2`-pointer chasing
with least-significant output bit `firstBit` on `Fin 16` strictly exceeds `2`. -/
example :
    (2 : ℕ∞) <
      Protocol.ecomplexityFun fun b a : Fin 16 → Fin 16 ↦
        pointerChasing firstBit (by decide) 2 a b :=
  div_eight_lt_ecomplexityFun_pointerChasing_firstBit (n := 16) (by decide) ⟨8, rfl⟩

end CslibFrontierTests.Computability.Communication.PointerChasing
