/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.KPlayerXOR.Gluing

/-!
# Tests for `KPlayerXOR.Gluing`

Concrete witnesses exercising `GeneralizedXORGame.glue`, `mem_support_glue_iff`,
`norm_tensorBias_sq_le_glue`, `norm_tensorBias_le_of_isEmpty`, and
`exists_tensorBias_decay_of_orderedContradiction` from [Braverman and Minzer][BravermanMinzer2026].
-/

namespace CslibFrontierTests.Computability.PCP.KPlayerXOR.Gluing

open Cslib.PCP Cslib.PCP.GeneralizedXORGame
open Cslib.Probability.PMF (uniformOfFintype)

/-- Uniform 1-player `ZMod 2` game with both targets `0` and `1` in its support: gluing on `univ`
produces a `0`-player game with two distinct targets in support, and `OrderedContradiction` yields
strict exponential decay of `tensorBias`. -/
example :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let Φ : GeneralizedXORGame 2 Unit (fun _ => Unit) :=
      ⟨uniformOfFintype ((∀ _ : Unit, Unit) × ZMod 2)⟩
    ((fun q : {j : Unit // j ∉ (Finset.univ : Finset Unit)} ⊕
        {j : Unit // j ∉ (Finset.univ : Finset Unit)} =>
        match q with
        | .inl j => False.elim (j.property (Finset.mem_univ _))
        | .inr j => False.elim (j.property (Finset.mem_univ _)),
      (1 : ZMod 2)) ∈ (Φ.glue Finset.univ).dist.support) ∧
    (∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (n : ℕ) (a : Fin n → ZMod 2), (∀ r, a r ≠ 0) →
        ∀ (F : ∀ _ : Unit, (Fin n → Unit) → ℂ), (∀ i x, ‖F i x‖ ≤ 1) →
          ‖Φ.tensorBias a F‖ ≤ ρ ^ n) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro Φ
  have hmem :
      ((fun q : {j : Unit // j ∉ (Finset.univ : Finset Unit)} ⊕
          {j : Unit // j ∉ (Finset.univ : Finset Unit)} =>
          match q with
          | .inl j => False.elim (j.property (Finset.mem_univ _))
          | .inr j => False.elim (j.property (Finset.mem_univ _)),
        (1 : ZMod 2)) ∈ (Φ.glue Finset.univ).dist.support) := by
    rw [mem_support_glue_iff]
    exact ⟨fun _ => (), 1, fun _ => (), 0, by simp [Φ], by simp [Φ], fun _ _ => rfl,
      fun j => False.elim (j.property (Finset.mem_univ _)),
      fun j => False.elim (j.property (Finset.mem_univ _)), sub_zero 1⟩
  let R : OrderedContradiction Φ 2 :=
    { challenge := fun
        | ⟨0, _⟩ => (fun _ => (), 1)
        | ⟨1, _⟩ => (fun _ => (), 0)
      sign := fun
        | ⟨0, _⟩ => true
        | ⟨1, _⟩ => false
      mem_support := fun r => by fin_cases r <;> simp [Φ]
      target_ne_zero := by decide
      word_eq_one := fun _ => by
        change FreeGroup.mk [((), true), ((), false)] = 1
        simpa [FreeGroup.of, FreeGroup.invRev] using mul_inv_cancel (FreeGroup.of ()) }
  obtain ⟨ρ, hρ_nn, hρ_lt, hdecay⟩ := exists_tensorBias_decay_of_orderedContradiction Φ R
  exact ⟨hmem, ρ, hρ_nn, hρ_lt, fun n a ha F hF => by
    simpa only [Fintype.card_fin] using hdecay (Fin n) a ha F hF⟩

/-- Concrete 2-player gluing witness: gluing a uniform 2-player `ZMod 2` game on `{0}` leaves
player `1` duplicated into `inl ⟨1, _⟩` and `inr ⟨1, _⟩`, and satisfies tensorized
Cauchy–Schwarz. -/
example (a : Fin 2 → ZMod 2) (F : ∀ _ : Fin 2, (Fin 2 → Bool) → ℂ) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let Φ : GeneralizedXORGame 2 (Fin 2) (fun _ => Bool) :=
      ⟨uniformOfFintype ((∀ _ : Fin 2, Bool) × ZMod 2)⟩
    let I : Finset (Fin 2) := {0}
    (gluePair I (fun _ => true) (fun _ => false), (1 : ZMod 2)) ∈ (Φ.glue I).dist.support ∧
      ‖Φ.tensorBias a F‖ ^ 2 ≤ ‖(Φ.glue I).tensorBias a (glueStrat I F)‖ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro Φ I
  refine ⟨?_, norm_tensorBias_sq_le_glue Φ I a F hF⟩
  rw [mem_support_glue_iff]
  exact ⟨fun i => if i = 0 then false else true, 1, fun _ => false, 0,
    by simp [Φ], by simp [Φ],
    fun i hi => by
      have hi0 : i = 0 := Finset.mem_singleton.mp hi
      simp [hi0],
    fun j => by
      have hj0 : j.val ≠ 0 := fun h => j.property (Finset.mem_singleton.mpr h)
      simp [gluePair, hj0],
    fun _ => rfl, sub_zero 1⟩

end CslibFrontierTests.Computability.PCP.KPlayerXOR.Gluing
