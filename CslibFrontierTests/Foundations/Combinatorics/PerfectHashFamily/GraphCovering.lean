/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.GraphCovering
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for multipartite graph-covering entropy and injective-subset bounds

Concrete tightness, boundary, and non-vacuity witnesses for
`CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.GraphCovering`:

* Tight `K_4` witness for `hansel_bipartite_covering` (`4 · log₂ 4 = 8 = 4 + 4`).
* Empty vertex set (`Fin 0`) boundary witness for
  `card_mul_logb_card_le_sum_card_mul_logb_parts`.
* Tripartite subset-and-image witness on `W = {0, 1, 2} ⊆ Fin 4` for
  `card_mul_logb_card_le_sum_inter_mul_logb_of_card_image_le`.
* Balanced `Fin 4 → Fin 2` witness exercising
  `card_powersetCard_injOn_le_choose_mul_div_pow` and `sum_powersetCard_extension_injOn`.
-/

namespace Cslib.Tests.PerfectHashFamilyGraphCovering

/-- Two complete bipartite graphs (`{0, 1} × {2, 3}` and `{0, 2} × {1, 3}`) cover `K_4` with
total vertex count `4 + 4 = 8 = 4 · log₂ 4`, witnessing exact tightness of
`hansel_bipartite_covering`. -/
example :
    let A : Fin 2 → Finset (Fin 4) := fun i => if i = 0 then {0, 1} else {0, 2}
    let B : Fin 2 → Finset (Fin 4) := fun i => if i = 0 then {2, 3} else {1, 3}
    (Fintype.card (Fin 4) : ℝ) * Real.logb 2 (Fintype.card (Fin 4)) ≤
      ∑ i : Fin 2, ((A i).card + (B i).card : ℝ) ∧
    (Fintype.card (Fin 4) : ℝ) * Real.logb 2 (Fintype.card (Fin 4)) = 8 ∧
    ∑ i : Fin 2, ((A i).card + (B i).card : ℝ) = 8 := by
  intro A B
  refine ⟨hansel_bipartite_covering A B ?_ ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro u v huv
    revert u v huv
    decide
  · rw [Fintype.card_fin, Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  · simp only [Fin.sum_univ_two, A, B]
    norm_num

/-- Empty vertex set boundary witness: `card_mul_logb_card_le_sum_card_mul_logb_parts` holds
without `[Nonempty V]`. -/
example :
    (Fintype.card (Fin 0) : ℝ) * Real.logb 2 (Fintype.card (Fin 0)) ≤
      ∑ _i : Fin 1, ((∅ : Finset (Fin 0)).card : ℝ) * Real.logb 2 (2 : ℕ) :=
  card_mul_logb_card_le_sum_card_mul_logb_parts
    (V := Fin 0) (ι := Fin 1) (fun _ => 2) (fun _ => by decide)
    (fun _ => ∅) (fun _ x => Fin.elim0 x) (fun u => Fin.elim0 u)

/-- Subset-and-image tripartite witness on `W = {0, 1, 2} ⊆ Fin 4`: a single color map separating
`W` into `3` parts yields `3 · log₂ 3 ≤ 3 · log₂ 3`. -/
example :
    let W : Finset (Fin 4) := {0, 1, 2}
    let S : Fin 1 → Finset (Fin 4) := fun _ => {0, 1, 2}
    (W.card : ℝ) * Real.logb 2 W.card ≤
      ∑ i : Fin 1, ((W ∩ S i).card : ℝ) * Real.logb 2 (3 : ℕ) := by
  intro W S
  let c : Fin 1 → Fin 4 → Fin 4 := fun _ x => x
  refine card_mul_logb_card_le_sum_inter_mul_logb_of_card_image_le
    W (fun _ => 3) (fun _ => by decide) S c ?_ ?_
  · intro i
    fin_cases i
    decide
  · intro u hu v hv huv
    exact ⟨0, hu, hv, huv⟩

open Classical in
/-- Balanced parity map `Fin 4 → Fin 2` witnesses `card_powersetCard_injOn_le_choose_mul_div_pow`
at `t = 2` (both sides equal `4`). -/
example :
    let f : Fin 4 → Fin 2 := fun x => ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩
    (((Finset.univ.powersetCard 2).filter
        fun B : Finset (Fin 4) => Set.InjOn f (B : Set (Fin 4))).card : ℝ) ≤
      ((Fintype.card (Fin 2)).choose 2 : ℝ) *
        ((Fintype.card (Fin 4) : ℝ) / (Fintype.card (Fin 2) : ℝ)) ^ 2 := by
  intro f
  convert card_powersetCard_injOn_le_choose_mul_div_pow (by decide) f 2

open Classical in
/-- Prefix-extension double-counting witness for the balanced parity map `Fin 4 → Fin 2` and
`t = 2`: both sides equal `2 · 4 = 8`. -/
example :
    let f : Fin 4 → Fin 2 := fun x => ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩
    ∑ A ∈ Finset.univ.powersetCard (2 - 1),
        ((Finset.univ \ A).filter
          fun x => Set.InjOn f ((insert x A : Finset (Fin 4)) : Set (Fin 4))).card =
      2 *
        ((Finset.univ.powersetCard 2).filter
          fun B : Finset (Fin 4) => Set.InjOn f (B : Set (Fin 4))).card := by
  intro f
  convert sum_powersetCard_extension_injOn f (t := 2) (by decide)

end Cslib.Tests.PerfectHashFamilyGraphCovering
