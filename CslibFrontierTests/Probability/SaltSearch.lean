/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Probability.KWiseIndependent.FallingMoment
public import CslibFrontier.Probability.KWiseIndependent.SaltSearch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Witnesses and Bounds for `SaltSearch` and General `FallingMoment` Helpers

1. **Concrete `SaltSearch` witnesses:**
   - Colliding-then-valid `toySaltHash : ℕ × Fin 2 → Fin (2 ^ 1)` verifying `SaltCollisionFree`,
     `minValidSalt = 1`, `saltCollisionFree_minValidSalt`, `minValidSalt_mono`, and
     `supMinValidSaltMasked = 1`.
   - Non-vacuous finite-universe `2`-wise independent witnesses exercising
     `dens_minValidSalt_eq_sMax_le`, `avg_minValidSalt_succ_le_two`,
     `avg_sup_minValidSalt_succ_le_add_two`, `dens_sum_log_minValidSalt_gt_le`, and
     `dens_sum_log_supMinValidSalt_gt_le`.
2. **Unified masking and hash-load checks (`FallingMoment`):**
   - Evaluates `maskLowBits`, `IsKWiseIndependentHash.maskLowBits`, `hashLoad`, `sum_hashLoad_eq`,
     `hashLoad_restrict_eq_card_hit`, `sum_expect_hashHitIndicator_eq`, `hashLoad_filter_and_eq`,
     and `dens_sum_restrict_gt_le_two_pow` on concrete finite hash families.
-/

public section

namespace CslibFrontierTests.Probability.SaltSearch

open Cslib.Probability
open Finset Fintype
open scoped BigOperators

/-- Toy salted hash on `Fin 2` that collides at salt `0` and is collision-free at salt `1`. -/
@[expose] def toySaltHash : ℕ × Fin 2 → Fin (2 ^ 1)
  | (0, _) => 0
  | (_, x) => ⟨x.val, x.isLt⟩

/-- Concrete witness: `toySaltHash` collides at salt `0`, succeeds at salt `1`, and satisfies
`saltCollisionFree_minValidSalt`, `minValidSalt_mono`, `minValidSalt_eq_of_scf_iff`,
`supMinValidSaltMasked_eq_of_bij`, and `supMinValidSaltMasked = 1`. -/
theorem test_minValidSalt_concrete :
    ¬ SaltCollisionFree toySaltHash Finset.univ 0 ∧
      SaltCollisionFree toySaltHash Finset.univ 1 ∧
      minValidSalt toySaltHash Finset.univ 4 = 1 ∧
      SaltCollisionFree toySaltHash Finset.univ (minValidSalt toySaltHash Finset.univ 4) ∧
      minValidSalt toySaltHash {0} 4 ≤ minValidSalt toySaltHash Finset.univ 4 ∧
      supMinValidSaltMasked (fun _ => 1) toySaltHash Finset.univ 4 = 1 ∧
      supMinValidSaltMasked (fun _ => 1)
        (fun (p : ℕ × Bool) => toySaltHash (p.1, ⟨if p.2 then 1 else 0, by cases p.2 <;> decide⟩))
        Finset.univ 4 = 1 := by
  have h0 : ¬ SaltCollisionFree toySaltHash Finset.univ 0 := by
    intro h
    exact (h 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)) rfl
  have h1 : SaltCollisionFree toySaltHash Finset.univ 1 := by
    intro u _ v _ huv
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · decide
    · decide
    · exact absurd rfl huv
  have hmin : minValidSalt toySaltHash Finset.univ 4 = 1 :=
    minValidSalt_eq_of_first toySaltHash Finset.univ (by decide) h1 fun t ht => by
      have : t = 0 := by omega
      subst this
      exact h0
  have hsup : supMinValidSaltMasked (fun _ => 1) toySaltHash Finset.univ 4 = 1 := by
    have hsub : (Finset.univ : Finset (Fin 2)).powerset.filter (fun Q' => 2 ≤ #Q') =
        {Finset.univ} := by
      decide
    unfold supMinValidSaltMasked
    rw [hsub, Finset.sup_singleton]
    refine minValidSalt_eq_of_first _ Finset.univ (by decide) (fun u _ v _ huv => ?_) fun t ht => ?_
    · fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide
    · have : t = 0 := by omega
      subst this
      intro h
      exact (h 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)) rfl
  have hbij : supMinValidSaltMasked (fun _ => 1)
      (fun p : ℕ × Bool => toySaltHash (p.1, ⟨if p.2 then 1 else 0, by cases p.2 <;> decide⟩))
      Finset.univ 4 = 1 :=
    (supMinValidSaltMasked_eq_of_bij (fun _ => 1) _ toySaltHash Finset.univ Finset.univ 4
      (fun b => ⟨if b then 1 else 0, by cases b <;> decide⟩) (fun _ _ => Finset.mem_univ _)
      (fun a b h => by cases a <;> cases b <;> simp at h ⊢)
      (fun v _ => by
        fin_cases v
        · exact ⟨false, Finset.mem_univ _, rfl⟩
        · exact ⟨true, Finset.mem_univ _, rfl⟩)
      fun _ _ _ _ => rfl).trans hsup
  exact ⟨h0, h1, hmin,
    saltCollisionFree_minValidSalt toySaltHash Finset.univ (by simp [hmin]),
    minValidSalt_mono toySaltHash (by decide) 4, hsup, hbij⟩

open Classical in
/-- Non-vacuous finite-universe `2`-wise independent witness exercising `SaltSearch` tail,
expectation (`≤ 2`), and subset-supremum (`≤ #B + 2`) bounds. -/
theorem test_saltSearch_finite_witness :
    let H : (Fin 1 × Bool → Fin (2 ^ 4)) → ℕ × Bool → Fin (2 ^ 4) :=
      fun f p => if h : p.1 < 1 then f (⟨p.1, h⟩, p.2) else 0
    (dens ({f : Fin 1 × Bool → Fin (2 ^ 4) | minValidSalt (H f) Finset.univ 1 = 1} :
      Finset _) : ℝ) ≤ (1 : ℝ) / 4 ∧
    (∑ f : Fin 1 × Bool → Fin (2 ^ 4),
      ((minValidSalt (H f) Finset.univ 1 + 1 : ℕ) : ℝ)) /
      Fintype.card (Fin 1 × Bool → Fin (2 ^ 4)) ≤ 2 ∧
    (∑ f : Fin 1 × Bool → Fin (2 ^ 4),
      ((supMinValidSaltMasked (fun _ => 4) (H f) Finset.univ 1 + 1 : ℕ) : ℝ)) /
      Fintype.card (Fin 1 × Bool → Fin (2 ^ 4)) ≤ ((Finset.univ : Finset Bool).card : ℝ) + 2 := by
  intro H
  have hh_eq : (fun (f : Fin 1 × Bool → Fin (2 ^ 4)) (p : Fin 1 × Bool) => H f (p.1.val, p.2)) =
      id := by
    funext f ⟨s, b⟩
    rw [Fin.eq_zero s]
    simp [H]
  have hh : IsKWiseIndependentHash (2 * 1)
      (fun (f : Fin 1 × Bool → Fin (2 ^ 4)) (p : Fin 1 × Bool) => H f (p.1.val, p.2)) :=
    hh_eq ▸ isKWiseIndependentHash_id (X := Fin 1 × Bool) (Y := Fin (2 ^ 4)) 2
  have hY : 4 * #(Finset.univ : Finset Bool) ^ 2 ≤ Fintype.card (Fin (2 ^ 4)) := by decide
  have hYpos : 0 < Fintype.card (Fin (2 ^ 4)) := by decide
  refine ⟨(dens_minValidSalt_eq_sMax_le hh Finset.univ hY hYpos).trans_eq (pow_one _),
    avg_minValidSalt_succ_le_two hh Finset.univ hY hYpos,
    avg_sup_minValidSalt_succ_le_add_two hh Finset.univ fun m hm2 hmB => ?_⟩
  have hm_eq : m = 2 := Nat.le_antisymm (hmB.trans (by decide)) hm2
  subst hm_eq
  decide

open Classical in
/-- Non-vacuous finite-universe witness instantiating `dens_sum_log_minValidSalt_gt_le` and
`dens_sum_log_supMinValidSalt_gt_le`. -/
theorem test_saltSearch_log_sum_witness :
    let H : (Fin 1 × Fin 2 → Fin (2 ^ 2)) → ℕ × Fin 2 → Fin (2 ^ 2) :=
      fun f p => if h : p.1 < 1 then f (⟨p.1, h⟩, p.2) else 0
    (dens ({f : Fin 1 × Fin 2 → Fin (2 ^ 2) | (3 + 2) * (1 : ℝ) <
      ∑ b ∈ ({0} : Finset (Fin 2)),
        (Nat.log 2 (minValidSalt (maskSaltHash 2 (H f)) {b} 1 + 1) : ℝ)} : Finset _) : ℝ) ≤
      2 * (3 * (1 : ℝ) * 3 / 2 ^ 2) ^ 1 ∧
    (dens ({f : Fin 1 × Fin 2 → Fin (2 ^ 2) | (3 + 2) * (1 : ℝ) <
      ∑ b ∈ ({0} : Finset (Fin 2)),
        (Nat.log 2 (supMinValidSaltMasked (fun _ => 2) (H f) {b} 1 + 1) : ℝ)} :
      Finset _) : ℝ) ≤ 2 * (3 * (1 : ℝ) * 3 / 2 ^ 2) ^ 1 := by
  intro H
  have hh_eq : (fun (f : Fin 1 × Fin 2 → Fin (2 ^ 2)) (p : Fin 1 × Fin 2) => H f (p.1.val, p.2)) =
      id := by
    funext f ⟨s, b⟩
    rw [Fin.eq_zero s]
    simp [H]
  have hh : IsKWiseIndependentHash 2
      (fun (f : Fin 1 × Fin 2 → Fin (2 ^ 2)) (p : Fin 1 × Fin 2) => H f (p.1.val, p.2)) :=
    hh_eq ▸ isKWiseIndependentHash_id (X := Fin 1 × Fin 2) (Y := Fin (2 ^ 2)) 2
  have h1 := dens_sum_log_minValidSalt_gt_le (m := 1) (D := 1) (cap := 1) (kDeg := 2)
    (sMax := 1) le_rfl Nat.one_pos (by decide) (maskExp := fun _ => 2) hh le_rfl le_rfl
    {0} (fun b => {b}) (fun _ _ => by simp) (fun _ _ _ _ h => by simp [h])
    (fun _ _ => ⟨le_rfl, by simp⟩) (μ := 3) (a := 2) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 := dens_sum_log_supMinValidSalt_gt_le (m := 1) (D := 1) (cap := 1) (kDeg := 2)
    (sMax := 1) le_rfl Nat.one_pos (by decide) (maskExp := fun _ => 2) hh le_rfl le_rfl
    {0} (fun b => {b}) (fun _ _ => by simp) (fun _ _ _ _ h => by simp [h])
    (fun _ h2 h1 => absurd (h2.trans h1) (by decide)) (μ := 3) (a := 2)
    (by simpa using (by norm_num : (1 : ℝ) + 1 ≤ 3 * 1)) (by norm_num) (by norm_num)
  simpa only [Nat.cast_one] using And.intro h1 h2

/-- Concrete evaluation of `maskLowBits`, `IsKWiseIndependentHash.maskLowBits`, `hashLoad`,
`sum_hashLoad_eq`, and `dens_sum_restrict_gt_le_two_pow`. -/
theorem test_maskLowBits_and_hashLoad :
    maskLowBits 2 (13 : Fin (2 ^ 4)) = 1 ∧
    IsKWiseIndependentHash 2
      (fun (t : Fin 1 → Fin (2 ^ 4)) x => maskLowBits 2 (t x)) ∧
    (∑ s : Fin (2 ^ 2), hashLoad Fin.val ({0, 1} : Finset (Fin 2)) id
      (({0, 1} : Finset (Fin 2)).restrict fun _ => (0 : Fin (2 ^ 2))) s = 2) ∧
    (dens ({t : Fin 1 → Fin (2 ^ 2) | (6 : ℝ) + 6 <
      ∑ _b ∈ ({0} : Finset (Fin 1)),
        (fun _ (_ : ({0} : Finset (Fin 1)) → Fin (2 ^ 2)) => (1 : ℝ)) _b
          (({0} : Finset (Fin 1)).restrict t)} : Finset _) : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ 1 := by
  have hmask : IsKWiseIndependentHash 2
      (fun (t : Fin 1 → Fin (2 ^ 4)) x => maskLowBits 2 (t x)) :=
    (isKWiseIndependentHash_id (X := Fin 1) (Y := Fin (2 ^ 4)) 2).maskLowBits (by decide)
  have hsum : ∑ s : Fin (2 ^ 2), hashLoad Fin.val ({0, 1} : Finset (Fin 2)) id
      (({0, 1} : Finset (Fin 2)).restrict fun _ => (0 : Fin (2 ^ 2))) s = 2 :=
    (sum_hashLoad_eq Fin.val (fun u => u.isLt.trans (by decide))
      ({0, 1} : Finset (Fin 2)) id _).trans (by decide)
  have hconc := dens_sum_restrict_gt_le_two_pow (m := 1) (K := 1) (kIndep := 2)
    le_rfl (isKWiseIndependentHash_id (X := Fin 1) (Y := Fin (2 ^ 2)) 2) (by decide)
    ({0} : Finset (Fin 1)) (fun b => {b}) (fun _ _ => by simp)
    (fun _ _ _ _ h => by simp [h])
    (fun _ _ => (1 : ℝ)) (fun _ _ _ => ⟨by norm_num, le_rfl⟩)
    (μ := 6) (a := 6) (by norm_num) (by norm_num) le_rfl (by norm_num)
  exact ⟨by decide, hmask, hsum, hconc⟩

open Classical in
/-- Concrete finite check of `hashLoad_restrict_eq_card_hit`, `sum_expect_hashHitIndicator_eq`,
and `hashLoad_filter_and_eq`. -/
theorem test_hashLoad_identities :
    let Z : Finset (Fin 2) := {0, 1}
    let f : Fin 2 → Fin (2 ^ 2) := fun _ => 0
    (hashLoad Fin.val Z id ((Z.image id).restrict f) 0 =
      #{z ∈ Z.image id | hashHitIndicator Fin.val Z id 0 z (f z)}) ∧
    (∑ z ∈ Z.image id,
      (𝔼 v : Fin (2 ^ 2), if hashHitIndicator Fin.val Z id 0 z v then (1 : ℝ) else 0) =
      (#Z : ℝ) / ((2 ^ 2 : ℕ) : ℝ)) ∧
    (hashLoad Fin.val (Z.filter fun u => u = 0 ∧ u = 0) id
      (((Z.filter fun u => u = 0 ∧ u = 0).image id).restrict f) 0 =
      #{u ∈ Z | u = 0 ∧ u = 0 ∧ (Fin.val u ^^^ (f (id u)).val) = (0 : Fin (2 ^ 2)).val}) := by
  intro Z f
  have hinj : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z, id u₁ = id u₂ → Fin.val u₁ = Fin.val u₂ → u₁ = u₂ :=
    fun _ _ _ _ h _ => h
  exact ⟨hashLoad_restrict_eq_card_hit Fin.val Z id hinj f 0,
    sum_expect_hashHitIndicator_eq (kExp := 2) Fin.val (fun u => u.isLt.trans (by decide))
      Z id hinj 0,
    hashLoad_filter_and_eq Fin.val Z (· = 0) (· = 0) id f 0⟩

end CslibFrontierTests.Probability.SaltSearch
