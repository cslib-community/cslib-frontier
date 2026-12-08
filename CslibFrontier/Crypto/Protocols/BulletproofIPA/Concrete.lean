/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BulletproofIPA
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Concrete Security and Knowledge Extraction for Bulletproofs IPA

This module lifts the algebraic 4-special-soundness extractor and discrete-log relation calculus of
`CslibFrontier.Crypto.Protocols.BulletproofIPA` into concrete `Game.succProbability` bounds,
knowledge-extraction bounds, and uniform asymptotic `Cslib.Crypto.Game.Indistinguishable` guarantees
over arbitrary finite-field / module families `(F : ℕ → Type, G : ℕ → Type)`:

1. **Challenge-square collision game (`ipaChallengeCollisionGame`,
   `succProbability_ipaChallengeCollisionGame_le`):** bounds the probability that `m n`
   independently sampled unit challenges `x : Fin (m n) → (F n)ˣ` collide on squares
   (`x i ^ 2 = x j ^ 2`, `i ≠ j`) by `(m n).choose 2 * 2 / (Fintype.card (F n) - 1)`.
2. **Round-lifting of discrete-log relations (`liftDLRelation`, `noDLRelation_fold`):** lifts any
   nontrivial `DLRelation (ipaFoldGenerators gens x)` back to `DLRelation gens` and propagates
   `IsEmpty (DLRelation gens)` across arbitrary folding challenges.
3. **Adaptive `k`-round IPA knowledge extraction & relation-free soundness (`IpaProver`,
   `ipaAcceptGame`, `ipaWitnessExtractGame`, `ipaTreeExtractor`, `ipaNoWitnessSoundnessGame`):**
   * Unconditionally proves on arbitrary `(F, G)` (including prime-order cryptographic groups where
     `ipaCommit` is surjective) that every adaptive prover satisfies
     `succProbability (ipaAcceptGame ...) ≤ ipaTreeErrorBound (|F n| - 1) (k n)
     (succProbability (ipaWitnessExtractGame ...) + succProbability (ipaDLRelationGame ...
     (ipaTreeExtractor gens prover)))` (`succProbability_ipaAcceptGame_le_treeErrorBound`), paired
     with conditional Rule-2 `Game.SuccWithin`-backed transfer steps
     (`ipaTree_accept_le_of_reduction_le`, `ipaStep_accept_le_of_reduction_le`; `#4088`, `#5285`,
     `#5293`).
   * For non-surjective, relation-free modules (`IsEmpty (DLRelation (gens n))`, which requires
     module dimension at least the generator count `2 * 2 ^ k n + 1` and fails in prime-order
     groups), proves concrete `6 * k n / (|F n| - 1)` soundness
     (`succProbability_ipaNoWitnessSoundnessGame_le_of_noRelation`) and asymptotic
     indistinguishability (`ipaInteractive_indistinguishable_of_noRelation`).

## Main definitions

* `Cslib.Crypto.Protocols.BulletproofIPA.ipaChallengeCollisionGame`: `m`-sample square collision
  experiment over `(F n)ˣ`.
* `Cslib.Crypto.Protocols.BulletproofIPA.liftDLRelation`: lifts `DLRelation` across one folding
  step `ipaFoldGenerators`.
* `Cslib.Crypto.Protocols.BulletproofIPA.IpaProver`: adaptive `k`-round interactive IPA prover.
* `Cslib.Crypto.Protocols.BulletproofIPA.ipaAcceptGame`: `k`-round interactive acceptance game.
* `Cslib.Crypto.Protocols.BulletproofIPA.ipaWitnessExtractGame`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaTreeExtractor`: `4^k`-leaf witness-or-relation tree
  extractor and witness extraction event.
* `Cslib.Crypto.Protocols.BulletproofIPA.ipaNoWitnessSoundnessGame`: `k`-round witnessless
  soundness game for non-surjective relation-free generator families.
* `Cslib.Crypto.Protocols.BulletproofIPA.ipaTreeErrorBound`: concrete nested `4`-th-root extraction
  bound across `k` rounds.

## Main results

* `Cslib.Crypto.Protocols.BulletproofIPA.succProbability_ipaChallengeCollisionGame_le`: concrete
  `(m n).choose 2 * 2 / (|F n| - 1)` square-collision bound.
* `succProbability_ipaNoWitnessSoundnessGame_le_of_noRelation` (in
  `Cslib.Crypto.Protocols.BulletproofIPA`): information-theoretic `6 * k n / (|F n| - 1)`
  soundness in relation-free modules.
* `Cslib.Crypto.Protocols.BulletproofIPA.succProbability_ipaAcceptGame_le_treeErrorBound`:
  unconditional `4^k`-leaf knowledge-or-relation extraction bound on arbitrary `(F, G)`.
* `Cslib.Crypto.Protocols.BulletproofIPA.ipaInteractive_indistinguishable_of_noRelation`:
  information-theoretic asymptotic soundness in relation-free modules.
-/

public section

namespace Cslib.Crypto.Protocols.BulletproofIPA

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

section ChallengeCollision

/-- Challenge-square collision game: draws `m` independent uniform challenges from `(F n)ˣ` and
wins iff two distinct indices `i ≠ j` share the same square `(x i).val ^ 2 = (x j).val ^ 2`. -/
@[expose] noncomputable def ipaChallengeCollisionGame (F : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] (m : ℕ → ℕ) (n : ℕ) :
    Game := do
  let x ← PMF.uniformOfFintype (Fin (m n) → (F n)ˣ)
  return decide (∃ i j : Fin (m n), i ≠ j ∧ (x i).val ^ 2 = (x j).val ^ 2)

private theorem card_subset_sq_eq_le {F : Type} [Field F] [DecidableEq F] (Sfin : Finset Fˣ)
    (u₀ : Fˣ) :
    (Sfin.filter fun u : Fˣ => u.val ^ 2 = u₀.val ^ 2).card ≤ 2 := by
  have hsub :
      Sfin.filter (fun u : Fˣ => u.val ^ 2 = u₀.val ^ 2) ⊆ ({u₀, -u₀} : Finset Fˣ) := by
    intro u hu
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (Finset.mem_filter.mp hu).2 with h | h
    · rw [Finset.mem_insert]; exact Or.inl (Units.ext h)
    · rw [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Units.ext h)
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

private theorem card_pair_sq_eq_le {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (i j : Fin m) (hij : i ≠ j) :
    (Finset.univ.filter fun x : Fin m → Fˣ => (x i).val ^ 2 = (x j).val ^ 2).card ≤
      2 * (Fintype.card Fˣ) ^ (m - 1) := by
  let bad := Finset.univ.filter fun x : Fin m → Fˣ => (x i).val ^ 2 = (x j).val ^ 2
  let proj (x : Fin m → Fˣ) (t : { t : Fin m // t ≠ j }) : Fˣ := x t.val
  have hfib := Finset.card_eq_sum_card_fiberwise (s := bad)
    (t := (Finset.univ : Finset ({ t : Fin m // t ≠ j } → Fˣ))) (f := proj)
    fun _ _ => Finset.mem_univ _
  have hbound : ∀ g : { t : Fin m // t ≠ j } → Fˣ,
      (bad.filter fun x => proj x = g).card ≤ 2 := fun g => by
    have hinj : Set.InjOn (fun x : Fin m → Fˣ => x j)
        ((bad.filter fun x => proj x = g) : Set (Fin m → Fˣ)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
      funext t
      by_cases ht : t = j
      · exact ht ▸ heq
      · have h1 : proj x₁ ⟨t, ht⟩ = g ⟨t, ht⟩ := congrFun hx₁.2 ⟨t, ht⟩
        have h2 : proj x₂ ⟨t, ht⟩ = g ⟨t, ht⟩ := congrFun hx₂.2 ⟨t, ht⟩
        exact h1.trans h2.symm
    have hmap : Set.MapsTo (fun x : Fin m → Fˣ => x j)
        ((bad.filter fun x => proj x = g) : Set (Fin m → Fˣ))
        (Finset.univ.filter fun u : Fˣ => u.val ^ 2 = (g ⟨i, hij⟩).val ^ 2) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      have hbad := (Finset.mem_filter.mp hx.1).2
      have hxi : x i = g ⟨i, hij⟩ := congrFun hx.2 ⟨i, hij⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hxi ▸ hbad.symm⟩
    exact (Finset.card_le_card_of_injOn _ hmap hinj).trans
      (card_subset_sq_eq_le Finset.univ (g ⟨i, hij⟩))
  calc bad.card = ∑ g : { t : Fin m // t ≠ j } → Fˣ, (bad.filter fun x => proj x = g).card := hfib
    _ ≤ ∑ _g : { t : Fin m // t ≠ j } → Fˣ, 2 := Finset.sum_le_sum fun g _ => hbound g
    _ = 2 * Fintype.card ({ t : Fin m // t ≠ j } → Fˣ) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ = 2 * (Fintype.card Fˣ) ^ (m - 1) := by
        have hfilt : (Finset.univ.filter fun t : Fin m => t ≠ j) = Finset.univ.erase j := by
          ext t; simp [ne_comm]
        rw [Fintype.card_fun, Fintype.card_subtype, hfilt,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]

private theorem card_ordered_pairs {m : ℕ} :
    (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).card = m.choose 2 := by
  have hbi : (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).card =
      (Finset.univ.powersetCard 2 : Finset (Finset (Fin m))).card := by
    refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp; rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hp.2.ne⟩
    · intro p hp q hq heq
      rw [Finset.mem_filter] at hp hq
      have hp1 : p.1 ∈ ({q.1, q.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
      have hp2 : p.2 ∈ ({q.1, q.2} : Finset (Fin m)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hp.2.ne
      · ext <;> [exact congrArg Fin.val h1; exact congrArg Fin.val h2]
      · have : q.2 < q.1 := h1 ▸ h2 ▸ hp.2; exact absurd this (not_lt_of_gt hq.2)
      · exact absurd (h1.trans h2.symm) hp.2.ne
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨(a, b), by simp [hlt], rfl⟩
      · exact ⟨(b, a), by simp [hlt], Finset.pair_comm b a⟩
  rw [hbi, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Concrete square-collision bound:** sampling `m n` independent uniform units in `(F n)ˣ`
collides on a square with probability at most
`((m n).choose 2 * 2) / (Fintype.card (F n) - 1)`. -/
theorem succProbability_ipaChallengeCollisionGame_le (F : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] (m : ℕ → ℕ) (n : ℕ) :
    Game.succProbability (ipaChallengeCollisionGame F m n) ≤
      (((m n).choose 2 * 2 : ℕ) : ℝ≥0) / ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) := by
  classical
  let q := Fintype.card (F n)ˣ
  have hq_pos : 0 < q := Fintype.card_pos
  have hq_eq : q = Fintype.card (F n) - 1 := Fintype.card_units (F n)
  have hprob : ipaChallengeCollisionGame F m n true =
      ((Finset.univ.filter fun x : Fin (m n) → (F n)ˣ =>
          ∃ i j : Fin (m n), i ≠ j ∧ (x i).val ^ 2 = (x j).val ^ 2).card : ℝ≥0∞) /
        ((q : ℝ≥0∞) ^ (m n)) := by
    simp only [ipaChallengeCollisionGame, Bind.bind, Pure.pure, PMF.bind_apply, PMF.pure_apply,
      PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_fun, Fintype.card_fin]
    rw [← Finset.mul_sum, Nat.cast_pow, mul_comm, ← div_eq_mul_inv]
    congr 1
    simp only [Finset.sum_boole, eq_comm (a := true), decide_eq_true_eq]
  have hcard : (Finset.univ.filter fun x : Fin (m n) → (F n)ˣ =>
        ∃ i j : Fin (m n), i ≠ j ∧ (x i).val ^ 2 = (x j).val ^ 2).card ≤
      (m n).choose 2 * (2 * q ^ (m n - 1)) := by
    let P := Finset.univ.filter fun p : Fin (m n) × Fin (m n) => p.1 < p.2
    have hsub : (Finset.univ.filter fun x : Fin (m n) → (F n)ˣ =>
          ∃ i j : Fin (m n), i ≠ j ∧ (x i).val ^ 2 = (x j).val ^ 2) ⊆
        P.biUnion fun p =>
          Finset.univ.filter fun x : Fin (m n) → (F n)ˣ => (x p.1).val ^ 2 = (x p.2).val ^ 2 := by
      intro x hx
      obtain ⟨i, j, hij, hsq⟩ := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_biUnion]
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq⟩⟩
      · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq.symm⟩⟩
    calc _ ≤ (P.biUnion fun p => Finset.univ.filter fun x : Fin (m n) → (F n)ˣ =>
            (x p.1).val ^ 2 = (x p.2).val ^ 2).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P, (Finset.univ.filter fun x : Fin (m n) → (F n)ˣ =>
            (x p.1).val ^ 2 = (x p.2).val ^ 2).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, (2 * q ^ (m n - 1)) := Finset.sum_le_sum fun p hp =>
            card_pair_sq_eq_le p.1 p.2 (Finset.mem_filter.mp hp).2.ne
      _ = (m n).choose 2 * (2 * q ^ (m n - 1)) := by
            rw [Finset.sum_const, smul_eq_mul, card_ordered_pairs (m := m n)]
  rcases Nat.eq_zero_or_pos (m n) with hm0 | hmpos
  · have hfilt : (Finset.univ.filter fun x : Fin (m n) → (F n)ˣ =>
        ∃ i j : Fin (m n), i ≠ j ∧ (x i).val ^ 2 = (x j).val ^ 2) = ∅ := by
      ext x; simp [hm0]
    simp [Game.succProbability, hprob, hfilt]
  · have hpow : (q : ℝ≥0∞) ^ (m n) = q * q ^ (m n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hmpos]
    have hle : ipaChallengeCollisionGame F m n true ≤
        (((m n).choose 2 * 2 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) := by
      rw [hprob, hpow]
      refine (ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _).trans_eq ?_
      have hqne : (q : ℝ≥0∞) ^ (m n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq_pos.ne')
      have hqtop : (q : ℝ≥0∞) ^ (m n - 1) ≠ ⊤ :=
        ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)
      rw [Nat.cast_mul ((m n).choose 2), Nat.cast_mul 2, Nat.cast_pow, ← mul_assoc,
        ENNReal.mul_div_mul_right _ _ hqne hqtop, ← Nat.cast_mul]
    rw [Game.succProbability, ← hq_eq]
    refine le_trans (ENNReal.toNNReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.mpr hq_pos.ne')) hle) ?_
    simp only [ENNReal.toNNReal_div, ENNReal.toNNReal_natCast, le_rfl]

end ChallengeCollision

section RelationLifting

private theorem leftIdx_val {k : ℕ} (i : Fin (2 ^ k)) : (leftIdx i).val = i.val := rfl

private theorem rightIdx_val {k : ℕ} (i : Fin (2 ^ k)) : (rightIdx i).val = 2 ^ k + i.val := rfl

/-- Lift a basis decomposition `d` over `ipaFoldGenerators gens x` back to `gens`. -/
@[expose] def liftDecomp {F : Type*} [Field F] {k : ℕ} (x : Fˣ)
    (d : IPABasisDecomp F (2 ^ k)) : IPABasisDecomp F (2 ^ (k + 1)) where
  a j :=
    if h : j.val < 2 ^ k then (x⁻¹ : Fˣ).val * d.a ⟨j.val, h⟩
    else x.val * d.a ⟨j.val - 2 ^ k, by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
      omega⟩
  b j :=
    if h : j.val < 2 ^ k then x.val * d.b ⟨j.val, h⟩
    else (x⁻¹ : Fˣ).val * d.b ⟨j.val - 2 ^ k, by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
      omega⟩
  z := d.z

private theorem liftDecomp_a_left {F : Type*} [Field F] {k : ℕ} (x : Fˣ)
    (d : IPABasisDecomp F (2 ^ k)) (i : Fin (2 ^ k)) :
    (liftDecomp x d).a (leftIdx i) = (x⁻¹ : Fˣ).val * d.a i := by
  simp only [liftDecomp, leftIdx_val, i.isLt, ↓reduceDIte, Fin.eta]

private theorem liftDecomp_a_right {F : Type*} [Field F] {k : ℕ} (x : Fˣ)
    (d : IPABasisDecomp F (2 ^ k)) (i : Fin (2 ^ k)) :
    (liftDecomp x d).a (rightIdx i) = x.val * d.a i := by
  have hnot : ¬ (2 ^ k + i.val < 2 ^ k) := by omega
  simp only [liftDecomp, rightIdx_val, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

private theorem liftDecomp_b_left {F : Type*} [Field F] {k : ℕ} (x : Fˣ)
    (d : IPABasisDecomp F (2 ^ k)) (i : Fin (2 ^ k)) :
    (liftDecomp x d).b (leftIdx i) = x.val * d.b i := by
  simp only [liftDecomp, leftIdx_val, i.isLt, ↓reduceDIte, Fin.eta]

private theorem liftDecomp_b_right {F : Type*} [Field F] {k : ℕ} (x : Fˣ)
    (d : IPABasisDecomp F (2 ^ k)) (i : Fin (2 ^ k)) :
    (liftDecomp x d).b (rightIdx i) = (x⁻¹ : Fˣ).val * d.b i := by
  have hnot : ¬ (2 ^ k + i.val < 2 ^ k) := by omega
  simp only [liftDecomp, rightIdx_val, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

/-- Basis commitment invariance under `liftDecomp`. -/
theorem ipaBasisCommit_liftDecomp {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}
    (gens : IPAGens F G (2 ^ (k + 1))) (x : Fˣ) (d : IPABasisDecomp F (2 ^ k)) :
    ipaBasisCommit gens (liftDecomp x d) = ipaBasisCommit (ipaFoldGenerators gens x) d := by
  have hsum {f : Fin (2 ^ (k + 1)) → G} : ∑ i : Fin (2 ^ (k + 1)), f i =
      (∑ i : Fin (2 ^ k), f (leftIdx i)) + (∑ i : Fin (2 ^ k), f (rightIdx i)) := by
    have heq : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    let e : Fin (2 ^ k + 2 ^ k) ≃ Fin (2 ^ (k + 1)) := finCongr heq.symm
    rw [← Fintype.sum_equiv e (fun y => f (e y)) f (fun _ => rfl), Fin.sum_univ_add]
    congr 1
  simp only [ipaBasisCommit, ipaFoldGenerators, smul_add, Finset.sum_add_distrib, smul_smul]
  rw [hsum (f := fun j => (liftDecomp x d).a j • gens.g j),
    hsum (f := fun j => (liftDecomp x d).b j • gens.h j)]
  have haL : (∑ i : Fin (2 ^ k), (liftDecomp x d).a (leftIdx i) • gens.g (leftIdx i)) =
      ∑ i : Fin (2 ^ k), (d.a i * (x⁻¹ : Fˣ).val) • leftHalf gens.g i :=
    Finset.sum_congr rfl fun i _ => by rw [liftDecomp_a_left, mul_comm]; rfl
  have haR : (∑ i : Fin (2 ^ k), (liftDecomp x d).a (rightIdx i) • gens.g (rightIdx i)) =
      ∑ i : Fin (2 ^ k), (d.a i * x.val) • rightHalf gens.g i :=
    Finset.sum_congr rfl fun i _ => by rw [liftDecomp_a_right, mul_comm]; rfl
  have hbL : (∑ i : Fin (2 ^ k), (liftDecomp x d).b (leftIdx i) • gens.h (leftIdx i)) =
      ∑ i : Fin (2 ^ k), (d.b i * x.val) • leftHalf gens.h i :=
    Finset.sum_congr rfl fun i _ => by rw [liftDecomp_b_left, mul_comm]; rfl
  have hbR : (∑ i : Fin (2 ^ k), (liftDecomp x d).b (rightIdx i) • gens.h (rightIdx i)) =
      ∑ i : Fin (2 ^ k), (d.b i * (x⁻¹ : Fˣ).val) • rightHalf gens.h i :=
    Finset.sum_congr rfl fun i _ => by rw [liftDecomp_b_right, mul_comm]; rfl
  rw [haL, haR, hbL, hbR]
  change _ = _ + _ + d.z • gens.u
  abel

/-- Lift a nontrivial discrete-log relation over `ipaFoldGenerators gens x` back to `gens`. -/
@[expose] def liftDLRelation {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}
    {gens : IPAGens F G (2 ^ (k + 1))} {x : Fˣ}
    (rel : DLRelation (ipaFoldGenerators gens x)) : DLRelation gens where
  coeffs := liftDecomp x rel.coeffs
  nontrivial := by
    rcases rel.nontrivial with ⟨i, ha⟩ | ⟨i, hb⟩ | hz
    · left; exact ⟨leftIdx i, by
        rw [liftDecomp_a_left]; exact mul_ne_zero (x⁻¹).ne_zero ha⟩
    · right; left; exact ⟨leftIdx i, by
        rw [liftDecomp_b_left]; exact mul_ne_zero x.ne_zero hb⟩
    · right; right; exact hz
  sum_eq_zero := by rw [ipaBasisCommit_liftDecomp, rel.sum_eq_zero]

/-- Relation-freeness is preserved under generator folding. -/
theorem noDLRelation_fold {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}
    (gens : IPAGens F G (2 ^ (k + 1))) (x : Fˣ) (hNo : IsEmpty (DLRelation gens)) :
    IsEmpty (DLRelation (ipaFoldGenerators gens x)) :=
  ⟨fun rel => hNo.false (liftDLRelation rel)⟩

open Classical in
private theorem exists_not_mem_sq_filter {F : Type} [Field F] (Sfin bad : Finset Fˣ)
    (hsub : bad ⊆ Sfin) (hbad : bad.card < Sfin.card) :
    ∃ x ∈ Sfin, x ∉ bad ∧
      (bad ∪ Sfin.filter fun v : Fˣ => v.val ^ 2 = x.val ^ 2) ⊆ Sfin ∧
      (bad ∪ Sfin.filter fun v : Fˣ => v.val ^ 2 = x.val ^ 2).card ≤ bad.card + 2 := by
  have hne : (Sfin \ bad).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hsub]; omega)
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_sdiff] at hx
  refine ⟨x, hx.1, hx.2, Finset.union_subset hsub (Finset.filter_subset _ _), ?_⟩
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_subset_sq_eq_le Sfin x) _)

open Classical in
private theorem card_units_ge_seven_distinct_sq {F : Type} [Field F]
    (Sfin : Finset Fˣ) (hcard : 7 ≤ Sfin.card) :
    ∃ x : Fin 4 → Fˣ, (∀ j, x j ∈ Sfin) ∧
      Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) := by
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < Sfin.card)
  let bad1 := Sfin.filter fun v : Fˣ => v.val ^ 2 = x0.val ^ 2
  have hsub1 : bad1 ⊆ Sfin := Finset.filter_subset _ _
  have hbad1 : bad1.card ≤ 2 := card_subset_sq_eq_le Sfin x0
  obtain ⟨x1, hx1, hnb1, hsub2, hbad2⟩ :=
    exists_not_mem_sq_filter Sfin bad1 hsub1 (by omega)
  let bad2 := bad1 ∪ Sfin.filter fun v : Fˣ => v.val ^ 2 = x1.val ^ 2
  have hbad2' : bad2.card ≤ 4 := by dsimp only [bad2]; omega
  obtain ⟨x2, hx2, hnb2, hsub3, hbad3⟩ :=
    exists_not_mem_sq_filter Sfin bad2 hsub2 (by omega)
  let bad3 := bad2 ∪ Sfin.filter fun v : Fˣ => v.val ^ 2 = x2.val ^ 2
  have hbad3' : bad3.card ≤ 6 := by dsimp only [bad3]; omega
  obtain ⟨x3, hx3, hnb3, _, _⟩ :=
    exists_not_mem_sq_filter Sfin bad3 hsub3 (by omega)
  simp only [bad3, bad2, bad1, Finset.mem_union, Finset.mem_filter,
    not_or, not_and] at hnb1 hnb2 hnb3
  have hx10 : x1.val ^ 2 ≠ x0.val ^ 2 := hnb1 hx1
  have hx20 : x2.val ^ 2 ≠ x0.val ^ 2 := hnb2.1 hx2
  have hx21 : x2.val ^ 2 ≠ x1.val ^ 2 := hnb2.2 hx2
  have hx30 : x3.val ^ 2 ≠ x0.val ^ 2 := hnb3.1.1 hx3
  have hx31 : x3.val ^ 2 ≠ x1.val ^ 2 := hnb3.1.2 hx3
  have hx32 : x3.val ^ 2 ≠ x2.val ^ 2 := hnb3.2 hx3
  refine ⟨![x0, x1, x2, x3], fun j => ?_, fun i j hij => ?_⟩
  · fin_cases j <;> simp [hx0, hx1, hx2, hx3]
  · fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three] <;>
      first
      | exact absurd rfl hij
      | exact hx10 | exact hx20 | exact hx21 | exact hx30 | exact hx31 | exact hx32
      | exact hx10.symm | exact hx20.symm | exact hx21.symm
      | exact hx30.symm | exact hx31.symm | exact hx32.symm

private def sqExcluded {F : Type} [Field F] [Fintype F] [DecidableEq F] (s : Finset Fˣ) :
    Finset Fˣ :=
  s.biUnion fun v => Finset.univ.filter fun u : Fˣ => u.val ^ 2 = v.val ^ 2

private theorem card_sqExcluded_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (s : Finset Fˣ) : (sqExcluded s).card ≤ 2 * s.card := by
  calc (sqExcluded s).card
      ≤ ∑ v ∈ s, (Finset.univ.filter fun u : Fˣ => u.val ^ 2 = v.val ^ 2).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ s, 2 := Finset.sum_le_sum fun v _ => card_subset_sq_eq_le Finset.univ v
    _ = 2 * s.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private theorem sum_sdiff_sqExcluded_ge {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (w : Fˣ → ℝ) (hw1 : ∀ x, w x ≤ 1) (s : Finset Fˣ) :
    (∑ x : Fˣ, w x) - 2 * (s.card : ℝ) ≤ ∑ x ∈ Finset.univ \ sqExcluded s, w x := by
  have hpart := Finset.sum_sdiff (Finset.subset_univ (sqExcluded s)) (f := w)
  have hle : ∑ x ∈ sqExcluded s, w x ≤ (sqExcluded s).card :=
    (Finset.sum_le_sum fun x _ => hw1 x).trans (by simp)
  cast_linarith [card_sqExcluded_le s]

private theorem distinct_sq_sigma_lower {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (w : Fˣ → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (h6 : 6 ≤ ∑ x : Fˣ, w x) :
    (∑ x : Fˣ, w x - 6) ^ 4 ≤
      ∑ t ∈ (Finset.univ : Finset Fˣ).sigma (fun x0 =>
        (Finset.univ \ sqExcluded {x0}).sigma fun x1 =>
          (Finset.univ \ sqExcluded {x0, x1}).sigma fun x2 =>
            Finset.univ \ sqExcluded {x0, x1, x2}),
        ((w t.1 * w t.2.1) * w t.2.2.1) * w t.2.2.2 := by
  let W := ∑ x : Fˣ, w x
  have hd : 0 ≤ W - 6 := by linarith
  have h3 (x0 x1 x2 : Fˣ) :
      W - 6 ≤ ∑ x3 ∈ Finset.univ \ sqExcluded {x0, x1, x2}, w x3 := by
    have hc : ({x0, x1, x2} : Finset Fˣ).card ≤ 3 := by finset_card
    have hs := sum_sdiff_sqExcluded_ge w hw1 {x0, x1, x2}
    cast_linarith
  have h2_sum (x0 x1 : Fˣ) : W - 6 ≤ ∑ x2 ∈ Finset.univ \ sqExcluded {x0, x1}, w x2 := by
    have hc : ({x0, x1} : Finset Fˣ).card ≤ 2 := by finset_card
    have hs := sum_sdiff_sqExcluded_ge w hw1 {x0, x1}
    cast_linarith
  have h1_sum (x0 : Fˣ) : W - 6 ≤ ∑ x1 ∈ Finset.univ \ sqExcluded {x0}, w x1 := by
    have hc : (({x0} : Finset Fˣ).card : ℝ) ≤ 1 := by simp
    linarith [sum_sdiff_sqExcluded_ge w hw1 {x0}]
  have h2 (x0 x1 : Fˣ) : (W - 6) ^ 2 ≤ ∑ x2 ∈ Finset.univ \ sqExcluded {x0, x1},
      w x2 * ∑ x3 ∈ Finset.univ \ sqExcluded {x0, x1, x2}, w x3 :=
    calc (W - 6) ^ 2 = (W - 6) * (W - 6) := sq _
      _ ≤ (∑ x2 ∈ Finset.univ \ sqExcluded {x0, x1}, w x2) * (W - 6) :=
          mul_le_mul_of_nonneg_right (h2_sum x0 x1) hd
      _ = ∑ x2 ∈ Finset.univ \ sqExcluded {x0, x1}, w x2 * (W - 6) := Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum fun x2 _ => mul_le_mul_of_nonneg_left (h3 x0 x1 x2) (hw0 x2)
  have h1 (x0 : Fˣ) : (W - 6) ^ 3 ≤ ∑ x1 ∈ Finset.univ \ sqExcluded {x0}, w x1 *
      ∑ x2 ∈ Finset.univ \ sqExcluded {x0, x1},
        w x2 * ∑ x3 ∈ Finset.univ \ sqExcluded {x0, x1, x2}, w x3 :=
    calc (W - 6) ^ 3 = (W - 6) * (W - 6) ^ 2 := by ring
      _ ≤ (∑ x1 ∈ Finset.univ \ sqExcluded {x0}, w x1) * (W - 6) ^ 2 :=
          mul_le_mul_of_nonneg_right (h1_sum x0) (sq_nonneg _)
      _ = ∑ x1 ∈ Finset.univ \ sqExcluded {x0}, w x1 * (W - 6) ^ 2 := Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum fun x1 _ => mul_le_mul_of_nonneg_left (h2 x0 x1) (hw0 x1)
  have h0 : (W - 6) ^ 4 ≤ ∑ x0 : Fˣ, w x0 * ∑ x1 ∈ Finset.univ \ sqExcluded {x0}, w x1 *
      ∑ x2 ∈ Finset.univ \ sqExcluded {x0, x1},
        w x2 * ∑ x3 ∈ Finset.univ \ sqExcluded {x0, x1, x2}, w x3 :=
    calc (W - 6) ^ 4 = (W - 6) * (W - 6) ^ 3 := by ring
      _ ≤ W * (W - 6) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hd 3)
      _ = ∑ x0 : Fˣ, w x0 * (W - 6) ^ 3 := Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum fun x0 _ => mul_le_mul_of_nonneg_left (h1 x0) (hw0 x0)
  refine h0.trans_eq ?_
  simp only [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
  rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_
  rw [← mul_assoc, Finset.mul_sum]

private theorem distinct_sq_sigma_pairwise {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {x0 x1 x2 x3 : Fˣ}
    (h1 : x1 ∈ Finset.univ \ sqExcluded {x0})
    (h2 : x2 ∈ Finset.univ \ sqExcluded {x0, x1})
    (h3 : x3 ∈ Finset.univ \ sqExcluded {x0, x1, x2}) :
    Pairwise (fun i j => (![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2) := by
  simp only [Finset.mem_sdiff, sqExcluded, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
    not_and] at h1 h2 h3
  have hlt : ∀ i j : Fin 4, i < j →
      (![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2 := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact absurd hij (lt_irrefl _)
      · exact fun h => h1 x0 rfl h.symm
      · exact fun h => h2 x0 (Or.inl rfl) h.symm
      · exact fun h => h3 x0 (Or.inl rfl) h.symm
    · fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
      · exact fun h => h2 x1 (Or.inr rfl) h.symm
      · exact fun h => h3 x1 (Or.inr (Or.inl rfl)) h.symm
    · fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
      · exact fun h => h3 x2 (Or.inr (Or.inr rfl)) h.symm
    · fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

open Classical in
private theorem distinct_sq_weighted_lower {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (w : Fˣ → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (h6 : 6 ≤ ∑ x : Fˣ, w x) :
    (∑ x : Fˣ, w x - 6) ^ 4 ≤
      ∑ x : Fin 4 → Fˣ,
        (if Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then ∏ j, w (x j) else 0) := by
  let T := (Finset.univ : Finset Fˣ).sigma fun x0 =>
    (Finset.univ \ sqExcluded {x0}).sigma fun x1 =>
      (Finset.univ \ sqExcluded {x0, x1}).sigma fun x2 =>
        Finset.univ \ sqExcluded {x0, x1, x2}
  let toVec (t : Σ _x0 : Fˣ, Σ _x1 : Fˣ, Σ _x2 : Fˣ, Fˣ) : Fin 4 → Fˣ :=
    ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  have hinj : Set.InjOn toVec (T : Set _) := by
    intro a _ b _ hab
    have h0 : a.1 = b.1 := congrFun hab 0
    have h1 : a.2.1 = b.2.1 := congrFun hab 1
    have h2 : a.2.2.1 = b.2.2.1 := congrFun hab 2
    have h3 : a.2.2.2 = b.2.2.2 := congrFun hab 3
    rcases a with ⟨a0, a1, a2, a3⟩
    rcases b with ⟨b0, b1, b2, b3⟩
    dsimp only at h0 h1 h2 h3
    subst h0
    subst h1
    subst h2
    subst h3
    rfl
  have hpair_img : ∀ x ∈ T.image toVec,
      Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) := by
    rintro x hx
    obtain ⟨⟨x0, x1, x2, x3⟩, ht, rfl⟩ := Finset.mem_image.mp hx
    simp only [T, Finset.mem_sigma, Finset.mem_univ, true_and] at ht
    exact distinct_sq_sigma_pairwise ht.1 ht.2.1 ht.2.2
  have hsum_le : ∑ t ∈ T, ∏ j, w (toVec t j) ≤
      ∑ x : Fin 4 → Fˣ,
        (if Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then ∏ j, w (x j) else 0) :=
    calc ∑ t ∈ T, ∏ j, w (toVec t j)
        = ∑ x ∈ T.image toVec, ∏ j, w (x j) :=
          (Finset.sum_image (f := fun x => ∏ j, w (x j))
            fun _ ha _ hb hab => hinj ha hb hab).symm
      _ = ∑ x ∈ T.image toVec,
            (if Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then ∏ j, w (x j) else 0) :=
          Finset.sum_congr rfl fun x hx => by simp only [hpair_img x hx, ↓reduceIte]
      _ ≤ ∑ x : Fin 4 → Fˣ,
            (if Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then ∏ j, w (x j) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => by
            split_ifs
            · exact Finset.prod_nonneg fun _ _ => hw0 _
            · exact le_rfl
  have hprod : ∑ t ∈ T, ∏ j, w (toVec t j) =
      ∑ t ∈ T, ((w t.1 * w t.2.1) * w t.2.2.1) * w t.2.2.2 :=
    Finset.sum_congr rfl fun t _ => by simp [Fin.prod_univ_four, toVec, mul_assoc]
  exact (distinct_sq_sigma_lower w hw0 hw1 h6).trans (hprod ▸ hsum_le)

open Classical in
private theorem ipa_distinct_sq_expectation_bound {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (w : Fˣ → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) :
    (∑ x : Fˣ, w x) / (Fintype.card Fˣ : ℝ) ≤
      6 / (Fintype.card Fˣ : ℝ) + Real.sqrt (Real.sqrt
        (∑ x : Fin 4 → Fˣ, ((Fintype.card Fˣ : ℝ)⁻¹) ^ 4 *
          if Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then
            ∏ j, w (x j) else 0)) := by
  have hqr : (0 : ℝ) < (Fintype.card Fˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  by_cases h6 : ∑ x : Fˣ, w x ≤ 6
  · have hdiv : (∑ x : Fˣ, w x) / (Fintype.card Fˣ : ℝ) ≤ 6 / (Fintype.card Fˣ : ℝ) :=
      div_le_div_of_nonneg_right h6 hqr.le
    linarith [Real.sqrt_nonneg (Real.sqrt
      (∑ x : Fin 4 → Fˣ, ((Fintype.card Fˣ : ℝ)⁻¹) ^ 4 *
        if Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then
          ∏ j, w (x j) else 0))]
  · have h4 := distinct_sq_weighted_lower w hw0 hw1 (le_of_not_ge h6)
    have hmul := mul_le_mul_of_nonneg_left h4 (pow_nonneg (inv_nonneg.mpr hqr.le) 4)
    rw [← mul_pow, inv_mul_eq_div, Finset.mul_sum] at hmul
    have hsq1 := Real.le_sqrt_of_sq_le (by
      simpa only [show ((∑ x : Fˣ, w x - 6) / (Fintype.card Fˣ : ℝ)) ^ 4 =
        (((∑ x : Fˣ, w x - 6) / (Fintype.card Fˣ : ℝ)) ^ 2) ^ 2 by ring] using hmul)
    have hsq2 := Real.le_sqrt_of_sq_le hsq1
    rw [sub_div] at hsq2
    linarith

end RelationLifting

section InteractiveSoundness

/-- Adaptive `k`-round interactive Bulletproofs IPA prover over `(F : ℕ → Type, G : ℕ → Type)`. -/
structure IpaProver (F G : ℕ → Type) [∀ n, Monoid (F n)] (k : ℕ → ℕ) where
  /-- Internal prover state indexed by security parameter `n`. -/
  State : ℕ → Type
  /-- Samples initial state and target commitment `P : G n`. -/
  init : (n : ℕ) → PMF (State n × G n)
  /-- Emits round cross-terms `(L, R)` and challenge-dependent state continuation. -/
  roundStep : (n : ℕ) → ℕ → State n → PMF (IPARound (G n) × ((F n)ˣ → State n))
  /-- Emits final length-`1` witness scalars `(a, b)` after `k n` folding rounds. -/
  final : (n : ℕ) → State n → PMF (F n × F n)

/-- Existence of a valid IPA witness `(a, b)` for `(gens, P)`. -/
@[expose] def HasIpaWitness {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) (P : G) : Prop :=
  ∃ w : IPAWitness F n, ipaCommit gens w = P

open Classical in
/-- Recursive execution of `rem` remaining IPA folding rounds with uniform `Fˣ` challenges. -/
@[expose] noncomputable def runIpaRounds {F G S : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G]
    (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S)))
    (final : S → PMF (F × F)) :
    (rem : ℕ) → S → IPAGens F G (2 ^ rem) → G → PMF Bool
  | 0, s, gens, P => do
    let ⟨a, b⟩ ← final s
    return decide (ipaCommit gens ⟨fun _ => a, fun _ => b⟩ = P)
  | m + 1, s, gens, P => do
    let ⟨round, next⟩ ← roundStep (m + 1) s
    let x ← PMF.uniformOfFintype Fˣ
    runIpaRounds roundStep final m (next x) (ipaFoldGenerators gens x) (ipaFoldTarget P round x)

open Classical in
/-- Acceptance probability game for an interactive `k n`-round IPA prover against `gens n`. -/
@[expose] noncomputable def ipaAcceptGame (F G : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)]
    (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n)) (prover : IpaProver F G k)
    (n : ℕ) : Game := do
  let ⟨s, P⟩ ← prover.init n
  runIpaRounds (prover.roundStep n) (prover.final n) (k n) s (gens n) P

open Classical in
/-- Interactive `k n`-round IPA witnessless-soundness game for non-surjective, relation-free
generator families (`IsEmpty (DLRelation (gens n))`): prover wins iff it opens a commitment `P`
with no valid IPA witness (`¬ HasIpaWitness (gens n) P`). In prime-order cryptographic groups
(`dim_F G = 1` with a nonzero generator), `HasIpaWitness` holds everywhere so this predicate is
unsatisfiable; use `ipaAcceptGame` / `ipaWitnessExtractGame` / `ipaTreeExtractor` there instead. -/
@[expose] noncomputable def ipaNoWitnessSoundnessGame (F G : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)]
    (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n)) (prover : IpaProver F G k)
    (n : ℕ) : Game := do
  let ⟨s, P⟩ ← prover.init n
  let ok ← runIpaRounds (prover.roundStep n) (prover.final n) (k n) s (gens n) P
  return ok && decide (¬ HasIpaWitness (gens n) P)

/-- Discrete-log relation search game against `gens n`. -/
abbrev IpaDLAdversary (F : ℕ → Type) (k : ℕ → ℕ) : Type :=
  (n : ℕ) → PMF (IPABasisDecomp (F n) (2 ^ k n))

open Classical in
/-- Checks whether `d` is a nontrivial discrete-log relation for `gens n`. -/
@[expose] noncomputable def ipaDLRelationGame (F G : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n))
    (adversary : IpaDLAdversary F k) (n : ℕ) : Game := do
  let d ← adversary n
  return decide (((∃ i, d.a i ≠ 0) ∨ (∃ i, d.b i ≠ 0) ∨ d.z ≠ 0) ∧
    ipaBasisCommit (gens n) d = 0)

open Classical in
private theorem noRelation_at_most_six_witnesses {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] {m : ℕ} (gens : IPAGens F G (2 ^ (m + 1)))
    (hNo : IsEmpty (DLRelation gens)) (P : G) (hNoW : ¬ HasIpaWitness gens P)
    (round : IPARound G) :
    (Finset.univ.filter fun x : Fˣ =>
      HasIpaWitness (ipaFoldGenerators gens x) (ipaFoldTarget P round x)).card ≤ 6 := by
  by_contra hlt
  have hge : 7 ≤ (Finset.univ.filter fun x : Fˣ =>
      HasIpaWitness (ipaFoldGenerators gens x) (ipaFoldTarget P round x)).card := by omega
  obtain ⟨x, hxMem, hxPair⟩ := card_units_ge_seven_distinct_sq _ hge
  have hw : ∀ j : Fin 4, ∃ w : IPAWitness F (2 ^ m),
      ipaCommit (ipaFoldGenerators gens (x j)) w = ipaFoldTarget P round (x j) := fun j =>
    (Finset.mem_filter.mp (hxMem j)).2
  let w' : Fin 4 → IPAWitness F (2 ^ m) := fun j => (hw j).choose
  have hw' : ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators gens (x j)) (w' j) = ipaFoldTarget P round (x j) :=
    fun j => (hw j).choose_spec
  cases hres : ipaExtractStep gens P round x hxPair w' hw' with
  | witness w hP => exact hNoW ⟨w, hP⟩
  | relation rel => exact hNo.false rel

open Classical in
private theorem noRelation_round_avg {F G S : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S)))
    (final : S → PMF (F × F)) {m : ℕ} (gens : IPAGens F G (2 ^ (m + 1)))
    (hNo : IsEmpty (DLRelation gens)) (P : G) (hNoW : ¬ HasIpaWitness gens P)
    (p : IPARound G × (Fˣ → S))
    (ih : ∀ x : Fˣ, ¬ HasIpaWitness (ipaFoldGenerators gens x) (ipaFoldTarget P p.1 x) →
      (runIpaRounds roundStep final m (p.2 x) (ipaFoldGenerators gens x)
        (ipaFoldTarget P p.1 x) true).toReal ≤ (6 * m : ℝ) / (Fintype.card F - 1 : ℕ)) :
    (∑' x : Fˣ, (PMF.uniformOfFintype Fˣ x) *
      (runIpaRounds roundStep final m (p.2 x) (ipaFoldGenerators gens x)
        (ipaFoldTarget P p.1 x) true)).toReal ≤
      (6 * (m + 1 : ℕ) : ℝ) / (Fintype.card F - 1 : ℕ) := by
  have hqr : (0 : ℝ) < (Fintype.card Fˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_eq : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  simp only [tsum_fintype, PMF.uniformOfFintype_apply]
  rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  let Sfin := Finset.univ.filter fun x : Fˣ =>
    HasIpaWitness (ipaFoldGenerators gens x) (ipaFoldTarget P p.1 x)
  have hcard : (Sfin.card : ℝ) ≤ 6 :=
    Nat.cast_le.mpr (noRelation_at_most_six_witnesses gens hNo P hNoW p.1)
  have hsum : ∑ x : Fˣ, (runIpaRounds roundStep final m (p.2 x) (ipaFoldGenerators gens x)
      (ipaFoldTarget P p.1 x) true).toReal ≤
      6 + (Fintype.card Fˣ : ℝ) * ((6 * m : ℝ) / (Fintype.card F - 1 : ℕ)) := by
    calc ∑ x : Fˣ, (runIpaRounds roundStep final m (p.2 x) (ipaFoldGenerators gens x)
          (ipaFoldTarget P p.1 x) true).toReal
        ≤ ∑ x : Fˣ, if x ∈ Sfin then (1 : ℝ) else (6 * m : ℝ) / (Fintype.card F - 1 : ℕ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ Sfin
          · simp only [hx, ↓reduceIte]
            exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ true)
          · simp only [hx, ↓reduceIte]; exact ih x (by simpa [Sfin] using hx)
      _ ≤ Sfin.card + (Fintype.card Fˣ : ℝ) * ((6 * m : ℝ) / (Fintype.card F - 1 : ℕ)) := by
          calc ∑ x : Fˣ, (if x ∈ Sfin then (1 : ℝ) else
                  (6 * m : ℝ) / (Fintype.card F - 1 : ℕ))
              ≤ ∑ x : Fˣ, ((if x ∈ Sfin then (1 : ℝ) else 0) +
                  (6 * m : ℝ) / (Fintype.card F - 1 : ℕ)) :=
                Finset.sum_le_sum fun x _ => by
                  split_ifs
                  · exact le_add_of_nonneg_right (by positivity)
                  · rw [zero_add]
            _ = Sfin.card + (Fintype.card Fˣ : ℝ) * ((6 * m : ℝ) / (Fintype.card F - 1 : ℕ)) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                simp
      _ ≤ 6 + (Fintype.card Fˣ : ℝ) * ((6 * m : ℝ) / (Fintype.card F - 1 : ℕ)) :=
          add_le_add hcard le_rfl
  rw [inv_mul_eq_div, ← hcard_eq, div_le_div_iff₀ hqr hqr]
  calc (∑ x : Fˣ, (runIpaRounds roundStep final m (p.2 x) (ipaFoldGenerators gens x)
          (ipaFoldTarget P p.1 x) true).toReal) * (Fintype.card Fˣ : ℝ)
      ≤ (6 + (Fintype.card Fˣ : ℝ) * ((6 * m : ℝ) / (Fintype.card Fˣ : ℝ))) *
          (Fintype.card Fˣ : ℝ) := by
        have := mul_le_mul_of_nonneg_right hsum hqr.le
        simpa only [hcard_eq] using this
    _ = (6 * ((m + 1 : ℕ) : ℝ)) * (Fintype.card Fˣ : ℝ) := by
        field_simp [hqr.ne']; push_cast; ring

open Classical in
private theorem runIpaRounds_succProbability_le_noRelation {F G S : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S))) (final : S → PMF (F × F)) :
    ∀ (rem : ℕ) (s : S) (gens : IPAGens F G (2 ^ rem)) (P : G),
      IsEmpty (DLRelation gens) → ¬ HasIpaWitness gens P →
      (runIpaRounds roundStep final rem s gens P true).toReal ≤
        (6 * rem : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ)
  | 0, s, gens, P, _, hNoW => by
    have hzero : runIpaRounds roundStep final 0 s gens P true = 0 := by
      simp only [runIpaRounds, Bind.bind, Pure.pure, PMF.bind_apply, PMF.pure_apply,
        tsum_eq_zero_iff]
      intro ⟨a, b⟩
      split_ifs with h
      · simp only [true_eq_decide_iff] at h
        exact absurd h fun h' => hNoW ⟨_, h'⟩
      · exact mul_zero _
    simp [hzero]
  | m + 1, s, gens, P, hNo, hNoW => by
    have hsum_le : ∀ p : IPARound G × (Fˣ → S),
        (∑' x : Fˣ, (PMF.uniformOfFintype Fˣ x) *
          (runIpaRounds roundStep final m (p.2 x) (ipaFoldGenerators gens x)
            (ipaFoldTarget P p.1 x) true)) ≤ 1 := fun p => by
      rw [tsum_fintype]
      calc _ ≤ ∑ x : Fˣ, (PMF.uniformOfFintype Fˣ x) * 1 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (PMF.coe_le_one _ true) bot_le
        _ = 1 := by
            simp [Finset.sum_const, nsmul_eq_mul,
              ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
                (ENNReal.natCast_ne_top _)]
    simp only [runIpaRounds, Bind.bind, PMF.bind_apply]
    rw [ENNReal.tsum_toReal_eq fun p => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      ((hsum_le p).trans_lt ENNReal.one_lt_top).ne]
    have hstep (p : IPARound G × (Fˣ → S)) :
        ((roundStep (m + 1) s p) *
          (∑' x : Fˣ, (PMF.uniformOfFintype Fˣ x) *
            (runIpaRounds roundStep final m (p.2 x) (ipaFoldGenerators gens x)
              (ipaFoldTarget P p.1 x) true))).toReal ≤
          (roundStep (m + 1) s p).toReal * ((6 * (m + 1 : ℕ) : ℝ) / (Fintype.card F - 1 : ℕ)) := by
      rw [ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_left (noRelation_round_avg roundStep final gens hNo P hNoW p
        (fun x hx => runIpaRounds_succProbability_le_noRelation roundStep final m (p.2 x)
          (ipaFoldGenerators gens x) (ipaFoldTarget P p.1 x) (noDLRelation_fold gens x hNo) hx))
        ENNReal.toReal_nonneg
    have hs1 : Summable fun p : IPARound G × (Fˣ → S) => ((roundStep (m + 1) s p) *
        (∑' x : Fˣ, (PMF.uniformOfFintype Fˣ x) *
          (runIpaRounds roundStep final m (p.2 x) (ipaFoldGenerators gens x)
            (ipaFoldTarget P p.1 x) true))).toReal :=
      Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hstep
        ((PMF.summable_toReal _).mul_right _)
    refine (hs1.tsum_le_tsum hstep ((PMF.summable_toReal _).mul_right _)).trans_eq ?_
    rw [tsum_mul_right, PMF.tsum_toReal, one_mul]

private theorem runIpaRounds_bind_pure_ne_top {F G S : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (init : PMF (S × G)) (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S)))
    (final : S → PMF (F × F)) (m : ℕ) (gens : IPAGens F G (2 ^ m))
    (f : G → Bool → Bool) (x : S × G) :
    (init x * ∑' ok : Bool, runIpaRounds roundStep final m x.1 gens x.2 ok *
      PMF.pure (f x.2 ok) true) ≠ ⊤ :=
  ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by
    rw [tsum_bool]
    simp only [PMF.pure_apply]
    exact ((add_le_add (mul_le_of_le_one_right bot_le (by split_ifs <;> simp))
      (mul_le_of_le_one_right bot_le (by split_ifs <;> simp))).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top,
        (PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top⟩)).ne)

open Classical in
/-- **Information-theoretic soundness in relation-free modules:** whenever `gens n` admits no
nontrivial discrete-log relation (`IsEmpty (DLRelation (gens n))`, possible when module dimension
exceeds the generator count; never in prime-order groups with `≥ 2` generators), every adaptive
`k n`-round prover wins `ipaNoWitnessSoundnessGame` with probability at most
`6 * k n / (Fintype.card (F n) - 1)`. -/
theorem succProbability_ipaNoWitnessSoundnessGame_le_of_noRelation (F G : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)] (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n))
    (hNo : ∀ n, IsEmpty (DLRelation (gens n))) (prover : IpaProver F G k) (n : ℕ) :
    Game.succProbability (ipaNoWitnessSoundnessGame F G k gens prover n) ≤
      ((6 * k n : ℕ) : ℝ≥0) / ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) := by
  refine NNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  simp only [ipaNoWitnessSoundnessGame, Bind.bind, Pure.pure, PMF.bind_apply]
  rw [ENNReal.tsum_toReal_eq (runIpaRounds_bind_pure_ne_top (prover.init n)
    (prover.roundStep n) (prover.final n) (k n) (gens n)
    fun P ok => ok && decide (¬ HasIpaWitness (gens n) P))]
  have hterm (x : prover.State n × G n) :
      ((prover.init n x) * ∑' ok : Bool,
        (runIpaRounds (prover.roundStep n) (prover.final n) (k n) x.1 (gens n) x.2 ok) *
          PMF.pure (ok && decide (¬ HasIpaWitness (gens n) x.2)) true).toReal ≤
        (prover.init n x).toReal * (((6 * k n : ℕ) : ℝ) / (Fintype.card (F n) - 1 : ℕ)) := by
    rw [ENNReal.toReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [tsum_bool]
    by_cases hH : HasIpaWitness (gens n) x.2
    · simp only [hH, not_true_eq_false, decide_false, Bool.and_false, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero, ENNReal.toReal_zero]
      positivity
    · simp only [hH, not_false_eq_true, decide_true, Bool.and_true, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte, mul_zero, mul_one, zero_add]
      have hle := runIpaRounds_succProbability_le_noRelation (prover.roundStep n) (prover.final n)
        (k n) x.1 (gens n) x.2 (hNo n) hH
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hle
  have hs1 : Summable fun x : prover.State n × G n =>
      ((prover.init n x) * ∑' ok : Bool,
        (runIpaRounds (prover.roundStep n) (prover.final n) (k n) x.1 (gens n) x.2 ok) *
          PMF.pure (ok && decide (¬ HasIpaWitness (gens n) x.2)) true).toReal :=
    Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hterm
      ((PMF.summable_toReal _).mul_right _)
  refine (hs1.tsum_le_tsum hterm ((PMF.summable_toReal _).mul_right _)).trans_eq ?_
  rw [tsum_mul_right, PMF.tsum_toReal, one_mul]

end InteractiveSoundness

section ComputationalTreeSoundness

/-- Single-step tree extraction bound map `t ↦ 6 / q + √(√t)` in `ℝ≥0`. -/
@[expose] noncomputable def ipaStepError (q t : ℝ≥0) : ℝ≥0 :=
  (6 : ℝ≥0) / q + NNReal.sqrt (NNReal.sqrt t)

/-- Concrete `k`-round tree extraction soundness bound: iterates `ipaStepError q` `k` times
starting from the base `DLRelation` extraction error `ε`. At `k = 1`, equals `6 / q + √(√ε)`. -/
@[expose] noncomputable def ipaTreeErrorBound (q : ℝ≥0) (k : ℕ) (ε : ℝ≥0) : ℝ≥0 :=
  Nat.iterate (ipaStepError q) k ε

private noncomputable def ipaStepErrorReal (q t : ℝ) : ℝ :=
  6 / q + Real.sqrt (Real.sqrt t)

private theorem ipaTreeErrorBound_coe (q : ℝ≥0) (k : ℕ) (ε : ℝ≥0) :
    (ipaTreeErrorBound q k ε : ℝ) = Nat.iterate (ipaStepErrorReal q) k (ε : ℝ) := by
  induction k generalizing ε with
  | zero => rfl
  | succ m ih =>
    simp only [ipaTreeErrorBound, Function.iterate_succ_apply] at ih ⊢
    rw [ih (ipaStepError q ε), ipaStepError, ipaStepErrorReal, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_ofNat, Real.coe_sqrt, Real.coe_sqrt]

private theorem ipaTreeErrorReal_nonneg {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) :
    ∀ m : ℕ, 0 ≤ Nat.iterate (ipaStepErrorReal q) m t
  | 0 => ht
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact add_nonneg (div_nonneg (by norm_num) hq) (Real.sqrt_nonneg _)

private theorem ipaTreeErrorReal_mono (q : ℝ) :
    ∀ (m : ℕ) {a b : ℝ}, a ≤ b →
      Nat.iterate (ipaStepErrorReal q) m a ≤ Nat.iterate (ipaStepErrorReal q) m b
  | 0, _, _, hab => hab
  | m + 1, a, b, hab => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact add_le_add le_rfl (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (ipaTreeErrorReal_mono q m hab)))

private theorem ipa_expectation_iterate_le {α : Type} (p : PMF α) (q : ℝ) (hq : 0 < q)
    (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∀ a, w a ≤ 1) :
    ∀ m : ℕ,
      (∑' a : α, (p a).toReal * Nat.iterate (ipaStepErrorReal q) m (w a)) ≤
        Nat.iterate (ipaStepErrorReal q) m (∑' a : α, (p a).toReal * w a)
  | 0 => le_rfl
  | m + 1 => by
    simp only [Function.iterate_succ_apply']
    let B : ℝ := Nat.iterate (ipaStepErrorReal q) m 1
    have hf0 (a : α) : 0 ≤ Nat.iterate (ipaStepErrorReal q) m (w a) :=
      ipaTreeErrorReal_nonneg hq.le (hw0 a) m
    have hfB (a : α) : Nat.iterate (ipaStepErrorReal q) m (w a) ≤ B :=
      ipaTreeErrorReal_mono q m (hw1 a)
    have hf1_sqrt (a : α) :
        Real.sqrt (Nat.iterate (ipaStepErrorReal q) m (w a)) ≤ Real.sqrt B :=
      Real.sqrt_le_sqrt (hfB a)
    have hsplit : (∑' a : α, (p a).toReal *
          ipaStepErrorReal q (Nat.iterate (ipaStepErrorReal q) m (w a))) =
        6 / q + ∑' a : α, (p a).toReal *
          Real.sqrt (Real.sqrt (Nat.iterate (ipaStepErrorReal q) m (w a))) := by
      have hs : Summable fun a => (p a).toReal *
          Real.sqrt (Real.sqrt (Nat.iterate (ipaStepErrorReal q) m (w a))) :=
        Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _))
          (fun a => mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (hf1_sqrt a)) ENNReal.toReal_nonneg)
          ((PMF.summable_toReal p).mul_right (Real.sqrt (Real.sqrt B)))
      have heq : (fun a => (p a).toReal *
          ipaStepErrorReal q (Nat.iterate (ipaStepErrorReal q) m (w a))) =
          fun a => (p a).toReal * (6 / q) +
            (p a).toReal * Real.sqrt (Real.sqrt (Nat.iterate (ipaStepErrorReal q) m (w a))) :=
        funext fun a => by simp [ipaStepErrorReal, mul_add]
      rw [heq, ((PMF.summable_toReal p).mul_right (6 / q)).tsum_add hs, tsum_mul_right,
        PMF.tsum_toReal, one_mul]
    rw [hsplit, ipaStepErrorReal]
    refine add_le_add le_rfl ?_
    calc ∑' a : α, (p a).toReal *
          Real.sqrt (Real.sqrt (Nat.iterate (ipaStepErrorReal q) m (w a)))
        ≤ Real.sqrt (∑' a : α, (p a).toReal *
            Real.sqrt (Nat.iterate (ipaStepErrorReal q) m (w a))) :=
          Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum p (Real.sqrt B)
            (fun _ => Real.sqrt_nonneg _) hf1_sqrt
      _ ≤ Real.sqrt (Real.sqrt (∑' a : α, (p a).toReal *
            Nat.iterate (ipaStepErrorReal q) m (w a))) :=
          Real.sqrt_le_sqrt (Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum p B hf0 hfB)
      _ ≤ Real.sqrt (Real.sqrt (Nat.iterate (ipaStepErrorReal q) m
            (∑' a : α, (p a).toReal * w a))) :=
          Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (ipa_expectation_iterate_le p q hq w hw0 hw1 m))

open Classical in
private noncomputable def ipaCombineFour {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    {m : ℕ} (gens : IPAGens F G (2 ^ (m + 1))) (P : G) (round : IPARound G) (x : Fin 4 → Fˣ)
    (r0 : Option ({ w // ipaCommit (ipaFoldGenerators gens (x 0)) w = ipaFoldTarget P round (x 0) }
      ⊕ DLRelation (ipaFoldGenerators gens (x 0))))
    (r1 : Option ({ w // ipaCommit (ipaFoldGenerators gens (x 1)) w = ipaFoldTarget P round (x 1) }
      ⊕ DLRelation (ipaFoldGenerators gens (x 1))))
    (r2 : Option ({ w // ipaCommit (ipaFoldGenerators gens (x 2)) w = ipaFoldTarget P round (x 2) }
      ⊕ DLRelation (ipaFoldGenerators gens (x 2))))
    (r3 : Option ({ w // ipaCommit (ipaFoldGenerators gens (x 3)) w = ipaFoldTarget P round (x 3) }
      ⊕ DLRelation (ipaFoldGenerators gens (x 3)))) :
    Option ({ w : IPAWitness F (2 ^ (m + 1)) // ipaCommit gens w = P } ⊕ DLRelation gens) :=
  if hxPair : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then
    match r0, r1, r2, r3 with
    | some (Sum.inr rel), _, _, _ => some (Sum.inr (liftDLRelation rel))
    | _, some (Sum.inr rel), _, _ => some (Sum.inr (liftDLRelation rel))
    | _, _, some (Sum.inr rel), _ => some (Sum.inr (liftDLRelation rel))
    | _, _, _, some (Sum.inr rel) => some (Sum.inr (liftDLRelation rel))
    | some (Sum.inl w0), some (Sum.inl w1), some (Sum.inl w2), some (Sum.inl w3) =>
      let w' : Fin 4 → IPAWitness F (2 ^ m) := ![w0.val, w1.val, w2.val, w3.val]
      have hw' : ∀ j : Fin 4,
          ipaCommit (ipaFoldGenerators gens (x j)) (w' j) = ipaFoldTarget P round (x j) := by
        intro j; fin_cases j <;> simp [w', w0.property, w1.property, w2.property, w3.property]
      match ipaExtractStep gens P round x hxPair w' hw' with
      | .witness w hP => some (Sum.inl ⟨w, hP⟩)
      | .relation rel => some (Sum.inr rel)
    | _, _, _, _ => none
  else
    none

open Classical in
private theorem ipaCombineFour_isSome {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    {m : ℕ} (gens : IPAGens F G (2 ^ (m + 1))) (P : G) (round : IPARound G) (x : Fin 4 → Fˣ)
    (hxPair : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    {r0 : Option ({ w // ipaCommit (ipaFoldGenerators gens (x 0)) w = ipaFoldTarget P round (x 0) }
      ⊕ DLRelation (ipaFoldGenerators gens (x 0)))}
    {r1 : Option ({ w // ipaCommit (ipaFoldGenerators gens (x 1)) w = ipaFoldTarget P round (x 1) }
      ⊕ DLRelation (ipaFoldGenerators gens (x 1)))}
    {r2 : Option ({ w // ipaCommit (ipaFoldGenerators gens (x 2)) w = ipaFoldTarget P round (x 2) }
      ⊕ DLRelation (ipaFoldGenerators gens (x 2)))}
    {r3 : Option ({ w // ipaCommit (ipaFoldGenerators gens (x 3)) w = ipaFoldTarget P round (x 3) }
      ⊕ DLRelation (ipaFoldGenerators gens (x 3)))}
    (h0 : r0.isSome) (h1 : r1.isSome) (h2 : r2.isSome) (h3 : r3.isSome) :
    (ipaCombineFour gens P round x r0 r1 r2 r3).isSome = true := by
  rcases r0 with _ | (w0 | rel0)
  · simp at h0
  · rcases r1 with _ | (w1 | rel1)
    · simp at h1
    · rcases r2 with _ | (w2 | rel2)
      · simp at h2
      · rcases r3 with _ | (w3 | rel3)
        · simp at h3
        · unfold ipaCombineFour; simp only [hxPair, ↓reduceDIte]; split <;> rfl
        · simp [ipaCombineFour, hxPair]
      · simp [ipaCombineFour, hxPair]
    · simp [ipaCombineFour, hxPair]
  · simp [ipaCombineFour, hxPair]

open Classical in
private noncomputable def runIpaTreeExtractor {F G S : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S))) (final : S → PMF (F × F)) :
    (rem : ℕ) → S → (gens : IPAGens F G (2 ^ rem)) → (P : G) →
      PMF (Option ({ w : IPAWitness F (2 ^ rem) // ipaCommit gens w = P } ⊕ DLRelation gens))
  | 0, s, gens, P => do
    let ⟨a, b⟩ ← final s
    let w : IPAWitness F 1 := ⟨fun _ => a, fun _ => b⟩
    if h : ipaCommit gens w = P then
      PMF.pure (some (Sum.inl ⟨w, h⟩))
    else
      PMF.pure none
  | m + 1, s, gens, P => do
    let ⟨round, next⟩ ← roundStep (m + 1) s
    let x ← PMF.uniformOfFintype (Fin 4 → Fˣ)
    let r0 ← runIpaTreeExtractor roundStep final m (next (x 0))
      (ipaFoldGenerators gens (x 0)) (ipaFoldTarget P round (x 0))
    let r1 ← runIpaTreeExtractor roundStep final m (next (x 1))
      (ipaFoldGenerators gens (x 1)) (ipaFoldTarget P round (x 1))
    let r2 ← runIpaTreeExtractor roundStep final m (next (x 2))
      (ipaFoldGenerators gens (x 2)) (ipaFoldTarget P round (x 2))
    let r3 ← runIpaTreeExtractor roundStep final m (next (x 3))
      (ipaFoldGenerators gens (x 3)) (ipaFoldTarget P round (x 3))
    PMF.pure (ipaCombineFour gens P round x r0 r1 r2 r3)

/-- Witness-extraction game for the `4 ^ (k n)`-leaf tree extractor: succeeds iff the extractor
outputs a valid IPA witness `w` with `ipaCommit (gens n) w = P` for the initial target `P`. -/
noncomputable def ipaWitnessExtractGame (F G : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)]
    (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n)) (prover : IpaProver F G k)
    (n : ℕ) : Game := do
  let ⟨s, P⟩ ← prover.init n
  let res ← runIpaTreeExtractor (prover.roundStep n) (prover.final n) (k n) s (gens n) P
  Option.elim res (PMF.pure false) (Sum.elim (fun _ => PMF.pure true) (fun _ => PMF.pure false))

/-- `IpaDLAdversary` extracted from an adaptive `k`-round `IpaProver` via
`runIpaTreeExtractor`. -/
noncomputable def ipaTreeExtractor {F G : ℕ → Type} [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)] {k : ℕ → ℕ} (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n))
    (prover : IpaProver F G k) : IpaDLAdversary F k := fun n => do
  let ⟨s, P⟩ ← prover.init n
  let res ← runIpaTreeExtractor (prover.roundStep n) (prover.final n) (k n) s (gens n) P
  Option.elim res (PMF.pure ⟨0, 0, 0⟩)
    (Sum.elim (fun _ => PMF.pure ⟨0, 0, 0⟩) (fun rel => PMF.pure rel.coeffs))

private noncomputable def nodeExtractMass {α : Type} (d : PMF (Option α)) : ℝ≥0∞ :=
  (d.bind fun r => PMF.pure r.isSome) true

private noncomputable def nodeExtractProb {α : Type} (d : PMF (Option α)) : ℝ :=
  (nodeExtractMass d).toReal

private theorem nodeExtractProb_bounds {α : Type} (d : PMF (Option α)) :
    0 ≤ nodeExtractProb d ∧ nodeExtractProb d ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,
    (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ true)).trans_eq ENNReal.toReal_one⟩

private theorem nodeExtractMass_bind {α β : Type} (d : PMF α) (f : α → PMF (Option β)) :
    nodeExtractMass (d.bind f) = ∑' a : α, d a * nodeExtractMass (f a) := by
  simp only [nodeExtractMass, PMF.bind_bind, PMF.bind_apply]

private theorem four_pmf_prod_le {α₀ α₁ α₂ α₃ : Type}
    (d₀ : PMF α₀) (d₁ : PMF α₁) (d₂ : PMF α₂) (d₃ : PMF α₃)
    (p₀ : α₀ → Bool) (p₁ : α₁ → Bool) (p₂ : α₂ → Bool) (p₃ : α₃ → Bool)
    (q : α₀ → α₁ → α₂ → α₃ → Bool)
    (hq : ∀ a₀ a₁ a₂ a₃, p₀ a₀ → p₁ a₁ → p₂ a₂ → p₃ a₃ → q a₀ a₁ a₂ a₃) :
    ((d₀.bind fun a => PMF.pure (p₀ a)) true) *
      ((d₁.bind fun a => PMF.pure (p₁ a)) true) *
      ((d₂.bind fun a => PMF.pure (p₂ a)) true) *
      ((d₃.bind fun a => PMF.pure (p₃ a)) true) ≤
      ((d₀.bind fun a₀ => d₁.bind fun a₁ => d₂.bind fun a₂ => d₃.bind fun a₃ =>
        PMF.pure (q a₀ a₁ a₂ a₃)) true) := by
  simp only [PMF.bind_apply, PMF.pure_apply]
  rw [mul_assoc, mul_assoc, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun a₀ => by
    by_cases h0 : p₀ a₀
    · simp only [h0, ↓reduceIte, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (bot_le : (0 : ℝ≥0∞) ≤ _)
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun a₁ => by
        by_cases h1 : p₁ a₁
        · simp only [h1, ↓reduceIte, mul_one]
          refine mul_le_mul_of_nonneg_left ?_ (bot_le : (0 : ℝ≥0∞) ≤ _)
          rw [← ENNReal.tsum_mul_right]
          refine tsum_le_tsum fun a₂ => by
            by_cases h2 : p₂ a₂
            · simp only [h2, ↓reduceIte, mul_one]
              refine mul_le_mul_of_nonneg_left ?_ (bot_le : (0 : ℝ≥0∞) ≤ _)
              refine tsum_le_tsum fun a₃ => by
                by_cases h3 : p₃ a₃
                · simp [h3, hq a₀ a₁ a₂ a₃ h0 h1 h2 h3]
                · simp [h3]
            · simp [h2]
        · simp [h1]
    · simp [h0]

private theorem four_pmf_nodeExtractMass_le {α₀ α₁ α₂ α₃ β : Type}
    (d₀ : PMF α₀) (d₁ : PMF α₁) (d₂ : PMF α₂) (d₃ : PMF α₃)
    (p₀ : α₀ → Bool) (p₁ : α₁ → Bool) (p₂ : α₂ → Bool) (p₃ : α₃ → Bool)
    (f : α₀ → α₁ → α₂ → α₃ → Option β)
    (hq : ∀ a₀ a₁ a₂ a₃, p₀ a₀ → p₁ a₁ → p₂ a₂ → p₃ a₃ → (f a₀ a₁ a₂ a₃).isSome) :
    ((d₀.bind fun a => PMF.pure (p₀ a)) true) *
      ((d₁.bind fun a => PMF.pure (p₁ a)) true) *
      ((d₂.bind fun a => PMF.pure (p₂ a)) true) *
      ((d₃.bind fun a => PMF.pure (p₃ a)) true) ≤
      nodeExtractMass (d₀.bind fun a₀ => d₁.bind fun a₁ => d₂.bind fun a₂ =>
        d₃.bind fun a₃ => PMF.pure (f a₀ a₁ a₂ a₃)) := by
  have heq : nodeExtractMass (d₀.bind fun a₀ => d₁.bind fun a₁ => d₂.bind fun a₂ =>
        d₃.bind fun a₃ => PMF.pure (f a₀ a₁ a₂ a₃)) =
      ((d₀.bind fun a₀ => d₁.bind fun a₁ => d₂.bind fun a₂ => d₃.bind fun a₃ =>
        PMF.pure (f a₀ a₁ a₂ a₃).isSome) true) := by
    simp only [nodeExtractMass, PMF.bind_bind, PMF.pure_bind]
  rw [heq]
  exact four_pmf_prod_le d₀ d₁ d₂ d₃ p₀ p₁ p₂ p₃ (fun a₀ a₁ a₂ a₃ => (f a₀ a₁ a₂ a₃).isSome) hq

open Classical in
private theorem nodeExtractMass_step_ge {F G S : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S)))
    (final : S → PMF (F × F)) (m : ℕ) (s : S) (gens : IPAGens F G (2 ^ (m + 1))) (P : G) :
    ∑' p : IPARound G × (Fˣ → S), roundStep (m + 1) s p *
      ∑' x : Fin 4 → Fˣ, (PMF.uniformOfFintype (Fin 4 → Fˣ) x) *
        (if Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then
           ∏ j : Fin 4, nodeExtractMass (runIpaTreeExtractor roundStep final m (p.2 (x j))
             (ipaFoldGenerators gens (x j)) (ipaFoldTarget P p.1 (x j)))
         else 0) ≤
      nodeExtractMass (runIpaTreeExtractor roundStep final (m + 1) s gens P) := by
  rw [runIpaTreeExtractor]
  dsimp only [Bind.bind, Pure.pure]
  rw [nodeExtractMass_bind]
  refine tsum_le_tsum fun p => mul_le_mul_of_nonneg_left ?_ bot_le
  rw [nodeExtractMass_bind]
  refine tsum_le_tsum fun x => mul_le_mul_of_nonneg_left ?_ bot_le
  split_ifs with hxPair
  · rw [Fin.prod_univ_four]
    exact four_pmf_nodeExtractMass_le _ _ _ _ _ _ _ _ _ fun r0 r1 r2 r3 h0 h1 h2 h3 =>
      ipaCombineFour_isSome gens P p.1 x hxPair h0 h1 h2 h3
  · exact bot_le

open Classical in
private theorem nodeExtractProb_step_ge {F G S : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S)))
    (final : S → PMF (F × F)) (m : ℕ) (s : S) (gens : IPAGens F G (2 ^ (m + 1))) (P : G) :
    ∑' p : IPARound G × (Fˣ → S), (roundStep (m + 1) s p).toReal *
      (∑ x : Fin 4 → Fˣ, ((Fintype.card Fˣ : ℝ)⁻¹) ^ 4 *
        (if Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then
           ∏ j : Fin 4, nodeExtractProb (runIpaTreeExtractor roundStep final m (p.2 (x j))
             (ipaFoldGenerators gens (x j)) (ipaFoldTarget P p.1 (x j)))
         else 0)) ≤
      nodeExtractProb (runIpaTreeExtractor roundStep final (m + 1) s gens P) := by
  have hle := nodeExtractMass_step_ge roundStep final m s gens P
  have hunit : (PMF.uniformOfFintype (Fin 4 → Fˣ) : _ → ℝ≥0∞) =
      fun _ => ((Fintype.card Fˣ : ℝ≥0∞)⁻¹) ^ 4 := by
    ext x
    rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      ENNReal.inv_pow]
  have hrhs_ne : ∀ p : IPARound G × (Fˣ → S),
      roundStep (m + 1) s p * ∑' x : Fin 4 → Fˣ, (PMF.uniformOfFintype (Fin 4 → Fˣ) x) *
        (if Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then
          ∏ j : Fin 4, nodeExtractMass (runIpaTreeExtractor roundStep final m (p.2 (x j))
            (ipaFoldGenerators gens (x j)) (ipaFoldTarget P p.1 (x j)))
        else 0) ≠ ⊤ := fun p =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by
      rw [tsum_fintype]
      refine ((calc ∑ x : Fin 4 → Fˣ, PMF.uniformOfFintype (Fin 4 → Fˣ) x *
            if Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then
              ∏ j : Fin 4, nodeExtractMass (runIpaTreeExtractor roundStep final m (p.2 (x j))
                (ipaFoldGenerators gens (x j)) (ipaFoldTarget P p.1 (x j)))
            else 0
          _ ≤ ∑ _x : Fin 4 → Fˣ, PMF.uniformOfFintype (Fin 4 → Fˣ) _x * 1 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
              split_ifs
              · exact Finset.prod_le_one fun _ _ => PMF.coe_le_one _ true
              · exact bot_le) bot_le
          _ = 1 := by
              simp only [mul_one, PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ,
                Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
              exact ENNReal.mul_inv_cancel
                (pow_ne_zero 4 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
                (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))).trans_lt ENNReal.one_lt_top).ne)
  have htoReal : ∑' p : IPARound G × (Fˣ → S), (roundStep (m + 1) s p).toReal *
      (∑ x : Fin 4 → Fˣ, ((Fintype.card Fˣ : ℝ)⁻¹) ^ 4 *
        if Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then
          ∏ j : Fin 4, nodeExtractProb (runIpaTreeExtractor roundStep final m (p.2 (x j))
            (ipaFoldGenerators gens (x j)) (ipaFoldTarget P p.1 (x j)))
        else 0) =
      (∑' p : IPARound G × (Fˣ → S), roundStep (m + 1) s p *
        ∑' x : Fin 4 → Fˣ, PMF.uniformOfFintype (Fin 4 → Fˣ) x *
          if Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then
            ∏ j : Fin 4, nodeExtractMass (runIpaTreeExtractor roundStep final m (p.2 (x j))
              (ipaFoldGenerators gens (x j)) (ipaFoldTarget P p.1 (x j)))
          else 0).toReal := by
    rw [ENNReal.tsum_toReal_eq hrhs_ne]
    refine tsum_congr fun p => ?_
    rw [ENNReal.toReal_mul, tsum_fintype, ENNReal.toReal_sum fun x _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by
        split_ifs
        · exact (ENNReal.prod_lt_top fun j _ =>
            (PMF.coe_le_one _ true).trans_lt ENNReal.one_lt_top).ne
        · exact ENNReal.zero_ne_top)]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    rw [hunit, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    split_ifs
    · congr 1; simp [nodeExtractProb, ENNReal.toReal_prod]
    · simp
  exact htoReal ▸ ENNReal.toReal_mono (PMF.apply_ne_top _ true) hle

open Classical in
private noncomputable def roundQuadProb {F G S : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S)))
    (final : S → PMF (F × F)) (m : ℕ) (gens : IPAGens F G (2 ^ (m + 1))) (P : G)
    (p : IPARound G × (Fˣ → S)) : ℝ :=
  ∑ x : Fin 4 → Fˣ, ((Fintype.card Fˣ : ℝ)⁻¹) ^ 4 *
    if Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then
      ∏ j : Fin 4, nodeExtractProb (runIpaTreeExtractor roundStep final m (p.2 (x j))
        (ipaFoldGenerators gens (x j)) (ipaFoldTarget P p.1 (x j)))
    else 0

open Classical in
private theorem roundQuadProb_bounds {F G S : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S)))
    (final : S → PMF (F × F)) (m : ℕ) (gens : IPAGens F G (2 ^ (m + 1))) (P : G)
    (p : IPARound G × (Fˣ → S)) :
    0 ≤ roundQuadProb roundStep final m gens P p ∧
      roundQuadProb roundStep final m gens P p ≤ 1 := by
  have hqr : (0 : ℝ) < (Fintype.card Fˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  dsimp only [roundQuadProb]
  refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (by
    split_ifs <;> [exact Finset.prod_nonneg fun j _ => (nodeExtractProb_bounds _).1; exact le_rfl]),
    ?_⟩
  calc ∑ x : Fin 4 → Fˣ, ((Fintype.card Fˣ : ℝ)⁻¹) ^ 4 *
        (if Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) then
          ∏ j : Fin 4, nodeExtractProb (runIpaTreeExtractor roundStep final m (p.2 (x j))
            (ipaFoldGenerators gens (x j)) (ipaFoldTarget P p.1 (x j)))
        else 0)
      ≤ ∑ _x : Fin 4 → Fˣ, ((Fintype.card Fˣ : ℝ)⁻¹) ^ 4 * 1 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
          split_ifs
          · exact (Finset.prod_induction
              (fun j => nodeExtractProb (runIpaTreeExtractor roundStep final m (p.2 (x j))
                (ipaFoldGenerators gens (x j)) (ipaFoldTarget P p.1 (x j))))
              (fun a => 0 ≤ a ∧ a ≤ 1)
              (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1,
                (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩)
              ⟨zero_le_one, le_rfl⟩ fun j _ => nodeExtractProb_bounds _).2
          · exact zero_le_one) (by positivity)
    _ = 1 := by
        simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
        rw [mul_inv_cancel₀ hqr.ne', one_pow]

open Classical in
private theorem runIpaRounds_le_treeError_round {F G S : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S)))
    (final : S → PMF (F × F)) (m : ℕ) (s : S) (gens : IPAGens F G (2 ^ (m + 1))) (P : G)
    (ih : ∀ s' gens' P', (runIpaRounds roundStep final m s' gens' P' true).toReal ≤
      Nat.iterate (ipaStepErrorReal (Fintype.card Fˣ)) m
        (nodeExtractProb (runIpaTreeExtractor roundStep final m s' gens' P')))
    (p : IPARound G × (Fˣ → S)) :
    ((roundStep (m + 1) s p) * (∑' u : Fˣ, (PMF.uniformOfFintype Fˣ u) *
      (runIpaRounds roundStep final m (p.2 u) (ipaFoldGenerators gens u)
        (ipaFoldTarget P p.1 u) true))).toReal ≤
      (roundStep (m + 1) s p).toReal *
        Nat.iterate (ipaStepErrorReal (Fintype.card Fˣ)) (m + 1)
          (roundQuadProb roundStep final m gens P p) := by
  have hqr : (0 : ℝ) < (Fintype.card Fˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let w (u : Fˣ) : ℝ := nodeExtractProb (runIpaTreeExtractor roundStep final m (p.2 u)
    (ipaFoldGenerators gens u) (ipaFoldTarget P p.1 u))
  rw [ENNReal.toReal_mul]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [tsum_fintype, PMF.uniformOfFintype_apply]
  rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, inv_mul_eq_div]
  have havg_ih : (∑ u : Fˣ, (runIpaRounds roundStep final m (p.2 u)
      (ipaFoldGenerators gens u) (ipaFoldTarget P p.1 u) true).toReal) / (Fintype.card Fˣ : ℝ) ≤
      ∑ u : Fˣ, (PMF.uniformOfFintype Fˣ u).toReal *
        Nat.iterate (ipaStepErrorReal (Fintype.card Fˣ)) m (w u) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_left (ih _ _ _) (inv_nonneg.mpr hqr.le)
  have hj := ipa_expectation_iterate_le (PMF.uniformOfFintype Fˣ) (Fintype.card Fˣ) hqr
    w (fun u => (nodeExtractProb_bounds _).1) (fun u => (nodeExtractProb_bounds _).2) m
  have hev : (∑' u : Fˣ, (PMF.uniformOfFintype Fˣ u).toReal * w u) ≤
      ipaStepErrorReal (Fintype.card Fˣ) (roundQuadProb roundStep final m gens P p) := by
    rw [tsum_fintype]
    simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [← Finset.mul_sum, inv_mul_eq_div]
    dsimp only [ipaStepErrorReal, roundQuadProb]
    exact ipa_distinct_sq_expectation_bound w (fun u => (nodeExtractProb_bounds _).1)
      (fun u => (nodeExtractProb_bounds _).2)
  rw [tsum_fintype] at hj
  rw [Function.iterate_succ_apply]
  exact havg_ih.trans (hj.trans (ipaTreeErrorReal_mono _ m hev))

open Classical in
private theorem runIpaRounds_le_treeError_step {F G S : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S)))
    (final : S → PMF (F × F)) (m : ℕ) (s : S) (gens : IPAGens F G (2 ^ (m + 1))) (P : G)
    (ih : ∀ s' gens' P', (runIpaRounds roundStep final m s' gens' P' true).toReal ≤
      Nat.iterate (ipaStepErrorReal (Fintype.card Fˣ)) m
        (nodeExtractProb (runIpaTreeExtractor roundStep final m s' gens' P'))) :
    (runIpaRounds roundStep final (m + 1) s gens P true).toReal ≤
      Nat.iterate (ipaStepErrorReal (Fintype.card Fˣ)) (m + 1)
        (nodeExtractProb (runIpaTreeExtractor roundStep final (m + 1) s gens P)) := by
  have hqr : (0 : ℝ) < (Fintype.card Fˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let e4 := roundQuadProb roundStep final m gens P
  let B : ℝ := Nat.iterate (ipaStepErrorReal (Fintype.card Fˣ)) (m + 1) 1
  have hstep := runIpaRounds_le_treeError_round roundStep final m s gens P ih
  have hpt (p : IPARound G × (Fˣ → S)) :
      (roundStep (m + 1) s p).toReal *
        Nat.iterate (ipaStepErrorReal (Fintype.card Fˣ)) (m + 1) (e4 p) ≤
        (roundStep (m + 1) s p).toReal * B :=
    mul_le_mul_of_nonneg_left (ipaTreeErrorReal_mono _ (m + 1)
      (roundQuadProb_bounds roundStep final m gens P p).2) ENNReal.toReal_nonneg
  have hsum_le : ∀ p : IPARound G × (Fˣ → S),
      (∑' u : Fˣ, (PMF.uniformOfFintype Fˣ u) *
        (runIpaRounds roundStep final m (p.2 u) (ipaFoldGenerators gens u)
          (ipaFoldTarget P p.1 u) true)) ≤ 1 := fun p => by
    rw [tsum_fintype]
    calc _ ≤ ∑ u : Fˣ, (PMF.uniformOfFintype Fˣ u) * 1 :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (PMF.coe_le_one _ true) bot_le
      _ = 1 := by
          simp [Finset.sum_const, nsmul_eq_mul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _)]
  have hs1 : Summable fun p : IPARound G × (Fˣ → S) =>
      ((roundStep (m + 1) s p) * (∑' u : Fˣ, (PMF.uniformOfFintype Fˣ u) *
        (runIpaRounds roundStep final m (p.2 u) (ipaFoldGenerators gens u)
          (ipaFoldTarget P p.1 u) true))).toReal :=
    Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
      (fun p => (hstep p).trans (hpt p)) ((PMF.summable_toReal _).mul_right B)
  have hs2 : Summable fun p : IPARound G × (Fˣ → S) =>
      (roundStep (m + 1) s p).toReal *
        Nat.iterate (ipaStepErrorReal (Fintype.card Fˣ)) (m + 1) (e4 p) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg ENNReal.toReal_nonneg
      (ipaTreeErrorReal_nonneg hqr.le (roundQuadProb_bounds roundStep final m gens P p).1 (m + 1)))
      hpt ((PMF.summable_toReal _).mul_right B)
  simp only [runIpaRounds, Bind.bind, PMF.bind_apply]
  rw [ENNReal.tsum_toReal_eq fun p => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    ((hsum_le p).trans_lt ENNReal.one_lt_top).ne]
  refine (hs1.tsum_le_tsum hstep hs2).trans ((ipa_expectation_iterate_le (roundStep (m + 1) s)
    (Fintype.card Fˣ) hqr e4 (fun p => (roundQuadProb_bounds roundStep final m gens P p).1)
    (fun p => (roundQuadProb_bounds roundStep final m gens P p).2) (m + 1)).trans ?_)
  exact ipaTreeErrorReal_mono _ (m + 1) (nodeExtractProb_step_ge roundStep final m s gens P)

open Classical in
private theorem runIpaRounds_le_treeError {F G S : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S)))
    (final : S → PMF (F × F)) :
    ∀ (rem : ℕ) (s : S) (gens : IPAGens F G (2 ^ rem)) (P : G),
      (runIpaRounds roundStep final rem s gens P true).toReal ≤
        Nat.iterate (ipaStepErrorReal (Fintype.card Fˣ)) rem
          (nodeExtractProb (runIpaTreeExtractor roundStep final rem s gens P))
  | 0, s, gens, P => by
    have heq : runIpaRounds roundStep final 0 s gens P true =
        nodeExtractMass (runIpaTreeExtractor roundStep final 0 s gens P) := by
      rw [runIpaRounds, runIpaTreeExtractor]
      dsimp only [Bind.bind, Pure.pure]
      rw [PMF.bind_apply, nodeExtractMass_bind]
      refine tsum_congr fun ⟨a, b⟩ => congrArg _ ?_
      dsimp only [nodeExtractMass]
      split_ifs with h
      · rw [PMF.pure_bind]; simp [h]
      · rw [PMF.pure_bind]; simp [h]
    rw [heq]; rfl
  | m + 1, s, gens, P =>
    runIpaRounds_le_treeError_step roundStep final m s gens P
      (fun s' gens' P' => runIpaRounds_le_treeError roundStep final m s' gens' P')

open Classical in
private noncomputable def nodeWitnessMass {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    {m : ℕ} {gens : IPAGens F G m} {P : G}
    (d : PMF (Option ({ w : IPAWitness F m // ipaCommit gens w = P } ⊕ DLRelation gens))) : ℝ≥0∞ :=
  (d.bind fun res =>
    Option.elim res (PMF.pure false) (Sum.elim (fun _ => PMF.pure true) (fun _ => PMF.pure false)))
    true

open Classical in
private noncomputable def nodeDLMass {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    {m : ℕ} {gens : IPAGens F G m} {P : G}
    (d : PMF (Option ({ w : IPAWitness F m // ipaCommit gens w = P } ⊕ DLRelation gens))) : ℝ≥0∞ :=
  (d.bind fun res =>
    Option.elim res (PMF.pure false) (Sum.elim (fun _ => PMF.pure false) (fun _ => PMF.pure true)))
    true

open Classical in
private theorem nodeWitnessMass_add_nodeDLMass {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    {m : ℕ} {gens : IPAGens F G m} {P : G}
    (d : PMF (Option ({ w : IPAWitness F m // ipaCommit gens w = P } ⊕ DLRelation gens))) :
    nodeWitnessMass d + nodeDLMass d = nodeExtractMass d := by
  simp only [nodeWitnessMass, nodeDLMass, nodeExtractMass, PMF.bind_apply,
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  refine tsum_congr fun res => ?_
  rw [← mul_add]
  rcases res with _ | (_ | _) <;> simp

open Classical in
private theorem nodeDLMass_eq_dlRelation {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    {m : ℕ} (gens : IPAGens F G m) (P : G)
    (d : PMF (Option ({ w : IPAWitness F m // ipaCommit gens w = P } ⊕ DLRelation gens))) :
    nodeDLMass d =
      ((d.bind fun res => Option.elim res (PMF.pure (⟨0, 0, 0⟩ : IPABasisDecomp F m))
          (Sum.elim (fun _ => PMF.pure ⟨0, 0, 0⟩) (fun rel => PMF.pure rel.coeffs))).bind
        fun c => PMF.pure (decide (((∃ i, c.a i ≠ 0) ∨ (∃ i, c.b i ≠ 0) ∨ c.z ≠ 0) ∧
          ipaBasisCommit gens c = 0))) true := by
  rw [nodeDLMass, PMF.bind_bind]
  refine congrArg (fun f => (d.bind f) true) (funext fun res => ?_)
  rcases res with _ | (_ | rel)
  · simp [PMF.pure_bind]
  · simp [PMF.pure_bind]
  · simp only [Option.elim_some, Sum.elim_inr, PMF.pure_bind]
    exact congrArg (fun b => PMF.pure b) (decide_eq_true ⟨rel.nontrivial, rel.sum_eq_zero⟩).symm

open Classical in
private theorem treeExpectation_eq_witness_add_dl {F G : ℕ → Type} [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)] (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n))
    (prover : IpaProver F G k) (n : ℕ) :
    ∑' x : prover.State n × G n, (prover.init n x).toReal *
        nodeExtractProb (runIpaTreeExtractor (prover.roundStep n) (prover.final n)
          (k n) x.1 (gens n) x.2) =
      ((ipaWitnessExtractGame F G k gens prover n) true).toReal +
        ((ipaDLRelationGame F G k gens (ipaTreeExtractor gens prover) n) true).toReal := by
  let ext (x : prover.State n × G n) :=
    runIpaTreeExtractor (prover.roundStep n) (prover.final n) (k n) x.1 (gens n) x.2
  have hsum {f : prover.State n × G n → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) :
      Summable fun x => (prover.init n x).toReal * (f x).toReal :=
    (PMF.summable_toReal _).of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg) fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg
        ((ENNReal.toReal_mono ENNReal.one_ne_top (hf x)).trans_eq ENNReal.toReal_one)
  have hw_eq : ((ipaWitnessExtractGame F G k gens prover n) true).toReal =
      ∑' x, (prover.init n x).toReal * (nodeWitnessMass (ext x)).toReal := by
    dsimp only [ipaWitnessExtractGame, Bind.bind]
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq]
    · exact tsum_congr fun x => by rw [ENNReal.toReal_mul]; rfl
    · exact fun x => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ true)
  have hdl_eq : ((ipaDLRelationGame F G k gens (ipaTreeExtractor gens prover) n) true).toReal =
      ∑' x, (prover.init n x).toReal * (nodeDLMass (ext x)).toReal := by
    dsimp only [ipaDLRelationGame, ipaTreeExtractor, Bind.bind, Pure.pure]
    rw [PMF.bind_bind, PMF.bind_apply, ENNReal.tsum_toReal_eq]
    · exact tsum_congr fun x => by
        rw [ENNReal.toReal_mul, ← nodeDLMass_eq_dlRelation (gens n) x.2 (ext x)]
    · exact fun x => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ true)
  have hw_sum : Summable fun x => (prover.init n x).toReal * (nodeWitnessMass (ext x)).toReal :=
    hsum (f := fun x => nodeWitnessMass (ext x)) fun x => PMF.coe_le_one _ true
  have hdl_sum : Summable fun x => (prover.init n x).toReal * (nodeDLMass (ext x)).toReal :=
    hsum (f := fun x => nodeDLMass (ext x)) fun x => PMF.coe_le_one _ true
  rw [hw_eq, hdl_eq, ← hw_sum.tsum_add hdl_sum]
  refine tsum_congr fun x => ?_
  have hwn : nodeWitnessMass (ext x) ≠ ⊤ := PMF.apply_ne_top _ true
  have hdn : nodeDLMass (ext x) ≠ ⊤ := PMF.apply_ne_top _ true
  rw [← mul_add, ← ENNReal.toReal_add hwn hdn, nodeWitnessMass_add_nodeDLMass]
  rfl

open Classical in
private theorem ipaAcceptGame_le_treeExpectation {F G : ℕ → Type} [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)] (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n))
    (prover : IpaProver F G k) (n : ℕ) :
    ((ipaAcceptGame F G k gens prover n) true).toReal ≤
      Nat.iterate (ipaStepErrorReal (Fintype.card (F n)ˣ)) (k n)
        (∑' x : prover.State n × G n, (prover.init n x).toReal *
          nodeExtractProb (runIpaTreeExtractor (prover.roundStep n) (prover.final n)
            (k n) x.1 (gens n) x.2)) := by
  have hqr : (0 : ℝ) < (Fintype.card (F n)ˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let w (x : prover.State n × G n) : ℝ :=
    nodeExtractProb (runIpaTreeExtractor (prover.roundStep n) (prover.final n)
      (k n) x.1 (gens n) x.2)
  have hw_bounds (x : prover.State n × G n) : 0 ≤ w x ∧ w x ≤ 1 := nodeExtractProb_bounds _
  let B : ℝ := Nat.iterate (ipaStepErrorReal (Fintype.card (F n)ˣ)) (k n) 1
  have hterm (x : prover.State n × G n) :
      ((prover.init n x) * runIpaRounds (prover.roundStep n) (prover.final n) (k n) x.1
          (gens n) x.2 true).toReal ≤
        (prover.init n x).toReal * Nat.iterate (ipaStepErrorReal (Fintype.card (F n)ˣ)) (k n)
          (w x) := by
    rw [ENNReal.toReal_mul]
    exact mul_le_mul_of_nonneg_left
      (runIpaRounds_le_treeError (prover.roundStep n) (prover.final n) (k n) x.1 (gens n) x.2)
      ENNReal.toReal_nonneg
  have hpt (x : prover.State n × G n) :
      (prover.init n x).toReal *
        Nat.iterate (ipaStepErrorReal (Fintype.card (F n)ˣ)) (k n) (w x) ≤
        (prover.init n x).toReal * B :=
    mul_le_mul_of_nonneg_left (ipaTreeErrorReal_mono _ (k n) (hw_bounds x).2) ENNReal.toReal_nonneg
  have hs1 : Summable fun x : prover.State n × G n =>
      ((prover.init n x) * runIpaRounds (prover.roundStep n) (prover.final n) (k n) x.1
          (gens n) x.2 true).toReal :=
    Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
      (fun x => (hterm x).trans (hpt x)) ((PMF.summable_toReal _).mul_right B)
  have hs2 : Summable fun x : prover.State n × G n =>
      (prover.init n x).toReal *
        Nat.iterate (ipaStepErrorReal (Fintype.card (F n)ˣ)) (k n) (w x) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg
      (ipaTreeErrorReal_nonneg hqr.le (hw_bounds x).1 (k n))) hpt
      ((PMF.summable_toReal _).mul_right B)
  simp only [ipaAcceptGame, Bind.bind, PMF.bind_apply]
  rw [ENNReal.tsum_toReal_eq fun x => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ true)]
  exact (hs1.tsum_le_tsum hterm hs2).trans (ipa_expectation_iterate_le (prover.init n)
    (Fintype.card (F n)ˣ) hqr w (fun x => (hw_bounds x).1) (fun x => (hw_bounds x).2) (k n))

open Classical in
private theorem runIpaTreeExtractor_zero_witness {F G S : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S))) (final : S → PMF (F × F)) :
    ∀ (m : ℕ) (_hm : m = 0) (s : S) (gens : IPAGens F G (2 ^ m)) (P : G),
      ((runIpaTreeExtractor roundStep final m s gens P).bind fun res =>
          Option.elim res (PMF.pure false)
            (Sum.elim (fun _ => PMF.pure true) (fun _ => PMF.pure false))) =
        runIpaRounds roundStep final m s gens P
  | 0, _, s, gens, P => by
    simp only [runIpaTreeExtractor, runIpaRounds, Bind.bind, Pure.pure, PMF.bind_bind]
    refine congrArg (final s).bind ?_
    funext ⟨a, b⟩
    split_ifs with h <;> simp [h, PMF.pure_bind]
  | _ + 1, hm, _, _, _ => by cases hm

open Classical in
/-- When `k n = 0`, `ipaWitnessExtractGame` coincides with `ipaAcceptGame`. -/
theorem ipaWitnessExtractGame_zero_rounds (F G : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)] (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n))
    (prover : IpaProver F G k) {n : ℕ} (hk : k n = 0) :
    ipaWitnessExtractGame F G k gens prover n = ipaAcceptGame F G k gens prover n := by
  simp only [ipaWitnessExtractGame, ipaAcceptGame]
  exact congrArg (prover.init n).bind (funext fun ⟨s, P⟩ =>
    runIpaTreeExtractor_zero_witness (prover.roundStep n) (prover.final n) (k n) hk s (gens n) P)

open Classical in
private theorem runIpaTreeExtractor_zero_dl {F G S : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (roundStep : ℕ → S → PMF (IPARound G × (Fˣ → S))) (final : S → PMF (F × F)) :
    ∀ (m : ℕ) (_hm : m = 0) (s : S) (gens : IPAGens F G (2 ^ m)) (P : G)
      (pred : IPABasisDecomp F (2 ^ m) → Bool) (_hp0 : pred ⟨0, 0, 0⟩ = false),
      ((runIpaTreeExtractor roundStep final m s gens P).bind fun res =>
          (Option.elim res (PMF.pure (⟨0, 0, 0⟩ : IPABasisDecomp F (2 ^ m)))
            (Sum.elim (fun _ => PMF.pure ⟨0, 0, 0⟩) (fun rel => PMF.pure rel.coeffs))).bind
            fun d => PMF.pure (pred d)) =
        PMF.pure false
  | 0, _, s, gens, P, pred, hp0 => by
    dsimp only [runIpaTreeExtractor, Bind.bind]
    rw [PMF.bind_bind]
    refine (congrArg (final s).bind (funext fun ab => ?_)).trans (PMF.bind_const _ (PMF.pure false))
    split_ifs
    · simp only [PMF.pure_bind, Option.elim_some, Sum.elim_inl, hp0]
    · simp only [PMF.pure_bind, Option.elim_none, hp0]
  | _ + 1, hm, _, _, _, _, _ => by cases hm

open Classical in
/-- When `k n = 0`, `ipaTreeExtractor` never outputs a nontrivial `DLRelation`, so
`ipaDLRelationGame` returns `false` almost surely. -/
theorem ipaDLRelationGame_treeExtractor_zero_rounds (F G : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)] (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n))
    (prover : IpaProver F G k) {n : ℕ} (hk : k n = 0) :
    ipaDLRelationGame F G k gens (ipaTreeExtractor gens prover) n = PMF.pure false := by
  dsimp only [ipaDLRelationGame, ipaTreeExtractor, Bind.bind, Pure.pure]
  rw [PMF.bind_bind]
  conv_lhs =>
    arg 2; ext x
    rw [PMF.bind_bind,
      runIpaTreeExtractor_zero_dl (prover.roundStep n) (prover.final n) (k n) hk x.1
        (gens n) x.2 _ (by simp)]
  exact PMF.bind_const _ (PMF.pure false)

open Classical in
/-- In any relation-free module (`IsEmpty (DLRelation (gens n))`), `ipaDLRelationGame` always
returns `false`. -/
theorem ipaDLRelationGame_eq_pure_false_of_isEmpty (F G : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)] (k : ℕ → ℕ)
    (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n)) (adv : IpaDLAdversary F k) {n : ℕ}
    (hNo : IsEmpty (DLRelation (gens n))) :
    ipaDLRelationGame F G k gens adv n = PMF.pure false := by
  have hfalse : ∀ d : IPABasisDecomp (F n) (2 ^ k n),
      (((∃ i, d.a i ≠ 0) ∨ (∃ i, d.b i ≠ 0) ∨ d.z ≠ 0) ∧
        ipaBasisCommit (gens n) d = 0) → False :=
    fun d ⟨hn, hz⟩ => hNo.false ⟨d, hn, hz⟩
  simp only [ipaDLRelationGame, Bind.bind, Pure.pure]
  conv_lhs => arg 2; ext d; rw [decide_eq_false (hfalse d)]
  exact PMF.bind_const _ _

open Classical in
/-- Witness-extraction probability plus `DLRelation`-extraction probability is at most `1`,
because the two branches of `runIpaTreeExtractor` are mutually exclusive. -/
theorem succProbability_ipaWitnessExtractGame_add_dl_le_one (F G : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)] (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n))
    (prover : IpaProver F G k) (n : ℕ) :
    Game.succProbability (ipaWitnessExtractGame F G k gens prover n) +
      Game.succProbability (ipaDLRelationGame F G k gens (ipaTreeExtractor gens prover) n) ≤ 1 := by
  refine NNReal.coe_le_coe.mp ?_
  rw [NNReal.coe_add, Game.coe_succProbability, Game.coe_succProbability,
    ← treeExpectation_eq_witness_add_dl]
  calc ∑' x, (prover.init n x).toReal *
        nodeExtractProb (runIpaTreeExtractor (prover.roundStep n) (prover.final n)
          (k n) x.1 (gens n) x.2)
      ≤ ∑' x, (prover.init n x).toReal * 1 :=
        ((PMF.summable_toReal _).of_nonneg_of_le
          (fun _ => mul_nonneg ENNReal.toReal_nonneg (nodeExtractProb_bounds _).1)
          fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg
            (nodeExtractProb_bounds _).2).tsum_le_tsum
          (fun x => mul_le_mul_of_nonneg_left (nodeExtractProb_bounds _).2 ENNReal.toReal_nonneg)
          ((PMF.summable_toReal _).mul_right 1)
    _ = 1 := by rw [tsum_mul_right, PMF.tsum_toReal, one_mul]

open Classical in
/-- **Unconditional knowledge-or-relation extraction bound:** for any finite-field / module
families `(F, G)` (including prime-order cryptographic groups) and any `k n`-round interactive IPA
prover, acceptance probability is bounded by `ipaTreeErrorBound` applied to the sum of valid witness
extraction probability and `ipaTreeExtractor`'s `DLRelation`-finding probability. -/
theorem succProbability_ipaAcceptGame_le_treeErrorBound (F G : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)] (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n))
    (prover : IpaProver F G k) (n : ℕ) :
    Game.succProbability (ipaAcceptGame F G k gens prover n) ≤
      ipaTreeErrorBound ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) (k n)
        (Game.succProbability (ipaWitnessExtractGame F G k gens prover n) +
          Game.succProbability
            (ipaDLRelationGame F G k gens (ipaTreeExtractor gens prover) n)) := by
  refine NNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability, ipaTreeErrorBound_coe, NNReal.coe_add, Game.coe_succProbability,
    Game.coe_succProbability, NNReal.coe_natCast, ← Fintype.card_units,
    ← treeExpectation_eq_witness_add_dl]
  exact ipaAcceptGame_le_treeExpectation k gens prover n

open Classical in
/-- Conditional step helper for multi-round IPA knowledge extraction: given `WithinDL`
preservation `hMap` for `ipaTreeExtractor` and concrete `ipaDLRelationGame` bound `hDL`, any
prover satisfying `WithinP n r prover` satisfies `succProbability (ipaAcceptGame ...)` bounded by
`ipaTreeErrorBound (|F n| - 1) (k n) (succProbability (ipaWitnessExtractGame ...) + εDL n ...)`.
This helper does not construct a word-level machine or certify `WithinDL` preservation for
`ipaTreeExtractor` (`#4088`, `#5285`, `#5293`). -/
theorem ipaTree_accept_le_of_reduction_le (F G : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)] (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n))
    {ResP ResDL : Type*}
    (WithinP : ℕ → ResP → IpaProver F G k → Prop)
    (WithinDL : ℕ → ResDL → IpaDLAdversary F k → Prop)
    (lift : ℕ → ResP → ResDL)
    (hMap : ∀ {n r prover}, WithinP n r prover →
      WithinDL n (lift n r) (ipaTreeExtractor gens prover))
    {εDL : ℕ → ResDL → ℝ≥0}
    (hDL : Game.SuccWithin (ipaDLRelationGame F G k gens) WithinDL εDL)
    {n : ℕ} {r : ResP} {prover : IpaProver F G k} (hP : WithinP n r prover) :
    Game.succProbability (ipaAcceptGame F G k gens prover n) ≤
      ipaTreeErrorBound ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) (k n)
        (Game.succProbability (ipaWitnessExtractGame F G k gens prover n) +
          εDL n (lift n r)) := by
  have hDL_prob := hDL n (lift n r) (ipaTreeExtractor gens prover) (hMap hP)
  refine (succProbability_ipaAcceptGame_le_treeErrorBound F G k gens prover n).trans ?_
  refine NNReal.coe_le_coe.mp ?_
  rw [ipaTreeErrorBound_coe, ipaTreeErrorBound_coe]
  exact ipaTreeErrorReal_mono _ (k n) (by exact_mod_cast add_le_add le_rfl hDL_prob)

open Classical in
/-- Conditional step helper for single-round IPA knowledge extraction: specialization of
`ipaTree_accept_le_of_reduction_le` to `k n = 1`, yielding
`6 / (|F n| - 1) + NNReal.sqrt (NNReal.sqrt (succProbability (ipaWitnessExtractGame ...) + εDL))`
under caller-supplied `hMap` (`#4088`, `#5285`, `#5293`). -/
theorem ipaStep_accept_le_of_reduction_le (F G : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)] (gens : ∀ n, IPAGens (F n) (G n) (2 ^ 1))
    {ResP ResDL : Type*}
    (WithinP : ℕ → ResP → IpaProver F G (fun _ => 1) → Prop)
    (WithinDL : ℕ → ResDL → IpaDLAdversary F (fun _ => 1) → Prop)
    (lift : ℕ → ResP → ResDL)
    (hMap : ∀ {n r prover}, WithinP n r prover →
      WithinDL n (lift n r) (ipaTreeExtractor gens prover))
    {εDL : ℕ → ResDL → ℝ≥0}
    (hDL : Game.SuccWithin (ipaDLRelationGame F G (fun _ => 1) gens) WithinDL εDL)
    {n : ℕ} {r : ResP} {prover : IpaProver F G (fun _ => 1)} (hP : WithinP n r prover) :
    Game.succProbability (ipaAcceptGame F G (fun _ => 1) gens prover n) ≤
      (6 : ℝ≥0) / ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) +
        NNReal.sqrt (NNReal.sqrt
          (Game.succProbability (ipaWitnessExtractGame F G (fun _ => 1) gens prover n) +
            εDL n (lift n r))) := by
  simpa only [ipaTreeErrorBound, Function.iterate_one, ipaStepError] using
    ipaTree_accept_le_of_reduction_le F G (fun _ => 1) gens WithinP WithinDL lift hMap hDL hP

/-- **Information-theoretic asymptotic soundness in relation-free modules:** whenever `gens n`
admits no nontrivial discrete-log relation (`dim_F G ≥ 2 * 2 ^ k n + 1`; false in prime-order
groups with `≥ 2` generators) and `6 * k n / (Fintype.card (F n) - 1)` is negligible,
`ipaNoWitnessSoundnessGame` is asymptotically indistinguishable from `PMF.pure false` against
arbitrary provers. -/
theorem ipaInteractive_indistinguishable_of_noRelation (F G : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (F n) (G n)] (k : ℕ → ℕ) (gens : ∀ n, IPAGens (F n) (G n) (2 ^ k n))
    (hNo : ∀ n, IsEmpty (DLRelation (gens n)))
    (hNegl : Negligible (fun n => ((6 * k n : ℕ) : ℝ≥0) /
      ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0))) :
    Game.Indistinguishable (ipaNoWitnessSoundnessGame F G k gens) (fun _ _ => PMF.pure false)
      (fun _ => True) := by
  intro prover _
  exact negligible_of_le hNegl fun n => by
    simpa only [Game.advantage_pure_false] using
      succProbability_ipaNoWitnessSoundnessGame_le_of_noRelation F G k gens hNo prover n

end ComputationalTreeSoundness

end Cslib.Crypto.Protocols.BulletproofIPA
