/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.CountMin.Basic
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Count-Min accuracy for fixed queries and bounded seed leakage

For a fixed insertion-only weighted stream and a fixed queried item, independently sampled
universal-hash rows give Count-Min its one-sided additive-error guarantee
[CormodeMuthukrishnan2005], Section 4.1, Theorem 1. The stream and query are fixed before the
hash seeds are sampled. This theorem makes no claim about adaptively selected queries or updates.

The collision noise in one row has mean at most total stream mass times the collision bound `μ`
of an `IsUniversalHash` family (in particular `1 / w` for a two-universal family, or `2 / 2 ^ M`
for Dietzfelbinger's multiply-shift family). Markov's inequality bounds one bad row; independent
uniform row seeds raise its failure bound to the number of rows. In particular, `2 * μ ≤ ε`
(`2 ≤ w * ε` for two-universal families, or `4 ≤ 2 ^ M * ε` for `2 / 2 ^ M`-universal families)
gives failure at most `2⁻ᵈ`.

## Main results

* `dens_estimate_error_le_of_leakage` allows stream and query selection using independent
  public coins and a bounded message about the row seeds.

* `Cslib.DataStructure.CountMin.expect_noise_le_of_universal`,
  `Cslib.DataStructure.CountMin.expect_noise_le`: expected single-row collision noise.
* `Cslib.DataStructure.CountMin.dens_noise_gt_le_of_universal`,
  `Cslib.DataStructure.CountMin.dens_noise_gt_le`: single-row tail bound.
* `Cslib.DataStructure.CountMin.dens_estimate_gt_le_of_universal`,
  `Cslib.DataStructure.CountMin.dens_estimate_gt_le`: independent-row amplification at an
  absolute threshold.
* `Cslib.DataStructure.CountMin.dens_estimate_error_le_of_universal`,
  `Cslib.DataStructure.CountMin.dens_estimate_error_le`: relative additive error for a fixed query.
* `Cslib.DataStructure.CountMin.dens_estimate_error_le_inv_two_pow_of_universal`,
  `Cslib.DataStructure.CountMin.dens_estimate_error_le_inv_two_pow`: the base-two parameter
  guarantee.

## References

* [G. Cormode, S. Muthukrishnan, *An Improved Data Stream Summary: The Count-Min Sketch
  and its Applications*][CormodeMuthukrishnan2005], Section 4.1, Theorem 1.
-/

public section

namespace Cslib.DataStructure.CountMin

open Finset Probability
open scoped BigOperators ENNReal

variable {X Seed : Type*} [DecidableEq X] [Fintype Seed] [Nonempty Seed] {d w : ℕ}

omit [DecidableEq X] in
private theorem expect_collision_le_of_universal {hash : Seed → X → Fin w} {μ : ℝ≥0∞}
    (hh : IsUniversalHash (PMF.uniformOfFintype Seed) hash μ) (hμ : μ ≠ ⊤)
    {y x : X} (hy : y ≠ x) :
    (𝔼 seed, if hash seed y = hash seed x then (1 : ℝ) else 0) ≤ μ.toReal := by
  have hsum := hh.sum_ite_toReal_le hμ hy
  simpa only [Fintype.expect_eq_sum_div_card, Finset.sum_div, ite_div, one_div, zero_div,
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast] using hsum

/-- The expected collision noise of one `μ`-universal hash row is at most `mass s * μ.toReal`.
No finiteness assumption on the item universe is needed. -/
theorem expect_noise_le_of_universal (hash : Seed → X → Fin w) {μ : ℝ≥0∞}
    (hh : IsUniversalHash (PMF.uniformOfFintype Seed) hash μ) (hμ : μ ≠ ⊤)
    (s : List (X × ℕ)) (x : X) :
    (𝔼 seed, (noise (hash seed) s x : ℝ)) ≤ (mass s : ℝ) * μ.toReal := by
  induction s with
  | nil => simp [noise, mass]
  | cons event s ih =>
    rcases event with ⟨y, c⟩
    simp only [noise_cons, mass_cons, Nat.cast_add, expect_add_distrib, add_mul]
    refine add_le_add ?_ ih
    rcases eq_or_ne y x with rfl | hy
    · simp only [ne_eq, not_true_eq_false, false_and, ite_false, Nat.cast_zero,
        Fintype.expect_const]
      positivity
    · have hcoll := expect_collision_le_of_universal hh hμ hy
      calc (𝔼 seed, ((if y ≠ x ∧ hash seed y = hash seed x then c else 0 : ℕ) : ℝ))
          = (c : ℝ) * 𝔼 seed, if hash seed y = hash seed x then (1 : ℝ) else 0 := by
            rw [mul_expect]
            exact expect_congr rfl fun _ _ => by simp [hy]
        _ ≤ (c : ℝ) * μ.toReal := mul_le_mul_of_nonneg_left hcoll (Nat.cast_nonneg c)

/-- Markov's inequality bounds the fraction of seeds whose collision noise exceeds `t` for any
`μ`-universal hash family. -/
theorem dens_noise_gt_le_of_universal (hash : Seed → X → Fin w) {μ : ℝ≥0∞}
    (hh : IsUniversalHash (PMF.uniformOfFintype Seed) hash μ) (hμ : μ ≠ ⊤)
    (s : List (X × ℕ)) (x : X) {t : ℝ} (ht : 0 < t) :
    (dens {seed | t < (noise (hash seed) s x : ℝ)} : ℝ) ≤ (mass s : ℝ) * μ.toReal / t := by
  classical
  have hsub : (dens {seed | t < (noise (hash seed) s x : ℝ)} : ℝ) ≤
      dens {seed | t ≤ (noise (hash seed) s x : ℝ)} := by
    exact_mod_cast dens_mono fun _ h => by
      simp only [mem_filter, mem_univ, true_and] at h ⊢
      exact h.le
  have hbound := ((mul_le_mul_of_nonneg_left hsub ht.le).trans
    (Fintype.mul_dens_filter_le_expect (fun _ => Nat.cast_nonneg _) t)).trans
    (expect_noise_le_of_universal hash hh hμ s x)
  exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hbound)

/-- Count-Min with `μ`-universal rows exceeds an absolute threshold `t` only when every
independent row exceeds `t`. -/
theorem dens_estimate_gt_le_of_universal [NeZero d] (hash : Seed → X → Fin w) {μ : ℝ≥0∞}
    (hh : IsUniversalHash (PMF.uniformOfFintype Seed) hash μ) (hμ : μ ≠ ⊤)
    (s : List (X × ℕ)) (x : X) {t : ℝ} (ht : 0 < t) :
    (dens {seeds : Fin d → Seed |
      (frequency s x : ℝ) + t <
        (estimate (fun r => hash (seeds r)) (run (fun r => hash (seeds r)) s) x : ℝ)} : ℝ) ≤
      ((mass s : ℝ) * μ.toReal / t) ^ d := by
  classical
  let bad : Finset Seed := {seed | t < (noise (hash seed) s x : ℝ)}
  have hsub : ({seeds : Fin d → Seed | (frequency s x : ℝ) + t <
      (estimate (fun r => hash (seeds r)) (run (fun r => hash (seeds r)) s) x : ℝ)} :
        Finset (Fin d → Seed)) ⊆ Fintype.piFinset fun _ : Fin d => bad := by
    intro seeds hseeds
    simp only [mem_filter, mem_univ, true_and] at hseeds
    refine Fintype.mem_piFinset.mpr fun r => ?_
    have hrow : (estimate (fun r => hash (seeds r)) (run (fun r => hash (seeds r)) s) x : ℝ) ≤
        bucket (hash (seeds r)) s (hash (seeds r) x) := by
      exact_mod_cast estimate_run_le_bucket (fun r => hash (seeds r)) s x r
    rw [bucket_hash_eq_frequency_add_noise, Nat.cast_add] at hrow
    simp only [bad, mem_filter, mem_univ, true_and]
    linarith
  calc
    _ ≤ (dens (Fintype.piFinset fun _ : Fin d => bad) : ℝ) := by exact_mod_cast dens_mono hsub
    _ = (dens bad : ℝ) ^ d := by rw [Fintype.dens_piFinset_const, Fintype.card_fin, NNRat.cast_pow]
    _ ≤ _ := pow_le_pow_left₀ (NNRat.cast_nonneg _)
      (dens_noise_gt_le_of_universal hash hh hμ s x ht) d

/-- A fixed Count-Min query with `μ`-universal rows has additive error at most `ε * mass s` except
on a fraction `(μ.toReal / ε) ^ d` of the independently sampled uniform hash banks. -/
theorem dens_estimate_error_le_of_universal [NeZero d] (hash : Seed → X → Fin w) {μ : ℝ≥0∞}
    (hh : IsUniversalHash (PMF.uniformOfFintype Seed) hash μ) (hμ : μ ≠ ⊤)
    (s : List (X × ℕ)) (x : X) {ε : ℝ} (hε : 0 < ε) :
    (dens {seeds : Fin d → Seed |
      (frequency s x : ℝ) + ε * mass s <
        (estimate (fun r => hash (seeds r)) (run (fun r => hash (seeds r)) s) x : ℝ)} : ℝ) ≤
      (μ.toReal / ε) ^ d := by
  classical
  rcases eq_or_ne (mass s) 0 with hm | hm
  · have hempty : ({seeds : Fin d → Seed | (frequency s x : ℝ) + ε * mass s <
        (estimate (fun r => hash (seeds r)) (run (fun r => hash (seeds r)) s) x : ℝ)} :
          Finset (Fin d → Seed)) = ∅ := eq_empty_of_forall_notMem fun seeds hseeds => by
      simp only [mem_filter, mem_univ, true_and, hm, Nat.cast_zero, mul_zero, add_zero] at hseeds
      have hz := Nat.eq_zero_of_le_zero (hm ▸ (estimate_run_le_bucket
        (fun r => hash (seeds r)) s x 0).trans (bucket_le_mass _ s _))
      rw [hz, Nat.cast_zero] at hseeds
      exact (not_lt_of_ge (Nat.cast_nonneg _)) hseeds
    rw [hempty, dens_empty, NNRat.cast_zero]
    positivity
  · have hmpos : (0 : ℝ) < mass s := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hcancel : (mass s : ℝ) * μ.toReal / (ε * mass s) = μ.toReal / ε := by field_simp
    simpa only [hcancel] using
      dens_estimate_gt_le_of_universal (d := d) hash hh hμ s x (mul_pos hε hmpos)

/-- Original bounded-leakage extension. First draw public coins independently of the
uniform bank of row seeds. The observer sees the coins and an arbitrary message with
at most `2 ^ b` values about the bank, then chooses both the weighted stream and query.
The loss accounts for the entire menu without any conditional universality assumption. -/
theorem dens_estimate_error_le_of_leakage [NeZero d] {Coins : Type*} [Fintype Coins]
    (coins : PMF Coins) (hash : Seed → X → Fin w) {μ : ℝ≥0∞}
    (hh : IsUniversalHash (PMF.uniformOfFintype Seed) hash μ) (hμ : μ ≠ ⊤)
    (b : ℕ) (leak : Coins → (Fin d → Seed) → Fin (2 ^ b))
    (stream : Coins → Fin (2 ^ b) → List (X × ℕ)) (query : Coins → Fin (2 ^ b) → X)
    {ε : ℝ} (hε : 0 < ε) :
    ∑ r, (coins r).toReal * (dens {seeds : Fin d → Seed |
      let s := stream r (leak r seeds)
      let x := query r (leak r seeds)
      (frequency s x : ℝ) + ε * mass s <
        (estimate (fun i => hash (seeds i)) (run (fun i => hash (seeds i)) s) x : ℝ)} : ℝ) ≤
      min 1 (2 ^ b * (μ.toReal / ε) ^ d) := by
  classical
  refine Probability.PMF.sum_toReal_mul_le_of_support coins fun r _ => ?_
  let bad (a : Fin (2 ^ b)) : Finset (Fin d → Seed) := {seeds |
    (frequency (stream r a) (query r a) : ℝ) + ε * mass (stream r a) <
      (estimate (fun i => hash (seeds i)) (run (fun i => hash (seeds i)) (stream r a))
        (query r a) : ℝ)}
  have hbad (a) : (dens (bad a) : ℝ) ≤ (μ.toReal / ε) ^ d :=
    dens_estimate_error_le_of_universal hash hh hμ (stream r a) (query r a) hε
  refine le_min (by exact_mod_cast dens_le_one) ?_
  calc
    _ ≤ (dens (univ.biUnion bad) : ℝ) := by
      refine NNRat.cast_le.mpr (dens_le_dens fun seeds hs => ?_)
      exact mem_biUnion.mpr ⟨leak r seeds, mem_univ _, mem_filter.mpr (mem_filter.mp hs)⟩
    _ ≤ ∑ a, (dens (bad a) : ℝ) := by
      simpa only [NNRat.cast_sum] using
        (NNRat.cast_le (K := ℝ)).mpr (dens_biUnion_le (s := univ) (t := bad))
    _ ≤ ∑ _a : Fin (2 ^ b), (μ.toReal / ε) ^ d := sum_le_sum fun a _ => hbad a
    _ = _ := by simp

/-- Whenever `2 * μ.toReal ≤ ε`, each additional independent `μ`-universal row halves the failure
bound, giving failure probability at most `2⁻ᵈ`. -/
theorem dens_estimate_error_le_inv_two_pow_of_universal [NeZero d] (hash : Seed → X → Fin w)
    {μ : ℝ≥0∞} (hh : IsUniversalHash (PMF.uniformOfFintype Seed) hash μ) (hμ : μ ≠ ⊤)
    (s : List (X × ℕ)) (x : X) {ε : ℝ} (hε : 0 < ε) (hμ_le : 2 * μ.toReal ≤ ε) :
    (dens {seeds : Fin d → Seed |
      (frequency s x : ℝ) + ε * mass s <
        (estimate (fun r => hash (seeds r)) (run (fun r => hash (seeds r)) s) x : ℝ)} : ℝ) ≤
      (2 ^ d : ℝ)⁻¹ := by
  refine (dens_estimate_error_le_of_universal hash hh hμ s x hε).trans ?_
  rw [← inv_pow]
  have hhalf : μ.toReal / ε ≤ (2 : ℝ)⁻¹ := by
    rw [div_le_iff₀ hε]
    linarith
  exact pow_le_pow_left₀ (by positivity) hhalf d

/-- The expected collision noise of one two-universal hash row is at most total mass divided by
the number of buckets. No finiteness assumption on the item universe is needed. -/
theorem expect_noise_le (hash : Seed → X → Fin w)
    (hh : IsTwoUniversal (PMF.uniformOfFintype Seed) hash) (s : List (X × ℕ)) (x : X) :
    (𝔼 seed, (noise (hash seed) s x : ℝ)) ≤ (mass s : ℝ) / w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact (hash (Classical.arbitrary Seed) x).elim0
  · have hne : (Fintype.card (Fin w) : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [hw.ne']
    simpa only [Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      div_eq_mul_inv] using expect_noise_le_of_universal hash hh hne s x

/-- Markov's inequality bounds the fraction of seeds whose collision noise exceeds `t`. -/
theorem dens_noise_gt_le (hash : Seed → X → Fin w)
    (hh : IsTwoUniversal (PMF.uniformOfFintype Seed) hash) (s : List (X × ℕ)) (x : X)
    {t : ℝ} (ht : 0 < t) :
    (dens {seed | t < (noise (hash seed) s x : ℝ)} : ℝ) ≤ (mass s : ℝ) / (w * t) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact (hash (Classical.arbitrary Seed) x).elim0
  · have hne : (Fintype.card (Fin w) : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [hw.ne']
    simpa only [Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← div_eq_mul_inv, div_div] using dens_noise_gt_le_of_universal hash hh hne s x ht

/-- Count-Min can exceed a fixed absolute additive threshold only when every independent
row exceeds that threshold. -/
theorem dens_estimate_gt_le [NeZero d] (hash : Seed → X → Fin w)
    (hh : IsTwoUniversal (PMF.uniformOfFintype Seed) hash) (s : List (X × ℕ)) (x : X)
    {t : ℝ} (ht : 0 < t) :
    (dens {seeds : Fin d → Seed |
      (frequency s x : ℝ) + t <
        (estimate (fun r => hash (seeds r)) (run (fun r => hash (seeds r)) s) x : ℝ)} : ℝ) ≤
      ((mass s : ℝ) / (w * t)) ^ d := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact (hash (Classical.arbitrary Seed) x).elim0
  · have hne : (Fintype.card (Fin w) : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [hw.ne']
    simpa only [Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← div_eq_mul_inv, div_div] using dens_estimate_gt_le_of_universal (d := d) hash hh hne s x ht

/-- A fixed Count-Min query has additive error at most `ε * mass s` except on a fraction
`(w * ε)⁻ᵈ` of the independently sampled uniform hash banks. -/
theorem dens_estimate_error_le [NeZero d] [NeZero w] (hash : Seed → X → Fin w)
    (hh : IsTwoUniversal (PMF.uniformOfFintype Seed) hash) (s : List (X × ℕ)) (x : X)
    {ε : ℝ} (hε : 0 < ε) :
    (dens {seeds : Fin d → Seed |
      (frequency s x : ℝ) + ε * mass s <
        (estimate (fun r => hash (seeds r)) (run (fun r => hash (seeds r)) s) x : ℝ)} : ℝ) ≤
      ((w : ℝ) * ε)⁻¹ ^ d := by
  have hne : (Fintype.card (Fin w) : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [NeZero.ne w]
  have hrew : ((Fintype.card (Fin w) : ℝ≥0∞)⁻¹).toReal / ε = ((w : ℝ) * ε)⁻¹ := by
    rw [Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv,
      mul_inv_rev, mul_comm]
  simpa only [hrew] using dens_estimate_error_le_of_universal (d := d) hash hh hne s x hε

/-- With at least `2 / ε` buckets, each additional independent row halves the failure bound. -/
theorem dens_estimate_error_le_inv_two_pow [NeZero d] [NeZero w]
    (hash : Seed → X → Fin w) (hh : IsTwoUniversal (PMF.uniformOfFintype Seed) hash)
    (s : List (X × ℕ)) (x : X) {ε : ℝ} (hε : 0 < ε) (hw : 2 ≤ (w : ℝ) * ε) :
    (dens {seeds : Fin d → Seed |
      (frequency s x : ℝ) + ε * mass s <
        (estimate (fun r => hash (seeds r)) (run (fun r => hash (seeds r)) s) x : ℝ)} : ℝ) ≤
      (2 ^ d : ℝ)⁻¹ := by
  have hne : (Fintype.card (Fin w) : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [NeZero.ne w]
  have hwpos : (0 : ℝ) < w := by exact_mod_cast NeZero.pos w
  refine dens_estimate_error_le_inv_two_pow_of_universal (d := d) hash hh hne s x hε ?_
  rw [Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_mul_inv,
    div_le_iff₀ hwpos]
  linarith

end Cslib.DataStructure.CountMin
