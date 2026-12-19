/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.FRI.DeepALI
public import CslibFrontier.Crypto.Protocols.FRI.Folding
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Data.Hamming

/-!
# Single-Step FRI Folding Proximity-Gap Games and Forged-Degree Soundness Witnesses

This module packages the standalone single-step Reed–Solomon FRI folding proximity-gap soundness
bounds of `CslibFrontier.Crypto.Protocols.FRI.DeepALI` (derived from the unique-decoding and
Johnson-regime correlated-agreement theorems of Ben-Sasson, Carmon, Ishai, Kopparty, and Saraf
[BenSassonCarmonIshaiKoppartySaraf2020]) into canonical `Cslib.Crypto.Game` (`Game.advantage : ℝ≥0`)
experiments, and proves sharp forged-degree soundness-failure witnesses:

1. **Single-step FRI folding games (`friFoldStepGameWith`, `friFoldStepGame`,
   `friFoldWeightedStepGame`)**: given a word `f : Fin (a * N) → F` on the multiplicative coset
   `cosetPoint g ω (a * N)`, samples a folding challenge `z` (uniformly in `friFoldStepGame` or
   from an arbitrary challenge law `chal` in `friFoldStepGameWith`) and checks whether
   `foldWord g ω f z` lies within Hamming distance `e / a` (or above pushed-forward weight `B`) of
   `reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k`.
2. **Completeness and `Game.advantage` proximity-gap soundness**:
   * `friFoldStepGame_advantage_pure_true_of_mem`: codewords in `reedSolomon ... (a * k)` are
     accepted with `0` advantage against `PMF.pure true`.
   * `friFoldStepGame_advantage_le_unique`: unique-decoding proximity-gap soundness bound
     `((a - 1) * N : ℝ≥0) / |F|` in `Game.advantage` (bridging
     `toOuterMeasure_foldWord_reedSolomon_close_le_unique`, [BenSassonCarmonIshaiKoppartySaraf2020],
     Theorems 1.2, 4.1, and 6.1).
   * `friFoldWeightedStepGame_advantage_le_johnson`: weighted Guruswami–Sudan Johnson-regime
     soundness bound `johnsonCurveBound N m_GS (k - 1) D (a - 1) W_tot / |F|` in `Game.advantage`
     (bridging `toOuterMeasure_foldWord_reedSolomon_weighted_agree_le_johnson_exact`,
     [BenSassonCarmonIshaiKoppartySaraf2020], Theorems 1.5, 6.2, and 7.2).
3. **Sharp forged-degree soundness-failure witnesses (`forgedFoldPoly`, `forgedFoldWord`)**:
   * `not_foldWord_mem_reedSolomon_of_natDegree_eq_mul`: shows why exceeding the degree bound
     `< a * k` by `1` at degree `a * k` itself never collides under `foldWord` when `k < N` (the
     `0`-th residue component carries a nonzero `X ^ k` term untouched by `z`).
   * `forgedFoldPoly a k zStar := X ^ (a * k + 1) - C zStar * X ^ (a * k)` has exact minimal
     forged degree `a * k + 1` (for `2 ≤ a`), yields a word `forgedFoldWord` at Hamming distance at
     least `a * N - (a * k + 1)` from `reedSolomon (cosetPoint g ω (a * N)) (a * k)`
     (`forgedFoldWord_hammingDist_ge`, `forgedFoldWord_not_mem_reedSolomon`), folds to `0` at the
     adversarial challenge `zStar` (`foldWord_forgedFoldWord_at_bad_eq_zero`), breaks deterministic
     challenge selection with exact `Game.advantage = 1`
     (`friFoldStepGameWith_forgedFoldWord_advantage_eq_one`), and achieves exact
     `Game.advantage = |F|⁻¹` under uniform random challenges when `e / a < N - k`
     (`friFoldStepGame_forgedFoldWord_advantage_eq_inv_card`).

## Scope

* All theorems operate directly on the single-step `a`-to-1 coset folding operator `foldWord` from
  `CslibFrontier.Crypto.Protocols.FRI.Folding` over any finite field `F` with `(a : F) ≠ 0`.
* Full multi-round FRI IOP and BCS-FRI compiled ROM soundness live in
  `CslibFrontier.Crypto.Protocols.FRI.JohnsonSoundness` and `FRI.Concrete`.

## Main definitions

* `Cslib.Crypto.Protocols.FRI.friFoldStepGameWith`, `Cslib.Crypto.Protocols.FRI.friFoldStepGame`,
  `Cslib.Crypto.Protocols.FRI.friFoldWeightedStepGame`: single-step FRI folding proximity games.
* `Cslib.Crypto.Protocols.FRI.forgedFoldPoly`, `Cslib.Crypto.Protocols.FRI.forgedFoldWord`:
  explicit forged-degree polynomial and coset evaluation word targeting a bad challenge `zStar`.

## Main results

* `Cslib.Crypto.Protocols.FRI.friFoldStepGame_advantage_pure_true_of_mem`: zero-error folding
  completeness.
* `Cslib.Crypto.Protocols.FRI.friFoldStepGame_advantage_le_unique`: `Game.advantage` unique-decoding
  proximity-gap soundness bound.
* `Cslib.Crypto.Protocols.FRI.friFoldWeightedStepGame_advantage_le_johnson`: `Game.advantage`
  weighted Guruswami–Sudan Johnson soundness bound.
* `Cslib.Crypto.Protocols.FRI.not_foldWord_mem_reedSolomon_of_natDegree_eq_mul`: minimal-degree
  non-collision barrier at degree `a * k`.
* `Cslib.Crypto.Protocols.FRI.forgedFoldWord_hammingDist_ge`,
  `Cslib.Crypto.Protocols.FRI.forgedFoldWord_not_mem_reedSolomon`,
  `Cslib.Crypto.Protocols.FRI.foldWord_forgedFoldWord_at_bad_mem_reedSolomon`,
  `Cslib.Crypto.Protocols.FRI.friFoldStepGameWith_forgedFoldWord_advantage_eq_one`,
  `Cslib.Crypto.Protocols.FRI.friFoldStepGame_forgedFoldWord_advantage_eq_inv_card`:
  forged-degree distance, adversarial `Game.advantage = 1` soundness failure, and exact uniform
  `Game.advantage = |F|⁻¹` acceptance.

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf, *Proximity Gaps for Reed–Solomon
  Codes*][BenSassonCarmonIshaiKoppartySaraf2020], Journal of the ACM 70(5), 2023, Theorems 1.2,
  1.5, 4.1, 6.1, 6.2, and 7.2, Section 8.2.
-/

public section

namespace Cslib.Crypto.Protocols.FRI

open Finset Polynomial Cslib.Code Cslib.Crypto Cslib.Probability
open scoped BigOperators ENNReal NNReal

section Games

variable {F : Type*} [Field F] [DecidableEq F]

/-- Single-step `a`-to-1 FRI folding proximity game under an arbitrary folding challenge
distribution `chal : PMF F`: accepts iff `foldWord g ω f z` lies within Hamming distance `e / a` of
`reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k`. -/
@[expose] noncomputable def friFoldStepGameWith (g ω : F) (a N k e : ℕ)
    (f : Fin (a * N) → F) (chal : PMF F) : Game :=
  chal.map fun z =>
    @decide (∃ c' ∈ reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k,
      hammingDist (foldWord g ω f z) c' ≤ e / a) (Classical.propDecidable _)

/-- Single-step `a`-to-1 FRI folding proximity-gap soundness game over a uniform challenge
`z ← PMF.uniformOfFintype F`. -/
@[expose] noncomputable def friFoldStepGame [Fintype F] (g ω : F) (a N k e : ℕ)
    (f : Fin (a * N) → F) : Game :=
  friFoldStepGameWith g ω a N k e f (PMF.uniformOfFintype F)

/-- Single-step `a`-to-1 weighted FRI folding proximity-gap soundness game over a uniform challenge
`z ← PMF.uniformOfFintype F`: accepts iff `foldWord g ω f z` achieves pushed-forward weight `> B`
agreement with some codeword in `reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k`. -/
@[expose] noncomputable def friFoldWeightedStepGame [Fintype F] (g ω : F) (a N k B : ℕ)
    (W : Fin (a * N) → ℕ) (f : Fin (a * N) → F) : Game :=
  (PMF.uniformOfFintype F).map fun z =>
    @decide (∃ c' ∈ reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k,
      B < ∑ j ∈ Finset.univ.filter (fun j => foldWord g ω f z j = c' j), pushWeight W j)
      (Classical.propDecidable _)

/-- Evaluating `friFoldStepGameWith` on a deterministic challenge `PMF.pure z`. -/
@[simp, scoped grind =]
theorem friFoldStepGameWith_pure (g ω : F) (a N k e : ℕ) (f : Fin (a * N) → F) (z : F) :
    friFoldStepGameWith g ω a N k e f (PMF.pure z) =
      PMF.pure (@decide (∃ c' ∈ reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k,
          hammingDist (foldWord g ω f z) c' ≤ e / a) (Classical.propDecidable _)) := by
  simp [friFoldStepGameWith]

/-- **Completeness of `friFoldStepGameWith`**: any codeword of
`reedSolomon (cosetPoint g ω (a * N)) (a * k)` folds into `reedSolomon (cosetPoint (g^a) (ω^a) N) k`
for every challenge, so `friFoldStepGameWith` equals `PMF.pure true`. -/
theorem friFoldStepGameWith_eq_pure_true_of_mem {g ω : F} {a N k e : ℕ}
    (hg : g ≠ 0) (ha : (a : F) ≠ 0) (hN : 0 < N) (hω : IsPrimitiveRoot ω (a * N))
    {f : Fin (a * N) → F} (hf : f ∈ reedSolomon (cosetPoint g ω (a * N)) (a * k))
    (chal : PMF F) :
    friFoldStepGameWith g ω a N k e f chal = PMF.pure true := by
  have hpred : (fun z : F => @decide (∃ c' ∈ reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k,
      hammingDist (foldWord g ω f z) c' ≤ e / a) (Classical.propDecidable _)) =
      Function.const F true := by
    funext z
    exact @decide_eq_true _ (Classical.propDecidable _)
      ⟨foldWord g ω f z, foldWord_mem_reedSolomon hg ha hN hω hf z, by simp⟩
  rw [friFoldStepGameWith, hpred, PMF.map_const]

/-- **Zero-error completeness of `friFoldStepGame`** in canonical `Game.advantage` spelling. -/
theorem friFoldStepGame_advantage_pure_true_of_mem [Fintype F] {g ω : F} {a N k e : ℕ}
    (hg : g ≠ 0) (ha : (a : F) ≠ 0) (hN : 0 < N) (hω : IsPrimitiveRoot ω (a * N))
    {f : Fin (a * N) → F} (hf : f ∈ reedSolomon (cosetPoint g ω (a * N)) (a * k)) :
    Game.advantage (friFoldStepGame g ω a N k e f) (PMF.pure true) = 0 := by
  rw [friFoldStepGame, friFoldStepGameWith_eq_pure_true_of_mem hg ha hN hω hf,
    Game.advantage_self]

/-- **Single-step FRI folding unique-decoding proximity-gap soundness** in canonical
`Game.advantage` (`ℝ≥0`) spelling ([BenSassonCarmonIshaiKoppartySaraf2020], Theorems 1.2, 4.1, and
6.1): if `2 * (e / a) + k ≤ N` and `f` has Hamming distance `> e` from
`reedSolomon (cosetPoint g ω (a * N)) (a * k)`, then
`Game.advantage (friFoldStepGame g ω a N k e f) (PMF.pure false) ≤ ((a - 1) * N) / |F|`. -/
theorem friFoldStepGame_advantage_le_unique [Fintype F] {g ω : F} {a N k e : ℕ}
    (hg : g ≠ 0) (ha : (a : F) ≠ 0) (hN : 0 < N) (hω : IsPrimitiveRoot ω (a * N))
    (huniq : 2 * (e / a) + k ≤ N) {f : Fin (a * N) → F}
    (hfar : ∀ c ∈ reedSolomon (cosetPoint g ω (a * N)) (a * k), e < hammingDist f c) :
    Game.advantage (friFoldStepGame g ω a N k e f) (PMF.pure false) ≤
      (((a - 1) * N : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0) := by
  rw [Game.advantage_pure_false, friFoldStepGame, friFoldStepGameWith,
    Game.succProbability_map_le_iff_toOuterMeasure_le]
  have hbound := toOuterMeasure_foldWord_reedSolomon_close_le_unique hg ha hN hω huniq hfar
  have hset : {z : F | @decide (∃ c' ∈ reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k,
        hammingDist (foldWord g ω f z) c' ≤ e / a) (Classical.propDecidable _) = true} =
      {z : F | ∃ c' ∈ reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k,
        hammingDist (foldWord g ω f z) c' ≤ e / a} := by
    ext z; exact @decide_eq_true_iff _ (Classical.propDecidable _)
  rw [hset]
  have hcard_ne : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [ENNReal.coe_div hcard_ne, ENNReal.coe_natCast] using hbound

/-- **Single-step weighted FRI folding Guruswami–Sudan Johnson soundness** in canonical
`Game.advantage` (`ℝ≥0`) spelling (in the setting of [BenSassonCarmonIshaiKoppartySaraf2020],
Theorems 1.5, 6.2, and 7.2): if no codeword in `reedSolomon (cosetPoint g ω (a * N)) (a * k)`
achieves `W`-weighted agreement `> B` with `f`, then
`Game.advantage (friFoldWeightedStepGame g ω a N k B W f) (PMF.pure false) ≤
johnsonCurveBound N m_GS (k - 1) D (a - 1) W_tot / |F|`. -/
theorem friFoldWeightedStepGame_advantage_le_johnson [Fintype F]
    {g ω : F} {a N k m_GS D M₀ W_tot B : ℕ}
    (hg : g ≠ 0) (ha : (a : F) ≠ 0) (hN : 0 < N) (hω : IsPrimitiveRoot ω (a * N))
    (hk : 1 ≤ k) (hm_GS : 1 ≤ m_GS) (hM₀ : 0 < M₀)
    {W : Fin (a * N) → ℕ} (hW_le : ∀ i, W i ≤ M₀) (hW_sum : ∑ i, W i ≤ W_tot)
    (hk_le : k ≤ (B + 1 + a * M₀ - 1) / (a * M₀))
    (hinterp : N * (m_GS * (m_GS + 1) / 2) < #(Sudan.monomials (k - 1) D))
    (hroot : D < m_GS * ((B + 1 + a * M₀ - 1) / (a * M₀)))
    {f : Fin (a * N) → F}
    (hfar : ∀ c ∈ reedSolomon (cosetPoint g ω (a * N)) (a * k),
      (∑ i ∈ Finset.univ.filter (fun i => f i = c i), W i) ≤ B) :
    Game.advantage (friFoldWeightedStepGame g ω a N k B W f) (PMF.pure false) ≤
      (ProximityGap.johnsonCurveBound N m_GS (k - 1) D (a - 1) W_tot : ℝ≥0) /
        (Fintype.card F : ℝ≥0) := by
  rw [Game.advantage_pure_false, friFoldWeightedStepGame,
    Game.succProbability_map_le_iff_toOuterMeasure_le]
  have hbound := toOuterMeasure_foldWord_reedSolomon_weighted_agree_le_johnson_exact
    hg ha hN hω hk hm_GS hM₀ hW_le hW_sum hk_le hinterp hroot hfar
  have hset : {z : F | @decide (∃ c' ∈ reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k,
        B < ∑ j ∈ Finset.univ.filter (fun j => foldWord g ω f z j = c' j),
          pushWeight W j) (Classical.propDecidable _) = true} =
      {z : F | ∃ c' ∈ reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k,
        B < ∑ j ∈ Finset.univ.filter (fun j => foldWord g ω f z j = c' j), pushWeight W j} := by
    ext z; exact @decide_eq_true_iff _ (Classical.propDecidable _)
  rw [hset]
  have hcard_ne : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [ENNReal.coe_div hcard_ne, ENNReal.coe_natCast] using hbound

end Games

section ForgedDegreeWitness

variable {F : Type*} [Field F]

/-- Evaluation distance lower bound: for any injective evaluation domain `α : ι → F`, any
polynomial `p : F[X]` with `p.natDegree = d`, and any codeword `c ∈ reedSolomon α k` with `k ≤ d`,
the evaluation word `p ∘ α` has Hamming distance at least `|ι| - d` from `c`. -/
private theorem hammingDist_eval_ge_of_natDegree_eq {ι : Type*} [Fintype ι] [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) {p : F[X]} {d k : ℕ}
    (hp_ne : p ≠ 0) (hp_deg : p.natDegree = d) (hk : k ≤ d)
    {c : ι → F} (hc : c ∈ reedSolomon α k) :
    Fintype.card ι - d ≤ hammingDist (fun i => p.eval (α i)) c := by
  classical
  obtain ⟨q, hq_deg, rfl⟩ := mem_reedSolomon.mp hc
  have hq_lt : q.degree < p.degree := by
    rw [degree_eq_natDegree hp_ne, hp_deg]
    exact hq_deg.trans_le (Nat.cast_le.mpr hk)
  have hdiff_ne : p - q ≠ 0 := fun h0 => by
    have hpq : p = q := sub_eq_zero.mp h0
    rw [hpq] at hq_lt
    exact lt_irrefl _ hq_lt
  have hdiff_deg : (p - q).natDegree = d := by
    have hdeg_eq : (p - q).degree = (d : WithBot ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt hq_lt, degree_eq_natDegree hp_ne, hp_deg]
    exact natDegree_eq_of_degree_eq_some hdeg_eq
  have hagree_sub : (Finset.univ.filter fun i : ι => p.eval (α i) = q.eval (α i)).image α ⊆
      (p - q).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hdiff_ne, IsRoot.def, eval_sub, sub_eq_zero]
    exact (Finset.mem_filter.mp hi).2
  have hagree_le : (Finset.univ.filter fun i : ι => p.eval (α i) = q.eval (α i)).card ≤ d :=
    calc _ = ((Finset.univ.filter fun i : ι => p.eval (α i) = q.eval (α i)).image α).card :=
            (Finset.card_image_of_injective _ hα).symm
      _ ≤ (p - q).roots.toFinset.card := Finset.card_le_card hagree_sub
      _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (p - q).natDegree := card_roots' _
      _ = d := hdiff_deg
  have htot := card_filter_eq_add_hammingDist (fun i => p.eval (α i)) (fun i => q.eval (α i))
  omega

/-- **Minimal-degree non-collision barrier at degree `a * k`**: if a polynomial `p` exceeds the
Reed–Solomon degree bound `< a * k` by exactly `1` (i.e. `p.natDegree = a * k`), and `k < N`, then
folding `p`'s evaluations on `cosetPoint g ω (a * N)` NEVER lands in
`reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k` for ANY challenge `z : F`, because its `0`-th
residue component carries the leading `X ^ k` term untouched by `z`. -/
theorem not_foldWord_mem_reedSolomon_of_natDegree_eq_mul {g ω : F} {a N k : ℕ}
    (hg : g ≠ 0) (ha : (a : F) ≠ 0) (hN : 0 < N) (hω : IsPrimitiveRoot ω (a * N))
    (hkN : k < N) {p : F[X]} (hp_ne : p ≠ 0) (hp_deg : p.natDegree = a * k) (z : F) :
    foldWord g ω (fun i => p.eval (cosetPoint g ω (a * N) i)) z ∉
      reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k := by
  classical
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h => ha (by simp [h])
  have hcoeff_k : (foldPoly a p z).coeff k = p.coeff (a * k) := by
    simp only [foldPoly, finsetSum_coeff, coeff_C_mul, coeff_polyComp ha_pos]
    rw [Finset.sum_eq_single ⟨0, ha_pos⟩]
    · simp
    · intro r _ hr
      have hr0 : 0 < r.val := Nat.pos_of_ne_zero (fun h => hr (Fin.ext h))
      rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hcoeff_gt : ∀ n, k < n → (foldPoly a p z).coeff n = 0 := fun n hn => by
    simp only [foldPoly, finsetSum_coeff, coeff_C_mul, coeff_polyComp ha_pos]
    exact Finset.sum_eq_zero fun r _ => by
      have hlt : p.natDegree < a * n + r.val := by nlinarith
      rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  have hlead_ne : p.coeff (a * k) ≠ 0 := hp_deg ▸ leadingCoeff_ne_zero.mpr hp_ne
  have hfold_ne : foldPoly a p z ≠ 0 := fun h0 => hlead_ne (by rw [← hcoeff_k, h0, coeff_zero])
  have hfold_deg : (foldPoly a p z).natDegree = k :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
      (le_natDegree_of_ne_zero (hcoeff_k ▸ hlead_ne))
  have hpow_inj : Function.Injective (cosetPoint (g ^ a) (ω ^ a) N) :=
    cosetPoint_injective (pow_ne_zero a hg)
      (by simpa only [Nat.mul_div_cancel_left N ha_pos] using hω.pow_of_dvd ha_pos.ne' ⟨N, rfl⟩)
  intro hmem
  have hword_eq : foldWord g ω (fun i => p.eval (cosetPoint g ω (a * N) i)) z =
      fun j => (foldPoly a p z).eval (cosetPoint (g ^ a) (ω ^ a) N j) :=
    funext fun j => foldWord_eval hg ha hN hω p z j
  rw [hword_eq] at hmem
  have hdist := hammingDist_eval_ge_of_natDegree_eq hpow_inj hfold_ne hfold_deg le_rfl hmem
  simp only [Fintype.card_fin, hammingDist_self] at hdist
  omega

/-- Explicit forged-degree polynomial `X ^ (a * k + 1) - C zStar * X ^ (a * k)` of sharp minimal
forging degree `a * k + 1` (for `2 ≤ a`), crafted to fold identically to `0` at challenge `zStar`.
-/
@[expose] noncomputable def forgedFoldPoly (a k : ℕ) (zStar : F) : F[X] :=
  Polynomial.X ^ (a * k + 1) - Polynomial.C zStar * Polynomial.X ^ (a * k)

/-- Coset evaluation word of `forgedFoldPoly a k zStar` on `cosetPoint g ω (a * N)`. -/
@[expose] noncomputable def forgedFoldWord (g ω : F) (a N k : ℕ) (zStar : F) : Fin (a * N) → F :=
  fun i => (forgedFoldPoly a k zStar).eval (cosetPoint g ω (a * N) i)

/-- `forgedFoldPoly a k zStar` is nonzero and has exact `natDegree = a * k + 1`. -/
theorem natDegree_forgedFoldPoly (a k : ℕ) (zStar : F) :
    forgedFoldPoly a k zStar ≠ 0 ∧ (forgedFoldPoly a k zStar).natDegree = a * k + 1 := by
  have hlt : (C zStar * X ^ (a * k)).degree < (X ^ (a * k + 1) : F[X]).degree := by
    have hle : (C zStar * X ^ (a * k)).natDegree ≤ a * k := by compute_degree!
    exact degree_le_natDegree.trans_lt (by rw [degree_X_pow]; exact Nat.cast_lt.mpr (by omega))
  have hdeg : (forgedFoldPoly a k zStar).natDegree = a * k + 1 := by
    unfold forgedFoldPoly
    exact natDegree_eq_of_degree_eq_some
      ((degree_sub_eq_left_of_degree_lt hlt).trans (degree_X_pow _))
  have hne : forgedFoldPoly a k zStar ≠ 0 := fun h0 => by
    rw [h0, natDegree_zero] at hdeg
    omega
  exact ⟨hne, hdeg⟩

/-- Exact distance lower bound for `forgedFoldWord`: every codeword in
`reedSolomon (cosetPoint g ω (a * N)) (a * k)` has Hamming distance at least `a * N - (a * k + 1)`
from `forgedFoldWord g ω a N k zStar`. -/
theorem forgedFoldWord_hammingDist_ge [DecidableEq F] {g ω : F} {a N k : ℕ}
    (hg : g ≠ 0) (hω : IsPrimitiveRoot ω (a * N)) (zStar : F)
    {c : Fin (a * N) → F} (hc : c ∈ reedSolomon (cosetPoint g ω (a * N)) (a * k)) :
    a * N - (a * k + 1) ≤ hammingDist (forgedFoldWord g ω a N k zStar) c := by
  obtain ⟨hne, hdeg⟩ := natDegree_forgedFoldPoly (F := F) a k zStar
  unfold forgedFoldWord
  simpa only [Fintype.card_fin] using
    hammingDist_eval_ge_of_natDegree_eq (cosetPoint_injective hg hω) hne hdeg (Nat.le_succ _) hc

/-- `forgedFoldWord` lies outside `reedSolomon (cosetPoint g ω (a * N)) (a * k)` whenever
`a * k + 1 < a * N` (for instance `2 ≤ a` and `k + 1 ≤ N`). -/
theorem forgedFoldWord_not_mem_reedSolomon {g ω : F} {a N k : ℕ}
    (hg : g ≠ 0) (hω : IsPrimitiveRoot ω (a * N)) (hdeg_lt : a * k + 1 < a * N) (zStar : F) :
    forgedFoldWord g ω a N k zStar ∉ reedSolomon (cosetPoint g ω (a * N)) (a * k) := by
  classical
  intro hmem
  have hdist := forgedFoldWord_hammingDist_ge hg hω zStar hmem
  rw [hammingDist_self] at hdist
  omega

/-- Closed-form polynomial folding of `forgedFoldPoly a k zStar` for `2 ≤ a`:
`foldPoly a (forgedFoldPoly a k zStar) z = C (z - zStar) * X ^ k`. -/
theorem foldPoly_forgedFoldPoly {a k : ℕ} (ha : 2 ≤ a) (zStar z : F) :
    foldPoly a (forgedFoldPoly a k zStar) z = C (z - zStar) * X ^ k := by
  have ha_pos : 0 < a := by omega
  ext n
  simp only [foldPoly, forgedFoldPoly, finsetSum_coeff, coeff_C_mul, coeff_polyComp ha_pos,
    coeff_sub, coeff_X_pow]
  rcases eq_or_ne n k with rfl | hnk
  · rw [Finset.sum_eq_add (⟨0, ha_pos⟩ : Fin a) (⟨1, by omega⟩ : Fin a) (by simp)
      (fun r _ hr => by
        have h0 : r.val ≠ 0 := fun h => hr.1 (Fin.ext h)
        have h1 : r.val ≠ 1 := fun h => hr.2 (Fin.ext h)
        simp [h0, h1])
      (fun h => False.elim (h (Finset.mem_univ _)))
      (fun h => False.elim (h (Finset.mem_univ _)))]
    simp only [pow_zero, pow_one, add_zero, one_mul, Nat.left_eq_add, one_ne_zero, ↓reduceIte,
      zero_sub, mul_neg, mul_one, Nat.add_eq_left]
    ring
  · simp only [hnk, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne1 : a * n + r.val ≠ a * k + 1 := fun h => by
      have hdiv := congrArg (· / a) h
      have h1 : (a * k + 1) / a = k := by
        rw [Nat.mul_add_div ha_pos, Nat.div_eq_of_lt (by omega), add_zero]
      have h2 : (a * n + r.val) / a = n := by
        rw [Nat.mul_add_div ha_pos, Nat.div_eq_of_lt r.isLt, add_zero]
      exact hnk (h2.symm.trans (hdiv.trans h1))
    have hne0 : a * n + r.val ≠ a * k := fun h => by
      have hdiv := congrArg (· / a) h
      have h1 : (a * k) / a = k := Nat.mul_div_cancel_left k ha_pos
      have h2 : (a * n + r.val) / a = n := by
        rw [Nat.mul_add_div ha_pos, Nat.div_eq_of_lt r.isLt, add_zero]
      exact hnk (h2.symm.trans (hdiv.trans h1))
    simp [hne1, hne0]

/-- At the adversarial challenge `zStar`, `forgedFoldWord` folds identically to the zero word. -/
theorem foldWord_forgedFoldWord_at_bad_eq_zero {g ω : F} {a N k : ℕ}
    (hg : g ≠ 0) (ha2 : 2 ≤ a) (ha : (a : F) ≠ 0) (hN : 0 < N) (hω : IsPrimitiveRoot ω (a * N))
    (zStar : F) :
    foldWord g ω (forgedFoldWord g ω a N k zStar) zStar = 0 := by
  ext j
  unfold forgedFoldWord
  rw [foldWord_eval hg ha hN hω, foldPoly_forgedFoldPoly ha2 zStar zStar]
  simp

/-- At the adversarial challenge `zStar`, `forgedFoldWord` folds into
`reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k` despite lying outside
`reedSolomon (cosetPoint g ω (a * N)) (a * k)`. -/
theorem foldWord_forgedFoldWord_at_bad_mem_reedSolomon {g ω : F} {a N k : ℕ}
    (hg : g ≠ 0) (ha2 : 2 ≤ a) (ha : (a : F) ≠ 0) (hN : 0 < N) (hω : IsPrimitiveRoot ω (a * N))
    (zStar : F) :
    foldWord g ω (forgedFoldWord g ω a N k zStar) zStar ∈
      reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k := by
  rw [foldWord_forgedFoldWord_at_bad_eq_zero hg ha2 ha hN hω zStar]
  exact Submodule.zero_mem _

/-- **Forged-degree soundness failure under deterministic / adversarial challenge selection**:
choosing the bad folding challenge `zStar` deterministically (`PMF.pure zStar`) makes the far
forged-degree word `forgedFoldWord g ω a N k zStar` pass `friFoldStepGameWith` with exact
`Game.advantage = 1`. -/
theorem friFoldStepGameWith_forgedFoldWord_advantage_eq_one [DecidableEq F] {g ω : F}
    {a N k e : ℕ} (hg : g ≠ 0) (ha2 : 2 ≤ a) (ha : (a : F) ≠ 0) (hN : 0 < N)
    (hω : IsPrimitiveRoot ω (a * N)) (zStar : F) :
    Game.advantage
        (friFoldStepGameWith g ω a N k e (forgedFoldWord g ω a N k zStar) (PMF.pure zStar))
        (PMF.pure false) = 1 := by
  rw [Game.advantage_pure_false, Game.succProbability_eq_one_iff, friFoldStepGameWith_pure]
  congr 1
  exact @decide_eq_true _ (Classical.propDecidable _)
    ⟨foldWord g ω (forgedFoldWord g ω a N k zStar) zStar,
      foldWord_forgedFoldWord_at_bad_mem_reedSolomon hg ha2 ha hN hω zStar, by simp⟩

/-- **Exact uniform acceptance probability of `forgedFoldWord`**: when `e / a < N - k`, every
challenge `z ≠ zStar` keeps `foldWord g ω (forgedFoldWord g ω a N k zStar) z` at Hamming distance
at least `N - k > e / a` from `reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k`, so over a uniform
random challenge `z ← PMF.uniformOfFintype F`, `forgedFoldWord` succeeds with exact
`Game.advantage = |F|⁻¹`. -/
theorem friFoldStepGame_forgedFoldWord_advantage_eq_inv_card [Fintype F] [DecidableEq F]
    {g ω : F} {a N k e : ℕ} (hg : g ≠ 0) (ha2 : 2 ≤ a) (ha : (a : F) ≠ 0) (hN : 0 < N)
    (hω : IsPrimitiveRoot ω (a * N)) (he : e / a < N - k) (zStar : F) :
    Game.advantage (friFoldStepGame g ω a N k e (forgedFoldWord g ω a N k zStar))
      (PMF.pure false) = (Fintype.card F : ℝ≥0)⁻¹ := by
  have ha_pos : 0 < a := by omega
  have hpow_inj : Function.Injective (cosetPoint (g ^ a) (ω ^ a) N) :=
    cosetPoint_injective (pow_ne_zero a hg)
      (by simpa only [Nat.mul_div_cancel_left N ha_pos] using hω.pow_of_dvd ha_pos.ne' ⟨N, rfl⟩)
  have hset : {z : F | @decide (∃ c' ∈ reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k,
        hammingDist (foldWord g ω (forgedFoldWord g ω a N k zStar) z) c' ≤ e / a)
        (Classical.propDecidable _) = true} =
      {zStar} := by
    ext z
    simp only [Set.mem_ofPred_eq, @decide_eq_true_iff _ (Classical.propDecidable _),
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨c', hc', hdist⟩
      by_contra hne
      have hne0 : z - zStar ≠ 0 := sub_ne_zero.mpr hne
      have hp_ne : (C (z - zStar) * X ^ k : F[X]) ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr hne0) (pow_ne_zero k X_ne_zero)
      have hp_deg : (C (z - zStar) * X ^ k : F[X]).natDegree = k := by
        rw [natDegree_C_mul hne0, natDegree_X_pow]
      have hword : foldWord g ω (forgedFoldWord g ω a N k zStar) z =
          fun j => (C (z - zStar) * X ^ k).eval (cosetPoint (g ^ a) (ω ^ a) N j) := by
        funext j
        unfold forgedFoldWord
        rw [foldWord_eval hg ha hN hω, foldPoly_forgedFoldPoly ha2 zStar z]
      rw [hword] at hdist
      have hge := hammingDist_eval_ge_of_natDegree_eq hpow_inj hp_ne hp_deg le_rfl hc'
      simp only [Fintype.card_fin] at hge
      omega
    · rintro rfl
      exact ⟨foldWord g ω (forgedFoldWord g ω a N k z) z,
        foldWord_forgedFoldWord_at_bad_mem_reedSolomon hg ha2 ha hN hω z, by simp⟩
  rw [Game.advantage_pure_false, friFoldStepGame, friFoldStepGameWith,
    Game.succProbability_map_eq_toOuterMeasure, hset, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply]
  have hcard_ne : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_inv hcard_ne, ENNReal.toNNReal_coe]

end ForgedDegreeWitness

end Cslib.Crypto.Protocols.FRI
