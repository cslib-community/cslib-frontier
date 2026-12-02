/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.PairLaw
public import CslibFrontier.Probability.MarkovChain.PathLaw

/-!
# Block entropies from a tracked description

The coding step of [OpenAI2026HamiltonianPermanent, proof of Lemma 7.2], in the form of a
general bound. Let a stationary Markov chain with kernel `K` and law `ρ` move on a finite set `V`.
A *tracker* follows the path with states in a finite set `Z`: it starts at `init (y 0)` and moves
by a deterministic update `z ↦ upd z (y k) (y (k + 1))`, and the label of each state of the path
is read off the tracker (`labZ`). Let `q` be a sub-probability kernel on `Z` that pays for every
step of the tracker: along every step of positive probability, `-log₂ q` is at most a step charge
`B u v` plus the decrease of a nonnegative potential `Φ`, which vanishes at the start. Then the
labels of the first `n + 1` states have entropy at most `log₂ |Z| + n 𝔼 B`
(`Cslib.Probability.MarkovChain.blockEntropy_le_of_tracker`).

The proof applies the Gibbs inequality (`Cslib.Probability.PMF.entropy_le_of_kraft`) to the law of
the tracker's sequence with the weights `|Z|⁻¹ ∏ₖ q(z_k, z_{k+1})`, which sum to at most one
(`Cslib.Probability.MarkovChain.sum_prod_kernel_le`), telescopes the potential along the path, and
computes the mean of the step charges by stationarity
(`Cslib.Probability.MarkovChain.sum_pathLaw_sum_step`).

## Main results

* `Cslib.Probability.MarkovChain.blockEntropy_le_of_tracker`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Real Cslib.Probability.PMF

namespace Cslib.Probability.PMF

/-- **Gibbs inequality with a sub-probability weighting**: if `q ≥ 0` has total at most one and is
positive on the support of `p`, then `H(p) ≤ ∑ p(a) (-log₂ q(a))`. -/
theorem entropy_le_of_kraft {α : Type*} [Fintype α] (p : PMF α) (q : α → ℝ) (hq0 : ∀ a, 0 ≤ q a)
    (hq1 : ∑ a, q a ≤ 1) (hsupp : ∀ a, p a ≠ 0 → 0 < q a) :
    entropy p ≤ ∑ a, (p a).toReal * -logb 2 (q a) := by
  rw [entropy_eq_sum]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2, sum_mul]
  have hterm : ∀ a, Real.negMulLog (p a).toReal ≤
      (p a).toReal * -logb 2 (q a) * Real.log 2 + (q a - (p a).toReal) := by
    intro a
    by_cases hpa : p a = 0
    · simp [hpa, hq0 a]
    have hp0 : 0 < (p a).toReal := ENNReal.toReal_pos hpa (PMF.apply_ne_top _ _)
    have hqa := hsupp a hpa
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqa hp0)
    rw [Real.log_div hqa.ne' hp0.ne'] at hlog
    rw [Real.negMulLog, Real.logb, div_eq_mul_inv]
    have h1 : (p a).toReal * (Real.log (q a) - Real.log (p a).toReal) ≤
        (p a).toReal * (q a / (p a).toReal - 1) := mul_le_mul_of_nonneg_left hlog hp0.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp0.ne', mul_one] at h1
    have h2 : (p a).toReal * -(Real.log (q a) * (Real.log 2)⁻¹) * Real.log 2 =
        -((p a).toReal * Real.log (q a)) := by field_simp
    rw [h2]
    linarith
  calc ∑ a, Real.negMulLog (p a).toReal
      ≤ ∑ a, ((p a).toReal * -logb 2 (q a) * Real.log 2 + (q a - (p a).toReal)) :=
        sum_le_sum fun a _ => hterm a
    _ = ∑ a, (p a).toReal * -logb 2 (q a) * Real.log 2 + (∑ a, q a - 1) := by
        rw [sum_add_distrib, sum_sub_distrib, sum_toReal]
    _ ≤ ∑ a, (p a).toReal * -logb 2 (q a) * Real.log 2 := by linarith

end Cslib.Probability.PMF

namespace Cslib.Probability.MarkovChain

variable {V : Type*} [Fintype V]

/-! ### Paths -/

omit [Fintype V] in
/-- The probability of a path extended by one step. -/
theorem pathLaw_snoc [Finite V] (ρ : PMF V) (K : V → PMF V) (n : ℕ) (y : Fin (n + 1) → V)
    (v : V) :
    pathLaw ρ K (n + 1) (Fin.snoc y v : Fin (n + 2) → V) =
      pathLaw ρ K n y * K (y (Fin.last n)) v := by
  classical
  have := Fintype.ofFinite V
  rw [pathLaw_succ, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single y]
  · congr 1
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single v]
    · simp
    · intro v' _ hv'
      have : (Fin.snoc y v : Fin (n + 2) → V) ≠ Fin.snoc y v' := fun e =>
        hv' (by simpa using (congrFun e (Fin.last _)).symm)
      simp [this]
    · simp
  · intro y' _ hy'
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero, mul_zero]
    intro v' _
    have : (Fin.snoc y v : Fin (n + 2) → V) ≠ Fin.snoc y' v' := fun e =>
      hy' (by simpa using (congrArg Fin.init e).symm)
    simp [this]
  · simp

omit [Fintype V] in
/-- Averaging a function of an image under a law is averaging over the image law. -/
theorem sum_toReal_comp {W : Type*} [Fintype V] [Fintype W] (μ : PMF V) (f : V → W)
    (g : W → ℝ) : ∑ x, (μ x).toReal * g (f x) = ∑ w, ((μ.map f) w).toReal * g w := by
  classical
  have hmap (w : W) : ((μ.map f) w).toReal = ∑ x, if w = f x then (μ x).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ => by
      split_ifs <;> simp [PMF.apply_ne_top]]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  simp only [hmap, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by simp

/-- The total of a law is one. -/
theorem sum_toReal_pmf (μ : PMF V) : ∑ x, (μ x).toReal = 1 := by
  have h := PMF.tsum_coe μ
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun x _ => PMF.apply_ne_top μ x, h, ENNReal.toReal_one]

/-- **Step charges along a stationary path**: the mean of `∑ₖ f(y_k, y_{k+1})` over the first
`n` steps is `n` times the mean of `f` over one step. -/
theorem sum_pathLaw_sum_step (ρ : PMF V) (K : V → PMF V) (hK : ρ.bind K = ρ) (f : V → V → ℝ)
    (n : ℕ) :
    ∑ y, (pathLaw ρ K n y).toReal * ∑ k : Fin n, f (y k.castSucc) (y k.succ) =
      n * ∑ u, (ρ u).toReal * ∑ v, (K u v).toReal * f u v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, pathLaw_snoc, ENNReal.toReal_mul]
    have hsum (y : Fin (n + 1) → V) (v : V) :
        ∑ k : Fin (n + 1), f ((Fin.snoc y v : Fin (n + 2) → V) k.castSucc)
          ((Fin.snoc y v : Fin (n + 2) → V) k.succ) =
          ∑ k : Fin n, f (y k.castSucc) (y k.succ) + f (y (Fin.last n)) v := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ (i := k), Fin.snoc_castSucc]
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    simp only [hsum, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    have h1 : ∑ y, ∑ v, (pathLaw ρ K n y).toReal * (K (y (Fin.last n)) v).toReal *
        ∑ k : Fin n, f (y k.castSucc) (y k.succ) =
        ∑ y, (pathLaw ρ K n y).toReal * ∑ k : Fin n, f (y k.castSucc) (y k.succ) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_toReal_pmf, mul_one]
    have h2 : ∑ v, ∑ y, (pathLaw ρ K n y).toReal * (K (y (Fin.last n)) v).toReal *
        f (y (Fin.last n)) v = ∑ u, (ρ u).toReal * ∑ v, (K u v).toReal * f u v := by
      rw [Finset.sum_comm]
      have := sum_toReal_comp (pathLaw ρ K n) (fun y => y (Fin.last n))
        (fun u => ∑ v, (K u v).toReal * f u v)
      rw [pathLaw_map_last ρ K hK n] at this
      rw [← this]
      exact Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]; simp only [mul_assoc]
    rw [h1, h2, ih]
    push_cast
    ring

omit [Fintype V] in
/-- Every step of a path of positive probability has positive probability. -/
theorem kernel_ne_zero_of_pathLaw_ne_zero [Finite V] (ρ : PMF V) (K : V → PMF V) :
    ∀ (n : ℕ) (y : Fin (n + 1) → V), pathLaw ρ K n y ≠ 0 →
      ∀ k : Fin n, K (y k.castSucc) (y k.succ) ≠ 0 := by
  intro n
  induction n with
  | zero => intro y _ k; exact k.elim0
  | succ n ih =>
    intro y hy k
    obtain ⟨⟨v, y'⟩, rfl⟩ := (Fin.snocEquiv fun _ => V).surjective y
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk] at hy ⊢
    rw [pathLaw_snoc, mul_ne_zero_iff] at hy
    rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
    · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      exact ih y' hy.1 k
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact hy.2

/-- **Products of a sub-probability kernel along sequences** sum to at most the number of
starting points. -/
theorem sum_prod_kernel_le {Z : Type*} [Fintype Z] (q : Z → Z → ℝ) (hq0 : ∀ z z', 0 ≤ q z z')
    (hq1 : ∀ z, ∑ z', q z z' ≤ 1) (n : ℕ) :
    ∑ zs : Fin (n + 1) → Z, ∏ k : Fin n, q (zs k.castSucc) (zs k.succ) ≤ Fintype.card Z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ => Z).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
    have hprod (zs : Fin (n + 1) → Z) (z : Z) :
        ∏ k : Fin (n + 1), q ((Fin.snoc zs z : Fin (n + 2) → Z) k.castSucc)
          ((Fin.snoc zs z : Fin (n + 2) → Z) k.succ) =
          (∏ k : Fin n, q (zs k.castSucc) (zs k.succ)) * q (zs (Fin.last n)) z := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ (i := k), Fin.snoc_castSucc]
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    simp only [hprod, ← Finset.mul_sum]
    calc ∑ zs : Fin (n + 1) → Z, (∏ k : Fin n, q (zs k.castSucc) (zs k.succ)) *
          ∑ z, q (zs (Fin.last n)) z
        ≤ ∑ zs : Fin (n + 1) → Z, (∏ k : Fin n, q (zs k.castSucc) (zs k.succ)) * 1 :=
          Finset.sum_le_sum fun zs _ => mul_le_mul_of_nonneg_left (hq1 _)
            (Finset.prod_nonneg fun k _ => hq0 _ _)
      _ ≤ _ := by simpa using ih

omit [Fintype V] in
/-- **Every state of a path of positive probability has positive stationary probability.** -/
theorem stationary_ne_zero_of_pathLaw_ne_zero (ρ : PMF V) (K : V → PMF V) (hK : ρ.bind K = ρ)
    {n : ℕ} {y : Fin (n + 1) → V} (hy : pathLaw ρ K n y ≠ 0) (i : Fin (n + 1)) : ρ (y i) ≠ 0 := by
  rw [← pathLaw_map_eval ρ K hK n i, PMF.map_apply]
  intro h
  apply hy
  exact (tsum_eq_zero_iff.1 h) y |>.symm ▸ (by simp)

/-! ### Trackers -/

variable {Z : Type*}

/-- The tracker along a path of `n + 1` states, as a function of time (constant after `n`). -/
@[expose] def trackN {n : ℕ} (init : V → Z) (upd : Z → V → V → Z) (y : Fin (n + 1) → V) :
    ℕ → Z
  | 0 => init (y 0)
  | k + 1 => upd (trackN init upd y k) (y ⟨min k n, Nat.lt_succ_of_le (min_le_right _ _)⟩)
      (y ⟨min (k + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩)

/-- The tracker along a path. -/
@[expose] def track {n : ℕ} (init : V → Z) (upd : Z → V → V → Z) (y : Fin (n + 1) → V) :
    Fin (n + 1) → Z :=
  fun i => trackN init upd y i

omit [Fintype V] in
theorem track_succ {n : ℕ} (init : V → Z) (upd : Z → V → V → Z) (y : Fin (n + 1) → V)
    (k : Fin n) :
    track init upd y k.succ = upd (track init upd y k.castSucc) (y k.castSucc) (y k.succ) := by
  simp only [track, Fin.val_succ, Fin.val_castSucc, trackN]
  congr 2
  · exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
  · exact Fin.ext (by simp only [Fin.val_succ]; omega)

omit [Fintype V] in
theorem track_zero {n : ℕ} (init : V → Z) (upd : Z → V → V → Z) (y : Fin (n + 1) → V) :
    track init upd y 0 = init (y 0) := rfl

/-- A telescoping sum over the steps of a path. -/
theorem sum_castSucc_sub_succ {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (g k.castSucc - g k.succ) = g 0 - g (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (fun i => g i.castSucc)
    simp only [Fin.castSucc_zero, ← Fin.succ_castSucc] at this ⊢
    rw [this, Fin.succ_last]
    ring

/-- **Block entropies from a tracker.** Along every step of positive probability the tracker
keeps an invariant, reads the label of the new state, and is paid for by `q` up to the step
charge `B` and the decrease of the potential `Φ ≥ 0`, which vanishes at the start. Then the
labels of the first `n + 1` states have entropy at most `log₂ |Z| + n 𝔼 B`. -/
theorem blockEntropy_le_of_tracker [Fintype Z] {Lab : Type*} [Finite Lab] (ρ : PMF V)
    (K : V → PMF V) (hK : ρ.bind K = ρ) (lab : V → Lab) (labZ : Z → Lab) (init : V → Z)
    (upd : Z → V → V → Z) (Inv : Z → V → Prop) (q : Z → Z → ℝ) (hq0 : ∀ z z', 0 ≤ q z z')
    (hq1 : ∀ z, ∑ z', q z z' ≤ 1) (B : V → V → ℝ) (Φ : Z → V → ℝ)
    (hinit : ∀ v, Inv (init v) v ∧ labZ (init v) = lab v ∧ Φ (init v) v = 0)
    (hΦ : ∀ z v, 0 ≤ Φ z v)
    (hstep : ∀ z u v, Inv z u → ρ u ≠ 0 → K u v ≠ 0 →
      Inv (upd z u v) v ∧ labZ (upd z u v) = lab v ∧ 0 < q z (upd z u v) ∧
        -logb 2 (q z (upd z u v)) ≤ B u v + Φ z u - Φ (upd z u v) v)
    (n : ℕ) :
    blockEntropy ρ K lab n ≤
      logb 2 (Fintype.card Z) + n * ∑ u, (ρ u).toReal * ∑ v, (K u v).toReal * B u v := by
  classical
  let := Fintype.ofFinite Lab
  set μ := pathLaw ρ K n
  set tr := track (n := n) init upd
  set Q : (Fin (n + 1) → Z) → ℝ := fun zs =>
    (Fintype.card Z : ℝ)⁻¹ * ∏ k : Fin n, q (zs k.castSucc) (zs k.succ)
  set w : (Fin (n + 1) → Z) × (Fin (n + 1) → Lab) → ℝ := fun p =>
    if p.2 = fun i => labZ (p.1 i) then Q p.1 else 0
  have hZ : (0 : ℝ) < Fintype.card Z := by
    have : Nonempty Z := ⟨init (ρ.support_nonempty.some)⟩
    exact_mod_cast Fintype.card_pos
  -- along a path of positive probability the invariant holds and the labels are read off
  have hpath (y : Fin (n + 1) → V) (hy : μ y ≠ 0) :
      (∀ i, Inv (tr y i) (y i) ∧ labZ (tr y i) = lab (y i)) ∧
        ∀ k : Fin n, 0 < q (tr y k.castSucc) (tr y k.succ) ∧
          -logb 2 (q (tr y k.castSucc) (tr y k.succ)) ≤ B (y k.castSucc) (y k.succ) +
            Φ (tr y k.castSucc) (y k.castSucc) - Φ (tr y k.succ) (y k.succ) := by
    have hK' := kernel_ne_zero_of_pathLaw_ne_zero ρ K n y hy
    have hinv : ∀ i : Fin (n + 1), Inv (tr y i) (y i) ∧ labZ (tr y i) = lab (y i) := by
      intro i
      induction i using Fin.induction with
      | zero => exact ⟨(hinit _).1, (hinit _).2.1⟩
      | succ k ih =>
        have := hstep _ _ _ ih.1 (stationary_ne_zero_of_pathLaw_ne_zero ρ K hK hy _) (hK' k)
        rw [show tr y k.succ = _ from track_succ init upd y k]
        exact ⟨this.1, this.2.1⟩
    refine ⟨hinv, fun k => ?_⟩
    have := hstep _ _ _ (hinv k.castSucc).1 (stationary_ne_zero_of_pathLaw_ne_zero ρ K hK hy _)
      (hK' k)
    rw [show tr y k.succ = _ from track_succ init upd y k]
    exact ⟨this.2.2.1, this.2.2.2⟩
  -- the labels are a function of the joint law of tracker and labels
  have hmap : μ.map (fun y i => lab (y i)) =
      (μ.map fun y => (tr y, fun i => lab (y i))).map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have h1 : blockEntropy ρ K lab n ≤ entropy (μ.map fun y => (tr y, fun i => lab (y i))) := by
    rw [blockEntropy, hmap]
    exact entropy_map_le _ _
  -- the Gibbs inequality with the weights `w`
  have hw0 : ∀ p, 0 ≤ w p := fun p => by
    simp only [w, Q]
    split_ifs
    · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun k _ => hq0 _ _)
    · exact le_rfl
  have hw1 : ∑ p, w p ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc ∑ zs : Fin (n + 1) → Z, Q zs
        = (Fintype.card Z : ℝ)⁻¹ * ∑ zs : Fin (n + 1) → Z,
            ∏ k : Fin n, q (zs k.castSucc) (zs k.succ) := by rw [Finset.mul_sum]
      _ ≤ (Fintype.card Z : ℝ)⁻¹ * Fintype.card Z :=
          mul_le_mul_of_nonneg_left (sum_prod_kernel_le q hq0 hq1 n) (by positivity)
      _ = 1 := inv_mul_cancel₀ hZ.ne'
  have hsupp : ∀ p, (μ.map fun y => (tr y, fun i => lab (y i))) p ≠ 0 → 0 < w p := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp
    obtain ⟨hinv, hq⟩ := hpath y hy
    have hl : (fun i => lab (y i)) = fun i => labZ (tr y i) := funext fun i => (hinv i).2.symm
    simp only [w, Q, hl, ↓reduceIte]
    exact mul_pos (by positivity) (Finset.prod_pos fun k _ => (hq k).1)
  have h2 := entropy_le_of_kraft _ w hw0 hw1 hsupp
  rw [← sum_toReal_comp μ (fun y => (tr y, fun i => lab (y i))) (fun p => -logb 2 (w p))] at h2
  -- the description length of each path
  have hlen (y : Fin (n + 1) → V) : (μ y).toReal * -logb 2 (w (tr y, fun i => lab (y i))) ≤
      (μ y).toReal * (logb 2 (Fintype.card Z) +
        ∑ k : Fin n, B (y k.castSucc) (y k.succ)) := by
    by_cases hy : μ y = 0
    · simp [hy]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    obtain ⟨hinv, hq⟩ := hpath y hy
    have hl : (fun i => lab (y i)) = fun i => labZ (tr y i) := funext fun i => (hinv i).2.symm
    simp only [w, Q, hl, ↓reduceIte]
    rw [Real.logb_mul (inv_ne_zero hZ.ne') (Finset.prod_ne_zero_iff.2 fun k _ => (hq k).1.ne'),
      Real.logb_inv, Real.logb_prod _ _ fun k _ => (hq k).1.ne', neg_add, neg_neg,
      ← Finset.sum_neg_distrib]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hq k).2
    have htel := sum_castSucc_sub_succ fun i => Φ (tr y i) (y i)
    simp only [add_sub_assoc, Finset.sum_add_distrib] at hsum
    have hΦ0 : Φ (tr y 0) (y 0) = 0 := (hinit (y 0)).2.2
    have hΦn := hΦ (tr y (Fin.last n)) (y (Fin.last n))
    rw [htel, hΦ0] at hsum
    linarith
  calc blockEntropy ρ K lab n ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ ∑ y, (μ y).toReal * (logb 2 (Fintype.card Z) +
          ∑ k : Fin n, B (y k.castSucc) (y k.succ)) := Finset.sum_le_sum fun y _ => hlen y
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal_pmf, one_mul]
      rw [sum_pathLaw_sum_step ρ K hK B n]

end Cslib.Probability.MarkovChain
