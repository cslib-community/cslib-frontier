/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.PathLaw
public import CslibFrontier.Probability.MarkovChain.PortObstruction
import CslibFrontier.Probability.MarkovChain.LampTranslation
import CslibFrontier.Probability.MarkovChain.LampEntropy
import CslibFrontier.Probability.HashSpread
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional label entropy for a reversible demand step

This is the reversible case with an affine block bound in the proof of
[OpenAI2026HamiltonianPermanent, Theorem 5.1]. The source treats stationary demand
and the limiting entropy rate. Symmetrization and passage to that rate are separate
steps in #8623. Here `blockEntropy ρ P L n` counts `n + 1` labels, including the start.

We hash independent copies of a demand step using `PMF.exists_hash_pi`. The energy
comparison in a family without ports forces the lamp translation to have large entropy.
The physical label blocks give an upper bound on this entropy. Taking sufficiently many
lamps and reservoir cells removes the additive constant in the block estimate.

## Main definitions

* `Lamp.labelStep` records the start and the label at the end of a step.

## Main results

* `Lamp.conditionalEntropy_le_of_reversible_of_blockEntropy_le` bounds the conditional
  entropy in bits by `3 * 10 ^ 13 * β * (1 + a)`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, 24 November 2026,
  entropy.tex, lines 193–213][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Real
open scoped BigOperators

namespace Cslib.Probability.MarkovChain.Lamp

open Cslib.Probability.PMF

section Cesaro

variable {V A : Type} [Fintype V] [Finite A] [AddCommGroup A] {r m : ℕ}

/-- A tag for the uniform time costs at most `log₂ (2T)` extra bits. -/
private theorem entropy_cesaroZ_le [NeZero r] [NeZero m] (ρ : PMF V) (P : V → PMF V)
    (hash : (Fin r → V) → A) {T : ℕ} (hT : 0 < T) {bound : ℝ}
    (hbound : ∀ j < T + T,
      entropy (zLaw (PMF.pi fun _ : Fin r => ρ) ((physWalk (m := m) P hash).lazy ^ (j + 1))) ≤
        bound) :
    entropy (cesaroZ (m := m) ρ P hash hT) ≤ logb 2 (T + T : ℕ) + bound := by
  let := Fintype.ofFinite A
  have : NeZero (T + T) := ⟨by omega⟩
  set q := PMF.uniformOfFintype (Fin (T + T))
  set k : Fin (T + T) → PMF (Fin m → A) := fun j =>
    zLaw (PMF.pi fun _ : Fin r => ρ) ((physWalk (m := m) P hash).lazy ^ (j.val + 1))
  change entropy (q.bind k) ≤ _
  rw [← map_snd_bind_pair q k]
  refine (entropy_map_le _ _).trans ?_
  rw [entropy_bind_pair, entropy_uniform, Fintype.card_fin]
  have hsum : ∑ j, (q j).toReal * entropy (k j) ≤ ∑ j, (q j).toReal * bound :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbound j.val j.isLt) ENNReal.toReal_nonneg
  rw [← sum_mul, sum_toReal, one_mul] at hsum
  exact add_le_add_right hsum _

end Cesaro

section Hash

variable {V Lab : Type*} [Finite V] [Finite Lab]

/-- The joint law of the start of a `D`-step and the label of its end. -/
@[expose] noncomputable def labelStep (ρ : PMF V) (D : V → PMF V) (L : V → Lab) : PMF (V × Lab) :=
  ρ.bind fun x => (D x).map fun y => (x, L y)

/-- `r` independent labeled steps, as starts and labels. -/
private theorem map_unzip_pi_labelStep (ρ : PMF V) (D : V → PMF V) (L : V → Lab) (r : ℕ) :
    (PMF.pi fun _ : Fin r => labelStep ρ D L).map
        (fun o => (fun i => (o i).1, fun i => (o i).2)) =
      (PMF.pi fun _ : Fin r => ρ).bind fun u =>
        ((PMF.pi fun i => D (u i)).map fun y i => L (y i)).map (u, ·) := by
  rw [labelStep, pi_bind (fun _ : Fin r => ρ) (fun _ x => (D x).map fun y => (x, L y)),
    PMF.map_bind]
  congr 1
  funext u
  rw [pi_map (fun i => D (u i)) (fun i y => (u i, L (y))), PMF.map_comp, PMF.map_comp]
  rfl

/-- The mass of the good starts. -/
private theorem hash_mass {V : Type} [Finite V] (ρ : PMF V) (D : V → PMF V) (L : V → Lab)
    {r : ℕ} (B : Finset (Fin r → V))
    {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hmass : 1 - δ ≤ ∑ s ∈ B, ((((PMF.pi fun _ : Fin r => labelStep ρ D L).map
      (fun o => (fun i => (o i).1, fun i => (o i).2))).map Prod.fst) s).toReal) :
    1 / 2 ≤ ∑ u ∈ B.filter (fun u => (PMF.pi (fun _ : Fin r => ρ) u).toReal ≠ 0),
      LampComparison.πr (fun a => (ρ a).toReal) u := by
  rw [map_unzip_pi_labelStep, map_fst_bind_pair] at hmass
  have hπ : ∀ u : Fin r → V, LampComparison.πr (fun a => (ρ a).toReal) u =
      (PMF.pi (fun _ : Fin r => ρ) u).toReal := fun u => by
    simp [LampComparison.πr, pi_apply, ENNReal.toReal_prod]
  simp only [hπ]
  rw [sum_filter_ne_zero]
  linarith

end Hash

/-! ### Arithmetic -/

/-- Taking logarithms in the lower bound of
`Cslib.Probability.MarkovChain.Lamp.card_lt_of_lamps`. -/
private theorem mul_lt_of_two_pow_lt {k m N : ℕ} {Hc U : ℝ} (hU : Hc ≤ U) (hU0 : 0 ≤ U)
    (h : ((2 ^ (k * m) : ℕ) : ℝ) < (16 * (2 ^ (8 * 192 * (Hc + 1)) + 1)) ^ (2 * N)) :
    (k * m : ℝ) < 2 * N * (1536 * (U + 1) + 5) := by
  set E : ℝ := 1536 * (U + 1)
  set E' : ℝ := 8 * 192 * (Hc + 1)
  have hE0 : 0 ≤ E := by positivity
  have h1 : (2 : ℝ) ^ E' ≤ 2 ^ E :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      simp only [E, E']
      linarith)
  have h2 : (1 : ℝ) ≤ 2 ^ E := Real.one_le_rpow (by norm_num) hE0
  have h3 : 16 * ((2 : ℝ) ^ E' + 1) ≤ 2 ^ (E + 5) := by
    rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (5 : ℝ) = 32 by norm_num]
    linarith
  have h4 : (16 * ((2 : ℝ) ^ E' + 1)) ^ (2 * N) ≤ (2 : ℝ) ^ ((E + 5) * ((2 * N : ℕ) : ℝ)) := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (E + 5), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) h3 _
  have h6 := h.trans_le h4
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_lt_rpow_left_iff (by norm_num)]
    at h6
  push_cast at h6
  linarith

private theorem logb_two_natCast_le (n : ℕ) : logb 2 n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  exact_mod_cast Nat.lt_two_pow_self.le

/-- The upper bound on the Cesàro entropy, simplified. -/
private theorem cesaro_bound_le {a M₀ Hc : ℝ} {m r T c : ℕ} (ha : 0 ≤ a) (hm : 1 ≤ m) (hmr : m ≤ r)
    (hcm : c ≤ m) (hM₀ : M₀ ≤ m)
    (hHc : Hc ≤ logb 2 (T + T : ℕ) + (3 * (T + T : ℕ) + (T + T : ℕ) * (c + r) / (2 * r) + r +
      a * (T + T : ℕ) + r * M₀)) :
    Hc ≤ 14 * T * (1 + a) + 2 * (r * m) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hm.trans hmr
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmr' : (m : ℝ) ≤ r := by exact_mod_cast hmr
  have hcm' : (c : ℝ) ≤ m := by exact_mod_cast hcm
  have hlog := logb_two_natCast_le (T + T)
  have hTT : ((T + T : ℕ) : ℝ) = 2 * T := by simp [two_mul]
  rw [hTT] at hlog hHc
  have hcr : 2 * (T : ℝ) * (c + r) / (2 * r) ≤ 2 * T := by
    rw [div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ T := T.cast_nonneg
    nlinarith
  have hrM : (r : ℝ) * M₀ ≤ r * m := mul_le_mul_of_nonneg_left hM₀ (by positivity)
  have hrm : (r : ℝ) ≤ r * m := le_mul_of_one_le_right (by positivity) hm1
  have hT0 : (0 : ℝ) ≤ T := T.cast_nonneg
  have haT0 : 0 ≤ a * T := mul_nonneg ha hT0
  linarith

/-- Compare the rounded hash width with the upper bound on the lamp entropy. -/
private theorem observable_arith {H a β Hc : ℝ} {k m r T N : ℕ} (ha : 0 ≤ a) (hβ : 1 ≤ β)
    (hm : 1 ≤ m) (hmr : m ≤ r) (hN : N ≤ 5383000)
    (hk : r * H / 4 < k + 1) (hT : (T : ℝ) ≤ 30 * r * m * β + 1)
    (hHc : Hc ≤ 14 * T * (1 + a) + 2 * (r * m))
    (hkm : ∀ U, Hc ≤ U → 0 ≤ U → (k * m : ℝ) < 2 * N * (1536 * (U + 1) + 5)) :
    H ≤ 3 * 10 ^ 13 * β * (1 + a) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hm.trans hmr
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN' : (N : ℝ) ≤ 5383000 := by exact_mod_cast hN
  set Q := (r * m : ℝ) * (β * (1 + a))
  have hβa : (1 : ℝ) ≤ β * (1 + a) := by nlinarith
  have hrm : (1 : ℝ) ≤ r * m := one_le_mul_of_one_le_of_one_le hr1 hm1
  have hrmQ : (r : ℝ) * m ≤ Q := le_mul_of_one_le_right (by positivity) hβa
  have hQ : (1 : ℝ) ≤ Q := hrm.trans hrmQ
  have hTQ : (T : ℝ) * (1 + a) ≤ 31 * Q := by
    have h1 : (T : ℝ) ≤ 31 * (r * m * β) := by nlinarith
    calc (T : ℝ) * (1 + a) ≤ 31 * (r * m * β) * (1 + a) := by gcongr
      _ = 31 * Q := by ring
  set U := 14 * T * (1 + a) + 2 * (r * m : ℝ)
  have hU0 : 0 ≤ U := by positivity
  have hUQ : U ≤ 438 * Q := by
    unfold U
    nlinarith
  have hkm' := hkm U hHc hU0
  have hbig : (r * H / 4 - 1) * m < 2 * 5383000 * 674309 * Q := by
    have h1 : (r * H / 4 - 1) * m ≤ k * m :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 1536 * (U + 1) + 5 ≤ 674309 * Q := by nlinarith
    have h3 : 2 * (N : ℝ) * (1536 * (U + 1) + 5) ≤ 2 * 5383000 * (674309 * Q) := by gcongr
    linarith
  have hrm0 : (0 : ℝ) < r * m := by linarith
  have hH : (r * m : ℝ) * (H / 4) < (r * m) * ((1 + 2 * 5383000 * 674309) * (β * (1 + a))) := by
    have : (r * H / 4 - 1) * m = (r * m) * (H / 4) - m := by ring
    have hmQ : (m : ℝ) ≤ Q := (le_mul_of_one_le_left (by positivity) hr1).trans hrmQ
    simp only [Q] at hbig hmQ
    nlinarith
  have := lt_of_mul_lt_mul_left hH hrm0.le
  nlinarith

/-! ### Choosing the parameters -/

private theorem exists_atom_bound {α : Type*} [Finite α] (J : PMF α) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ J.support, (2 : ℝ) ^ (-b) ≤ (J x).toReal := by
  let := Fintype.ofFinite α
  refine ⟨1 + ∑ x, |logb 2 (J x).toReal|, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < (J x).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hx) (PMF.apply_ne_top _ _)
  conv_rhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hx0]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h1 := single_le_sum (f := fun x => |logb 2 (J x).toReal|) (fun _ _ => abs_nonneg _)
    (mem_univ x)
  have h2 := neg_abs_le (logb 2 (J x).toReal)
  linarith

private theorem tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun r : ℕ => Real.exp (-(c * r))) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

/-- For sufficiently many cells the concentration error is below `1/2`. -/
private theorem exists_cells {H b : ℝ} (hH : 0 < H) (hb : 0 < b) (m : ℕ) :
    ∃ r : ℕ, 2 ≤ r ∧ m ≤ r ∧ 4 / H < r ∧
      2 * Real.exp (-(r * H ^ 2) / (8 * b ^ 2)) + 8 * (2 : ℝ) ^ (-(r * H / 4)) < 1 / 2 := by
  have h1 := tendsto_exp_neg_mul (c := H ^ 2 / (8 * b ^ 2)) (by positivity)
  have h2 := tendsto_exp_neg_mul (c := Real.log 2 * (H / 4)) (by positivity)
  have h3 := (h1.const_mul 2).add (h2.const_mul 8)
  rw [mul_zero, mul_zero, add_zero] at h3
  have hev := h3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨r, hr, hm, hrH, hfin⟩ := ((Filter.eventually_ge_atTop 2).and
    ((Filter.eventually_ge_atTop m).and ((tendsto_natCast_atTop_atTop.eventually
      (Filter.eventually_gt_atTop (4 / H))).and hev))).exists
  refine ⟨r, hr, hm, hrH, ?_⟩
  · convert hfin using 3
    · congr 1
      ring
    · rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      ring

section Spread

variable {V Lab : Type} [Fintype V] [Fintype Lab]

/-- The hash hypotheses of `Cslib.Probability.MarkovChain.Lamp.card_lt_of_lamps`, from
`Cslib.Probability.PMF.exists_hash_pi`. -/
private theorem hash_spread (ρ : PMF V) (D : V → PMF V) (L : V → Lab) {r k : ℕ}
    (hash' : (Fin r → Lab) → (Fin k → Bool)) (B : Finset (Fin r → V))
    (hspread : ∀ s ∈ B, ∀ a, 1 / (4 * 2 ^ k) ≤ ∑ t ∈ univ.filter (fun t => hash' t = a),
      (conditionalSnd ((PMF.pi fun _ : Fin r => labelStep ρ D L).map
        (fun o => (fun i => (o i).1, fun i => (o i).2))) s t).toReal) :
    ∀ u ∈ B.filter (fun u => (PMF.pi (fun _ : Fin r => ρ) u).toReal ≠ 0), ∀ z : Fin k → Bool,
      1 / (4 * Fintype.card (Fin k → Bool)) ≤ ∑ u' : Fin r → V, (∏ i, (D (u i) (u' i)).toReal) *
        (if hash' (fun c => L (u' c)) = z then 1 else 0) := by
  intro u hu z
  rw [mem_filter] at hu
  have hu0 : PMF.pi (fun _ : Fin r => ρ) u ≠ 0 := (ENNReal.toReal_ne_zero.mp hu.2).1
  have h := hspread u hu.1 z
  rw [map_unzip_pi_labelStep, conditionalSnd_bind_pair _ _ u
    ((PMF.mem_support_iff _ _).mpr hu0), sum_filter] at h
  have hcard : (Fintype.card (Fin k → Bool) : ℝ) = 2 ^ k := by simp
  rw [hcard]
  refine h.trans_eq ?_
  have := sum_map_mul (PMF.pi fun i => D (u i)) (fun y i => L (y i))
    (fun t => if hash' t = z then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [this]
  refine sum_congr rfl fun u' _ => ?_
  rw [pi_apply, ENNReal.toReal_prod]
  simp only [mul_ite, mul_one, mul_zero]

end Spread

section Main

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompleteCAT0Space (X i)]
  {V Lab : Type} [Fintype V] [Finite Lab]

private theorem rate_bound_mono {a M₀ : ℝ} (ha : 0 ≤ a) {r c : ℕ} {t t' : ℕ} (htt : t ≤ t') :
    3 * (t : ℝ) + t * (c + r) / (2 * r) + r + a * t + r * M₀ ≤
      3 * (t' : ℝ) + t' * (c + r) / (2 * r) + r + a * t' + r * M₀ := by
  have h : (t : ℝ) ≤ t' := by exact_mod_cast htt
  gcongr

/-- A step toward the observable entropy bound (#8623). Assume detailed balance
for the demand kernel and an affine upper bound on blocks of `n + 1` physical labels.
The uniform energy comparison then bounds the label entropy of one demand step
conditioned on its starting state. -/
theorem conditionalEntropy_le_of_reversible_of_blockEntropy_le
    (hno : ¬RotationMap.HasPorts X) (ρ : PMF V) (P D : V → PMF V)
    (hPstat : ρ.bind P = ρ)
    (hDsym : ∀ x y, (ρ x).toReal * (D x y).toReal = (ρ y).toReal * (D y x).toReal)
    {β : ℝ} (hβ : 1 ≤ β)
    (hcomp : ∀ k (g : V → X k),
      ∑ x, ∑ y, (ρ x).toReal * (D x y).toReal * dist (g x) (g y) ^ 2 ≤
        β * ∑ x, ∑ y, (ρ x).toReal * (P x y).toReal * dist (g x) (g y) ^ 2)
    (L : V → Lab) {a M₀ : ℝ} (hrate : ∀ n, blockEntropy ρ P L n ≤ a * n + M₀) :
    conditionalEntropy (labelStep ρ D L) ≤ 3 * 10 ^ 13 * β * (1 + a) := by
  classical
  let := Fintype.ofFinite Lab
  have ha : 0 ≤ a := by
    by_contra! h
    obtain ⟨n, hn⟩ := exists_lt_nsmul (neg_pos.mpr h) M₀
    rw [nsmul_eq_mul] at hn
    linarith [(entropy_nonneg _).trans (hrate n)]
  set H := conditionalEntropy (labelStep ρ D L)
  rcases le_or_gt H 0 with hH0 | hH0
  · exact hH0.trans (by positivity)
  obtain ⟨b, hb, hatoms⟩ := exists_atom_bound (labelStep ρ D L)
  -- The number of lamps.
  let m := max 1 ⌈M₀⌉₊
  have hm1 : 1 ≤ m := le_max_left _ _
  have hM₀ : M₀ ≤ m := (Nat.le_ceil M₀).trans (by exact_mod_cast le_max_right _ _)
  -- The number of cells.
  obtain ⟨r, hr2, hmr, hrH, hconc⟩ := exists_cells hH0 hb m
  have : NeZero r := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  set k := ⌊r * H / 4⌋₊ with hkdef
  have hk1 : 1 ≤ k := by
    rw [hkdef, Nat.one_le_floor_iff]
    rw [div_lt_iff₀ hH0] at hrH
    linarith
  obtain ⟨hash', B, hmass, hspread⟩ := exists_hash_pi (labelStep ρ D L) hb hatoms r k (by omega)
    (Nat.floor_le (by positivity))
  set B' := B.filter fun u => (PMF.pi (fun _ : Fin r => ρ) u).toReal ≠ 0
  -- The lower bound from the lamps.
  have hcard := card_lt_of_lamps (A := Fin k → Bool) hno
    (fun z => funext fun i => Bool.xor_self (z i)) ρ P hPstat (fun x y => (D x y).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (fun x => sum_toReal (D x)) hDsym hβ hcomp hr2
    (fun u => hash' (fun c => L (u c))) B' (hash_spread ρ D L hash' B hspread)
    (hash_mass ρ D L B (δ := 2 * Real.exp (-(r * H ^ 2) / (8 * b ^ 2)) +
      8 * (2 : ℝ) ^ (-(r * H / 4))) hconc.le (by
        convert hmass using 1
        ring)) (by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact (Nat.le_self_pow (by omega : k ≠ 0) 2).trans (Nat.le_self_pow (by omega : m ≠ 0) _))
  have hcardeq : Fintype.card (Fin m → Fin k → Bool) = 2 ^ (k * m) := by
    simp [← pow_mul]
  rw [hcardeq] at hcard
  -- The upper bound from coding.
  let T := ⌈30 * r * m * β⌉₊
  have hTpos : 0 < T := Nat.ceil_pos.mpr (by positivity)
  have hHc := entropy_cesaroZ_le (m := m) ρ P (fun u => hash' fun c => L (u c))
    hTpos (bound := 3 * ((T + T : ℕ) : ℝ) + (T + T : ℕ) * (Nat.clog 2 m + r) / (2 * r) + r +
      a * (T + T : ℕ) + r * M₀) fun j hj =>
    (entropy_zLaw_le_of_rate (m := m) ρ P L hash' hrate (j + 1)).trans
      (rate_bound_mono ha (by omega))
  have hU := cesaro_bound_le ha hm1 hmr (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le) hM₀
    (by simpa only [add_assoc] using hHc)
  refine observable_arith (k := k) (m := m) (r := r) (T := T)
    (N := ⌈(7000 : ℝ) * (1 + 4 * 192)⌉₊) ha hβ hm1 hmr (Nat.ceil_le.mpr (by norm_num))
    (Nat.lt_floor_add_one _) (Nat.ceil_lt_add_one (by positivity)).le hU
    fun U hcU hU0 => ?_
  exact mul_lt_of_two_pow_lt hcU hU0 hcard

end Main

end Cslib.Probability.MarkovChain.Lamp
