/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.RoutingGrid
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.VolumeToSize
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SpectralPorts
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Combinatorics.Expander.MetricPoincare
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Element distinctness in the absence of metric ports

Let `p` be the volume per delivered bit in a joint realization of tagged permutations on
`2 ^ h` records. Its rectangle has order at least `2 ^ h`, degree at most a constant times
`h p`, and squared-distance Poincaré bound at most a constant times `p²`. In the absence of
metric ports the logarithmic obstruction gives one finite inequality,
`h ≤ C p² log(2 + h p)`. Since the logarithm grows slower than each positive power,
`p > h ^ ε` eventually for every `ε < 1/2`.

The signed projection from element distinctness keeps the graph. Applying the routing
inequality at an exponent strictly between `ε` and `1/2` absorbs the width shift and the
ratio of record lengths. The same exponent reaches the full binary Boolean circuit basis.

This proves the no-ports case of [OpenAI2026MatrixExponentNineFourths, Theorem 2.2] through
the independent-pair obstruction of [OpenAI2026HamiltonianPermanent, Theorem 4.2].
-/

public section

namespace Cslib.Circuits.Boolean.ElementDistinctness

open Filter

/-- Normalize the graph order bound for a graph of degree three times `q`, where
`q ≤ 13 h p` and `p` is the price per payload bit. -/
private theorem exists_graph_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {h q : ℕ} {p : ℝ}, 0 < h → 0 < q → 1 ≤ p → (q : ℝ) ≤ 13 * h * p →
      2 ^ h ≤ (24 * q) ^ (2 * ⌈7000 * (1 + 12 * (2 * ((q : ℝ) * 3 / h)) ^ 2)⌉₊) →
      (h : ℝ) ≤ C * p ^ 2 * Real.log (2 + h * p) := by
  let a : ℝ := 12 * (2 * (3 * 13)) ^ 2
  let c : ℝ := 2 * (7000 * (1 + a) + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by dsimp [c, a]; positivity
  refine ⟨10 * c / Real.log 2, by positivity, fun {h q p} hh hq hp hcap hsize => ?_⟩
  have hh' : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hp' : 0 < p := by linarith
  let b := 12 * (2 * ((q : ℝ) * 3 / h)) ^ 2
  have hratio : (q : ℝ) * 3 / h ≤ 3 * 13 * p :=
    (div_le_iff₀ hh').mpr (by nlinarith only [hcap])
  have hb : b ≤ a * p ^ 2 := calc
    _ ≤ 12 * (2 * (3 * 13 * p)) ^ 2 := by dsimp [b]; gcongr
    _ = _ := by dsimp [a]; ring
  have hceil : 2 * (⌈7000 * (1 + b)⌉₊ : ℝ) ≤ c * p ^ 2 := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 7000 * (1 + b) by dsimp [b]; positivity)
    dsimp only [c]
    nlinarith only [hceil, hb, one_le_pow₀ hp (n := 2)]
  have hdegree : Real.log (24 * (q : ℝ)) ≤ 10 * Real.log (2 + h * p) := by
    real_log [show 24 * (q : ℝ) ≤ 512 * (h * p) by nlinarith,
      show (2 : ℝ) ≤ 2 + h * p by nlinarith, show (h : ℝ) * p ≤ 2 + h * p by linarith]
  change 2 ^ h ≤ (24 * q) ^ (2 * ⌈7000 * (1 + b)⌉₊) at hsize
  have hsizeR : (2 : ℝ) ^ h ≤ (24 * (q : ℝ)) ^ (2 * ⌈7000 * (1 + b)⌉₊) := by exact_mod_cast hsize
  have hl : (h : ℝ) * Real.log 2 ≤ 2 * (⌈7000 * (1 + b)⌉₊ : ℝ) * Real.log (24 * q) := by
    real_log [hsizeR]
  have hf := hl.trans
    (mul_le_mul hceil hdegree (Real.log_nonneg (by cast_linarith)) (by positivity))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linarith only [hf]

private theorem eventually_rpow_lt_of_log_bound {C ε : ℝ} (hC : 0 < C) (hε : ε < 1 / 2) :
    ∀ᶠ h : ℕ in atTop, ∀ p : ℝ, 0 ≤ p →
      (h : ℝ) ≤ C * p ^ 2 * Real.log (2 + h * p) → (h : ℝ) ^ ε < p := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (Real.eventually_log_le_mul_rpow (show 0 < 1 - 2 * ε by linarith)
        (show 0 < 1 / (6 * C) by positivity)),
    eventually_ge_atTop 2] with h hlim hh
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < h := by positivity
  have hlim' : 3 * C * Real.log h < (h : ℝ) ^ (1 - 2 * ε) := by
    have : 0 < (h : ℝ) ^ (1 - 2 * ε) := Real.rpow_pos_of_pos hh0 _
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hlim
    linarith
  intro p hp hcost
  by_contra! hcheap
  have hph := hcheap.trans (Real.rpow_le_self_of_one_le (by linarith) (by linarith))
  have hlogp : Real.log (2 + h * p) ≤ 3 * Real.log h := by
    real_log [show (2 : ℝ) + h * p ≤ h ^ 3 by
      nlinarith [mul_le_mul_of_nonneg_left hh' (sq_nonneg (h : ℝ)),
        mul_le_mul_of_nonneg_left hph hh0.le]]
  have hp0 : 0 < p := hp.lt_of_ne' (by rintro rfl; linarith)
  have hmid : (h : ℝ) ≤ C * p ^ 2 * (3 * Real.log h) :=
    hcost.trans (mul_le_mul_of_nonneg_left hlogp (by positivity))
  have hlogh : 0 < Real.log h := Real.log_pos (by linarith)
  have hbig : (h : ℝ) < h := calc
    (h : ℝ) ≤ (3 * C * Real.log h) * p ^ 2 := by linarith
    _ < (h : ℝ) ^ (1 - 2 * ε) * ((h : ℝ) ^ ε) ^ 2 :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlim' (pow_le_pow_left₀ hp hcheap 2)
        (by positivity) (by positivity)
    _ = h := by real_log
  exact hbig.false

open Frontier

section MetricTargets

universe u

variable (K : Type) [Field K] {ι : Type*} (X : ι → Type u)
  [∀ i, MetricSpace (X i)] [hCAT : ∀ i, CompleteCAT0Space (X i)]
  (hprice : ∀ i, PartyTensor.IsPrice K (dist : X i → X i → ℝ))
  (hno : ¬RotationMap.HasPorts X)

include hCAT hprice hno

open scoped Classical in
/-- Without metric ports, the volume per delivered bit `p` satisfies
`h ≤ C p² log(2 + h p)` on every positive-width tagged-permutation batch in the dyadic range. -/
theorem exists_routing_volume_log_bound_of_not_metricPorts :
    ∃ C : ℝ, 0 < C ∧ ∀ {h t : ℕ}, 0 < h → 0 < t → t ≤ 2 * 2 ^ h → ∀ {V E : Type}
      [Fintype V] [Fintype E] [DecidableEq E] (N : OpenBitNetwork K (Fin t × RoutingBit h) V E),
      N.Trivalent → (∀ z, N.contraction z =
        ∏ a : Fin t, if TaggedPermutation (fun q => z (a, q)) then 1 else 0) →
      let p := (N.volume : ℝ) / (t * 2 ^ h * h)
      (h : ℝ) ≤ C * p ^ 2 * Real.log (2 + h * p) := by
  obtain ⟨C, hC, bound⟩ := exists_graph_log_bound
  refine ⟨C, hC, fun {h t} hh ht htr {V E} _ _ _ N hN hT => ?_⟩
  let : NeZero h := ⟨hh.ne'⟩
  obtain ⟨k, hk, _, ht4, R, hR⟩ := exists_regular_of_taggedPermutation.{u} ht htr N hN hT
  let S := Fin (2 ^ k) × Fin (2 ^ k) × Fin (2 ^ (h - k))
  let B := 2 ^ k * 2 ^ h
  let q := Fintype.card V / B + 1 + 8 * h
  let p := (N.volume : ℝ) / (t * 2 ^ h * h)
  have hcost : (N.volume : ℝ) = t * 2 ^ h * h * p := by dsimp [p]; field_simp
  have leftBits : 3 * (t * 2 ^ h * h) ≤ N.volume := by
    simp only [OpenBitNetwork.volume, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, card_routingBit]
    nlinarith
  have hp : 1 ≤ p := by
    dsimp only [p]
    apply (le_div_iff₀ (by positivity)).mpr
    exact (show 1 * ((t : ℝ) * 2 ^ h * h) ≤ 3 * ((t : ℝ) * 2 ^ h * h) by
      gcongr; norm_num).trans (by exact_mod_cast leftBits)
  have hB : Fintype.card S = B := by
    simp only [S, B, Fintype.card_prod, Fintype.card_fin]
    rw [← pow_add, Nat.add_sub_of_le hk]
  have horder : 2 ^ h ≤ Fintype.card S := by
    rw [hB]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hS : 2 ≤ Fintype.card S :=
    (show 2 ≤ 2 ^ h by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hh).trans horder
  have hqpos : 0 < q := by dsimp [q]; lia
  let : NeZero q := ⟨hqpos.ne'⟩
  have hmetric : ∀ i, R.HasPoincareBound (X i) (12 * (2 * ((q : ℝ) * 3 / h)) ^ 2) :=
    fun i => hR (X i) (hprice i)
  have hg := R.card_lt_pow_of_not_hasPorts (by positivity) hS hmetric hno
  have hdegree : 8 * Fintype.card (Fin q × Fin 3) = 24 * q := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    lia
  change Fintype.card S < (8 * Fintype.card (Fin q × Fin 3)) ^ _ at hg
  rw [hdegree] at hg
  apply bound hh hqpos hp _ (horder.trans hg.le)
  have hV : Fintype.card V ≤ N.volume := by
    simp only [OpenBitNetwork.volume, Nat.card_eq_fintype_card]
    lia
  have hcap : ((Fintype.card V / B : ℕ) : ℝ) ≤ 4 * h * p := by
    apply (le_of_mul_le_mul_right · (by dsimp [B]; positivity : (0 : ℝ) < B))
    calc
      _ ≤ (N.volume : ℝ) := by exact_mod_cast (Nat.div_mul_le_self (Fintype.card V) B).trans hV
      _ = _ := hcost
      _ ≤ _ := by
        dsimp [B]
        cast_nlinarith [show 0 ≤ (2 : ℝ) ^ h * h * p by positivity]
  dsimp [q]
  have hp' := le_mul_of_one_le_right (Nat.cast_nonneg h : (0 : ℝ) ≤ h) hp
  cast_linarith [hcap, hp']

open scoped Classical in
/-- A routing batch pays more than `h ^ ε` per delivered bit for every `ε < 1/2`,
uniformly for all batch sizes between one and twice the number of addresses. -/
theorem eventually_routing_volume_of_not_metricPorts {ε : ℝ} (hε : ε < 1 / 2) :
    ∀ᶠ h : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ 2 * 2 ^ h → ∀ {V E : Type} [Fintype V]
      [Fintype E] [DecidableEq E] (N : OpenBitNetwork K (Fin t × RoutingBit h) V E),
      N.Trivalent → (∀ z, N.contraction z =
        ∏ a : Fin t, if TaggedPermutation (fun q => z (a, q)) then 1 else 0) →
      (t : ℝ) * 2 ^ h * h * (h : ℝ) ^ ε < N.volume := by
  obtain ⟨C, hC, hbound⟩ := exists_routing_volume_log_bound_of_not_metricPorts K X hprice hno
  filter_upwards [eventually_rpow_lt_of_log_bound hC hε, eventually_gt_atTop 0] with h rate hh
  intro t ht htr V E _ _ _ N hN hT
  have hp := rate _ (by positivity) (hbound hh ht htr N hN hT)
  exact (lt_div_iff₀' (by positivity)).mp hp

omit hCAT hprice hno in
private theorem shifted_input_bits_le {ε δ : ℝ} (hε : ε ≤ 1) {h : ℕ} (hh : 0 < h)
    (hscale : 16 * (h : ℝ) ^ ε ≤ (h : ℝ) ^ δ) :
    ((2 ^ (h + 1) * (2 * (h + 1)) : ℕ) : ℝ) * ((h + 1 : ℕ) : ℝ) ^ ε ≤
      (2 : ℝ) ^ h * h * (h : ℝ) ^ δ := by
  have hh0 : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  push_cast
  real_log [hscale, show (h : ℝ) ≤ h + 1 by linarith, show (h : ℝ) + 1 ≤ 2 * h by cast_linarith]

open scoped Classical in
/-- The same exponent below one half applies to dyadic element distinctness, uniformly over
joint trivalent batches up to the number of records. -/
theorem eventually_elementDistinctness_volume_of_not_metricPorts {ε : ℝ} (hε : ε < 1 / 2) :
    ∀ᶠ w : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ 2 ^ w → ∀ {V E : Type} [Fintype V]
      [Fintype E] [DecidableEq E] (N : OpenBitNetwork K (Fin t × Fin (2 ^ w * (2 * w))) V E),
      N.Trivalent → (∀ z, N.contraction z = ∏ i : Fin t,
        if elementDistinctness (2 ^ w) (2 * w) (fun q => z (i, q)) then 1 else 0) →
      (t : ℝ) * (2 ^ w * (2 * w) : ℕ) * (w : ℝ) ^ ε < N.volume := by
  let δ := (ε + 1 / 2) / 2
  have hd : δ < 1 / 2 := by dsimp [δ]; linarith
  have hpred := tendsto_sub_atTop_nat 1
  filter_upwards [hpred.eventually (eventually_routing_volume_of_not_metricPorts K X hprice hno hd),
    hpred.eventually (Cslib.eventually_mul_rpow_le_rpow (show ε < δ by dsimp [δ]; linarith) 16),
    eventually_ge_atTop 2] with w hr hg hw
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : w ≠ 0)
  simp only [Nat.succ_sub_one] at hr hg
  intro t ht htr V E _ _ _ N hN hD
  obtain ⟨M, _, hM, hv, hT⟩ := exists_taggedPermutationNetwork N hN hD
  have hc := hr t ht (by simpa only [pow_succ, Nat.mul_comm] using htr) M hM hT
  have hs := mul_le_mul_of_nonneg_left
    (shifted_input_bits_le (by linarith : ε ≤ 1) (by lia) hg) (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
  exact (by simpa only [mul_assoc] using hs : _ ≤ (t : ℝ) * 2 ^ h * h * (h : ℝ) ^ δ).trans_lt
    (hc.trans_le (by exact_mod_cast hv))

end MetricTargets

variable (K : Type) [Field K] (hno : ¬PartyTensor.HasPorts K)

include hno

open scoped Classical in
/-- Over a field without ports, a dyadic element-distinctness batch of up to `2 ^ w` lists
costs more than its exterior bit count times `w ^ ε` for each `ε < 1 / 2` and all large `w`. -/
theorem eventually_elementDistinctness_volume_of_not_hasPorts {ε : ℝ} (hε : ε < 1 / 2) :
    ∀ᶠ w : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ 2 ^ w → ∀ {V E : Type} [Fintype V]
      [Fintype E] [DecidableEq E] (N : OpenBitNetwork K (Fin t × Fin (2 ^ w * (2 * w))) V E),
      N.Trivalent → (∀ z, N.contraction z = ∏ i : Fin t,
        if elementDistinctness (2 ^ w) (2 * w) (fun q => z (i, q)) then 1 else 0) →
      (t : ℝ) * (2 ^ w * (2 * w) : ℕ) * (w : ℝ) ^ ε < N.volume :=
  eventually_elementDistinctness_volume_of_not_metricPorts K
    (fun X : PartyTensor.HadamardPriceSpace.{0} K => X.Carrier) (fun X => X.isPrice)
    (fun hp => hno ((PartyTensor.hasPorts_iff_metricPorts K).mpr hp)) hε

/-- Over a field without ports, all sufficiently large record counts have Boolean circuit
size greater than `N (log₂ N)^ε / 128` for every `ε < 1/2`, at unrestricted depth and fan-out. -/
theorem eventually_complexity_of_not_hasPorts {ε : ℝ} (hε : ε < 1 / 2) :
    ∀ᶠ m : ℕ in atTop, let N := m * (2 * Nat.clog 2 m)
      1 / 128 * N * (Real.logb 2 N) ^ ε <
        complexity (fullInterpretation (k := 2))
          (single (elementDistinctness m (2 * Nat.clog 2 m))) := by
  let δ := max ε (1 / 4)
  have hδ : 0 < δ := (show (0 : ℝ) < 1 / 4 by norm_num).trans_le (le_max_right _ _)
  have hd : δ < 1 / 2 := max_lt hε (by norm_num)
  have upper := eventual_complexity_of_single_copy_volume K (ε := δ) (a := 1) hδ zero_lt_one
  have hvol := eventually_elementDistinctness_volume_of_not_hasPorts K hno hd
  have lower := upper (by
    filter_upwards [hvol] with w hw
    intro V E _ _ _ N hN hD
    let I := Fin (2 ^ w * (2 * w))
    let e : Fin 1 × I ≃ I := Equiv.uniqueProd _ _
    obtain ⟨M, hM, hv, hc⟩ := N.exists_reindex hN e
    have hMcon (x : Fin 1 × I → Bool) : M.contraction x = ∏ i : Fin 1,
        if elementDistinctness (2 ^ w) (2 * w) (fun q => x (i, q)) then 1 else 0 := by
      rw [hc, hD, Fin.prod_univ_one]
      rfl
    have hs := hw 1 (by decide) Nat.one_le_two_pow M hM hMcon
    simpa only [Nat.cast_one, hv] using hs.le)
  filter_upwards [lower, eventually_gt_atTop 1] with m hm hm1
  let N := m * (2 * Nat.clog 2 m)
  have hN : 2 ≤ N := (show 2 ≤ m by lia).trans
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hm1)))
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 ≤ Real.logb 2 N := by real_log [Real.logb, hN2]
  have hεδ : ε ≤ δ := le_max_left _ _
  apply lt_of_le_of_lt _ hm
  change 1 / 128 * (N : ℝ) * (Real.logb 2 N) ^ ε ≤ 1 / (64 * 4 ^ δ) * N * (Real.logb 2 N) ^ δ
  real_log [hlog]

end Cslib.Circuits.Boolean.ElementDistinctness
