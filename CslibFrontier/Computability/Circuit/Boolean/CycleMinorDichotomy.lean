/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CycleMinorMeasures
public import CslibFrontier.Foundations.Data.Nat.CeilDiv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The two measure bounds for the cycle-and-minor function

The lower bound of #8623 for syntactically multilinear circuits computing the multilinear
representative of the cycle-and-minor function is a proof by cases on whether the characteristic
admits ports. Each case bounds one measure of
`Cslib.Circuits.measures_le_of_syntacticallyMultilinear` from below:

* `Cslib.Circuits.PortsComponentBound`, adapted from Theorem 12.2 of
  [OpenAI2026HamiltonianPermanent] (the manuscript's Proposition 8): every circuit whose
  homogeneous component of degree `d` is `HC_d` has more than `2 ^ (d ^ ε)` gates;
* `Cslib.Circuits.NoPortsCutBound`, adapted from the cut bound of
  [Anonymous, Appendix A][Anonymous2026MultilinearCircuits], the sharper form of its
  Proposition 12: a common list of `L` cuts of sizes between `d / 3` and `2 d / 3` writing every
  Vandermonde minor table (`Cslib.Circuits.VandermondeCutRepresentable`) as a sum of products has
  `log (2 L) ≥ c √d / log (2 d) ^ (5 / 4)`.

Either bound suffices: `Cslib.Circuits.exists_rpow_le_size_of_measureBound` gives a fixed `δ > 0`
such that every syntactically multilinear circuit computing the multilinear representative of the
function on `N = d² + d + 1` bits has at least `2 ^ (N ^ δ)` gates, for every large even `d`.

This is not Theorem 1 of the manuscript, which remains open: the two bounds are steps of its proof
that are not formalized here, and #8623 tracks them. They are hypotheses adapted from the papers,
not their statements. Theorem 12.2 is a lower bound on border complexity, uniform over the fields
of a characteristic whose class of Hadamard spaces admits ports
[OpenAI2026HamiltonianPermanent, Section 2.2]; `PortsComponentBound` is the bound it gives for
exact circuits over one field `K`. Appendix A works over an uncountable algebraically closed field
of a characteristic without ports; `NoPortsCutBound` states its conclusion for the field `K`. The
case split on ports belongs to the layer that proves these bounds from the cited results, once the
library relates the ports of a field to the ports of its characteristic.

## Main definitions

* `Cslib.Circuits.VandermondeCutRepresentable`: one list of cuts writing every Vandermonde minor
  table as a sum of products.
* `Cslib.Circuits.PortsComponentBound`, `Cslib.Circuits.NoPortsCutBound`: the two bounds.

## Main results

* `Cslib.Circuits.exists_rpow_le_size_of_measureBound`: the `2 ^ (N ^ δ)` bound from either one.

## References

* [Anonymous, *An Exponential Lower Bound for Syntactically Multilinear Circuits*, Theorem 1,
  Proposition 8, Proposition 12 and Appendix A][Anonymous2026MultilinearCircuits]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 2.2 and
  Theorem 12.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Filter Real

/-- **The component bound**, adapted from [OpenAI2026HamiltonianPermanent, Theorem 12.2], which
proves it, for border complexity and uniformly over the fields of a characteristic, when that
characteristic admits ports: for some `ε > 0`, every arithmetic circuit over `K` whose homogeneous
component of degree `d` is the Hamiltonian cycle polynomial has more than `2 ^ (d ^ ε)` gates, for
every large `d`. -/
@[expose] def PortsComponentBound (K : Type*) [Field K] : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ d : ℕ in atTop, ∀ s : ℕ, hcComponentSize K d ≤ s →
    (2 : ℝ) ^ ((d : ℝ) ^ ε) < s

/-- One list of `L` sets of between `a` and `b` of the `d` coordinates writes every Vandermonde
minor table as a sum of `L` products of a table of the coordinates in a set and a table of the
others. A Vandermonde minor table is the minor table of `(rectVandermonde v 1 (d / 2))ᵀ`, whose
column `j` is `1, v j, …, v j ^ (d / 2 - 1)`, at distinct parameters `v`. -/
@[expose]
def VandermondeCutRepresentable (K : Type*) [Field K] (d a b L : ℕ) : Prop :=
  ∃ cut : Fin L → Finset (Fin d), (∀ j, a ≤ (cut j).card ∧ (cut j).card ≤ b) ∧
    ∀ v : Fin d → K, Function.Injective v → ∃ A B : Fin L → (Fin d → Bool) → K,
      (∀ j, DependsOn (A j) (cut j)) ∧ (∀ j, DependsOn (B j) (↑(cut j))ᶜ) ∧
      ∀ x, minorTable K (Matrix.rectVandermonde v 1 (d / 2)).transpose x = ∑ j, A j x * B j x

/-- A list of cuts writing every minor table as a sum writes every Vandermonde minor table as
one. -/
theorem CutRepresentable.vandermonde {K : Type*} [Field K] {d a b L : ℕ}
    (h : CutRepresentable K d a b L) : VandermondeCutRepresentable K d a b L := by
  obtain ⟨cut, hcard, h⟩ := h
  exact ⟨cut, hcard, fun _ _ => h _⟩

/-- **The cut bound**, adapted from [Anonymous, Appendix A][Anonymous2026MultilinearCircuits],
which proves it over an uncountable algebraically closed field of a characteristic without ports:
for some `c > 0`, every list of `L` cuts with both sides of at least `d / 3` coordinates writing
every Vandermonde minor table over `K` as a sum of products has
`c √d ≤ log (2 d) ^ (5 / 4) log (2 L)`, for every large even `d`. The manuscript states it for lists
writing every minor table, and its proof uses only the Vandermonde ones. -/
@[expose] def NoPortsCutBound (K : Type*) [Field K] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, Even d → ∀ L : ℕ,
    VandermondeCutRepresentable K d (d ⌈/⌉ 3) (d - d ⌈/⌉ 3) L →
      c * √(d : ℝ) ≤ log (2 * d) ^ (5 / 4 : ℝ) * log (2 * L)

/-! ### Asymptotics -/

/-- `C x ^ (γ / 2) + D ≤ x ^ γ` for every large `x`. -/
private theorem eventually_const_mul_rpow_half_add_le {γ : ℝ} (hγ : 0 < γ) (C D : ℝ) :
    ∀ᶠ d : ℕ in atTop, C * (d : ℝ) ^ (γ / 2) + D ≤ (d : ℝ) ^ γ := by
  have ht := (tendsto_rpow_atTop (by positivity : 0 < γ / 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (|C| + |D| + 1)] with d hd
  simp only [Function.comp_apply] at hd
  set x := (d : ℝ) ^ (γ / 2)
  have hx : (d : ℝ) ^ γ = x * x := by
    rw [← Real.rpow_add' (Nat.cast_nonneg d) (by positivity)]; ring_nf
  rw [hx]
  have hx1 : 1 ≤ x := le_trans (by linarith [abs_nonneg C, abs_nonneg D]) hd
  have h1 := mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ x)
  have h2 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg D)
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith : 0 ≤ x)
  nlinarith [le_abs_self D]

/-- The number of inputs `N = d² + d + 1` satisfies `N ^ (γ / 4) log 2 + log 6 ≤ d ^ γ log 2` for
every large `d`. -/
private theorem eventually_inputs_rpow {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ d : ℕ in atTop,
      (CycleMinor.inputs d : ℝ) ^ (γ / 4) * log 2 + log 6 ≤ (d : ℝ) ^ γ * log 2 := by
  filter_upwards [eventually_const_mul_rpow_half_add_le hγ ((3 : ℝ) ^ (γ / 4)) (log 6 / log 2),
    eventually_ge_atTop 1] with d hd hd1
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hN : (CycleMinor.inputs d : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    push_cast [CycleMinor.inputs]; nlinarith
  have hpow : (CycleMinor.inputs d : ℝ) ^ (γ / 4) ≤ (3 : ℝ) ^ (γ / 4) * (d : ℝ) ^ (γ / 2) := by
    calc (CycleMinor.inputs d : ℝ) ^ (γ / 4) ≤ (3 * (d : ℝ) ^ 2) ^ (γ / 4) :=
          rpow_le_rpow (Nat.cast_nonneg _) hN (by positivity)
      _ = (3 : ℝ) ^ (γ / 4) * (d : ℝ) ^ (γ / 2) := by
          rw [mul_rpow (by norm_num) (by positivity), ← rpow_natCast,
            ← rpow_mul (Nat.cast_nonneg d)]
          ring_nf
  have h6 : log 6 = log 6 / log 2 * log 2 := by field_simp
  rw [h6]
  nlinarith

/-- A lower bound `d ^ γ log 2 ≤ log (6 s)` gives `2 ^ (N ^ (γ / 4)) ≤ s` for every large `d`. -/
private theorem eventually_rpow_le_of_log {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℕ, (d : ℝ) ^ γ * log 2 ≤ log (6 * s) →
      (2 : ℝ) ^ ((CycleMinor.inputs d : ℝ) ^ (γ / 4)) ≤ s := by
  filter_upwards [eventually_inputs_rpow hγ, eventually_ge_atTop 1] with d hd hd1 s hs
  have hdγ : 0 < (d : ℝ) ^ γ * log 2 :=
    mul_pos (rpow_pos_of_pos (by exact_mod_cast hd1) γ) (log_pos (by norm_num))
  have hs0 : 0 < (s : ℝ) := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp only [Nat.cast_zero, mul_zero, log_zero] at hs; linarith
    · exact_mod_cast h
  rw [log_mul (by norm_num) hs0.ne'] at hs
  rw [← exp_log hs0,
    ← exp_log (by positivity : (0 : ℝ) < 2 ^ ((CycleMinor.inputs d : ℝ) ^ (γ / 4))),
    exp_le_exp, log_rpow (by norm_num)]
  linarith

/-- `log (2 d) ^ (5 / 4) (d ^ (1 / 3) log 2) < c √d` for every large `d`. -/
private theorem eventually_log_rpow_mul_lt {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop,
      log (2 * d) ^ (5 / 4 : ℝ) * ((d : ℝ) ^ (1 / 3 : ℝ) * log 2) < c * √(d : ℝ) := by
  -- `log (2 x) ^ (5 / 4) = o (x ^ (1 / 6))`.
  have h1 : (fun x : ℝ => log (2 * x) ^ (5 / 4 : ℝ)) =o[atTop] fun x => (2 * x) ^ (1 / 6 : ℝ) :=
    (isLittleO_log_rpow_rpow_atTop (5 / 4) (by norm_num)).comp_tendsto
      (tendsto_id.const_mul_atTop (by norm_num))
  have h2 : (fun x : ℝ => (2 * x) ^ (1 / 6 : ℝ)) =O[atTop] fun x => x ^ (1 / 6 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (1 / 6 : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [mul_rpow (by norm_num) hx, norm_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
  have h3 := (h1.trans_isBigO h2).mul_isBigO
    (Asymptotics.isBigO_refl (fun x : ℝ => x ^ (1 / 3 : ℝ)) atTop)
  have h4 := h3.def (by positivity : 0 < c / 2)
  have h5 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (h4.and (eventually_gt_atTop 0))
  filter_upwards [h5] with d ⟨hd, hpos⟩
  have hsq : (d : ℝ) ^ (1 / 6 : ℝ) * (d : ℝ) ^ (1 / 3 : ℝ) = √(d : ℝ) := by
    rw [← rpow_add hpos, sqrt_eq_rpow]; norm_num
  have hl : 0 ≤ log (2 * d) ^ (5 / 4 : ℝ) := by
    apply rpow_nonneg; apply log_nonneg; nlinarith [show (1 : ℝ) ≤ d from by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hpos)]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), hsq] at hd
  have hlog2 : log 2 < 1 := by
    have := log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith
  have hsd : 0 < √(d : ℝ) := sqrt_pos.mpr hpos
  calc log (2 * d) ^ (5 / 4 : ℝ) * ((d : ℝ) ^ (1 / 3 : ℝ) * log 2)
      ≤ log (2 * d) ^ (5 / 4 : ℝ) * (d : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hlog2.le
    _ ≤ c / 2 * √(d : ℝ) := hd
    _ < c * √(d : ℝ) := by nlinarith [mul_pos hc hsd]

/-! ### The two cases -/

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
/-- In the ports case, every large `d` has `d ^ ε log 2 ≤ log (6 s)`. -/
private theorem eventually_log_of_ports (h : PortsComponentBound K) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ d : ℕ in atTop, ∀ A : Circuit (arithSignature K) (CycleMinor.inputs d) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (cycleMinorFn d) →
        (d : ℝ) ^ γ * log 2 ≤ log (6 * A.size) := by
  obtain ⟨ε, hε, hbound⟩ := h
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hbound] with d hd A hA hf
  have hpos : 0 < (2 : ℝ) ^ ((d : ℝ) ^ ε) := by positivity
  have hlt : (2 : ℝ) ^ ((d : ℝ) ^ ε) < A.size + 1 := by
    exact_mod_cast hd _ (hcComponentSize_le_of_syntacticallyMultilinear A hA hf)
  have hs : 1 ≤ A.size := by
    by_contra h0
    have : A.size = 0 := by omega
    rw [this] at hlt
    have := one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (rpow_nonneg (Nat.cast_nonneg d) ε)
    push_cast at hlt; linarith
  have h6 : (A.size : ℝ) + 1 ≤ 6 * A.size := by
    have : (1 : ℝ) ≤ A.size := by exact_mod_cast hs
    linarith
  have := log_lt_log hpos (hlt.trans_le h6)
  rw [log_rpow (by norm_num)] at this
  exact this.le

/-- In the no-ports case, every large even `d` has `d ^ (1 / 3) log 2 ≤ log (6 s)`. -/
private theorem eventually_log_of_noPorts (h : NoPortsCutBound K) :
    ∀ᶠ d : ℕ in atTop, Even d → ∀ A : Circuit (arithSignature K) (CycleMinor.inputs d) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (cycleMinorFn d) →
        (d : ℝ) ^ (1 / 3 : ℝ) * log 2 ≤ log (6 * A.size) := by
  obtain ⟨c, hc, hbound⟩ := h
  filter_upwards [hbound, eventually_log_rpow_mul_lt hc, eventually_ge_atTop 4]
    with d hd hlt hd4 heven A hA hf
  have h3 := Nat.le_ceilDiv_mul (a := d) (b := 3) (by norm_num)
  have h3' := Nat.ceilDiv_mul_lt (a := d) (b := 3) (by norm_num)
  obtain ⟨L, hL, hrep⟩ := exists_cutRepresentable_of_syntacticallyMultilinear (K := K) A hA hf
    (a := d ⌈/⌉ 3) (b := d - d ⌈/⌉ 3) (by omega) (by omega) (by omega) (by omega)
  have hcut := hd heven L hrep.vandermonde
  have hd1 : (1 : ℝ) < 2 * d := by
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd4
    linarith
  have hlogpos : 0 < log (2 * d) ^ (5 / 4 : ℝ) := rpow_pos_of_pos (log_pos hd1) _
  -- `log (2 L) > d ^ (1 / 3) log 2`.
  have hbig : (d : ℝ) ^ (1 / 3 : ℝ) * log 2 < log (2 * L) := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon hlogpos.le
    linarith
  have hL0 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · simp only [Nat.cast_zero, mul_zero, log_zero] at hbig
      have : 0 < (d : ℝ) ^ (1 / 3 : ℝ) * log 2 :=
        mul_pos (rpow_pos_of_pos (by linarith) _) (log_pos (by norm_num))
      linarith
    · exact h
  have hs : 1 ≤ A.size := by
    by_contra h0
    have hL1 : L = 1 := by omega
    rw [hL1] at hbig
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) :=
      one_le_rpow (by exact_mod_cast (by omega : 1 ≤ d)) (by norm_num)
    have : log 2 ≤ (d : ℝ) ^ (1 / 3 : ℝ) * log 2 :=
      le_mul_of_one_le_left (log_nonneg (by norm_num)) h1
    simp only [Nat.cast_one, mul_one] at hbig; linarith
  have h6 : (2 : ℝ) * L ≤ 6 * A.size := by
    have : (L : ℝ) ≤ 2 * A.size + 1 := by exact_mod_cast hL
    have : (1 : ℝ) ≤ A.size := by exact_mod_cast hs
    linarith
  exact hbig.le.trans (log_le_log (by positivity) h6)

/-! ### The main theorem -/

/-- **The size bound from either measure bound.** This is not Theorem 1 of
[Anonymous][Anonymous2026MultilinearCircuits]: over a field of characteristic two, it assumes the
component bound or the cut bound, both adapted from the papers. From either, for some `δ > 0` and
every large even `d`, every syntactically multilinear arithmetic circuit computing the multilinear
representative of the cycle-and-minor function on `N = d² + d + 1` bits has at least `2 ^ (N ^ δ)`
gates. -/
theorem exists_rpow_le_size_of_measureBound (K : Type) [Field K] [CharP K 2]
    (h : PortsComponentBound K ∨ NoPortsCutBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℕ in atTop, Even d →
      ∀ A : Circuit (arithSignature K) (CycleMinor.inputs d) 1, A.IsSyntacticallyMultilinear →
        A.ComputesMultilinear (cycleMinorFn d) →
          (2 : ℝ) ^ ((CycleMinor.inputs d : ℝ) ^ δ) ≤ A.size := by
  have key : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ d : ℕ in atTop, Even d →
      ∀ A : Circuit (arithSignature K) (CycleMinor.inputs d) 1, A.IsSyntacticallyMultilinear →
        A.ComputesMultilinear (cycleMinorFn d) → (d : ℝ) ^ γ * log 2 ≤ log (6 * A.size) := by
    rcases h with hp | hn
    · obtain ⟨γ, hγ, h⟩ := eventually_log_of_ports hp
      exact ⟨γ, hγ, h.mono fun d hd _ => hd⟩
    · exact ⟨1 / 3, by norm_num, eventually_log_of_noPorts hn⟩
  obtain ⟨γ, hγ, h⟩ := key
  refine ⟨γ / 4, by positivity, ?_⟩
  filter_upwards [h, eventually_rpow_le_of_log hγ] with d hd hrpow heven A hA hf
  exact hrpow A.size (hd heven A hA hf)

end Cslib.Circuits
