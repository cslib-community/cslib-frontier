/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SmallWeights
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Tactic.CircuitBound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wire-bounded `TC⁰` equivalence (`TC0 = TC0Wires`) and fixed-depth `P/poly` collapse

Every constant-depth polynomial-gate majority circuit has an equivalent constant-depth
polynomial-gate, polynomial-wire threshold circuit (`Cslib.Circuits.Boolean.TC0_eq_TC0Wires`),
proved by collapsing duplicate gate inputs into weighted multiplicities (`Unbounded.multCircuit`),
replacing each arbitrary-weight threshold gate by an integer-weight threshold of bit-length
`O(N ^ 2)` (`SmallWeights.exists_small_threshold`), and evaluating the resulting `N + 1`-number
sum in constant depth with polynomial wires via `Threshold.iteratedAddCircuit`.

As a direct corollary via `circuitEvalLanguage` and `Unbounded.substituteCircuit` (which adds two
zero-arity constant gates and zero incoming wires, `Unbounded.totalFanIn_substituteCircuit`),
assuming `P encBits ⊆ TC0` collapses all of `PPoly` to a single fixed depth `d₀` with polynomial
gate and wire counts (`Cslib.Circuits.Boolean.exists_uniform_depth_TC0Wires_of_P_subset_TC0`;
cf. [Williams2014], Lemma 5.1).

## Main results

* `Cslib.Circuits.Boolean.Unbounded.totalFanIn_substituteCircuit`: `substituteCircuit` has zero
  total incoming wire count.
* `Cslib.Circuits.Boolean.TC0_eq_TC0Wires`: `TC0 = TC0Wires`.
* `Cslib.Circuits.Boolean.exists_uniform_depth_TC0Wires_of_P_subset_TC0`: under `P ⊆ TC⁰`, all of
  `P/poly` has fixed-depth polynomial-gate, polynomial-wire `TC⁰` circuits.

## References

* [E. Allender, M. Koucký, *Amplifying lower bounds by means of
  self-reducibility*][AllenderKoucky2010]
* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, Lemma 5.1][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Cslib.Complexity Finset

/-- `Unbounded.substituteCircuit φ ρ` uses only two zero-arity constant gates, so its total
incoming wire count is `0`. -/
theorem Unbounded.totalFanIn_substituteCircuit {σ : Signature} (φ : Unbounded.signature.Hom σ)
    {n N : ℕ} (ρ : Fin N → Fin n ⊕ Bool) :
    (Unbounded.substituteCircuit φ ρ).totalFanIn = 0 := by
  unfold Unbounded.substituteCircuit projectionCircuit Circuit.totalFanIn
  rw [Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_append,
    Circuit.cost_program_append]
  change (Circuit.id σ n).program.cost σ.Arity +
    ((Unbounded.constCircuit φ false).totalFanIn +
      (Unbounded.constCircuit φ true).totalFanIn) + 0 = 0
  have hconst (b : Bool) : (Unbounded.constCircuit (n := n) φ b).totalFanIn = 0 := by
    cases b
    · rw [Unbounded.constCircuit, Circuit.totalFanIn_mapOp]
      rfl
    · rw [Unbounded.constCircuit, Circuit.totalFanIn_mapOp]
      rfl
  rw [Circuit.id, Circuit.cost_program_wiring, hconst false, hconst true]

/-! ### Small-weight constant-depth replacement of weighted majority gates -/

private def multMajorityCount (total count : ℕ) : Bool :=
  decide ((total + 1) / 2 ≤ count)

private theorem weightBound_sum_lt_two_pow (N : ℕ) :
    (N + 1) * SmallWeights.weightBound N + 1 < 2 ^ ((N + 2) ^ 2) := by
  have hpow : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
  have h1 : SmallWeights.weightBound N ≤ 2 ^ ((N + 1) * (N + 1)) := by
    rw [SmallWeights.weightBound, pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hpow.le _)
  have hprod : (N + 1) * SmallWeights.weightBound N ≤ 2 ^ (N + 1 + (N + 1) * (N + 1)) :=
    (Nat.mul_le_mul hpow.le h1).trans_eq (pow_add _ _ _).symm
  have hpos : 1 ≤ 2 ^ (N + 1 + (N + 1) * (N + 1)) := Nat.one_le_two_pow
  calc (N + 1) * SmallWeights.weightBound N + 1
      ≤ 2 ^ (N + 1 + (N + 1) * (N + 1)) + 2 ^ (N + 1 + (N + 1) * (N + 1)) :=
        Nat.add_le_add hprod hpos
    _ = 2 ^ (N + 1 + (N + 1) * (N + 1) + 1) := by
      rw [pow_succ]
      ring
    _ < 2 ^ ((N + 2) ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

private def thrConstGate (n : ℕ) (b : Bool) : Circuit Threshold.signature n 1 :=
  Circuit.oneGate (σ := Threshold.signature) (.threshold 0 (if b then 0 else 1)) Fin.elim0

private theorem eval_thrConstGate (n : ℕ) (b : Bool) (x : BitString n) (o : Fin 1) :
    (thrConstGate n b).eval Threshold.interpretation x o = b := by
  cases b <;> simp [thrConstGate, Circuit.eval_oneGate, Threshold.interpretation, threshold,
    BitString.weight]

private theorem totalFanIn_thrConstGate (n : ℕ) (b : Bool) :
    (thrConstGate n b).totalFanIn = 0 := by
  cases b <;> rfl

private def weightedBaseLayer (N : ℕ) : Circuit Threshold.signature N (2 + N + N) :=
  Circuit.pi fun idx : Fin (2 + N + N) =>
    if _h0 : idx.val = 0 then thrConstGate N false
    else if _h1 : idx.val = 1 then thrConstGate N true
    else if hlt : idx.val < 2 + N then
      Circuit.wiring Threshold.signature fun _ : Fin 1 => ⟨idx.val - 2, by omega⟩
    else
      Circuit.oneGate (σ := Threshold.signature) .not fun _ => ⟨idx.val - (2 + N), by omega⟩

private theorem depth_weightedBaseLayer_le (N : ℕ) :
    (weightedBaseLayer N).depth ≤ 1 := by
  refine Circuit.depth_pi_le _ fun idx => ?_
  split_ifs <;> simp [thrConstGate]

private theorem size_weightedBaseLayer_le (N : ℕ) :
    (weightedBaseLayer N).size ≤ 2 + N + N := by
  rw [weightedBaseLayer, Circuit.size_pi]
  refine (Finset.sum_le_card_nsmul Finset.univ _ 1 fun idx _ => ?_).trans (by simp)
  split_ifs <;> simp [thrConstGate]

private theorem totalFanIn_weightedBaseLayer_le (N : ℕ) :
    (weightedBaseLayer N).totalFanIn ≤ 2 + N + N := by
  rw [weightedBaseLayer, Circuit.totalFanIn, Circuit.cost_program_pi]
  refine (Finset.sum_le_card_nsmul Finset.univ _ 1 fun idx _ => ?_).trans (by simp)
  dsimp only
  by_cases h0 : idx.val = 0
  · rw [dite_eq_left h0]
    exact (totalFanIn_thrConstGate N false).le.trans (Nat.zero_le 1)
  · rw [dite_eq_right h0]
    by_cases h1 : idx.val = 1
    · rw [dite_eq_left h1]
      exact (totalFanIn_thrConstGate N true).le.trans (Nat.zero_le 1)
    · rw [dite_eq_right h1]
      by_cases hlt : idx.val < 2 + N
      · rw [dite_eq_left hlt, Circuit.cost_program_wiring]
        exact Nat.zero_le 1
      · rw [dite_eq_right hlt, Circuit.cost_program_oneGate]

private theorem eval_weightedBaseLayer_zero (N : ℕ) (x : BitString N) :
    (weightedBaseLayer N).eval Threshold.interpretation x ⟨0, by omega⟩ = false := by
  rw [weightedBaseLayer, Circuit.eval_pi]
  simpa using eval_thrConstGate N false x 0

private theorem eval_weightedBaseLayer_one (N : ℕ) (x : BitString N) :
    (weightedBaseLayer N).eval Threshold.interpretation x ⟨1, by omega⟩ = true := by
  rw [weightedBaseLayer, Circuit.eval_pi]
  simpa using eval_thrConstGate N true x 0

private theorem eval_weightedBaseLayer_pos (N : ℕ) (x : BitString N) (i : Fin N) :
    (weightedBaseLayer N).eval Threshold.interpretation x ⟨2 + i.val, by omega⟩ = x i := by
  rw [weightedBaseLayer, Circuit.eval_pi]
  have h0 : 2 + i.val ≠ 0 := by omega
  have h1 : 2 + i.val ≠ 1 := by omega
  have hlt : 2 + i.val < 2 + N := by omega
  simp only [h0, h1, hlt, ↓reduceDIte, Circuit.eval_wiring, Function.comp_apply]
  congr 1
  ext
  simp

private theorem eval_weightedBaseLayer_neg (N : ℕ) (x : BitString N) (i : Fin N) :
    (weightedBaseLayer N).eval Threshold.interpretation x ⟨2 + N + i.val, by omega⟩ = !x i := by
  rw [weightedBaseLayer, Circuit.eval_pi]
  have h0 : 2 + N + i.val ≠ 0 := by omega
  have h1 : 2 + N + i.val ≠ 1 := by omega
  have hlt : ¬ (2 + N + i.val < 2 + N) := by omega
  simp only [h0, h1, hlt, ↓reduceDIte, Circuit.eval_oneGate, Threshold.interpretation]
  congr 2
  ext
  simp

private def weightedAddWire (N outW : ℕ) (u : Fin N → ℤ) (pad : ℕ)
    (idx : Fin ((N + 1) * outW)) : Fin (2 + N + N) :=
  let aj := finProdFinEquiv.symm idx
  if ha : aj.1.val < N then
    let i : Fin N := ⟨aj.1.val, ha⟩
    if ((u i).natAbs).testBit aj.2.val then
      if u i < 0 then ⟨2 + N + i.val, by omega⟩ else ⟨2 + i.val, by omega⟩
    else ⟨0, by omega⟩
  else
    if pad.testBit aj.2.val then ⟨1, by omega⟩ else ⟨0, by omega⟩

private def weightedAddPrep (N outW : ℕ) (u : Fin N → ℤ) (pad : ℕ) :
    Circuit Threshold.signature N ((N + 1) * outW) :=
  (Circuit.wiring Threshold.signature (weightedAddWire N outW u pad)).comp (weightedBaseLayer N)

private theorem equivFin_eq_of_testBit {w m : ℕ} (hm : m < 2 ^ w) (v : BitString w)
    (hv : ∀ j : Fin w, v j = m.testBit j.val) : (BitString.equivFin w v : ℕ) = m := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < w
  · exact (BitString.testBit_equivFin v ⟨k, hk⟩).trans (hv ⟨k, hk⟩)
  · have h1 : (BitString.equivFin w v : ℕ) < 2 ^ k :=
      (BitString.equivFin w v).isLt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hk))
    have h2 : m < 2 ^ k := hm.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hk))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private theorem iteratedAddVal_weightedAddPrep {N outW : ℕ} {u : Fin N → ℤ} {pad : ℕ}
    (hu : ∀ i, (u i).natAbs < 2 ^ outW) (hpad : pad < 2 ^ outW) (x : BitString N) :
    Threshold.iteratedAddVal (N + 1) outW
        ((weightedAddPrep N outW u pad).eval Threshold.interpretation x) =
      (∑ i : Fin N, (u i).natAbs * (if u i < 0 then (!x i).toNat else (x i).toNat)) + pad := by
  unfold Threshold.iteratedAddVal
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    let b : Bool := if u i < 0 then !x i else x i
    have hterm_lt : (u i).natAbs * b.toNat < 2 ^ outW := by
      cases b <;> simp [hu i]
    refine (equivFin_eq_of_testBit hterm_lt _ fun j => ?_).trans (by
      dsimp only [b]
      split_ifs <;> rfl)
    simp only [BitString.block_apply, weightedAddPrep, Circuit.eval_comp, Circuit.eval_wiring,
      Function.comp_apply, weightedAddWire, Equiv.symm_apply_apply, Fin.val_castSucc, i.isLt,
      ↓reduceDIte]
    rw [show (⟨i.val, i.isLt⟩ : Fin N) = i from Fin.ext rfl]
    by_cases htb : ((u i).natAbs).testBit j.val = true
    · simp only [htb, ↓reduceIte]
      by_cases hneg : u i < 0
      · simp only [hneg, ↓reduceIte, eval_weightedBaseLayer_neg]
        dsimp only [b]
        rw [ite_eq_left hneg]
        cases !x i <;> simp [htb]
      · simp only [hneg, ↓reduceIte, eval_weightedBaseLayer_pos]
        dsimp only [b]
        rw [ite_eq_right hneg]
        cases x i <;> simp [htb]
    · have htbF : ((u i).natAbs).testBit j.val = false := Bool.eq_false_iff.2 htb
      simp only [htbF, Bool.false_eq_true, ↓reduceIte, eval_weightedBaseLayer_zero]
      cases b <;> simp [htbF]
  · refine equivFin_eq_of_testBit hpad _ fun j => ?_
    simp only [BitString.block_apply, weightedAddPrep, Circuit.eval_comp, Circuit.eval_wiring,
      Function.comp_apply, weightedAddWire, Equiv.symm_apply_apply, Fin.val_last,
      lt_self_iff_false, ↓reduceDIte]
    cases pad.testBit j.val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact eval_weightedBaseLayer_zero N x
    · simp only [↓reduceIte]
      exact eval_weightedBaseLayer_one N x

private theorem testBit_eq_true_iff_le_of_lt_two_pow_succ {w s : ℕ} (hs : s < 2 ^ (w + 1)) :
    s.testBit w = true ↔ 2 ^ w ≤ s := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hdiv : s / 2 ^ w < 2 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).2 (by simpa [pow_succ'] using hs)
  have hmod := Nat.div_add_mod s (2 ^ w)
  have hrem := Nat.mod_lt s (Nat.two_pow_pos w)
  rcases Nat.eq_zero_or_pos (s / 2 ^ w) with h0 | hpos
  · rw [h0] at hmod ⊢
    simp only [Nat.zero_mod, zero_ne_one, mul_zero, zero_add, false_iff] at hmod ⊢
    omega
  · have h1 : s / 2 ^ w = 1 := Nat.le_antisymm (Nat.lt_succ_iff.1 hdiv) hpos
    rw [h1] at hmod ⊢
    simp only [Nat.mod_succ, mul_one, true_iff] at hmod ⊢
    omega

private theorem shift_signed_sum {N : ℕ} (u : Fin N → ℤ) (x : BitString N) :
    (∑ i : Fin N, u i * ((x i).toNat : ℤ)) +
        ((∑ i : Fin N, if u i < 0 then (u i).natAbs else 0 : ℕ) : ℤ) =
      ((∑ i : Fin N, (u i).natAbs * (if u i < 0 then (!x i).toNat else (x i).toNat) : ℕ) : ℤ) := by
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hneg : u i < 0
  · simp only [hneg, ↓reduceIte]
    have hui : u i = -((u i).natAbs : ℤ) := by
      have := Int.ofNat_natAbs_of_nonpos hneg.le
      omega
    rw [hui]
    cases x i <;> simp
  · simp only [hneg, ↓reduceIte, add_zero, abs_of_nonneg (not_lt.1 hneg)]

private noncomputable def smallMajorityThr {N : ℕ} (mult : Fin N → ℕ) :
    Circuit Threshold.signature N 1 :=
  let h := SmallWeights.exists_small_threshold mult (((∑ i, mult i) + 1) / 2)
  let u := h.choose
  let θ := h.choose_spec.choose
  let outW := (N + 2) ^ 2
  let negSum : ℕ := ∑ i : Fin N, if u i < 0 then (u i).natAbs else 0
  let T_int : ℤ := θ + 1 + (negSum : ℤ)
  if T_int ≤ 0 then thrConstGate N true
  else if (2 ^ outW : ℤ) ≤ T_int then thrConstGate N false
  else
    let pad := 2 ^ outW - T_int.toNat
    ((Circuit.wiring Threshold.signature fun _ : Fin 1 => Fin.last outW).comp
      (Threshold.iteratedAddCircuit (N + 1) outW (outW + 1))).comp
      (weightedAddPrep N outW u pad)

private theorem computes_smallMajorityThr {N : ℕ} (mult : Fin N → ℕ) :
    (smallMajorityThr mult).Computes Threshold.interpretation
      (single (Unbounded.multInterpretation multMajorityCount (.gate N mult))) := by
  classical
  intro x
  funext o
  rw [Subsingleton.elim o 0]
  set h := SmallWeights.exists_small_threshold mult (((∑ i, mult i) + 1) / 2)
  set u := h.choose
  set θ := h.choose_spec.choose
  obtain ⟨hu_bd, _, hiff⟩ := h.choose_spec.choose_spec
  set outW := (N + 2) ^ 2
  set negSum : ℕ := ∑ i : Fin N, if u i < 0 then (u i).natAbs else 0
  set posSum : ℕ := ∑ i : Fin N, (u i).natAbs * (if u i < 0 then (!x i).toNat else (x i).toNat)
  set T_int : ℤ := θ + 1 + (negSum : ℤ)
  have hWlt : (N + 1) * SmallWeights.weightBound N + 1 < 2 ^ outW := weightBound_sum_lt_two_pow N
  have hu_le (i : Fin N) : (u i).natAbs ≤ SmallWeights.weightBound N :=
    Int.ofNat_le.1 (by simpa [Int.natCast_natAbs] using hu_bd i)
  have hu_lt (i : Fin N) : (u i).natAbs < 2 ^ outW := by
    have h1 := hu_le i
    have h2 : SmallWeights.weightBound N ≤ (N + 1) * SmallWeights.weightBound N :=
      Nat.le_mul_of_pos_left (SmallWeights.weightBound N) (Nat.succ_pos N)
    omega
  have hpos_lt : posSum < 2 ^ outW := by
    have h1 : posSum ≤ N * SmallWeights.weightBound N := by
      refine (Finset.sum_le_card_nsmul Finset.univ _ (SmallWeights.weightBound N)
        fun i _ => ?_).trans (by simp)
      have hbit : (if u i < 0 then (!x i).toNat else (x i).toNat) ≤ 1 := by
        split_ifs <;> cases x i <;> decide
      exact (Nat.mul_le_mul (hu_le i) hbit).trans (by simp)
    have h2 : N * SmallWeights.weightBound N ≤ (N + 1) * SmallWeights.weightBound N :=
      Nat.mul_le_mul_right (SmallWeights.weightBound N) (Nat.le_succ N)
    omega
  have htarget_iff : (((∑ i, mult i) + 1) / 2 ≤ Unbounded.multWeight mult x) ↔
      T_int ≤ (posSum : ℤ) := by
    unfold Unbounded.multWeight
    rw [hiff x]
    have hshift := shift_signed_sum u x
    dsimp only [T_int, negSum, posSum, u, θ] at hshift ⊢
    omega
  change (smallMajorityThr mult).eval Threshold.interpretation x 0 =
    decide (((∑ i, mult i) + 1) / 2 ≤ Unbounded.multWeight mult x)
  have hdec : decide (((∑ i, mult i) + 1) / 2 ≤ Unbounded.multWeight mult x) =
      decide (T_int ≤ (posSum : ℤ)) := by
    simp only [htarget_iff]
  rw [hdec]
  unfold smallMajorityThr
  dsimp only
  change (if T_int ≤ 0 then thrConstGate N true
    else if (2 ^ outW : ℤ) ≤ T_int then thrConstGate N false
    else ((Circuit.wiring Threshold.signature fun _ : Fin 1 => Fin.last outW).comp
      (Threshold.iteratedAddCircuit (N + 1) outW (outW + 1))).comp
      (weightedAddPrep N outW u (2 ^ outW - T_int.toNat))).eval Threshold.interpretation x 0 = _
  split_ifs with hT0 hThi
  · rw [eval_thrConstGate]
    have : T_int ≤ (posSum : ℤ) := hT0.trans (Int.natCast_nonneg _)
    simp [this]
  · rw [eval_thrConstGate]
    have hposZ : (posSum : ℤ) < (2 ^ outW : ℤ) := by exact_mod_cast hpos_lt
    simp [show ¬ T_int ≤ (posSum : ℤ) by omega]
  · have hT_nat_eq : (T_int.toNat : ℤ) = T_int := Int.toNat_of_nonneg (by omega)
    have hT_nat_pos : 0 < T_int.toNat := by omega
    have hT_nat_lt : T_int.toNat < 2 ^ outW :=
      Int.ofNat_lt.1 (by simpa [hT_nat_eq] using not_le.1 hThi)
    set pad := 2 ^ outW - T_int.toNat
    rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
      Threshold.eval_iteratedAddCircuit, iteratedAddVal_weightedAddPrep hu_lt (by omega) x,
      Fin.val_last, Bool.eq_iff_iff, decide_eq_true_iff,
      testBit_eq_true_iff_le_of_lt_two_pow_succ (by rw [pow_succ]; omega)]
    omega

private theorem bounds_smallMajorityThr {N K : ℕ} (mult : Fin N → ℕ) (hK : N ≤ K) :
    (smallMajorityThr mult).depth ≤ 15 ∧
    (smallMajorityThr mult).size ≤
      30 * ((K + 2) ^ 2 + 2 * (K + 1) + 2) * (K + 2) ^ 2 +
        20 * ((K + 2) ^ 2 + 2) ^ 3 + 30 * ((K + 2) ^ 2 + 1) * (K + 2) + 20 + (2 + K + K) ∧
    (smallMajorityThr mult).totalFanIn ≤
      60 * ((K + 2) ^ 2 + 2 * (K + 1) + 2) * (K + 2) ^ 4 +
        20 * ((K + 2) ^ 2 + 2) ^ 3 + 100 * ((K + 2) ^ 2 + 1) * (K + 2) ^ 2 +
        20 * ((K + 2) ^ 2 + 2) * (K + 2) + 20 + (2 + K + K) := by
  unfold smallMajorityThr
  dsimp only
  split_ifs
  · refine ⟨by simp [thrConstGate], ?_, ?_⟩
    · simp only [thrConstGate, Circuit.size_oneGate]
      omega
    · rw [totalFanIn_thrConstGate]
      omega
  · refine ⟨by simp [thrConstGate], ?_, ?_⟩
    · simp only [thrConstGate, Circuit.size_oneGate]
      omega
    · rw [totalFanIn_thrConstGate]
      omega
  · set h := SmallWeights.exists_small_threshold mult (((∑ i, mult i) + 1) / 2)
    set u := h.choose
    set θ := h.choose_spec.choose
    set outW := (N + 2) ^ 2
    set negSum : ℕ := ∑ i : Fin N, if u i < 0 then (u i).natAbs else 0
    set pad := 2 ^ outW - (θ + 1 + (negSum : ℤ)).toNat
    have houtW : outW ≤ (K + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hd_add := Threshold.depth_iteratedAddCircuit_le (N + 1) outW (outW + 1)
    have hs_add := Threshold.size_iteratedAddCircuit_le (N + 1) outW (outW + 1)
    have hf_add := Threshold.totalFanIn_iteratedAddCircuit_le (N + 1) outW (outW + 1)
    have hd_base : (weightedBaseLayer N).depth ≤ 1 := depth_weightedBaseLayer_le N
    have hN1 : N + 1 ≤ K + 1 := by omega
    have hN2 : N + 1 + 1 ≤ K + 2 := by omega
    refine ⟨?_, ?_, ?_⟩
    · have hd_prep : (weightedAddPrep N outW u pad).depth ≤ 1 := by
        circuit_bound [weightedAddPrep]
      circuit_bound
    · rw [Circuit.size_comp, Circuit.size_comp, Circuit.size_wiring, add_zero,
        weightedAddPrep, Circuit.size_comp, Circuit.size_wiring, add_zero]
      have hbase := (size_weightedBaseLayer_le N).trans (by omega : 2 + N + N ≤ 2 + K + K)
      refine (Nat.add_le_add hbase hs_add).trans ?_
      rw [Nat.add_comm]
      gcongr
    · rw [Circuit.totalFanIn, Circuit.cost_program_comp, Circuit.cost_program_comp,
        Circuit.cost_program_wiring, add_zero, weightedAddPrep, Circuit.cost_program_comp,
        Circuit.cost_program_wiring, add_zero]
      change (weightedBaseLayer N).totalFanIn +
        (Threshold.iteratedAddCircuit (N + 1) outW (outW + 1)).totalFanIn ≤ _
      have hbase := (totalFanIn_weightedBaseLayer_le N).trans (by omega : 2 + N + N ≤ 2 + K + K)
      refine (Nat.add_le_add hbase hf_add).trans ?_
      rw [Nat.add_comm]
      gcongr

private noncomputable def multToThr :
    (op : Unbounded.MultOp) → Circuit Threshold.signature op.arity 1
  | .ac op => Circuit.oneGate (σ := Threshold.signature) (Threshold.ofUnbounded op)
      (Fin.cast (Threshold.ofUnbounded.arity_eq op))
  | .gate _ mult => smallMajorityThr mult

private theorem computes_multToThr (op : Unbounded.MultOp) :
    (multToThr op).Computes Threshold.interpretation
      (single (Unbounded.multInterpretation multMajorityCount op)) := by
  cases op with
  | ac op =>
    intro x
    funext o
    rw [Subsingleton.elim o 0]
    simp only [multToThr, Circuit.eval_oneGate, single_apply, Unbounded.multInterpretation_ac]
    exact (Threshold.preserves_ofUnbounded.interpret_eq op _).trans (by congr 1)
  | gate _ mult => exact computes_smallMajorityThr mult

/-- **`TC0 = TC0Wires`**: every constant-depth polynomial-gate majority circuit has an equivalent
constant-depth polynomial-gate, polynomial-wire threshold circuit (via `Unbounded.multCircuit`,
`SmallWeights.exists_small_threshold`, and `Threshold.iteratedAddCircuit`). -/
theorem TC0_eq_TC0Wires : TC0 = TC0Wires := by
  refine Set.Subset.antisymm (fun L hL => ?_) TC0Wires_subset_TC0
  rw [TC0Wires_eq_constDepthWires_threshold]
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
  let pBound (K : ℕ) : ℕ :=
    60 * ((K + 2) ^ 2 + 2 * (K + 1) + 2) * (K + 2) ^ 4 +
      20 * ((K + 2) ^ 2 + 2) ^ 3 + 100 * ((K + 2) ^ 2 + 1) * (K + 2) ^ 2 +
      30 * ((K + 2) ^ 2 + 1) * (K + 2) + 20 * ((K + 2) ^ 2 + 2) * (K + 2) + 20 + (2 + K + K) +
      K + 1
  have hp_mono : Monotone pBound := fun _ _ _ => by
    dsimp only [pBound]
    gcongr
  have hpoly : PolynomiallyBounded fun n => s n * pBound (n + s n) := by
    dsimp only [pBound]
    fun_prop
  refine ⟨15 * d, fun n => s n * pBound (n + s n), hpoly, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  let M := Unbounded.multCircuit C
  let D := M.simulate multToThr
  have hK : n + C.size ≤ n + s n := Nat.add_le_add_left hCs n
  have hbounds (op : Unbounded.MultOp) (hop : op.arity ≤ n + C.size) :
      (multToThr op).depth ≤ 15 ∧
      (multToThr op).size ≤ pBound (n + C.size) ∧
      (multToThr op).totalFanIn ≤ pBound (n + C.size) := by
    cases op with
    | ac op =>
      refine ⟨by simp [multToThr], ?_, ?_⟩
      · dsimp only [multToThr, pBound]
        rw [Circuit.size_oneGate]
        omega
      · dsimp only [multToThr, pBound]
        rw [Circuit.totalFanIn, Circuit.cost_program_oneGate]
        have har : Threshold.signature.Arity (Threshold.ofUnbounded op) = op.arity :=
          Threshold.ofUnbounded.arity_eq op
        rw [har]
        change op.arity ≤ _
        change op.arity ≤ n + C.size at hop
        omega
    | gate N mult =>
      obtain ⟨hd1, hs1, hf1⟩ := bounds_smallMajorityThr mult hop
      have hsq : (n + C.size + 2) ^ 2 ≤ (n + C.size + 2) ^ 4 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      refine ⟨hd1, hs1.trans ?_, hf1.trans ?_⟩
      · dsimp only [pBound]
        have hmul : 30 * ((n + C.size + 2) ^ 2 + 2 * (n + C.size + 1) + 2) * (n + C.size + 2) ^ 2 ≤
            60 * ((n + C.size + 2) ^ 2 + 2 * (n + C.size + 1) + 2) * (n + C.size + 2) ^ 4 := by
          nlinarith
        omega
      · dsimp only [pBound]
        omega
  have hcost (cost : ∀ {k}, Circuit Threshold.signature k 1 → ℕ)
      (hcost_le : ∀ op, op.arity ≤ n + C.size → cost (multToThr op) ≤ pBound (n + C.size)) :
      M.program.cost (fun op => cost (multToThr op)) ≤ s n * pBound (n + s n) := by
    rw [Program.cost_eq_sum]
    have hsum : (∑ k : Fin M.size, cost (multToThr (M.program.lines k).op)) ≤
        C.size * pBound (n + C.size) := by
      refine (Finset.sum_le_card_nsmul Finset.univ _ (pBound (n + C.size)) fun k _ =>
        hcost_le _ (Unbounded.arity_lines_multCircuit_le C k)).trans_eq ?_
      change (Finset.univ : Finset (Fin M.size)).card * pBound (n + C.size) = _
      rw [Finset.card_univ, Fintype.card_fin]
      exact congrArg (· * pBound (n + C.size)) (Unbounded.size_multCircuit C)
    exact hsum.trans (Nat.mul_le_mul hCs (hp_mono hK))
  refine ⟨D, fun x =>
    (congrFun (Circuit.eval_simulate M multToThr computes_multToThr) x).trans
      ((congrFun (Unbounded.eval_multCircuit (G := multMajorityCount) (fun _ _ => rfl) C) x).trans
        (hCc x)),
    (Circuit.depth_simulate_le M multToThr).trans <|
      (Circuit.depthWith_le_mul_depth M fun k =>
        (hbounds _ (Unbounded.arity_lines_multCircuit_le C k)).1).trans <|
      Nat.mul_le_mul_left 15 ((Unbounded.depth_multCircuit_le C).trans hCd),
    ?_, ?_⟩
  · rw [Circuit.size_simulate]
    exact hcost Circuit.size fun op h => (hbounds op h).2.1
  · rw [Circuit.totalFanIn_simulate]
    exact hcost Circuit.totalFanIn fun op h => (hbounds op h).2.2

/-- **Fixed-depth polynomial-wire `TC⁰` collapse of `P/poly` under `P ⊆ TC⁰`** (cf. [Williams2014],
Lemma 5.1): if `P encBits ⊆ TC0`, then there is a single constant depth `d₀` such that every
language `L ∈ PPoly` has depth-`≤ d₀`, polynomial-size, polynomial-wire `TC⁰` circuits. -/
theorem exists_uniform_depth_TC0Wires_of_P_subset_TC0
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ TC0) :
    ∃ d₀ : ℕ, ∀ L ∈ PPoly, ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
      ∃ C : Circuit Unbounded.extSignature n 1,
        C.Computes (Unbounded.extInterpretation majority) (single (L.slice n)) ∧
        C.depth ≤ d₀ ∧ C.size ≤ s n ∧ C.totalFanIn ≤ s n := by
  have hEval_w : circuitEvalLanguage ∈ TC0Wires :=
    TC0_eq_TC0Wires ▸ hP circuitEvalLanguage circuitEvalLanguage_mem_P
  obtain ⟨d, sE, hsE, hU⟩ := hEval_w
  obtain ⟨cE, kE, hsE_le⟩ := polynomiallyBounded_iff_le.1 hsE
  refine ⟨d + 1, fun L hL => ?_⟩
  obtain ⟨Cfam, p, hp, hCfam⟩ := mem_PPoly_iff_exists_circuits.1 hL
  let Nbound : ℕ → ℕ := fun n => n + 124 * (p n + 1) * (n + p n + 2)
  have hpoly : PolynomiallyBounded fun n => cE * (Nbound n + 1) ^ kE + 2 := by
    dsimp only [Nbound]
    fun_prop
  refine ⟨fun n => cE * (Nbound n + 1) ^ kE + 2, hpoly, fun n => ?_⟩
  obtain ⟨hCs, hCc⟩ := hCfam n
  obtain ⟨U, hUc, hUd, hUs, hUw⟩ := hU ((evalPrefix (Cfam n)).length + n)
  let ρ : Fin ((evalPrefix (Cfam n)).length + n) → Fin n ⊕ Bool :=
    prependInputs (n := n) fun i : Fin (evalPrefix (Cfam n)).length => (evalPrefix (Cfam n))[i]
  let C : Circuit Unbounded.extSignature n 1 :=
    U.comp (Unbounded.substituteCircuit Unbounded.toExt ρ)
  have hNle : (evalPrefix (Cfam n)).length + n ≤ Nbound n := by
    have h1 := length_evalPrefix_le (Cfam n)
    have hlog : Nat.log 2 (n + (Cfam n).size + 1) + 1 ≤ n + p n + 2 :=
      Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 124 (Nat.add_le_add_right hCs 1)) hlog
    dsimp only [Nbound]
    omega
  have hU_le : U.size ≤ cE * (Nbound n + 1) ^ kE ∧ U.totalFanIn ≤ cE * (Nbound n + 1) ^ kE :=
    ⟨(hUs.trans (hsE_le _)).trans (by gcongr), (hUw.trans (hsE_le _)).trans (by gcongr)⟩
  have hC_w : C.totalFanIn = U.totalFanIn := by
    dsimp only [C, Circuit.totalFanIn]
    rw [Circuit.cost_program_comp]
    change (Unbounded.substituteCircuit Unbounded.toExt ρ).totalFanIn + U.totalFanIn = U.totalFanIn
    rw [Unbounded.totalFanIn_substituteCircuit, zero_add]
  refine ⟨C, fun x => ?_, by circuit_bound [C], ?_, ?_⟩
  · funext o
    rw [Subsingleton.elim o 0, Circuit.eval_comp, Unbounded.eval_substituteCircuit,
      Circuit.computes_single_iff.mp hUc, single_apply, Bool.eq_iff_iff, Language.slice_eq_true_iff]
    have hofFn : List.ofFn (substitute ρ x) = evalPrefix (Cfam n) ++ List.ofFn x := by
      dsimp only [ρ]
      rw [substitute_prependInputs, List.ofFn_fin_append]
      congr 1
      exact List.ofFn_getElem
    rw [hofFn, mem_circuitEvalLanguage_evalPrefix, ← Circuit.computes_single_iff.mp hCc x]
  · simp only [C, Circuit.size_comp, Unbounded.size_substituteCircuit]
    omega
  · dsimp only
    omega

end Cslib.Circuits.Boolean
