/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification
import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SmallWeights
import CslibFrontier.Foundations.Data.BitString.List
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Equality of gate-bounded and wire-bounded `TC⁰`

In `Cslib.Circuits.Boolean.TC0`, circuit size counts gates while allowing majority gates to read
the same input or gate wire arbitrarily many times. In contrast, `TC0Wires`
(`CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification`) requires
both gate count and total incoming wire count (`Circuit.totalFanIn`) to be polynomially bounded.

This module proves that the two definitions coincide: **`TC0 = TC0Wires`** (`TC0_eq_TC0Wires`)
[Vollmer1999], [AllenderKoucky2010], [ChandraStockmeyerVishkin1984]. Given a constant-depth
polynomial-size majority circuit `C` on `n` inputs:

1. `Unbounded.multCircuit C` aggregates repeated wires of each majority gate into multiplicities
   on at most `K = n + C.size` distinct wires.
2. `SmallWeights.exists_small_threshold` replaces arbitrary multiplicities on `N ≤ K` distinct
   wires by signed integer weights and bias of magnitude at most `(N + 1)!`, fitting in
   `W ≤ (K + 2) ^ 2` bits.
3. `Threshold.iteratedAddCircuit` sums the `N` masked `W`-bit literal weights together with the
   two's-complement threshold offset `2 ^ W - T` in depth at most `14` and polynomial gate and
   wire count, so each multiplicity gate is simulated in depth at most `15` over
   `Threshold.signature`.
4. `TC0Wires_eq_constDepthWires_threshold` translates the resulting polynomial-wire threshold
   circuit family back to `TC0Wires`.

## Main results

* `Cslib.Circuits.Boolean.TC0_subset_TC0Wires`: `TC0 ⊆ TC0Wires`.
* `Cslib.Circuits.Boolean.TC0_eq_TC0Wires`: `TC0 = TC0Wires`.

## References

* [E. Allender, M. Koucký, *Amplifying Lower Bounds by Means of Self-Reducibility*]
  [AllenderKoucky2010]
* [A. K. Chandra, L. Stockmeyer, U. Vishkin, *Constant Depth Reducibility*]
  [ChandraStockmeyerVishkin1984]
* [H. Vollmer, *Introduction to Circuit Complexity*, Chapter 4][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset

private def majCount (total count : ℕ) : Bool :=
  decide ((total + 1) / 2 ≤ count)

private noncomputable def smallMajOp {N : ℕ} (mult : Fin N → ℕ) : IntThreshold.Op :=
  let h := SmallWeights.exists_small_threshold mult (((∑ i, mult i) + 1) / 2)
  ⟨N, h.choose, h.choose_spec.choose⟩

private theorem smallMajOp_spec {N : ℕ} (mult : Fin N → ℕ) :
    (∀ i, |(smallMajOp mult).weight i| ≤ SmallWeights.weightBound N) ∧
    |(smallMajOp mult).bias| ≤ SmallWeights.weightBound N ∧
    ∀ x, ((∑ i, mult i) + 1) / 2 ≤ Unbounded.multWeight mult x ↔
      (smallMajOp mult).bias < ∑ i, (smallMajOp mult).weight i * ((x i).toNat : ℤ) :=
  (SmallWeights.exists_small_threshold mult (((∑ i, mult i) + 1) / 2)).choose_spec.choose_spec

private def ltfAbsW (op : IntThreshold.Op) (i : Fin op.arity) : ℕ :=
  (op.weight i).natAbs

private def ltfNegMass (op : IntThreshold.Op) : ℕ :=
  ∑ i, if op.weight i < 0 then ltfAbsW op i else 0

private def ltfTarget (op : IntThreshold.Op) : ℤ :=
  op.bias + (ltfNegMass op : ℤ) + 1

private def ltfWordWidth (op : IntThreshold.Op) : ℕ :=
  Nat.size ((∑ i, ltfAbsW op i) + (ltfTarget op).toNat)

private theorem ltfWordWidth_smallMajOp_le {N K : ℕ} (mult : Fin N → ℕ) (hK : N ≤ K) :
    ltfWordWidth (smallMajOp mult) ≤ (K + 2) ^ 2 := by
  obtain ⟨hw, hb, -⟩ := smallMajOp_spec mult
  set op := smallMajOp mult
  have hB : SmallWeights.weightBound N ≤ SmallWeights.weightBound K :=
    Nat.factorial_le (Nat.succ_le_succ hK)
  have habs (i : Fin op.arity) : ltfAbsW op i ≤ SmallWeights.weightBound K := by
    have h1 := hw i
    rw [Int.abs_eq_natAbs] at h1
    exact (Nat.cast_le.mp h1).trans hB
  have hsum : ∑ i, ltfAbsW op i ≤ N * SmallWeights.weightBound K :=
    (Finset.sum_le_sum fun i _ => habs i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; rfl)
  have hneg : ltfNegMass op ≤ N * SmallWeights.weightBound K :=
    (Finset.sum_le_sum fun i _ => by split_ifs <;> simp).trans hsum
  have hb' : op.bias ≤ (SmallWeights.weightBound K : ℤ) :=
    (le_abs_self _).trans (hb.trans (by exact_mod_cast hB))
  have htarget :
      (ltfTarget op).toNat ≤ SmallWeights.weightBound K + N * SmallWeights.weightBound K + 1 := by
    have hnegZ : (ltfNegMass op : ℤ) ≤ (N * SmallWeights.weightBound K : ℕ) := by
      exact_mod_cast hneg
    simp only [ltfTarget]
    omega
  rw [ltfWordWidth, Nat.size_le]
  have h1 : (K + 1).factorial ≤ 2 ^ ((K + 1) * (K + 1)) :=
    (Nat.factorial_le_pow _).trans
      (by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have h2 : SmallWeights.weightBound K + 1 ≤ 2 ^ (1 + (K + 1) * (K + 1)) := by
    have : 0 < 2 ^ ((K + 1) * (K + 1)) := by positivity
    rw [SmallWeights.weightBound, pow_add, pow_one]
    omega
  have h4 : 2 * K + 2 ≤ 2 ^ (K + 1) := by
    have : K < 2 ^ K := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  calc (∑ i, ltfAbsW op i) + (ltfTarget op).toNat
      ≤ (2 * K + 2) * (SmallWeights.weightBound K + 1) := by nlinarith
    _ ≤ 2 ^ (K + 1) * 2 ^ (1 + (K + 1) * (K + 1)) := Nat.mul_le_mul h4 h2
    _ = 2 ^ (K + 1 + (1 + (K + 1) * (K + 1))) := (pow_add ..).symm
    _ < 2 ^ ((K + 2) ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

private def thrConstGate (n : ℕ) : Bool → Circuit Threshold.signature n 1
  | true => Circuit.oneGate (σ := Threshold.signature) (.threshold 0 0) Fin.elim0
  | false => Circuit.oneGate (σ := Threshold.signature) (.threshold 0 1) Fin.elim0

private theorem eval_thrConstGate (n : ℕ) (b : Bool) (x : BitString n) (o : Fin 1) :
    (thrConstGate n b).eval Threshold.interpretation x o = b := by
  cases b
  · change Cslib.threshold 0 1 (x ∘ Fin.elim0) = false
    exact threshold_eq_false_of_lt (by decide) _
  · change Cslib.threshold 0 0 (x ∘ Fin.elim0) = true
    exact threshold_zero_right _

private def thrLitLayer (n : ℕ) : Circuit Threshold.signature n (2 + n + n) :=
  (((thrConstGate n false).append (thrConstGate n true)).append
    (Circuit.id Threshold.signature n)).append
    (Circuit.pi fun i : Fin n => Circuit.oneGate (σ := Threshold.signature) .not fun _ => i)

private theorem eval_thrLitLayer (n : ℕ) (x : BitString n) (idx : Fin (2 + n + n)) :
    (thrLitLayer n).eval Threshold.interpretation x idx =
      if h0 : idx.val = 0 then false
      else if h1 : idx.val = 1 then true
      else if h2 : idx.val < 2 + n then x ⟨idx.val - 2, by omega⟩
      else !x ⟨idx.val - (2 + n), by omega⟩ := by
  unfold thrLitLayer
  simp only [Circuit.eval_append, Circuit.id, Circuit.eval_wiring, Circuit.eval_pi,
    Circuit.eval_oneGate, Threshold.interpretation_not]
  rcases idx with ⟨v, hv⟩
  change Fin.append _ _ ⟨v, hv⟩ = _
  by_cases h0 : v = 0
  · subst h0
    have hidx : (⟨0, hv⟩ : Fin (2 + n + n)) = Fin.castAdd n (Fin.castAdd n (Fin.castAdd 1 0)) := rfl
    conv_lhs => rw [hidx, Fin.append_left, Fin.append_left, Fin.append_left]
    simp only [↓reduceDIte]
    exact eval_thrConstGate n false x 0
  · by_cases h1 : v = 1
    · subst h1
      have hidx : (⟨1, hv⟩ : Fin (2 + n + n)) =
          Fin.castAdd n (Fin.castAdd n (Fin.natAdd 1 (0 : Fin 1))) := by ext; simp [Fin.natAdd]
      conv_lhs => rw [hidx, Fin.append_left, Fin.append_left, Fin.append_right]
      simp only [h0, ↓reduceDIte]
      exact eval_thrConstGate n true x 0
    · by_cases h2 : v < 2 + n
      · have hidx :
            (⟨v, hv⟩ : Fin (2 + n + n)) = Fin.castAdd n (Fin.natAdd 2 ⟨v - 2, by omega⟩) := by
          ext; simp [Fin.natAdd]; omega
        conv_lhs => rw [hidx, Fin.append_left, Fin.append_right]
        simp only [h0, h1, h2, ↓reduceDIte, Function.comp_id]
      · have hidx : (⟨v, hv⟩ : Fin (2 + n + n)) =
            Fin.natAdd (2 + n) ⟨v - (2 + n), by omega⟩ := by
          ext; simp [Fin.natAdd]; omega
        conv_lhs => rw [hidx, Fin.append_right]
        simp only [h0, h1, h2, ↓reduceDIte]

private def maskWire (op : IntThreshold.Op) (W offset : ℕ)
    (p : Fin ((op.arity + 1) * W)) : Fin (2 + op.arity + op.arity) :=
  let a := p.val / W
  let b := p.val % W
  if ha : a < op.arity then
    if (ltfAbsW op ⟨a, ha⟩).testBit b then
      if 0 ≤ op.weight ⟨a, ha⟩ then ⟨2 + a, by omega⟩ else ⟨2 + op.arity + a, by omega⟩
    else ⟨0, by omega⟩
  else
    if offset.testBit b then ⟨1, by omega⟩ else ⟨0, by omega⟩

private def intThresholdIterAdd (op : IntThreshold.Op) : Circuit Threshold.signature op.arity 1 :=
  let W := ltfWordWidth op
  if ltfTarget op ≤ 0 then
    thrConstGate op.arity true
  else
    let offset := 2 ^ W - (ltfTarget op).toNat
    let maskCirc : Circuit Threshold.signature op.arity ((op.arity + 1) * W) :=
      (Circuit.wiring Threshold.signature (maskWire op W offset)).comp (thrLitLayer op.arity)
    ((Circuit.wiring Threshold.signature fun _ : Fin 1 => Fin.last W).comp
      (Threshold.iteratedAddCircuit (op.arity + 1) W (W + 1))).comp maskCirc

private theorem val_equivFin_testBit (W v : ℕ) (hv : v < 2 ^ W) :
    (BitString.equivFin W (fun b : Fin W => v.testBit b.val) : ℕ) = v := by
  have hbits : (fun b : Fin W => v.testBit b.val) = BitString.ofList W (BitString.lowBits W v) := by
    funext b
    simp [BitString.ofList, BitString.lowBits, List.getD_eq_getElem?_getD, b.isLt]
  rw [hbits, ← BitString.lsbValue_ofFn, BitString.ofFn_ofList (by simp [BitString.lowBits]),
    BitString.lsbValue_lowBits hv]

private theorem maskWire_block_div_mod (W : ℕ) (hW : 0 < W) (a : ℕ) (b : Fin W) :
    (b.val + W * a) / W = a ∧ (b.val + W * a) % W = b.val :=
  ⟨by rw [Nat.mul_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt b.isLt, Nat.zero_add],
   by rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]⟩

private theorem eval_maskWire_block (op : IntThreshold.Op) (W offset : ℕ) (hW : 0 < W)
    (x : BitString op.arity) (a : Fin op.arity) :
    BitString.block (fun p => (thrLitLayer op.arity).eval Threshold.interpretation x
        (maskWire op W offset p)) a.castSucc =
      fun b : Fin W =>
        (ltfAbsW op a * (if 0 ≤ op.weight a then x a else !x a).toNat).testBit b.val := by
  funext b
  obtain ⟨hdiv, hmod⟩ := maskWire_block_div_mod W hW a.val b
  simp only [BitString.block_apply, finProdFinEquiv_apply_val, Fin.val_castSucc, maskWire,
    hdiv, hmod, a.isLt, ↓reduceDIte]
  by_cases htb : (ltfAbsW op a).testBit b.val = true
  · rw [ite_eq_left htb]
    by_cases hw : 0 ≤ op.weight a
    · simp only [hw, ↓reduceIte, eval_thrLitLayer]
      have hne0 : ¬ 2 + a.val = 0 := by omega
      have hne1 : ¬ 2 + a.val = 1 := by omega
      have hlt2 : 2 + a.val < 2 + op.arity := by omega
      simp only [hne0, hne1, hlt2, ↓reduceDIte, show 2 + a.val - 2 = a.val by omega]
      cases x a <;> simp [htb]
    · simp only [hw, ↓reduceIte, eval_thrLitLayer]
      have hne0 : ¬ 2 + op.arity + a.val = 0 := by omega
      have hne1 : ¬ 2 + op.arity + a.val = 1 := by omega
      have hlt2 : ¬ 2 + op.arity + a.val < 2 + op.arity := by omega
      simp only [hne0, hne1, hlt2, ↓reduceDIte,
        show 2 + op.arity + a.val - (2 + op.arity) = a.val by omega]
      cases x a <;> simp [htb]
  · simp only [htb, Bool.false_eq_true, ↓reduceIte, eval_thrLitLayer]
    cases (if 0 ≤ op.weight a then x a else !x a) <;> simp [htb]

private theorem eval_maskWire_last (op : IntThreshold.Op) (W offset : ℕ) (hW : 0 < W)
    (x : BitString op.arity) :
    BitString.block (fun p => (thrLitLayer op.arity).eval Threshold.interpretation x
        (maskWire op W offset p)) (Fin.last op.arity) =
      fun b : Fin W => offset.testBit b.val := by
  funext b
  obtain ⟨hdiv, hmod⟩ := maskWire_block_div_mod W hW op.arity b
  simp only [BitString.block_apply, finProdFinEquiv_apply_val, Fin.val_last, maskWire,
    hdiv, hmod, lt_irrefl, ↓reduceDIte]
  cases offset.testBit b.val <;> simp [eval_thrLitLayer]

private theorem sum_weight_eq_posLitSum (op : IntThreshold.Op) (x : BitString op.arity) :
    ∑ i : Fin op.arity, op.weight i * ((x i).toNat : ℤ) =
      ((∑ i : Fin op.arity, ltfAbsW op i * (if 0 ≤ op.weight i then x i else !x i).toNat : ℕ) : ℤ) -
        (ltfNegMass op : ℤ) := by
  simp only [ltfNegMass, Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ltfAbsW]
  by_cases hw : 0 ≤ op.weight i
  · rw [ite_eq_left hw, ite_eq_right (not_lt.mpr hw), Int.natCast_natAbs, abs_of_nonneg hw,
      sub_zero]
  · rw [ite_eq_right hw, ite_eq_left (not_le.mp hw), Int.natCast_natAbs, abs_of_neg (not_le.mp hw)]
    cases x i <;> simp

private theorem eval_intThresholdIterAdd (op : IntThreshold.Op) (x : BitString op.arity) :
    (intThresholdIterAdd op).eval Threshold.interpretation x 0 =
      IntThreshold.interpretation op x := by
  set S : ℕ := ∑ i : Fin op.arity, ltfAbsW op i * (if 0 ≤ op.weight i then x i else !x i).toNat
  have hinterp : IntThreshold.interpretation op x = decide (ltfTarget op ≤ (S : ℤ)) := by
    rw [IntThreshold.interpretation, sum_weight_eq_posLitSum, ltfTarget]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  rw [hinterp, intThresholdIterAdd]
  dsimp only
  split_ifs with ht
  · rw [eval_thrConstGate]
    exact (decide_eq_true (by omega)).symm
  · set W := ltfWordWidth op
    have hltW : (∑ i, ltfAbsW op i) + (ltfTarget op).toNat < 2 ^ W := Nat.size_le.mp le_rfl
    have ht_pos : 0 < ltfTarget op := lt_of_not_ge ht
    have ht_eq : ((ltfTarget op).toNat : ℤ) = ltfTarget op := Int.toNat_of_nonneg ht_pos.le
    have hS_le : S ≤ ∑ i, ltfAbsW op i := Finset.sum_le_sum fun i _ => by
      cases (if 0 ≤ op.weight i then x i else !x i) <;> simp
    have hW_pos : 0 < W := by
      by_contra h0
      have hW0 : W = 0 := by omega
      rw [hW0, pow_zero] at hltW
      omega
    set offset := 2 ^ W - (ltfTarget op).toNat
    simp only [Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
      Threshold.eval_iteratedAddCircuit, Fin.val_last]
    have hval : Threshold.iteratedAddVal (op.arity + 1) W
        (fun p => (thrLitLayer op.arity).eval Threshold.interpretation x (maskWire op W offset p)) =
        S + offset := by
      rw [Threshold.iteratedAddVal, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        have habs_lt : ltfAbsW op a < 2 ^ W :=
          lt_of_le_of_lt
            (Finset.single_le_sum (f := ltfAbsW op) (fun _ _ => Nat.zero_le _) (mem_univ a))
            (by omega)
        rw [eval_maskWire_block op W offset hW_pos x a, val_equivFin_testBit]
        cases (if 0 ≤ op.weight a then x a else !x a) <;> simp [habs_lt]
      · rw [eval_maskWire_last op W offset hW_pos x, val_equivFin_testBit W offset (by omega)]
    change (Threshold.iteratedAddVal (op.arity + 1) W
        (fun p => (thrLitLayer op.arity).eval Threshold.interpretation x
          (maskWire op W offset p))).testBit W = _
    rw [hval, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hsum_lt : S + offset < 2 * 2 ^ W := by omega
    have hdiv : (S + offset) / 2 ^ W = if 2 ^ W ≤ S + offset then 1 else 0 := by
      split_ifs with hle
      · have : 1 ≤ (S + offset) / 2 ^ W := (Nat.le_div_iff_mul_le (Nat.two_pow_pos W)).2 (by omega)
        have : (S + offset) / 2 ^ W < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      · exact Nat.div_eq_of_lt (by omega)
    rw [hdiv]
    split_ifs with hle <;> simp <;> omega

private theorem bounds_thrLitLayer (n : ℕ) :
    (thrLitLayer n).depth ≤ 1 ∧ (thrLitLayer n).size = 2 + n ∧
      (thrLitLayer n).totalFanIn = n := by
  refine ⟨?_, ?_, ?_⟩
  · circuit_bound [thrLitLayer, thrConstGate, Circuit.id]
  · simp [thrLitLayer, thrConstGate, Circuit.id]
  · unfold thrLitLayer thrConstGate
    rw [Circuit.totalFanIn, Circuit.cost_program_append, Circuit.cost_program_append,
      Circuit.cost_program_append, Circuit.cost_program_oneGate, Circuit.cost_program_oneGate,
      Circuit.id, Circuit.cost_program_wiring, Circuit.cost_program_pi]
    simp only [Circuit.cost_program_oneGate, Threshold.signature, Threshold.Op.arity, zero_add,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

private theorem bounds_intThresholdIterAdd (op : IntThreshold.Op) {K : ℕ}
    (hk : op.arity ≤ K) (hW : ltfWordWidth op ≤ (K + 2) ^ 2) :
    (intThresholdIterAdd op).depth ≤ 15 ∧
    (intThresholdIterAdd op).size ≤
      200 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 2 + 20 * ((K + 2) ^ 2 + 2) ^ 3 + 100 ∧
    (intThresholdIterAdd op).totalFanIn ≤
      200 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 4 + 20 * ((K + 2) ^ 2 + 2) ^ 3 + 100 := by
  unfold intThresholdIterAdd
  dsimp only
  split_ifs with ht
  · refine ⟨by simp [thrConstGate], by simp [thrConstGate], ?_⟩
    rw [thrConstGate, Circuit.totalFanIn, Circuit.cost_program_oneGate]
    exact Nat.zero_le _
  · set W := ltfWordWidth op
    obtain ⟨hlit_d, hlit_s, hlit_w⟩ := bounds_thrLitLayer op.arity
    have hadd_d := Threshold.depth_iteratedAddCircuit_le (op.arity + 1) W (W + 1)
    have hadd_s := Threshold.size_iteratedAddCircuit_le (op.arity + 1) W (W + 1)
    have hadd_w := Threshold.totalFanIn_iteratedAddCircuit_le (op.arity + 1) W (W + 1)
    have hW1 : W + 2 * (op.arity + 1) + 2 ≤ (K + 2) ^ 2 + 2 * K + 4 := by omega
    have hA1 : op.arity + 1 + 1 ≤ K + 2 := by omega
    refine ⟨by circuit_bound, ?_, ?_⟩
    · simp only [Circuit.size_comp, Circuit.size_wiring, hlit_s]
      have h1 : 30 * (W + 2 * (op.arity + 1) + 2) * (op.arity + 1 + 1) ^ 2 ≤
          30 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 2 := by gcongr
      have h2 : 20 * (W + 2) ^ 3 ≤ 20 * ((K + 2) ^ 2 + 2) ^ 3 := by gcongr
      have h3 : 30 * (W + 1) * (op.arity + 1 + 1) ≤
          30 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 2 := by
        have hK2 : K + 2 ≤ (K + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
        nlinarith
      nlinarith
    · rw [Circuit.totalFanIn, Circuit.cost_program_comp, Circuit.cost_program_comp,
        Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_wiring]
      change (thrLitLayer op.arity).totalFanIn + 0 +
          ((Threshold.iteratedAddCircuit (op.arity + 1) W (W + 1)).totalFanIn + 0) ≤ _
      rw [hlit_w]
      have h1 : 60 * (W + 2 * (op.arity + 1) + 2) * (op.arity + 1 + 1) ^ 4 ≤
          60 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 4 := by gcongr
      have h2 : 20 * (W + 2) ^ 3 ≤ 20 * ((K + 2) ^ 2 + 2) ^ 3 := by gcongr
      have hK24 : (K + 2) ^ 2 ≤ (K + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have hK14 : K + 2 ≤ (K + 2) ^ 4 := Nat.le_self_pow (by omega) _
      have h3 : 100 * (W + 1) * (op.arity + 1 + 1) ^ 2 ≤
          100 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 (by omega))
          ((Nat.pow_le_pow_left hA1 2).trans hK24)
      have h4 : 20 * (W + 2) * (op.arity + 1 + 1) ≤
          20 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 20 (by omega)) (hA1.trans hK14)
      nlinarith

private noncomputable def multToThr : (op : Unbounded.MultOp) →
    Circuit Threshold.signature op.arity 1
  | .ac .not => Circuit.oneGate (σ := Threshold.signature) .not id
  | .ac (.and m) => Circuit.oneGate (σ := Threshold.signature) (.threshold m m) id
  | .ac (.or m) => Circuit.oneGate (σ := Threshold.signature) (.threshold m 1) id
  | .gate _ mult => intThresholdIterAdd (smallMajOp mult)

private theorem computes_multToThr (op : Unbounded.MultOp) :
    (multToThr op).Computes Threshold.interpretation
      (single (Unbounded.multInterpretation majCount op)) := by
  intro x
  funext o
  rw [Subsingleton.elim o 0]
  cases op with
  | ac op =>
    cases op with
    | not => rfl
    | and m => exact Cslib.threshold_self x
    | or m => exact Cslib.threshold_one_right x
  | gate N mult =>
    refine (eval_intThresholdIterAdd (smallMajOp mult) x).trans ?_
    change IntThreshold.interpretation (smallMajOp mult) x =
      majCount (∑ i, mult i) (Unbounded.multWeight mult x)
    unfold IntThreshold.interpretation majCount
    exact decide_eq_decide.mpr ((smallMajOp_spec mult).2.2 x).symm

private def multToThrBound (K : ℕ) : ℕ :=
  200 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 4 + 20 * ((K + 2) ^ 2 + 2) ^ 3 + 100

private theorem bounds_multToThr (op : Unbounded.MultOp) {K : ℕ}
    (hK : Unbounded.multSignature.Arity op ≤ K) :
    (multToThr op).depth ≤ 15 ∧ (multToThr op).size ≤ multToThrBound K ∧
      (multToThr op).totalFanIn ≤ multToThrBound K := by
  cases op with
  | ac op =>
    cases op with
    | not =>
      refine ⟨by simp [multToThr], by simp [multToThr, multToThrBound], ?_⟩
      rw [multToThr, Circuit.totalFanIn, Circuit.cost_program_oneGate]
      change 1 ≤ multToThrBound K
      unfold multToThrBound
      omega
    | and m | or m =>
      change m ≤ K at hK
      refine ⟨by simp [multToThr], by simp [multToThr, multToThrBound], ?_⟩
      rw [multToThr, Circuit.totalFanIn, Circuit.cost_program_oneGate]
      change m ≤ multToThrBound K
      unfold multToThrBound
      have h4 : 1 ≤ (K + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
      nlinarith
  | gate N mult =>
    have hb := bounds_intThresholdIterAdd (smallMajOp mult) hK (ltfWordWidth_smallMajOp_le mult hK)
    refine ⟨hb.1, hb.2.1.trans ?_, hb.2.2⟩
    unfold multToThrBound
    have : (K + 2) ^ 2 ≤ (K + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith

/-- **`TC⁰ ⊆ TC⁰_wires`**: every constant-depth polynomial-size majority circuit (allowing
arbitrary repeated wires) is simulated in constant depth by polynomial-wire `TC⁰` circuits
[Vollmer1999], [AllenderKoucky2010]. -/
theorem TC0_subset_TC0Wires : TC0 ⊆ TC0Wires := by
  rw [TC0Wires_eq_constDepthWires_threshold]
  rintro L hL
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
  have hS_mono : Monotone multToThrBound := fun a b h => by unfold multToThrBound; gcongr
  have hS_poly : PolynomiallyBounded multToThrBound := by unfold multToThrBound; fun_prop
  refine ⟨15 * d, fun n => s n * multToThrBound (n + s n), by fun_prop, fun n => ?_⟩
  obtain ⟨C, hc, hd, hszC⟩ := hC n
  have hsum : ∀ (cost : ∀ {k}, Circuit Threshold.signature k 1 → ℕ),
      (∀ op, cost (multToThr op) ≤ multToThrBound (Unbounded.multSignature.Arity op)) →
      (Unbounded.multCircuit C).program.cost (fun op => cost (multToThr op)) ≤
        C.size * multToThrBound (n + C.size) := fun cost hcost => by
    rw [Program.cost_eq_sum]
    refine (Finset.sum_le_card_nsmul _ _ (multToThrBound (n + C.size))
      fun (k : Fin (Unbounded.multCircuit C).size) _ =>
        (hcost _).trans (hS_mono (Unbounded.arity_lines_multCircuit_le C k))).trans_eq ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul, Unbounded.size_multCircuit]
  have hmul : C.size * multToThrBound (n + C.size) ≤ s n * multToThrBound (n + s n) :=
    Nat.mul_le_mul hszC (hS_mono (Nat.add_le_add_left hszC n))
  refine ⟨(Unbounded.multCircuit C).simulate multToThr, fun x => ?_, ?_,
    (Circuit.size_simulate _ _ ▸ hsum (·.size) fun op => (bounds_multToThr op le_rfl).2.1).trans
      hmul,
    (Circuit.totalFanIn_simulate _ _ ▸
      hsum (·.totalFanIn) fun op => (bounds_multToThr op le_rfl).2.2).trans hmul⟩
  · have he := Circuit.eval_simulate (Unbounded.multCircuit C) multToThr computes_multToThr
    have hm := Unbounded.eval_multCircuit (G := majCount) (fun _ _ => rfl) C
    exact (congrFun he x).trans ((congrFun hm x).trans (hc x))
  · exact (Circuit.depth_simulate_le _ _).trans
      (((Unbounded.multCircuit C).depthWith_le_mul_depth fun k =>
        (bounds_multToThr _ le_rfl).1).trans
        (Nat.mul_le_mul_left 15 ((Unbounded.depth_multCircuit_le C).trans hd)))

/-- **`TC⁰ = TC⁰_wires`**: constant-depth polynomial-size majority circuits (allowing arbitrary
repeated wires) coincide with constant-depth polynomial-wire majority circuits
[Vollmer1999], [AllenderKoucky2010]. -/
theorem TC0_eq_TC0Wires : TC0 = TC0Wires :=
  TC0_subset_TC0Wires.antisymm TC0Wires_subset_TC0

end Cslib.Circuits.Boolean
