/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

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
2. `Unbounded.smallMajority` (`TCSubsetNC.lean`) replaces arbitrary multiplicities on `N ≤ K`
   distinct wires by a signed integer threshold gate of bit-width `W ≤ (K + 2) ^ 2`
   (`Unbounded.width_smallMajority_le`).
3. `Threshold.iteratedAddCircuit` sums the `N` masked `W`-bit literal weights together with the
   two's-complement threshold offset `2 ^ W - T` in depth at most `14` and polynomial gate and
   wire count, so each multiplicity gate is simulated in depth at most `15` over
   `Threshold.signature`.
4. `ConstDepthWires.of_multSimulation` and `TC0Wires_eq_constDepthWires_threshold` translate the
   resulting polynomial-wire threshold circuit family back to `TC0Wires`.

## Main results

* `Cslib.Circuits.Boolean.TC0_eq_TC0Wires`: `TC0 = TC0Wires`.
* `Cslib.Circuits.Boolean.exists_wireEvaluator_of_circuitEvalLanguage_mem_TC0`: if
  `circuitEvalLanguage ∈ TC0`, then every De Morgan circuit `Q` has a constant-depth polynomial-code
  `TC⁰` multi-output wire-evaluator circuit computing `Q.program.eval Boolean.interpretation`.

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

private def thrLitLayer (n : ℕ) : Circuit Threshold.signature n (2 + n + n) :=
  (((Threshold.constGate n false).append (Threshold.constGate n true)).append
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
    exact Threshold.eval_constGate n false x 0
  · by_cases h1 : v = 1
    · subst h1
      have hidx : (⟨1, hv⟩ : Fin (2 + n + n)) =
          Fin.castAdd n (Fin.castAdd n (Fin.natAdd 1 (0 : Fin 1))) := by ext; simp [Fin.natAdd]
      conv_lhs => rw [hidx, Fin.append_left, Fin.append_left, Fin.append_right]
      simp only [h0, ↓reduceDIte]
      exact Threshold.eval_constGate n true x 0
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
    if (op.absWeight ⟨a, ha⟩).testBit b then
      if 0 ≤ op.weight ⟨a, ha⟩ then ⟨2 + a, by omega⟩ else ⟨2 + op.arity + a, by omega⟩
    else ⟨0, by omega⟩
  else
    if offset.testBit b then ⟨1, by omega⟩ else ⟨0, by omega⟩

private def intThresholdIterAdd (op : IntThreshold.Op) : Circuit Threshold.signature op.arity 1 :=
  let W := op.width
  if op.target ≤ 0 then
    Threshold.constGate op.arity true
  else
    let offset := 2 ^ W - op.target.toNat
    let maskCirc : Circuit Threshold.signature op.arity ((op.arity + 1) * W) :=
      (Circuit.wiring Threshold.signature (maskWire op W offset)).comp (thrLitLayer op.arity)
    ((Circuit.wiring Threshold.signature fun _ : Fin 1 => Fin.last W).comp
      (Threshold.iteratedAddCircuit (op.arity + 1) W (W + 1))).comp maskCirc

private theorem maskWire_block_div_mod (W : ℕ) (hW : 0 < W) (a : ℕ) (b : Fin W) :
    (b.val + W * a) / W = a ∧ (b.val + W * a) % W = b.val :=
  ⟨by rw [Nat.mul_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt b.isLt, Nat.zero_add],
   by rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]⟩

private theorem eval_maskWire_block (op : IntThreshold.Op) (W offset : ℕ) (hW : 0 < W)
    (x : BitString op.arity) (a : Fin op.arity) :
    BitString.block (fun p => (thrLitLayer op.arity).eval Threshold.interpretation x
        (maskWire op W offset p)) a.castSucc =
      fun b : Fin W => (op.absWeight a * (op.literal a x).toNat).testBit b.val := by
  funext b
  obtain ⟨hdiv, hmod⟩ := maskWire_block_div_mod W hW a.val b
  simp only [BitString.block_apply, finProdFinEquiv_apply_val, Fin.val_castSucc, maskWire,
    hdiv, hmod, a.isLt, ↓reduceDIte, IntThreshold.Op.literal]
  by_cases htb : (op.absWeight a).testBit b.val = true
  · rw [ite_eq_left htb]
    by_cases hw : 0 ≤ op.weight a <;> simp only [hw, ↓reduceIte, eval_thrLitLayer]
    · have h1 : ¬ 2 + a.val = 0 ∧ ¬ 2 + a.val = 1 ∧ 2 + a.val < 2 + op.arity := by omega
      simp only [h1, ↓reduceDIte, show 2 + a.val - 2 = a.val by omega]
      cases x a <;> simp [htb]
    · have h1 : ¬ 2 + op.arity + a.val = 0 ∧ ¬ 2 + op.arity + a.val = 1 ∧
          ¬ 2 + op.arity + a.val < 2 + op.arity := by omega
      simp only [h1, ↓reduceDIte, show 2 + op.arity + a.val - (2 + op.arity) = a.val by omega]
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

private theorem eval_intThresholdIterAdd (op : IntThreshold.Op) (x : BitString op.arity) :
    (intThresholdIterAdd op).eval Threshold.interpretation x 0 =
      IntThreshold.interpretation op x := by
  set S : ℕ := ∑ i : Fin op.arity, op.absWeight i * (op.literal i x).toNat
  rw [op.interpretation_iff, intThresholdIterAdd]
  dsimp only
  split_ifs with ht
  · rw [Threshold.eval_constGate]
    exact (decide_eq_true (by omega)).symm
  · set W := op.width
    have hltW : (∑ i, op.absWeight i) + op.target.toNat < 2 ^ W := op.lt_two_pow_width
    have hS_le : S ≤ ∑ i, op.absWeight i :=
      Finset.sum_le_sum fun i _ => by cases op.literal i x <;> simp
    have hW_pos : 0 < W := by
      by_contra h0
      have hW0 : W = 0 := by omega
      rw [hW0, pow_zero] at hltW
      omega
    set offset := 2 ^ W - op.target.toNat
    simp only [Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
      Threshold.eval_iteratedAddCircuit, Fin.val_last]
    have hval : Threshold.iteratedAddVal (op.arity + 1) W
        (fun p => (thrLitLayer op.arity).eval Threshold.interpretation x
          (maskWire op W offset p)) = S + offset := by
      rw [Threshold.iteratedAddVal, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        have habs_lt : op.absWeight a < 2 ^ W :=
          lt_of_le_of_lt
            (Finset.single_le_sum (f := op.absWeight) (fun _ _ => Nat.zero_le _) (mem_univ a))
            (by omega)
        rw [eval_maskWire_block op W offset hW_pos x a, BitString.val_equivFin_testBit]
        cases op.literal a x <;> simp [habs_lt]
      · rw [eval_maskWire_last op W offset hW_pos x, BitString.val_equivFin_testBit (by omega)]
    change (Threshold.iteratedAddVal (op.arity + 1) W
        (fun p => (thrLitLayer op.arity).eval Threshold.interpretation x
          (maskWire op W offset p))).testBit W = _
    rw [hval, Nat.testBit_eq_decide_le (by rw [pow_succ]; omega)]
    exact decide_eq_decide.mpr (by omega)

private theorem bounds_thrLitLayer (n : ℕ) :
    (thrLitLayer n).depth ≤ 1 ∧ (thrLitLayer n).size = 2 + n ∧
      (thrLitLayer n).totalFanIn = n := by
  refine ⟨?_, ?_, ?_⟩
  · have := Threshold.depth_constGate n false
    have := Threshold.depth_constGate n true
    circuit_bound [thrLitLayer, Circuit.id]
  · simp [thrLitLayer, Threshold.size_constGate, Circuit.id]
  · unfold thrLitLayer
    rw [Circuit.totalFanIn, Circuit.cost_program_append, Circuit.cost_program_append,
      Circuit.cost_program_append, Circuit.id, Circuit.cost_program_wiring, Circuit.cost_program_pi]
    change (Threshold.constGate n false).totalFanIn + (Threshold.constGate n true).totalFanIn + 0 +
        ∑ _ : Fin n, _ = n
    rw [Threshold.totalFanIn_constGate, Threshold.totalFanIn_constGate]
    simp only [Circuit.cost_program_oneGate, Threshold.signature, Threshold.Op.arity, zero_add,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

private theorem bounds_intThresholdIterAdd (op : IntThreshold.Op) {K : ℕ}
    (hk : op.arity ≤ K) (hW : op.width ≤ (K + 2) ^ 2) :
    (intThresholdIterAdd op).depth ≤ 15 ∧
    (intThresholdIterAdd op).size ≤
      200 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 2 + 20 * ((K + 2) ^ 2 + 2) ^ 3 + 100 ∧
    (intThresholdIterAdd op).totalFanIn ≤
      200 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 4 + 20 * ((K + 2) ^ 2 + 2) ^ 3 + 100 := by
  unfold intThresholdIterAdd
  dsimp only
  split_ifs with ht
  · exact ⟨(Threshold.depth_constGate op.arity true).trans_le (by omega),
      (Threshold.size_constGate op.arity true).trans_le (by omega),
      (Threshold.totalFanIn_constGate op.arity true).trans_le (Nat.zero_le _)⟩
  · set W := op.width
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
  | .gate _ mult => intThresholdIterAdd (Unbounded.smallMajority mult)

private theorem computes_multToThr (op : Unbounded.MultOp) :
    (multToThr op).Computes Threshold.interpretation
      (single (Unbounded.multInterpretation Unbounded.majorityCount op)) := by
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
    exact (eval_intThresholdIterAdd (Unbounded.smallMajority mult) x).trans
      (Unbounded.interpretation_smallMajority mult x)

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
    have hb := bounds_intThresholdIterAdd (Unbounded.smallMajority mult) hK
      (Unbounded.width_smallMajority_le mult hK)
    refine ⟨hb.1, hb.2.1.trans ?_, hb.2.2⟩
    unfold multToThrBound
    have : (K + 2) ^ 2 ≤ (K + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith

/-- **`TC⁰ = TC⁰_wires`**: constant-depth polynomial-size majority circuits (allowing arbitrary
repeated wires) coincide with constant-depth polynomial-wire majority circuits
[Vollmer1999], [AllenderKoucky2010]. -/
theorem TC0_eq_TC0Wires : TC0 = TC0Wires := by
  refine Set.Subset.antisymm ?_ TC0Wires_subset_TC0
  rw [TC0Wires_eq_constDepthWires_threshold]
  exact ConstDepthWires.of_multSimulation (G := Unbounded.majorityCount) (fun _ _ => rfl)
    multToThr computes_multToThr (D := 15) (S := multToThrBound)
    (fun _ _ h => by unfold multToThrBound; gcongr) (by unfold multToThrBound; fun_prop)
    (fun op => (bounds_multToThr op le_rfl).1)
    (fun op => (bounds_multToThr op le_rfl).2.1)
    (fun op => (bounds_multToThr op le_rfl).2.2)

/-- **Universal constant-depth `TC⁰` wire evaluators for De Morgan circuits**: if
`circuitEvalLanguage ∈ TC0`, then there exist constants `d₀, cE, kE` such that every De Morgan
circuit `Q` on `q` inputs has an `Unbounded.extSignature` (`majority`) wire-evaluator circuit `E`
on `q` inputs with `Q.size` outputs computing `Q.program.eval Boolean.interpretation` at depth
`≤ d₀ + 1` and canonical code length `≤ cE * (q + Q.size + 1) ^ kE`. -/
theorem exists_wireEvaluator_of_circuitEvalLanguage_mem_TC0
    (hEval : circuitEvalLanguage ∈ TC0) :
    ∃ d₀ cE kE : ℕ, ∀ {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out),
      ∃ E : Circuit Unbounded.extSignature q Q.size,
        E.eval (Unbounded.extInterpretation majority) = Q.program.eval Boolean.interpretation ∧
        E.depth ≤ d₀ + 1 ∧
        (Circuit.encCode Unbounded.encExtOp E.code).length ≤ cE * (q + Q.size + 1) ^ kE := by
  classical
  obtain ⟨d₀, s, hs_poly, hU⟩ : circuitEvalLanguage ∈ TC0Wires := TC0_eq_TC0Wires ▸ hEval
  obtain ⟨Cs, ds, hs_le⟩ := Cslib.polynomiallyBounded_iff_le.1 hs_poly
  obtain ⟨Cb, db, hbigB_le⟩ := Cslib.polynomiallyBounded_iff_le.1
    (show Cslib.PolynomiallyBounded fun n => Cs * (n + 124 * (n + 2) ^ 2 + 1) ^ ds + 2 by fun_prop)
  refine ⟨d₀, 32 * (Cb + 1) * (Cb + 2) * (Cb + 2), (db + 1) * 3, fun {q m_out} Q => ?_⟩
  have hb_le : Cs * (q + 124 * (Q.size + 1) * (q + Q.size + 2) + 1) ^ ds + 2 ≤
      Cb * (q + Q.size + 1) ^ db := by
    refine le_trans ?_ (hbigB_le (q + Q.size))
    have hpref_sq : 124 * (Q.size + 1) * (q + Q.size + 2) ≤ 124 * (q + Q.size + 2) ^ 2 := by
      rw [sq, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 124 (by omega))
    have hq1 : q ≤ q + Q.size := Nat.le_add_right q Q.size
    have hq2 : q + Q.size + 2 = (q + Q.size) + 2 := by omega
    rw [← hq2]
    gcongr
  have hgate (k : Fin Q.size) :
      ∃ Ek : Circuit Unbounded.extSignature q 1,
        (∀ x, Ek.eval (Unbounded.extInterpretation majority) x 0 =
          Q.program.eval Boolean.interpretation x k) ∧
        Ek.depth ≤ d₀ + 1 ∧ Ek.size ≤ Cb * (q + Q.size + 1) ^ db ∧
        Ek.totalFanIn ≤ Cb * (q + Q.size + 1) ^ db := by
    let Qk : Circuit Boolean.signature q 1 := ⟨Q.program, fun _ => .gate k⟩
    obtain ⟨U, hUc, hUd, hUs, hUw⟩ := hU ((evalPrefix Qk).length + q)
    have hpref : (evalPrefix Qk).length ≤ 124 * (Q.size + 1) * (q + Q.size + 2) :=
      length_evalPrefix_le_of_le le_rfl Qk le_rfl
    have hs_b : s ((evalPrefix Qk).length + q) + 2 ≤ Cb * (q + Q.size + 1) ^ db :=
      (Nat.add_le_add_right ((hs_le _).trans (Nat.mul_le_mul_left Cs
        (Nat.pow_le_pow_left (by omega) ds))) 2).trans hb_le
    refine ⟨hardwirePrefix Unbounded.toExt (evalPrefix Qk) U, fun x => ?_,
      (depth_hardwirePrefix_le Unbounded.toExt _ U).trans (Nat.add_le_add_right hUd 1),
      (size_hardwirePrefix Unbounded.toExt _ U).trans_le (by omega),
      (totalFanIn_hardwirePrefix Unbounded.toExt _ U).trans_le (by omega)⟩
    rw [congrFun (eval_hardwirePrefix (evalPrefix Qk) U x) 0,
      congrFun (hUc (BitString.ofList _ (evalPrefix Qk ++ List.ofFn x))) 0]
    simp only [single, Language.slice]
    rw [BitString.ofFn_ofList (by simp), Bool.eq_iff_iff, decide_eq_true_iff,
      mem_circuitEvalLanguage_evalPrefix]
    rfl
  choose Ek hEk_eval hEk_depth hEk_size hEk_wires using hgate
  let E : Circuit Unbounded.extSignature q Q.size := Circuit.pi Ek
  have hsum_le (f : Fin Q.size → ℕ) (hf : ∀ k, f k ≤ Cb * (q + Q.size + 1) ^ db) :
      ∑ k : Fin Q.size, f k ≤ Cb * (q + Q.size + 1) ^ (db + 1) := by
    calc ∑ k : Fin Q.size, f k
        ≤ Q.size * (Cb * (q + Q.size + 1) ^ db) :=
          (Finset.sum_le_card_nsmul Finset.univ f _ fun k _ => hf k).trans (by simp)
      _ ≤ (q + Q.size + 1) * (Cb * (q + Q.size + 1) ^ db) := Nat.mul_le_mul_right _ (by omega)
      _ = Cb * (q + Q.size + 1) ^ (db + 1) := by rw [pow_succ']; ac_rfl
  have hE_size : E.size ≤ Cb * (q + Q.size + 1) ^ (db + 1) :=
    (Circuit.size_pi Ek).trans_le (hsum_le _ hEk_size)
  have hE_wires : E.totalFanIn ≤ Cb * (q + Q.size + 1) ^ (db + 1) :=
    (Circuit.totalFanIn_pi Ek).trans_le (hsum_le _ hEk_wires)
  refine ⟨E, funext fun x => funext fun k =>
    (congrFun (Circuit.eval_pi Ek x) k).trans (hEk_eval k x), Circuit.depth_pi_le Ek hEk_depth, ?_⟩
  have hpow1 : 1 ≤ (q + Q.size + 1) ^ (db + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hqsz1 : q + Q.size + 1 ≤ (q + Q.size + 1) ^ (db + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero db) _
  have h1 : E.totalFanIn + 1 ≤ (Cb + 1) * (q + Q.size + 1) ^ (db + 1) := by nlinarith
  have h2 : q + E.size + 1 ≤ (Cb + 2) * (q + Q.size + 1) ^ (db + 1) := by nlinarith
  have h3 : E.size + Q.size + 1 ≤ (Cb + 2) * (q + Q.size + 1) ^ (db + 1) := by nlinarith
  calc (Circuit.encCode Unbounded.encExtOp E.code).length
      ≤ 32 * (E.totalFanIn + 1) * (q + E.size + 1) * (E.size + Q.size + 1) :=
        Unbounded.length_encCode_le_of_arity_le E
          (Program.fanInAtMost_iff.1 (Circuit.fanInAtMost_totalFanIn E))
    _ ≤ 32 * ((Cb + 1) * (q + Q.size + 1) ^ (db + 1)) *
          ((Cb + 2) * (q + Q.size + 1) ^ (db + 1)) *
          ((Cb + 2) * (q + Q.size + 1) ^ (db + 1)) := by gcongr
    _ = 32 * (Cb + 1) * (Cb + 2) * (Cb + 2) * (q + Q.size + 1) ^ ((db + 1) * 3) := by
        conv_rhs =>
          rw [show (db + 1) * 3 = (db + 1) + (db + 1) + (db + 1) by omega, pow_add, pow_add]
        ac_rfl

end Cslib.Circuits.Boolean
