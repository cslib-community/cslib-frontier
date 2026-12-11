/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.SplitCompare
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RectMatMul
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.Compile
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.WitnessVerifier
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Exact `#(ACC⁰ ∘ THR)-SAT`, `AND_r`, and `ℤ`-Linear `#SAT`

This module formalizes Williams's exact counting algorithm for constant-depth `ACC⁰ ∘ THR`
circuits and its conjunction and `ℤ`-linear extensions on canonical `Turing.MultiTapeTM`
(`ComputableInO`) and `ACC0Thr.AccThrCircuit` models, backed unconditionally by
`computableInO_rectMatMul`:

1. **Exact native `MultiTapeTM` `#(ACC⁰[m] ∘ THR)-SAT` counter**
   (`splitAccThrSatCount`, `splitAccThrSatCount_eq`, `exists_acc0Thr_sharpSatCounter`):
   uses the depth-4 `AC⁰` integer comparator and `2 ^ r`-output split leaf circuit from
   `ACC0Thr.SplitCompare`, compiles it via `SymAnd.compileMultiSumFixed`, builds the
   `2 ^ h × 2 ^ h` leaf tables via a single-pass batched `radixSortLSB` across all bottom LTF
   gates, evaluates the rectangular matrix product via `computableInO_rectMatMul`, and stream-sums
   `SymCountParam.decodeCount` in deterministic time and space `O(2 ^ (n - c₀ * n ^ δ))`.
2. **`AND_r ∘ (ACC⁰[m] ∘ THR)` `#SAT` and `ℤ`-linear `#SAT`**
   (`AccThrRawSpec`, `encAndAccThrQuery`, `andRawAccThrSpecs`, `IntSumAccThrTerm`,
   `IntSumAccThrInstance`, `exists_andAcc0Thr_sharpSatCounter`,
   `exists_intLinearAcc0Thr_sharpSatCounter`):
   exact `#SAT` for arbitrary conjunctions `AND_r ∘ (ACC⁰[m] ∘ THR)` and exact total-sum evaluation
   for `ℤ`-linear combinations `∑_{x ∈ {0,1}^n} ∑_j w_j C_j(x)` in deterministic time and space
   `O(2 ^ (n - c₀ * n ^ δ))` ([Williams2014Thr], [Williams2018]).

`CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.SAT` derives exact `ACC⁰[m] ∘ THR`-SAT
(`splitAccThrSAT`, `splitSAT_eq_true_iff`, `exists_accThrSAT_decider`) directly from this module.

## Scope note

All counting and total-sum theorems in this module are **unconditional** on native
`Turing.MultiTapeTM`, backed directly by `computableInO_rectMatMul` from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RectMatMul`.

## Main definitions

* `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.satCount`: exact satisfying-assignment count of an
  `ACC0Thr.AccThrCircuit n 1` under modulus `m`.
* `Cslib.Circuits.Boolean.splitAccThrSatCount`: split-branch exact `#(ACC⁰[m] ∘ THR)-SAT` counter
  parameterized by an exact rectangular integer matrix multiplier.
* `Cslib.Circuits.Boolean.AccThrRawSpec`, `Cslib.Circuits.Boolean.encAccThrRawSpec`,
  `Cslib.Circuits.Boolean.encAndAccThrQuery`, `Cslib.Circuits.Boolean.andCountAccThr`,
  `Cslib.Circuits.Boolean.andRawAccThrSpecs`: serialized `ACC0Thr.AccThrCircuit` specifications and
  conjunction compiler.
* `Cslib.Circuits.Boolean.IntSumAccThrTerm`, `Cslib.Circuits.Boolean.encIntSumAccThrTerm`,
  `Cslib.Circuits.Boolean.IntSumAccThrInstance`, `Cslib.Circuits.Boolean.encIntSumAccThrInstance`:
  `ℤ`-linear combinations of serialized `ACC0Thr.AccThrCircuit`s and their total sum.

## Main results

* `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.satCount_eq_sum`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.satCount_le_two_pow`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.satCount_ne_zero_iff`: basic `satCount`
  properties.
* `Cslib.Circuits.Boolean.splitAccThrSatCount_eq`: exact functional correctness of
  `splitAccThrSatCount`.
* `Cslib.Circuits.Boolean.exists_acc0Thr_sharpSatCounter`: unconditional native `MultiTapeTM`
  `O(2 ^ (n - c₀ * n ^ δ))` exact `#(ACC⁰[m] ∘ THR)-SAT` counter ([Williams2014Thr]).
* `Cslib.Circuits.Boolean.exists_andAcc0Thr_sharpSatCounter`: unconditional native `MultiTapeTM`
  `O(2 ^ (n - c₀ * n ^ δ))` exact `#(AND_r ∘ (ACC⁰[m] ∘ THR))-SAT` counter.
* `Cslib.Circuits.Boolean.exists_intLinearAcc0Thr_sharpSatCounter`: unconditional native
  `MultiTapeTM` `O(2 ^ (n - c₀ * n ^ δ))` exact total-sum evaluator for `ℤ`-linear combinations of
  `ACC⁰[m] ∘ THR` circuits ([Williams2018]).

## References

* [R. Beigel, J. Tarui, *On ACC*][BeigelTarui1994]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
* [R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*]
  [Williams2014Thr]
* [R. Williams, *Limits on Representing Boolean Functions by Linear Combinations of Simple
  Functions*][Williams2018]
* [S. Žák, *A Turing Machine Time Hierarchy*][Zak1983]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Filter Cslib.Circuits Turing.MultiTapeTM

/-! ### Section 1: Exact Native `MultiTapeTM` `#(ACC⁰[m] ∘ THR)-SAT` Counter -/

namespace ACC0Thr.AccThrCircuit

/-- Exact count of satisfying inputs `x : BitString n` of `C : AccThrCircuit n 1` under
modulus `m`. -/
@[expose] def satCount {n : ℕ} (m : ℕ) (C : AccThrCircuit n 1) : ℕ :=
  (Finset.univ.filter fun x : BitString n => C.eval m x 0 = true).card

/-- `satCount` written as the sum of `(C.eval m x 0).toNat` over all `x : BitString n`. -/
theorem satCount_eq_sum {n : ℕ} (m : ℕ) (C : AccThrCircuit n 1) :
    C.satCount m = ∑ x : BitString n, (C.eval m x 0).toNat := by
  rw [satCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases C.eval m x 0 <;> rfl

/-- `C.satCount m ≤ 2 ^ n`. -/
theorem satCount_le_two_pow {n : ℕ} (m : ℕ) (C : AccThrCircuit n 1) :
    C.satCount m ≤ 2 ^ n :=
  (Finset.card_filter_le Finset.univ _).trans_eq
    (by simp only [Finset.card_univ, BitString, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin])

/-- `C.satCount m ≠ 0` iff `C` is satisfiable. -/
theorem satCount_ne_zero_iff {n : ℕ} (m : ℕ) (C : AccThrCircuit n 1) :
    C.satCount m ≠ 0 ↔ ∃ x : BitString n, C.eval m x 0 = true := by
  simp only [satCount, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_forall,
    Finset.mem_univ, true_implies, not_not]

/-- Exact sum of outputs of `splitMultiLeafCircuit` equals the exact `γ`-slice satisfying count. -/
private theorem sumEval_splitMultiLeafCircuit {h r : ℕ} (C : AccThrCircuit (h + h + r) 1)
    (m : ℕ) (x y : BitString h) :
    (SymAnd.MultiOutACC0.mk _ (2 ^ r) C.splitMultiLeafCircuit).sumEval m
        (Fin.append (C.splitLeftLeaves x) (C.splitRightLeaves y)) =
      ∑ γ : BitString r, (C.eval m (Fin.append (Fin.append x y) γ) 0).toNat := by
  dsimp only [SymAnd.MultiOutACC0.sumEval]
  refine (Finset.sum_congr rfl fun idx _ => by
    rw [eval_splitMultiLeafCircuit C m x y idx]).trans ?_
  exact Fintype.sum_equiv (BitString.equivFin r).symm _ _ fun _ => rfl

end ACC0Thr.AccThrCircuit

section SharpSatInternals


open Turing.MultiTapeTM.ComputableInPolyTime

/-! #### Section 1A: Shared split parameters, encoding unpackers, and arithmetic helpers -/

private theorem nthRoot_le_self_acc {r : ℕ} (hr : 0 < r) (n : ℕ) : Nat.nthRoot r n ≤ n := by
  have hp : (Nat.nthRoot r n) ^ r ≤ n := (Nat.le_nthRoot_iff hr.ne').1 le_rfl
  exact (Nat.le_self_pow hr.ne' _).trans hp

private theorem nthRoot_anti_acc {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) (n : ℕ) :
    Nat.nthRoot r₂ n ≤ Nat.nthRoot r₁ n := by
  by_cases h0 : Nat.nthRoot r₂ n = 0
  · omega
  · rw [Nat.le_nthRoot_iff hr₁.ne']
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) hle).trans
      ((Nat.le_nthRoot_iff (lt_of_lt_of_le hr₁ hle).ne').1 le_rfl)

private def castAccThr {n₁ n₂ o : ℕ} (heq : n₁ = n₂) (C : ACC0Thr.AccThrCircuit n₁ o) :
    ACC0Thr.AccThrCircuit n₂ o :=
  heq ▸ C

private theorem castAccThr_thr {n₁ n₂ o : ℕ} (heq : n₁ = n₂) (C : ACC0Thr.AccThrCircuit n₁ o) :
    (castAccThr heq C).thr = C.thr := by subst heq; rfl

private theorem castAccThr_top_depth {n₁ n₂ o : ℕ} (heq : n₁ = n₂)
    (C : ACC0Thr.AccThrCircuit n₁ o) :
    (castAccThr heq C).top.depth = C.top.depth := by subst heq; rfl

private theorem castAccThr_top_size {n₁ n₂ o : ℕ} (heq : n₁ = n₂) (C : ACC0Thr.AccThrCircuit n₁ o) :
    (castAccThr heq C).top.size = C.top.size := by subst heq; rfl

private theorem castAccThr_top_code {n₁ n₂ o : ℕ} (heq : n₁ = n₂) (C : ACC0Thr.AccThrCircuit n₁ o) :
    (castAccThr heq C).top.code = C.top.code := by subst heq; rfl

private theorem castAccThr_satCount (m : ℕ) {n₁ n₂ : ℕ} (heq : n₁ = n₂)
    (C : ACC0Thr.AccThrCircuit n₁ 1) :
    (castAccThr heq C).satCount m = C.satCount m := by subst heq; rfl

private theorem encAccThr_unpack_poly :
    ComputableInPolyTime
      (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 =>
        (c.1, (c.2.thr, (c.1 + c.2.thr.length, c.2.top.code))))
      (ACC0Thr.AccThrCircuit.encAccThr 1)
      (encProd encUnary
        (encProd (encList encIntLTFCode)
          (encProd encUnary (Circuit.encCode Unbounded.encExtOp)))) :=
  of_eq fun _ => rfl

private theorem encAccThr_arity_poly :
    ComputableInPolyTime (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 => c.1)
      (ACC0Thr.AccThrCircuit.encAccThr 1) encUnary :=
  encAccThr_unpack_poly.fst'

private theorem encAccThr_thr_poly :
    ComputableInPolyTime (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 => c.2.thr)
      (ACC0Thr.AccThrCircuit.encAccThr 1) (encList encIntLTFCode) :=
  encAccThr_unpack_poly.snd'.fst'

private theorem encAccThr_topCode_poly :
    ComputableInPolyTime (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 => c.2.top.code)
      (ACC0Thr.AccThrCircuit.encAccThr 1) (Circuit.encCode Unbounded.encExtOp) :=
  encAccThr_unpack_poly.snd'.snd'.snd'

private theorem thr_len_le_encAccThr (c : Σ n, ACC0Thr.AccThrCircuit n 1) :
    c.2.thr.length ≤ (ACC0Thr.AccThrCircuit.encAccThr 1 c).length ∧
    (encList encIntLTFCode c.2.thr).length ≤ (ACC0Thr.AccThrCircuit.encAccThr 1 c).length ∧
    c.1 ≤ (ACC0Thr.AccThrCircuit.encAccThr 1 c).length ∧
    c.2.top.size ≤ (ACC0Thr.AccThrCircuit.encAccThr 1 c).length := by
  rw [ACC0Thr.AccThrCircuit.encAccThr_apply, length_encProd, length_encProd, encUnary_apply,
    List.length_replicate]
  dsimp only
  have h1 : c.2.thr.length ≤ (encList encIntLTFCode c.2.thr).length :=
    length_le_length_encList encIntLTFCode c.2.thr
  have h2 : c.2.top.size ≤ (Unbounded.encExtCircuit 1 ⟨c.1 + c.2.thr.length, c.2.top⟩).length := by
    rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply, length_encProd, Circuit.encCode,
      length_encProd]
    dsimp only
    have hgl := length_le_length_encList (Circuit.encGate Unbounded.encExtOp) c.2.top.code.1
    rw [Circuit.length_code_fst] at hgl
    omega
  omega

private theorem computableInPolyTime_splitH_unary (p_root : ℕ) (_hp : 0 < p_root) :
    ComputableInPolyTime (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 => splitH p_root c.1)
      (ACC0Thr.AccThrCircuit.encAccThr 1) encUnary := by
  have hn_u := encAccThr_arity_poly
  have hn_b := unary_to_binary.comp hn_u
  have hrt := binary_nthRoot' (const p_root) hn_b
  have hdiff_u := binary_to_unary_bounded (binary_sub' hn_b hrt) hn_u fun _ => Nat.sub_le _ _
  exact (unary_div_const 2).comp hdiff_u

private theorem computableInPolyTime_splitR_unary (p_root : ℕ) (hp : 0 < p_root) :
    ComputableInPolyTime (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 => splitR p_root c.1)
      (ACC0Thr.AccThrCircuit.encAccThr 1) encUnary := by
  have hh := computableInPolyTime_splitH_unary p_root hp
  have h2h := unary_add.comp (hh.prod hh)
  exact (unary_sub.comp (encAccThr_arity_poly.prod h2h)).of_enc_eq fun c =>
    congrArg encUnary (by dsimp only [Function.comp_apply, splitR]; omega)

private theorem splitR_le_len_encAccThr (p_root : ℕ) (c : Σ n, ACC0Thr.AccThrCircuit n 1) :
    splitR p_root c.1 ≤ (ACC0Thr.AccThrCircuit.encAccThr 1 c).length := by
  have h1 := (thr_len_le_encAccThr c).2.2.1
  dsimp only [splitR]; omega

private theorem size_add_le_acc (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le]
  have ha : a < 2 ^ max a.size b.size :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ max a.size b.size :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [pow_succ]; omega

private theorem size_mul_le_acc (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

private theorem decodeCount_le_acc (p : SymAnd.SymCountParam) (z : ℕ) :
    p.decodeCount z ≤ z + 1 := by
  dsimp only [SymAnd.SymCountParam.decodeCount]
  have hmod : SymAnd.SymOutParam.nestedMod p.mods z ≤ z := by
    dsimp only [SymAnd.SymOutParam.nestedMod]
    induction p.mods with
    | nil => exact le_rfl
    | cons M ms ih => exact (Nat.mod_le _ M).trans ih
  have hpow : 2 ^ (p.seedBits - 1) ≤ 2 ^ p.seedBits :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hpos : 0 < 2 ^ p.seedBits := Nat.two_pow_pos _
  have hle : SymAnd.SymOutParam.nestedMod p.mods z + 2 ^ (p.seedBits - 1) ≤
      (z + 1) * 2 ^ p.seedBits := by
    have hz : z ≤ z * 2 ^ p.seedBits := Nat.le_mul_of_pos_right z hpos
    rw [Nat.add_mul, one_mul]
    omega
  exact (Nat.div_le_div_right hle).trans_eq (Nat.mul_div_cancel _ hpos)

private theorem length_encSymCountParam_le_acc (p : SymAnd.SymCountParam) {B : ℕ}
    (hB : ∀ M ∈ p.mods, M.size ≤ B) :
    (SymAnd.encSymCountParam p).length ≤ 2 * p.seedBits + p.mods.length * (2 * B + 1) + 1 := by
  rw [SymAnd.encSymCountParam_apply, length_encProd]
  dsimp only
  have hs : (encUnary p.seedBits).length = p.seedBits := by simp [encUnary_apply]
  have hmods := length_encList_le encNat p.mods (b := B) fun M hM => by
    rw [encNat_apply]
    simpa only [Nat.size_eq_bits_len] using hB M hM
  omega

/-! #### Section 1B: `ComputableInO` builder for `splitMultiLeafOf` -/

private theorem computableInPolyTime_extAnd :
    ComputableInPolyTime (fun m : ℕ => (Unbounded.ExtOp.ac (.and m) : Unbounded.ExtOp))
      encUnary Unbounded.encExtOp :=
  of_enc_eq (f := fun m : ℕ => 3 * m + 1) (by fun_prop) fun _ => rfl

private theorem computableInPolyTime_code_oneGate_var {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {op : α → Unbounded.ExtOp}
    {args : (a : α) → Fin (Unbounded.extSignature.Arity (op a)) → Fin (n a)}
    (hn : ComputableInPolyTime n enc encNat)
    (hop : ComputableInPolyTime op enc Unbounded.encExtOp)
    (harity : ComputableInPolyTime (fun a => Unbounded.extSignature.Arity (op a)) enc encUnary)
    (hargs : ComputableInPolyTime
      (fun q : Σ a : α, Fin (Unbounded.extSignature.Arity (op a)) => (args q.1 q.2).val)
      (Circuit.encWithFinUnary enc (fun a => Unbounded.extSignature.Arity (op a))) encNat) :
    ComputableInPolyTime
      (fun a => (Circuit.oneGate (σ := Unbounded.extSignature) (op a) (args a)).code)
      enc (Circuit.encCode Unbounded.encExtOp) := by
  have h1 := ((hop.prod (Circuit.computableInPolyTime_ofFn_unary
    (f := fun a j => (args a j).val) harity hargs)).cons'
    (const [])).prod (hn.cons' (const []))
  exact h1.of_enc_eq fun a => congrArg (Circuit.encCode Unbounded.encExtOp)
    (Circuit.code_oneGate (σ := Unbounded.extSignature) (op a) (args a)).symm

private theorem computableInPolyTime_code_geCircuit :
    ComputableInPolyTime (fun W : ℕ => (geCircuit W).code)
      encUnary (Circuit.encCode Unbounded.encExtOp) := by
  let encW := encUnary
  have hW_u : ComputableInPolyTime (fun W : ℕ => W) encW encUnary := id'
  have hW_b : ComputableInPolyTime (fun W : ℕ => W) encW encNat := unary_to_binary
  have h2W_u : ComputableInPolyTime (fun W : ℕ => W + W) encW encUnary :=
    unary_add' hW_u hW_u
  have h2W_b : ComputableInPolyTime (fun W : ℕ => W + W) encW encNat :=
    binary_add' hW_b hW_b
  have h4W_b : ComputableInPolyTime (fun W : ℕ => (W + W) + (W + W)) encW encNat :=
    binary_add' h2W_b h2W_b
  have h1W_u : ComputableInPolyTime (fun W : ℕ => 1 + W) encW encUnary :=
    unary_add' (const 1) hW_u
  have h1W_b : ComputableInPolyTime (fun W : ℕ => 1 + W) encW encNat :=
    binary_add' (const 1) hW_b
  have hL1 : ComputableInPolyTime (fun W : ℕ => (geLayer1 W).code)
      encW (Circuit.encCode Unbounded.encExtOp) := by
    refine Circuit.computableInPolyTime_code_append h2W_b
      (Circuit.computableInPolyTime_code_wiring h2W_u
        (Circuit.computableInPolyTime_withFinUnary_val_binary id')) ?_
    refine Circuit.computableInPolyTime_code_pi h2W_b h2W_u ?_
    refine Circuit.computableInPolyTime_code_oneGate (σ := Unbounded.extSignature) (.ac .not)
      (h2W_b.comp (Circuit.computableInPolyTime_withFinUnary_fst id')) fun _ =>
      Circuit.computableInPolyTime_withFinUnary_val_binary id'
  have hL2 : ComputableInPolyTime (fun W : ℕ => (geLayer2 W).code)
      encW (Circuit.encCode Unbounded.encExtOp) := by
    have hkeep : ComputableInPolyTime
        (fun q : Σ W : ℕ, Fin (W + W) =>
          (Fin.addCases (m := q.1) (n := q.1)
            (motive := fun _ => Fin ((q.1 + q.1) + (q.1 + q.1)))
            (fun j : Fin q.1 => Fin.castAdd (q.1 + q.1) (Fin.castAdd q.1 j))
            (fun j : Fin q.1 => Fin.natAdd (q.1 + q.1) (Fin.natAdd q.1 j)) q.2).val)
        (Circuit.encWithFinUnary encW fun W => W + W) encNat := by
      have hW' := unary_to_binary.comp
        (Circuit.computableInPolyTime_withFinUnary_fst (k := fun W => W + W) id')
      have hi' := Circuit.computableInPolyTime_withFinUnary_val_binary (enc := encW)
        (k := fun W => W + W) id'
      have hcond := binary_lt' hi' hW'
      have hbr := binary_add' (binary_add' hW' hW') hi'
      refine (hcond.ite hi' hbr).of_enc_eq fun ⟨W, p⟩ => congrArg encNat ?_
      cases p using Fin.addCases with
      | left j =>
        have hj : j.val < W := j.isLt
        dsimp only [Function.comp_apply]
        simp [hj]
      | right j =>
        have hj : ¬ W + j.val < W := by omega
        dsimp only [Function.comp_apply]
        simp only [Fin.addCases_right, Fin.val_natAdd, hj, decide_false, Bool.false_eq_true,
          ↓reduceIte]
    have hpairOr
        (f₁ f₂ : (W : ℕ) → Fin W → Fin ((W + W) + (W + W)))
        (hf₁ : ComputableInPolyTime (fun p : Σ W : ℕ, Fin W => (f₁ p.1 p.2).val)
          (Circuit.encWithFinUnary encW id) encNat)
        (hf₂ : ComputableInPolyTime (fun p : Σ W : ℕ, Fin W => (f₂ p.1 p.2).val)
          (Circuit.encWithFinUnary encW id) encNat) :
        ComputableInPolyTime
          (fun W : ℕ => (Circuit.pi fun j : Fin W =>
            Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2))
              (Fin.cases (f₁ W j) fun _ => f₂ W j)).code)
          encW (Circuit.encCode Unbounded.encExtOp) := by
      refine Circuit.computableInPolyTime_code_pi h4W_b hW_u ?_
      refine Circuit.computableInPolyTime_code_oneGate (σ := Unbounded.extSignature) (.ac (.or 2))
        (h4W_b.comp (Circuit.computableInPolyTime_withFinUnary_fst id')) fun p => ?_
      refine Fin.cases ?_ (fun _ => ?_) p
      · exact hf₁.of_enc_eq fun ⟨W, j⟩ => congrArg encNat (by simp [Fin.cases_zero])
      · exact hf₂.of_enc_eq fun ⟨W, j⟩ => congrArg encNat (by simp [Fin.cases_succ])
    have hW' := unary_to_binary.comp
      (Circuit.computableInPolyTime_withFinUnary_fst (k := fun W => W) id')
    have hj' := Circuit.computableInPolyTime_withFinUnary_val_binary (enc := encW)
      (k := fun W => W) id'
    have himp1 := hpairOr
      (fun W j => Fin.castAdd (W + W) (Fin.castAdd W j))
      (fun W j => Fin.natAdd (W + W) (Fin.natAdd W j))
      (hj'.of_enc_eq fun _ => rfl)
      ((binary_add' (binary_add' (binary_add' hW' hW') hW') hj').of_enc_eq fun ⟨W, j⟩ =>
        congrArg encNat (by simp; omega))
    have himp2 := hpairOr
      (fun W j => Fin.natAdd (W + W) (Fin.castAdd W j))
      (fun W j => Fin.castAdd (W + W) (Fin.natAdd W j))
      ((binary_add' (binary_add' hW' hW') hj').of_enc_eq fun ⟨W, j⟩ =>
        congrArg encNat (by simp; omega))
      ((binary_add' hW' hj').of_enc_eq fun ⟨W, j⟩ =>
        congrArg encNat (by simp; omega))
    exact Circuit.computableInPolyTime_code_append h4W_b
      (Circuit.computableInPolyTime_code_wiring h2W_u hkeep)
      (Circuit.computableInPolyTime_code_append h4W_b himp1 himp2)
  have hL3 : ComputableInPolyTime (fun W : ℕ => (geLayer3 W).code)
      encW (Circuit.encCode Unbounded.encExtOp) := by
    have hall : ComputableInPolyTime
        (fun W : ℕ => (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and (W + W)))
          (Fin.natAdd (W + W))).code)
        encW (Circuit.encCode Unbounded.encExtOp) := by
      refine computableInPolyTime_code_oneGate_var h4W_b
        (computableInPolyTime_extAnd.comp h2W_u) h2W_u ?_
      have hW' := unary_to_binary.comp
        (Circuit.computableInPolyTime_withFinUnary_fst (k := fun W => W + W) id')
      have hp' := Circuit.computableInPolyTime_withFinUnary_val_binary (enc := encW)
        (k := fun W => W + W) id'
      exact (binary_add' (binary_add' hW' hW') hp').of_enc_eq fun _ => rfl
    have hgt : ComputableInPolyTime
        (fun W : ℕ => (Circuit.pi fun i : Fin W =>
          Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and (2 + 2 * (W - 1 - i.val))))
            (geGtArgs W i)).code)
        encW (Circuit.encCode Unbounded.encExtOp) := by
      refine Circuit.computableInPolyTime_code_pi h4W_b hW_u ?_
      let encWi := Circuit.encWithFinUnary encW fun W => W
      have hWi_W : ComputableInPolyTime (fun q : Σ W : ℕ, Fin W => q.1) encWi encUnary :=
        Circuit.computableInPolyTime_withFinUnary_fst id'
      have hWi_i : ComputableInPolyTime (fun q : Σ W : ℕ, Fin W => q.2.val) encWi encUnary :=
        Circuit.computableInPolyTime_withFinUnary_val id'
      have hrem_u : ComputableInPolyTime (fun q : Σ W : ℕ, Fin W => q.1 - 1 - q.2.val)
          encWi encUnary :=
        unary_sub.comp ((unary_sub.comp (hWi_W.prod (const 1))).prod hWi_i)
      have har_u : ComputableInPolyTime (fun q : Σ W : ℕ, Fin W => 2 + 2 * (q.1 - 1 - q.2.val))
          encWi encUnary :=
        (unary_add' (const 2) (unary_add' hrem_u hrem_u)).of_enc_eq fun q =>
          congrArg encUnary (by omega)
      refine computableInPolyTime_code_oneGate_var
        (h4W_b.comp hWi_W) (computableInPolyTime_extAnd.comp har_u) har_u ?_
      have hfst := Circuit.computableInPolyTime_withFinUnary_fst (enc := encWi)
        (k := fun q : Σ W : ℕ, Fin W => 2 + 2 * (q.1 - 1 - q.2.val)) id'
      have hWb := unary_to_binary.comp (hWi_W.comp hfst)
      have hib := unary_to_binary.comp (hWi_i.comp hfst)
      have hremb := unary_to_binary.comp (hrem_u.comp hfst)
      have hpb := Circuit.computableInPolyTime_withFinUnary_val_binary (enc := encWi)
        (k := fun q : Σ W : ℕ, Fin W => 2 + 2 * (q.1 - 1 - q.2.val)) id'
      have h2W := binary_add' hWb hWb
      have h3W := binary_add' h2W hWb
      have hqb := binary_sub' hpb (const 2)
      have hbr0 := hib
      have hbr1 := binary_add' hWb hib
      have hbr2 := binary_add' h2W (binary_add' (binary_add' hib (const 1)) hqb)
      have hbr3 := binary_add' h3W (binary_add' (binary_add' hib (const 1)) (binary_sub' hqb hremb))
      have heval := (decide_eq' hpb (const 0)).ite hbr0
        ((decide_eq' hpb (const 1)).ite hbr1 ((binary_lt' hqb hremb).ite hbr2 hbr3))
      refine heval.of_enc_eq fun ⟨⟨W, i⟩, p⟩ => congrArg encNat ?_
      dsimp only [geGtArgs, Function.comp_apply]
      by_cases h0 : p.val = 0
      · simp [h0]
      · by_cases h1 : p.val = 1
        · simp [h1]; omega
        · by_cases hq : p.val - 2 < W - 1 - i.val
          · simp only [h0, h1, hq, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
              ↓reduceDIte, Fin.val_natAdd, Fin.val_castAdd]
          · simp only [h0, h1, hq, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
              Fin.val_natAdd]
            omega
    exact Circuit.computableInPolyTime_code_append h4W_b hall hgt
  have hL4 : ComputableInPolyTime (fun W : ℕ => (geLayer4 W).code)
      encW (Circuit.encCode Unbounded.encExtOp) := by
    refine computableInPolyTime_code_oneGate_var h1W_b
      (Unbounded.computableInPolyTime_extOr.comp h1W_u) h1W_u ?_
    exact Circuit.computableInPolyTime_withFinUnary_val_binary id'
  exact Circuit.computableInPolyTime_code_comp h2W_b hL4
    (Circuit.computableInPolyTime_code_comp h2W_b hL3
      (Circuit.computableInPolyTime_code_comp h2W_b hL2 hL1))

/-- Multi-output leaf circuit wrapper for `c : Σ n, ACC0Thr.AccThrCircuit n 1` at root `p_root`. -/
private def splitMultiLeafOf (p_root : ℕ) (c : Σ n, ACC0Thr.AccThrCircuit n 1) :
    SymAnd.MultiOutACC0 :=
  ⟨_, 2 ^ splitR p_root c.1,
    (castAccThr (splitH_add_splitR p_root c.1).symm c.2).splitMultiLeafCircuit⟩

private theorem computableInO_splitMultiLeafOf (p_root : ℕ) (hp : 0 < p_root) :
    ∃ C, ComputableInO (splitMultiLeafOf p_root) (ACC0Thr.AccThrCircuit.encAccThr 1)
      SymAnd.encMultiOutACC0
      (fun c => ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 2 ^ splitR p_root c.1 + 1) ^ C)
      (fun c =>
        ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 2 ^ splitR p_root c.1 + 1) ^ C) := by
  have hr_b : ComputableInPolyTime (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 => splitR p_root c.1)
      (ACC0Thr.AccThrCircuit.encAccThr 1) encNat :=
    unary_to_binary.comp (computableInPolyTime_splitR_unary p_root hp)
  obtain ⟨dr, _, hrDeg⟩ := hr_b.exists_degree
  have h2rO : ComputableInO (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 => 2 ^ splitR p_root c.1)
      (ACC0Thr.AccThrCircuit.encAccThr 1) encUnary _ _ :=
    SymAnd.computableInO_pow2_unary.comp hrDeg.inO
  have hpairO : ComputableInO
      (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 => (c, 2 ^ splitR p_root c.1))
      (ACC0Thr.AccThrCircuit.encAccThr 1)
      (encProd (ACC0Thr.AccThrCircuit.encAccThr 1) encUnary) _ _ :=
    (ComputableInO.id' (encMid := ACC0Thr.AccThrCircuit.encAccThr 1)).prod h2rO
  let Q := (Σ n, ACC0Thr.AccThrCircuit n 1) × ℕ
  let encQ : Q ↪ List Bool := encProd (ACC0Thr.AccThrCircuit.encAccThr 1) encUnary
  have hq1 : ComputableInPolyTime (fun q : Q => q.1) encQ (ACC0Thr.AccThrCircuit.encAccThr 1) :=
    fst _ _
  have hR2_u : ComputableInPolyTime (fun q : Q => q.2) encQ encUnary := snd _ _
  have hR2_b : ComputableInPolyTime (fun q : Q => q.2) encQ encNat := unary_to_binary.comp hR2_u
  have hh_u : ComputableInPolyTime (fun q : Q => splitH p_root q.1.1) encQ encUnary :=
    (computableInPolyTime_splitH_unary p_root hp).comp hq1
  have hr_u : ComputableInPolyTime (fun q : Q => splitR p_root q.1.1) encQ encUnary :=
    (computableInPolyTime_splitR_unary p_root hp).comp hq1
  have hk_u : ComputableInPolyTime
      (fun q : Q => (castAccThr (splitH_add_splitR p_root q.1.1).symm q.1.2).thr.length)
      encQ encUnary :=
    ((length_list encIntLTFCode).comp (encAccThr_thr_poly.comp hq1)).of_enc_eq fun q =>
      congrArg encUnary (by dsimp only [Function.comp_apply]; rw [castAccThr_thr])
  have hh_b := unary_to_binary.comp hh_u
  have hk_b := unary_to_binary.comp hk_u
  have hh1_u := unary_add' hh_u (const 1)
  have hh1_b := binary_add' hh_b (const 1)
  have hkh1_u := unary_mul' hk_u hh1_u
  have hkh1_b := binary_mul' hk_b hh1_b
  have hL_u := unary_add' hh_u hkh1_u
  have hL_b := binary_add' hh_b hkh1_b
  have hR_u := unary_add' hh_u (unary_mul' hR2_u hkh1_u)
  have hR_b := binary_add' hh_b (binary_mul' hR2_b hkh1_b)
  have hNin_u : ComputableInPolyTime
      (fun q : Q => ACC0Thr.AccThrCircuit.splitLeafIn (splitH p_root q.1.1)
        (castAccThr (splitH_add_splitR p_root q.1.1).symm q.1.2).thr.length q.2)
      encQ encUnary := unary_add' hL_u hR_u
  have hNin_b : ComputableInPolyTime
      (fun q : Q => ACC0Thr.AccThrCircuit.splitLeafIn (splitH p_root q.1.1)
        (castAccThr (splitH_add_splitR p_root q.1.1).symm q.1.2).thr.length q.2)
      encQ encNat := binary_add' hL_b hR_b
  have htopCode : ComputableInPolyTime
      (fun q : Q =>
        (castAccThr (splitH_add_splitR p_root q.1.1).symm q.1.2).top.code)
      encQ (Circuit.encCode Unbounded.encExtOp) :=
    (encAccThr_topCode_poly.comp hq1).of_enc_eq fun q =>
      congrArg (Circuit.encCode Unbounded.encExtOp) (castAccThr_top_code _ _)
  have hbuild_code : ComputableInPolyTime
      (fun q : Q =>
        (ACC0Thr.AccThrCircuit.splitMultiLeafTyped (splitH p_root q.1.1) (splitR p_root q.1.1)
          (castAccThr (splitH_add_splitR p_root q.1.1).symm q.1.2).thr.length q.2
          (castAccThr (splitH_add_splitR p_root q.1.1).symm q.1.2).top).code)
      encQ (Circuit.encCode Unbounded.encExtOp) := by
    refine Circuit.computableInPolyTime_code_pi hNin_b hR2_u ?_
    let encQi := Circuit.encWithFinUnary encQ fun q : Q => q.2
    have hqF : ComputableInPolyTime (fun p : Σ q : Q, Fin q.2 => p.1) encQi encQ :=
      Circuit.computableInPolyTime_withFinUnary_fst id'
    have hidx_b : ComputableInPolyTime (fun p : Σ q : Q, Fin q.2 => p.2.val) encQi encNat :=
      Circuit.computableInPolyTime_withFinUnary_val_binary id'
    have hNin_i := hNin_b.comp hqF
    have hL_i := hL_b.comp hqF
    have hh_iu := hh_u.comp hqF
    have hh_ib := hh_b.comp hqF
    have hr_iu := hr_u.comp hqF
    have hk_iu := hk_u.comp hqF
    have hh1_iu := hh1_u.comp hqF
    have hh1_ib := hh1_b.comp hqF
    have hkh1_ib := hkh1_b.comp hqF
    refine Circuit.computableInPolyTime_code_comp hNin_i (htopCode.comp hqF) ?_
    have hxW : ComputableInPolyTime
        (fun p : Σ q : Q, Fin q.2 =>
          (Circuit.wiring Unbounded.extSignature fun i : Fin (splitH p_root p.1.1.1) =>
            Fin.castAdd (splitH p_root p.1.1.1 + p.1.2 *
                ((castAccThr (splitH_add_splitR p_root p.1.1.1).symm p.1.1.2).thr.length *
                  (splitH p_root p.1.1.1 + 1)))
              (Fin.castAdd
                ((castAccThr (splitH_add_splitR p_root p.1.1.1).symm p.1.1.2).thr.length *
                  (splitH p_root p.1.1.1 + 1)) i)).code)
        encQi (Circuit.encCode Unbounded.encExtOp) :=
      Circuit.computableInPolyTime_code_wiring hh_iu
        (Circuit.computableInPolyTime_withFinUnary_val_binary id')
    have hyW : ComputableInPolyTime
        (fun p : Σ q : Q, Fin q.2 =>
          (Circuit.wiring Unbounded.extSignature fun i : Fin (splitH p_root p.1.1.1) =>
            Fin.natAdd (splitH p_root p.1.1.1 +
                (castAccThr (splitH_add_splitR p_root p.1.1.1).symm p.1.1.2).thr.length *
                  (splitH p_root p.1.1.1 + 1))
              (Fin.castAdd (p.1.2 *
                ((castAccThr (splitH_add_splitR p_root p.1.1.1).symm p.1.1.2).thr.length *
                  (splitH p_root p.1.1.1 + 1))) i)).code)
        encQi (Circuit.encCode Unbounded.encExtOp) :=
      Circuit.computableInPolyTime_code_wiring hh_iu
        ((binary_add' (hL_i.comp (Circuit.computableInPolyTime_withFinUnary_fst id'))
          (Circuit.computableInPolyTime_withFinUnary_val_binary id')).of_enc_eq fun _ => rfl)
    have hγC : ComputableInPolyTime
        (fun p : Σ q : Q, Fin q.2 =>
          (ACC0Thr.AccThrCircuit.splitGammaCircuit (splitH p_root p.1.1.1) (splitR p_root p.1.1.1)
            (castAccThr (splitH_add_splitR p_root p.1.1.1).symm p.1.1.2).thr.length p.1.2 p.2).code)
        encQi (Circuit.encCode Unbounded.encExtOp) := by
      have hconstP : ComputableInPolyTime
          (fun p : Σ q : Q, Fin q.2 =>
            ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 0)) Fin.elim0).append
              (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 0)) Fin.elim0)).code)
          encQi (Circuit.encCode Unbounded.encExtOp) :=
        Circuit.computableInPolyTime_code_append hNin_i
          (Circuit.computableInPolyTime_code_oneGate (σ := Unbounded.extSignature)
            (.ac (.or 0)) hNin_i fun j => j.elim0)
          (Circuit.computableInPolyTime_code_oneGate (σ := Unbounded.extSignature)
            (.ac (.and 0)) hNin_i fun j => j.elim0)
      refine Circuit.computableInPolyTime_code_comp hNin_i ?_ hconstP
      refine Circuit.computableInPolyTime_code_wiring hr_iu ?_
      have hidx_f := hidx_b.comp
        (Circuit.computableInPolyTime_withFinUnary_fst (enc := encQi)
          (k := fun p : Σ q : Q, Fin q.2 => splitR p_root p.1.1.1) id')
      have hi_f := Circuit.computableInPolyTime_withFinUnary_val_binary (enc := encQi)
        (k := fun p : Σ q : Q, Fin q.2 => splitR p_root p.1.1.1) id'
      have hbit := decide_eq' (binary_and' (binary_shiftRight' hidx_f hi_f) (const 1)) (const 1)
      refine (hbit.ite (const 1) (const 0)).of_enc_eq fun ⟨⟨q, idx⟩, i⟩ => congrArg encNat ?_
      have htb : idx.val.testBit i.val = decide ((idx.val >>> i.val &&& 1) = 1) := by
        rw [Nat.testBit, Nat.and_one_is_mod]
        rcases Nat.mod_two_eq_zero_or_one (idx.val >>> i.val) with h | h <;> simp [h]
      dsimp only [Function.comp_apply]
      rw [htb]
      split_ifs <;> rfl
    have hcmpC : ComputableInPolyTime
        (fun p : Σ q : Q, Fin q.2 =>
          (Circuit.pi fun j :
            Fin (castAccThr (splitH_add_splitR p_root p.1.1.1).symm p.1.1.2).thr.length =>
            ACC0Thr.AccThrCircuit.splitCmpGate (splitH p_root p.1.1.1)
              (castAccThr (splitH_add_splitR p_root p.1.1.1).symm p.1.1.2).thr.length
              p.1.2 p.2 j).code)
        encQi (Circuit.encCode Unbounded.encExtOp) := by
      refine Circuit.computableInPolyTime_code_pi hNin_i hk_iu ?_
      let encQij := Circuit.encWithFinUnary encQi fun p : Σ q : Q, Fin q.2 =>
        (castAccThr (splitH_add_splitR p_root p.1.1.1).symm p.1.1.2).thr.length
      have hpF : ComputableInPolyTime
          (fun r : Σ p : Σ q : Q, Fin q.2,
            Fin (castAccThr (splitH_add_splitR p_root p.1.1.1).symm p.1.1.2).thr.length => r.1)
          encQij encQi :=
        Circuit.computableInPolyTime_withFinUnary_fst id'
      have hj_b := Circuit.computableInPolyTime_withFinUnary_val_binary (enc := encQi)
        (k := fun p : Σ q : Q, Fin q.2 =>
          (castAccThr (splitH_add_splitR p_root p.1.1.1).symm p.1.1.2).thr.length) id'
      refine Circuit.computableInPolyTime_code_comp (hNin_i.comp hpF)
        (computableInPolyTime_code_geCircuit.comp (hh1_iu.comp hpF)) ?_
      refine Circuit.computableInPolyTime_code_wiring
        (unary_add' (hh1_iu.comp hpF) (hh1_iu.comp hpF)) ?_
      have hrF := Circuit.computableInPolyTime_withFinUnary_fst (enc := encQij)
        (k := fun r : Σ p : Σ q : Q, Fin q.2,
            Fin (castAccThr (splitH_add_splitR p_root p.1.1.1).symm p.1.1.2).thr.length =>
          (splitH p_root r.1.1.1.1 + 1) + (splitH p_root r.1.1.1.1 + 1)) id'
      have hqb := Circuit.computableInPolyTime_withFinUnary_val_binary (enc := encQij)
        (k := fun r : Σ p : Σ q : Q, Fin q.2,
            Fin (castAccThr (splitH_add_splitR p_root p.1.1.1).symm p.1.1.2).thr.length =>
          (splitH p_root r.1.1.1.1 + 1) + (splitH p_root r.1.1.1.1 + 1)) id'
      have hh' := hh_ib.comp (hpF.comp hrF)
      have hh1' := hh1_ib.comp (hpF.comp hrF)
      have hL' := hL_i.comp (hpF.comp hrF)
      have hkh1' := hkh1_ib.comp (hpF.comp hrF)
      have hidx' := hidx_b.comp (hpF.comp hrF)
      have hj' := hj_b.comp hrF
      have hleft := binary_add' hh' (binary_add' (binary_mul' hj' hh1') hqb)
      have hbR := binary_sub' hqb hh1'
      have hright := binary_add' hL' (binary_add' hh'
        (binary_add' (binary_mul' hidx' hkh1') (binary_add' (binary_mul' hj' hh1') hbR)))
      refine ((binary_lt' hqb hh1').ite hleft hright).of_enc_eq fun ⟨⟨⟨q, idx⟩, j⟩, qb⟩ =>
        congrArg encNat ?_
      cases qb using Fin.addCases with
      | left b =>
        have hb : b.val < splitH p_root q.1.1 + 1 := b.isLt
        dsimp only [Function.comp_apply]
        simp [hb]
      | right b =>
        have hb : ¬ (splitH p_root q.1.1 + 1) + b.val < splitH p_root q.1.1 + 1 := by omega
        dsimp only [Function.comp_apply]
        simp only [Fin.addCases_right, Fin.val_natAdd, finProdFinEquiv, Equiv.coe_fn_mk,
          hb, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
        ring
    exact Circuit.computableInPolyTime_code_append hNin_i
      (Circuit.computableInPolyTime_code_append hNin_i
        (Circuit.computableInPolyTime_code_append hNin_i hxW hyW) hγC)
      hcmpC
  have hbuild_full : ComputableInPolyTime
      (fun q : Q =>
        (ACC0Thr.AccThrCircuit.splitLeafIn (splitH p_root q.1.1)
            (castAccThr (splitH_add_splitR p_root q.1.1).symm q.1.2).thr.length q.2,
          (q.2, (ACC0Thr.AccThrCircuit.splitMultiLeafTyped
            (splitH p_root q.1.1) (splitR p_root q.1.1)
            (castAccThr (splitH_add_splitR p_root q.1.1).symm q.1.2).thr.length q.2
            (castAccThr (splitH_add_splitR p_root q.1.1).symm q.1.2).top).code)))
      encQ (encProd encUnary (encProd encUnary (Circuit.encCode Unbounded.encExtOp))) :=
    hNin_u.prod (hR2_u.prod hbuild_code)
  obtain ⟨ds, _, hsDeg⟩ := hbuild_full.exists_degree
  have hcomp : ComputableInO (splitMultiLeafOf p_root) (ACC0Thr.AccThrCircuit.encAccThr 1)
      SymAnd.encMultiOutACC0 _ _ :=
    (hsDeg.inO.comp hpairO).of_enc_eq (encC := SymAnd.encMultiOutACC0) fun c => by
      rw [SymAnd.encMultiOutACC0_apply]
      rfl
  let C := (max dr 4 + 2) * (ds + 2) + 4
  refine ⟨C, hcomp.mono (16 * 16 ^ (ds + 1) + 64)
    (T' := fun c => ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 2 ^ splitR p_root c.1 + 1) ^ C)
    (S' := fun c => ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 2 ^ splitR p_root c.1 + 1) ^ C)
    (fun c => ?_) (fun c => ?_)⟩
  all_goals
    set E := (ACC0Thr.AccThrCircuit.encAccThr 1 c).length
    set r := splitR p_root c.1
    set B := E + 2 ^ r + 1
    have hB_def : B = E + 2 ^ r + 1 := rfl
    have hB1 : 1 ≤ B := Nat.succ_pos _
    have h2r_pos : 1 ≤ 2 ^ r := Nat.two_pow_pos r
    have hr_le : r ≤ E := splitR_le_len_encAccThr p_root c
    have hE1_le : (E + 1) ^ dr ≤ B ^ (max dr 4 + 2) :=
      (Nat.pow_le_pow_left (by omega : E + 1 ≤ B) dr).trans
        (Nat.pow_le_pow_right hB1 (by omega))
    have h2r_le : 2 ^ r ≤ B := by omega
    have hr_B : r + 1 ≤ B := by omega
    have hpow_r : (r + 1) * (2 ^ r + (r + 1) ^ 2) ≤ 2 * B ^ 3 := by
      have h1 : (r + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hr_B 2
      have h2 : 2 ^ r ≤ B ^ 2 := h2r_le.trans (Nat.le_self_pow (by decide) B)
      calc (r + 1) * (2 ^ r + (r + 1) ^ 2) ≤ B * (B ^ 2 + B ^ 2) := Nat.mul_le_mul hr_B (by omega)
        _ = 2 * B ^ 3 := by ring
    have hB3_le : B ^ 3 ≤ B ^ (max dr 4 + 2) := Nat.pow_le_pow_right hB1 (by omega)
    have hpair_len :
        (encProd (ACC0Thr.AccThrCircuit.encAccThr 1) encUnary (c, 2 ^ r)).length + 1 ≤ 4 * B := by
      rw [length_encProd, encUnary_apply, List.length_replicate]
      dsimp only
      omega
    have hpair_pow :
        ((encProd (ACC0Thr.AccThrCircuit.encAccThr 1) encUnary (c, 2 ^ r)).length + 1) ^ ds ≤
          16 ^ (ds + 1) * B ^ C := by
      calc _ ≤ (4 * B) ^ ds := Nat.pow_le_pow_left hpair_len ds
        _ = 4 ^ ds * B ^ ds := Nat.mul_pow 4 B ds
        _ ≤ 16 ^ (ds + 1) * B ^ C :=
            Nat.mul_le_mul ((Nat.pow_le_pow_left (by decide : 4 ≤ 16) ds).trans
              (Nat.pow_le_pow_right (by decide) (Nat.le_succ ds)))
              (Nat.pow_le_pow_right hB1 (by
                have h1 : 1 ≤ max dr 4 + 2 := by omega
                have h2 : ds ≤ (max dr 4 + 2) * (ds + 2) :=
                  (by omega : ds ≤ ds + 2).trans (Nat.le_mul_of_pos_left _ h1)
                dsimp only [C]; omega))
    have hM_le_C : B ^ (max dr 4 + 2) ≤ B ^ C :=
      Nat.pow_le_pow_right hB1 (by
        have := Nat.le_mul_of_pos_right (max dr 4 + 2) (by omega : 0 < ds + 2)
        dsimp only [C]; omega)
    have hE_le_C : E ≤ B ^ C :=
      (by omega : E ≤ B).trans (Nat.le_self_pow (by dsimp only [C]; omega) B)
    have h2r_r_le : 2 ^ r + r ≤ 2 * B ^ (max dr 4 + 2) := by
      have := Nat.le_self_pow (by omega : max dr 4 + 2 ≠ 0) B; omega
    have hcoeff1 : 1 ≤ 16 ^ (ds + 1) := Nat.one_le_pow _ _ (by decide)
    have hfin : (16 * 16 ^ (ds + 1) + 64) * (B ^ C + 1) =
        16 * (16 ^ (ds + 1) * B ^ C) + 64 * B ^ C + (16 * 16 ^ (ds + 1) + 64) := by ring
    dsimp only [encQ]
    first
    | (change E + ((E + 1) ^ dr + (r + 1) * (2 ^ r + (r + 1) ^ 2)) +
          ((encProd (ACC0Thr.AccThrCircuit.encAccThr 1) encUnary (c, 2 ^ r)).length + 1) ^ ds ≤ _;
        omega)
    | (change E + ((E + 1) ^ dr + (2 ^ r + r)) +
          ((encProd (ACC0Thr.AccThrCircuit.encAccThr 1) encUnary (c, 2 ^ r)).length + 1) ^ ds ≤ _;
        omega)

private theorem splitMultiLeafOf_size_bounds (p_root : ℕ) (hp : 0 < p_root)
    (c : Σ n, ACC0Thr.AccThrCircuit n 1) :
    let sc := splitMultiLeafOf p_root c
    let L := (ACC0Thr.AccThrCircuit.encAccThr 1 c).length
    let r := splitR p_root c.1
    sc.numInputs ≤ 4 * 2 ^ r * (L + 1) ^ 2 ∧
    sc.numOutputs = 2 ^ r ∧
    sc.circuit.size ≤ 20 * 2 ^ r * (L + 1) ^ 2 := by
  dsimp only [splitMultiLeafOf]
  obtain ⟨hk_le, _, hn_le, htop_le⟩ := thr_len_le_encAccThr c
  set L := (ACC0Thr.AccThrCircuit.encAccThr 1 c).length
  set h := splitH p_root c.1
  set r := splitR p_root c.1
  have hh_le : h ≤ L := by have := (splitR_bounds hp c.1).2.2.2; omega
  have h2r : 1 ≤ 2 ^ r := Nat.two_pow_pos r
  have hthr_eq :
      (castAccThr (splitH_add_splitR p_root c.1).symm c.2).thr.length = c.2.thr.length := by
    rw [castAccThr_thr]
  have htop_eq : (castAccThr (splitH_add_splitR p_root c.1).symm c.2).top.size = c.2.top.size :=
    castAccThr_top_size _ _
  refine ⟨?_, rfl, ?_⟩
  · rw [hthr_eq]
    have hkh : c.2.thr.length * (h + 1) ≤ (L + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h1 : h ≤ (L + 1) ^ 2 := (by omega : h ≤ L + 1).trans (Nat.le_self_pow (by decide) _)
    have h2 : (L + 1) ^ 2 ≤ 2 ^ r * (L + 1) ^ 2 := Nat.le_mul_of_pos_left _ h2r
    have h3 : 2 ^ r * (c.2.thr.length * (h + 1)) ≤ 2 ^ r * (L + 1) ^ 2 := Nat.mul_le_mul_left _ hkh
    nlinarith
  · have hs : (castAccThr (splitH_add_splitR p_root c.1).symm c.2).splitMultiLeafCircuit.size ≤
        2 ^ r * (c.2.top.size + c.2.thr.length * (5 * h + 7) + 2) := by
      simpa only [hthr_eq, htop_eq] using
        (castAccThr (splitH_add_splitR p_root c.1).symm c.2).size_splitMultiLeafCircuit_le
    have hinner : c.2.top.size + c.2.thr.length * (5 * h + 7) + 2 ≤ 20 * (L + 1) ^ 2 := by
      have hsq : (L + 1) ^ 2 = (L + 1) * (L + 1) := sq _
      have h1 : c.2.thr.length * (5 * h + 7) ≤ 12 * (L + 1) ^ 2 := by
        calc _ ≤ (L + 1) * (12 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
          _ = 12 * (L + 1) ^ 2 := by ring
      have h2 : c.2.top.size + 2 ≤ 8 * (L + 1) ^ 2 := by
        have := Nat.le_self_pow (by decide : 2 ≠ 0) (L + 1); omega
      omega
    exact hs.trans ((Nat.mul_le_mul_left (2 ^ r) hinner).trans_eq (by ring))

/-! #### Section 1C: Small-`n` brute-force evaluator and exact counter -/

/-- Weighted integer sum of `ws` masked by Boolean bit list `bs`. -/
private def weightedBitSum (ws : List ℤ) (bs : List Bool) : ℤ :=
  ((ws.zip bs).map fun p => if p.2 then p.1 else 0).sum

/-- Equivalence between `weightedBitSum` and indexed finite-type summation over `bs.length`. -/
private theorem weightedBitSum_eq_sum (ws : List ℤ) (bs : List Bool) :
    weightedBitSum ws bs =
      ∑ i : Fin bs.length, ws.getD i.val 0 * ((bs.getD i.val false).toNat : ℤ) := by
  induction bs generalizing ws with
  | nil => simp [weightedBitSum]
  | cons b t ih =>
    cases ws with
    | nil =>
      simp only [weightedBitSum, List.zip_nil_left, List.map_nil, List.sum_nil]
      symm
      exact Finset.sum_eq_zero fun i _ => by simp [List.getD_eq_getElem?_getD]
    | cons w wt =>
      simp only [weightedBitSum, List.zip_cons_cons, List.map_cons, List.sum_cons,
        List.length_cons, Fin.sum_univ_succ]
      rw [← weightedBitSum, ih wt]
      congr 1
      · cases b <;> simp

private theorem evalIntLTFCode_list (g : IntLTFCode) {n : ℕ} (x : BitString n) :
    decide (g.threshold ≤ weightedBitSum g.weights (List.ofFn x)) = g.eval x := by
  rw [weightedBitSum_eq_sum, IntLTFCode.eval]
  congr 1; congr 1
  refine Finset.sum_bij (fun i _ => ⟨i.val, by simpa using i.isLt⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
    (fun j _ => ⟨⟨j.val, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ => by
      have hi : i.val < n := by simpa using i.isLt
      simp [List.getD_eq_getElem?_getD, hi]

/-- Single gate evaluation step over `Unbounded.extSignature` with `modGate m`. -/
private def evalExtOpStep (m : ℕ) (vals : List Bool) (gate : Unbounded.ExtOp × List ℕ) : Bool :=
  let t := gate.1.toNat
  if t = 0 then !(vals.getD (gate.2.headD 0) false)
  else if t % 3 = 1 then
    let k := (t - 1) / 3
    (gate.2.take k).all fun i => vals.getD i false
  else if t % 3 = 2 then
    let k := (t - 2) / 3
    (gate.2.take k).any fun i => vals.getD i false
  else
    let k := (t - 3) / 3
    decide (((gate.2.take k).countP fun i => vals.getD i false) % m ≠ 0)

/-- Appending `evalExtOpStep` matches `Circuit.evalCodeStep` for arity-valid extended gates. -/
private theorem evalExtOpStep_eq_evalCodeStep (m : ℕ) (vals : List Bool)
    (op : Unbounded.ExtOp) (args : List ℕ) (hlen : args.length = Unbounded.extSignature.Arity op) :
    vals ++ [evalExtOpStep m vals (op, args)] =
      evalCodeStep (Unbounded.extInterpretation (modGate m)) false (vals, op, args) := by
  dsimp only [evalCodeStep, evalExtOpStep]
  congr 1; congr 1
  cases op with
  | ac a =>
    cases a with
    | not =>
      have hlen1 : args.length = 1 := hlen
      simp only [Unbounded.ExtOp.toNat, ↓reduceIte, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_not, List.headD_eq_head?_getD, List.head?_eq_getElem?]
      cases h0 : args[0]? with
      | none =>
        have : args.length ≤ 0 := List.getElem?_eq_none_iff.1 h0
        omega
      | some w =>
        simp only [Fin.val_zero, h0, Option.getD_some, Option.elim_some]
    | and k =>
      have hk : args.length = k := hlen
      have h1 : (3 * k + 1) % 3 = 1 := by omega
      have h2 : (3 * k + 1 - 1) / 3 = k := by omega
      simp only [Unbounded.ExtOp.toNat, show 3 * k + 1 ≠ 0 by omega, h1, h2, ↓reduceIte,
        List.take_of_length_le hk.le]
      rw [Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
        Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
      constructor
      · intro h i
        have hi : i.val < args.length := by omega
        have := h args[i.val] (List.getElem_mem hi)
        simpa [List.getElem?_eq_getElem hi] using this
      · intro h a ha
        rw [List.mem_iff_getElem] at ha
        obtain ⟨j, hj, rfl⟩ := ha
        have := h ⟨j, by omega⟩
        simpa [List.getElem?_eq_getElem hj] using this
    | or k =>
      have hk : args.length = k := hlen
      have h1 : (3 * k + 2) % 3 = 2 := by omega
      have h2 : (3 * k + 2 - 2) / 3 = k := by omega
      simp only [Unbounded.ExtOp.toNat, show 3 * k + 2 ≠ 0 by omega, h1,
        show (2 : ℕ) ≠ 1 by decide, h2, ↓reduceIte, List.take_of_length_le hk.le]
      rw [Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
        Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨a, ha, hv⟩
        rw [List.mem_iff_getElem] at ha
        obtain ⟨j, hj, rfl⟩ := ha
        exact ⟨⟨j, by omega⟩, by simpa [List.getElem?_eq_getElem hj] using hv⟩
      · rintro ⟨i, hi⟩
        have hilt : i.val < args.length := by omega
        exact ⟨args[i.val], List.getElem_mem hilt,
            by simpa [List.getElem?_eq_getElem hilt] using hi⟩
  | gate k =>
    have hk : args.length = k := hlen
    have h2 : (3 * k + 3 - 3) / 3 = k := by omega
    simp only [Unbounded.ExtOp.toNat, show 3 * k + 3 ≠ 0 by omega,
      show (3 * k + 3) % 3 ≠ 1 by omega, show (3 * k + 3) % 3 ≠ 2 by omega, h2, ↓reduceIte,
      List.take_of_length_le hk.le]
    rw [Unbounded.extInterpretation_gate, modGate]
    congr 1; congr 1; congr 1
    subst hk
    rw [List.countP_eq_card_filter_getElem, Finset.card_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [List.getElem?_eq_getElem i.isLt, Option.elim]
    cases vals.getD args[i.val] false <;> rfl

private def evalAccThrRaw (m : ℕ) (c : Σ n, ACC0Thr.AccThrCircuit n 1) (bs : List Bool) : Bool :=
  let thrVals := c.2.thr.map fun g => decide (g.threshold ≤ weightedBitSum g.weights bs)
  let vals := c.2.top.code.1.foldl (fun acc gate => acc ++ [evalExtOpStep m acc gate])
    (bs ++ thrVals)
  vals.getD (c.2.top.code.2.headD 0) false

private theorem evalAccThrRaw_eq (m : ℕ) (c : Σ n, ACC0Thr.AccThrCircuit n 1) (x : BitString c.1) :
    evalAccThrRaw m c (List.ofFn x) = c.2.eval m x 0 := by
  have hthr : (c.2.thr.map fun g => decide (g.threshold ≤ weightedBitSum g.weights (List.ofFn x))) =
      List.ofFn (c.2.thrValues x) := by
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, ACC0Thr.AccThrCircuit.thrValues,
      List.get_eq_getElem]
    exact evalIntLTFCode_list _ x
  have hcat : List.ofFn x ++ List.ofFn (c.2.thrValues x) =
      List.ofFn (Fin.append x (c.2.thrValues x)) := by
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    rw [List.getElem_ofFn]
    by_cases hlt : i < c.1
    · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
      have : (⟨i, by simp at hi₁; omega⟩ : Fin (c.1 + c.2.thr.length)) =
          Fin.castAdd _ ⟨i, hlt⟩ := by ext; rfl
      rw [this, Fin.append_left]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt), List.getElem_ofFn]
      have hi2 : i - c.1 < c.2.thr.length := by simp at hi₁; omega
      have : (⟨i, by simp at hi₁; omega⟩ : Fin (c.1 + c.2.thr.length)) =
          Fin.natAdd c.1 ⟨i - c.1, hi2⟩ := by ext; simp; omega
      rw [this, Fin.append_right]
      congr 1; ext; simp
  have hisCode :
      Program.IsCodeFrom Unbounded.extSignature (c.1 + c.2.thr.length) 0 c.2.top.code.1 :=
    (Circuit.isSome_ofCode_iff.1 (by rw [Circuit.ofCode_code]; rfl)).1
  have hfold : ∀ (gs : List (Unbounded.ExtOp × List ℕ)) (init : List Bool),
      (∀ g ∈ gs, g.2.length = Unbounded.extSignature.Arity g.1) →
      gs.foldl (fun acc gate => acc ++ [evalExtOpStep m acc gate]) init =
        evalCode (Unbounded.extInterpretation (modGate m)) false init gs := by
    intro gs init hgs
    induction gs generalizing init with
    | nil => rfl
    | cons g t ih =>
      simp only [List.foldl_cons, evalCode]
      rw [evalExtOpStep_eq_evalCodeStep m init g.1 g.2 (hgs g List.mem_cons_self)]
      exact ih _ fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
  have hgs_ar : ∀ g ∈ c.2.top.code.1, g.2.length = Unbounded.extSignature.Arity g.1 := by
    have haux : ∀ (k : ℕ) (gs : List (Unbounded.ExtOp × List ℕ)),
        Program.IsCodeFrom Unbounded.extSignature (c.1 + c.2.thr.length) k gs →
        ∀ g ∈ gs, g.2.length = Unbounded.extSignature.Arity g.1 := by
      intro k gs hcf
      induction gs generalizing k with
      | nil => intro g hg; cases hg
      | cons g t ih =>
        intro g' hg'
        rcases List.mem_cons.1 hg' with rfl | ht
        · exact hcf.1.1
        · exact ih (k + 1) hcf.2 g' ht
    exact haux 0 c.2.top.code.1 hisCode
  dsimp only [evalAccThrRaw]
  rw [hthr, hcat, hfold c.2.top.code.1 _ hgs_ar]
  have hout : c.2.top.code.2.headD 0 = (c.2.top.outputs 0).toNat := by
    simp [Circuit.code, List.ofFn_succ]
  rw [hout]
  exact (c.2.top.eval_eq_getD (Unbounded.extInterpretation (modGate m)) false _ 0).symm

/-- `weightedBitSum` is polynomial-time computable in binary integer weights and bit list. -/
private theorem computableInPolyTime_weightedBitSum :
    ComputableInPolyTime (fun p : List ℤ × List Bool => weightedBitSum p.1 p.2)
      (encProd (encList encIntBin) encBits) encIntBin := by
  let encP := encProd (encList encIntBin) encBits
  have hws := fst (encList encIntBin) encBits
  have hbs := bitsToList.comp (snd (encList encIntBin) encBits)
  have hzip := (zip encIntBin encBool).comp (hws.prod hbs)
  have hmap : ComputableInPolyTime
      (fun l : List (ℤ × Bool) => l.map fun q => if q.2 then q.1 else 0)
      (encList (encProd encIntBin encBool)) (encList encIntBin) :=
    ((snd encIntBin encBool).ite (fst encIntBin encBool) (const (0 : ℤ))).map
  exact intBin_sum.comp (hmap.comp hzip)

/-- `evalExtOpStep m` is polynomial-time computable for fixed modulus `m`. -/
private theorem computableInPolyTime_evalExtOpStep (m : ℕ) :
    ComputableInPolyTime (fun p : List Bool × (Unbounded.ExtOp × List ℕ) =>
        evalExtOpStep m p.1 p.2)
      (encProd encBits (Circuit.encGate Unbounded.encExtOp)) encBool := by
  let encP := encProd encBits (Circuit.encGate Unbounded.encExtOp)
  have hvals : ComputableInPolyTime (fun p : List Bool × (Unbounded.ExtOp × List ℕ) => p.1)
      encP encBits := fst _ _
  have hgate := snd encBits (Circuit.encGate Unbounded.encExtOp)
  have hop := hgate.fst'
  have hargs := hgate.snd'
  have ht_u : ComputableInPolyTime (fun p : List Bool × (Unbounded.ExtOp × List ℕ) => p.2.1.toNat)
      encP encUnary := Unbounded.computableInPolyTime_extOp_toNat.comp hop
  have hmod3 := unary_mod' ht_u (const 3)
  have hread : ComputableInPolyTime
      (fun q : (List Bool × (Unbounded.ExtOp × List ℕ)) × ℕ => q.1.1.getD q.2 false)
      (encProd (encProd encBits (Circuit.encGate Unbounded.encExtOp)) encNat) encBool := by
    have hv := hvals.comp (fst encP encNat)
    have hi := snd encP encNat
    have hlen := length_bits.comp hv
    have hmin := binary_min_unary' hlen hi
    exact (bitsGetDWithInput hv hmin false).of_enc_eq fun ⟨⟨vals, _⟩, i⟩ => congrArg encBool (by
      dsimp only [Function.comp_apply]
      by_cases hlt : i < vals.length
      · simp [Nat.min_eq_right hlt.le]
      · simp [Nat.min_eq_left (Nat.le_of_not_lt hlt), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (Nat.le_of_not_lt hlt)])
  have hnot := bool_not.comp (hread.comp (id'.prod (listHeadDWithInput hargs (const 0))))
  have hk1 : ComputableInPolyTime
      (fun p : List Bool × (Unbounded.ExtOp × List ℕ) => (p.2.1.toNat - 1) / 3)
      encP encUnary := (unary_div_const 3).comp (unary_sub.comp (ht_u.prod (const 1)))
  have hk2 : ComputableInPolyTime
      (fun p : List Bool × (Unbounded.ExtOp × List ℕ) => (p.2.1.toNat - 2) / 3)
      encP encUnary := (unary_div_const 3).comp (unary_sub.comp (ht_u.prod (const 2)))
  have hk3 : ComputableInPolyTime
      (fun p : List Bool × (Unbounded.ExtOp × List ℕ) => (p.2.1.toNat - 3) / 3)
      encP encUnary := (unary_div_const 3).comp (unary_sub.comp (ht_u.prod (const 3)))
  have hand := allWithInput (test := fun p i => p.1.getD i false)
    (listTakeWithInput hargs hk1) hread
  have hor := anyWithInput (test := fun p i => p.1.getD i false)
    (listTakeWithInput hargs hk2) hread
  have hcnt := countPWithInput (test := fun p i => p.1.getD i false)
    (listTakeWithInput hargs hk3) hread
  have hmod := bool_not.comp (decide_eq' (unary_mod' hcnt (const m)) (const 0))
  exact ((decide_eq' ht_u (const 0)).ite hnot
    ((decide_eq' hmod3 (const 1)).ite hand
      ((decide_eq' hmod3 (const 2)).ite hor hmod))).of_enc_eq fun p => congrArg encBool (by
    dsimp only [evalExtOpStep, Function.comp_apply]
    simp only [decide_eq_true_eq]
    split_ifs <;> rfl)

private theorem computableInPolyTime_evalAccThrRaw (m : ℕ) :
    ComputableInPolyTime
      (fun p : (Σ n, ACC0Thr.AccThrCircuit n 1) × List Bool => evalAccThrRaw m p.1 p.2)
      (encProd (ACC0Thr.AccThrCircuit.encAccThr 1) encBits) encBool := by
  let encP := encProd (ACC0Thr.AccThrCircuit.encAccThr 1) encBits
  have hc := fst (ACC0Thr.AccThrCircuit.encAccThr 1) encBits
  have hbs := snd (ACC0Thr.AccThrCircuit.encAccThr 1) encBits
  have hthr := encAccThr_thr_poly.comp hc
  have htop := encAccThr_topCode_poly.comp hc
  have hltfEval : ComputableInPolyTime
      (fun q : List Bool × IntLTFCode => decide (q.2.threshold ≤ weightedBitSum q.2.weights q.1))
      (encProd encBits encIntLTFCode) encBool := by
    have hq1 := fst encBits encIntLTFCode
    have hq2 := snd encBits encIntLTFCode
    have hws : ComputableInPolyTime (fun q : List Bool × IntLTFCode => q.2.weights)
        (encProd encBits encIntLTFCode) (encList encIntBin) := by fun_prop
    have hth : ComputableInPolyTime (fun q : List Bool × IntLTFCode => q.2.threshold)
        (encProd encBits encIntLTFCode) encIntBin := by fun_prop
    exact intBin_le' hth (computableInPolyTime_weightedBitSum.comp (hws.prod hq1))
  have hthrVals : ComputableInPolyTime
      (fun p : (Σ n, ACC0Thr.AccThrCircuit n 1) × List Bool =>
        p.1.2.thr.map fun g => decide (g.threshold ≤ weightedBitSum g.weights p.2))
      encP encBits :=
    mapToBitsWithInput hthr
      (hltfEval.comp ((hbs.comp (fst encP encIntLTFCode)).prod (snd encP encIntLTFCode)))
  have hinit := bitsAppend hbs hthrVals
  have hstep : ComputableInPolyTime
      (fun q : List Bool × (Unbounded.ExtOp × List ℕ) => q.1 ++ [evalExtOpStep m q.1 q.2])
      (encProd encBits (Circuit.encGate Unbounded.encExtOp)) encBits :=
    (bitsAppend (fst _ _)
      ((computableInPolyTime_evalExtOpStep m).ite (const (encOut := encBits) [true])
        (const (encOut := encBits) [false]))).of_enc_eq fun q => congrArg encBits (by
      cases evalExtOpStep m q.1 q.2 <;> rfl)
  have hvals : ComputableInPolyTime
      (fun p : (Σ n, ACC0Thr.AccThrCircuit n 1) × List Bool =>
        p.1.2.top.code.1.foldl (fun acc gate => acc ++ [evalExtOpStep m acc gate])
          (p.2 ++ p.1.2.thr.map fun g => decide (g.threshold ≤ weightedBitSum g.weights p.2)))
      encP encBits := by
    refine foldl' htop.fst' hinit hstep (B := fun p => (encP p).length) .self fun p i hi => ?_
    have hlen_fold : ∀ (gs : List (Unbounded.ExtOp × List ℕ)) (acc : List Bool),
        (gs.foldl (fun a g => a ++ [evalExtOpStep m a g]) acc).length = acc.length + gs.length := by
      intro gs acc
      induction gs generalizing acc with
      | nil => simp
      | cons g t ih => simp [ih]; omega
    rw [encBits_apply, hlen_fold, List.length_append, List.length_map, List.length_take]
    have htl := thr_len_le_encAccThr p.1
    have hgl : p.1.2.top.code.1.length = p.1.2.top.size := Circuit.length_code_fst _
    dsimp only [encP]
    rw [length_encProd, encBits_apply]
    omega
  have houtIdx := listHeadDWithInput htop.snd' (const 0)
  have hmin := binary_min_unary' (length_bits.comp hvals) houtIdx
  exact (bitsGetDWithInput hvals hmin false).of_enc_eq fun p => congrArg encBool (by
    dsimp only [evalAccThrRaw, Function.comp_apply]
    set vs := p.1.2.top.code.1.foldl (fun acc gate => acc ++ [evalExtOpStep m acc gate])
      (p.2 ++ p.1.2.thr.map fun g => decide (g.threshold ≤ weightedBitSum g.weights p.2))
    set idx := p.1.2.top.code.2.headD 0
    by_cases hlt : idx < vs.length
    · rw [Nat.min_eq_right hlt.le]
    · rw [Nat.min_eq_left (Nat.le_of_not_lt hlt), List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
        List.getElem?_eq_none le_rfl])

private theorem mem_allMasks_length {k : ℕ} {bs : List Bool} (hbs : bs ∈ allMasks k) :
    bs.length = k := by
  rw [allMasks_eq, List.mem_map] at hbs
  obtain ⟨j, _, rfl⟩ := hbs
  simp [BitString.lowBits]

/-- Brute-force exact satisfying-assignment counter for small `n < n₀`. -/
private def bruteForceAccThrSatCount (m : ℕ) (c : Σ n, ACC0Thr.AccThrCircuit n 1) : ℕ :=
  ((allMasks c.1).flatMap fun bs => if evalAccThrRaw m c bs then [true] else []).length

private theorem bruteForceAccThrSatCount_eq (m : ℕ) (c : Σ n, ACC0Thr.AccThrCircuit n 1) :
    bruteForceAccThrSatCount m c = c.2.satCount m := by
  unfold bruteForceAccThrSatCount ACC0Thr.AccThrCircuit.satCount
  rw [allMasks_eq, List.flatMap_map]
  have hlen : ∀ l : List ℕ,
      (l.flatMap fun j =>
        if evalAccThrRaw m c (BitString.lowBits c.1 j) then [true] else []).length =
        (l.filter fun j => evalAccThrRaw m c (BitString.lowBits c.1 j)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, List.filter_cons, List.length_append]
      cases evalAccThrRaw m c (BitString.lowBits c.1 a) <;> simp [ih, add_comm]
  rw [hlen, ← List.countP_eq_length_filter, List.countP_eq_card_filter_getElem, Finset.card_filter]
  have h1 : (∑ k : Fin (List.range (2 ^ c.1)).length,
      if evalAccThrRaw m c (BitString.lowBits c.1 (List.range (2 ^ c.1))[k]) = true then 1 else 0) =
      ∑ j : Fin (2 ^ c.1), (evalAccThrRaw m c (BitString.lowBits c.1 j.val)).toNat := by
    refine Finset.sum_bij (fun k _ => ⟨k.val, by simpa using k.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 ^ c.1) → ℕ) h))
      (fun j _ => ⟨⟨j.val, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun k _ => by
        simp only [Fin.getElem_fin, List.getElem_range]
        cases evalAccThrRaw m c (BitString.lowBits c.1 k.val) <;> rfl
  rw [h1, Finset.card_filter]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    (Fintype.sum_equiv (BitString.equivFin c.1).symm _ _ fun _ => rfl)
  have hof : BitString.lowBits c.1 j.val = List.ofFn ((BitString.equivFin c.1).symm j) := by
    refine List.ext_getElem (by simp [BitString.lowBits]) fun i hi₁ _ => ?_
    simp [BitString.lowBits, BitString.equivFin_symm_apply]
  rw [hof, evalAccThrRaw_eq]
  cases c.2.eval m ((BitString.equivFin c.1).symm j) 0 <;> rfl

private theorem computableInO_bruteForceAccThrSatCount (m : ℕ) :
    ∃ C, ComputableInO (bruteForceAccThrSatCount m) (ACC0Thr.AccThrCircuit.encAccThr 1) encNat
      (fun c => (2 ^ c.1 + 1) ^ C * ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 1) ^ C)
      (fun c => (2 ^ c.1 + 1) ^ C * ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 1) ^ C) := by
  have hn : ComputableInPolyTime (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 => c.1)
      (ACC0Thr.AccThrCircuit.encAccThr 1) encNat :=
    unary_to_binary.comp encAccThr_arity_poly
  obtain ⟨dn, _, hnDeg⟩ := hn.exists_degree
  obtain ⟨dm, hall⟩ := computableInO_allMasks
  have hmasks := (ComputableInO.id' (encMid := ACC0Thr.AccThrCircuit.encAccThr 1)).prod
    (hall.comp hnDeg.inO)
  have hemit : ComputableInPolyTime
      (fun q : (Σ n, ACC0Thr.AccThrCircuit n 1) × List Bool =>
        if evalAccThrRaw m q.1 q.2 then [true] else [])
      (encProd (ACC0Thr.AccThrCircuit.encAccThr 1) encBits) (encList encBool) :=
    (computableInPolyTime_evalAccThrRaw m).ite (const [true]) (const [])
  obtain ⟨df, hfm⟩ := computableInO_streamFlatMapWith _ hemit
  have hlistO := hfm.comp hmasks
  obtain ⟨c_l, hc_l⟩ := hlistO.length_le
  have hlenBin : ComputableInPolyTime (fun bs : List Bool => bs.length) (encList encBool) encNat :=
    unary_to_binary.comp (length_list encBool)
  obtain ⟨dl, _, hlDeg⟩ := hlenBin.exists_degree
  have hcomp : ComputableInO (bruteForceAccThrSatCount m)
      (ACC0Thr.AccThrCircuit.encAccThr 1) encNat _ _ :=
    (hlDeg.inO.comp hlistO).of_enc_eq fun _ => rfl
  let C0 := max (max dn dm) df + 3
  let C := C0 * (dl + 2) + 4
  refine ⟨C, hcomp.mono (16 * (2 * c_l + 4) ^ (dl + 1) * (32 * 2 ^ df + 32) ^ (dl + 1) + 64)
    (T' := fun c => (2 ^ c.1 + 1) ^ C * ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 1) ^ C)
    (S' := fun c => (2 ^ c.1 + 1) ^ C * ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 1) ^ C)
    (fun c => ?_) (fun c => ?_)⟩
  all_goals
    set E := (ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 1
    set B0 := (2 ^ c.1 + 1) * E ^ C0
    have hE1 : 1 ≤ E := Nat.succ_pos _
    have h2n1 : 1 ≤ 2 ^ c.1 + 1 := Nat.succ_pos _
    have hB0_pos : 1 ≤ B0 := Nat.mul_pos h2n1 (Nat.one_le_pow _ _ hE1)
    have hc1_le : c.1 + 1 ≤ E := by
      have := (thr_len_le_encAccThr c).2.2.1; dsimp only [E]; omega
    have hall_len : (allMasks c.1).length = 2 ^ c.1 := by rw [allMasks_eq]; simp
    have hmax_mask : listMax (fun bs => (encBits bs).length) (allMasks c.1) ≤ c.1 :=
      listMax_le fun bs hbs => by rw [encBits_apply, mem_allMasks_length hbs]
    have hT0 :
        (ACC0Thr.AccThrCircuit.encAccThr 1 c).length +
          ((((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 1) ^ dn +
            2 ^ c.1 * (c.1 + 1) ^ dm)) +
        ((encStateStream (ACC0Thr.AccThrCircuit.encAccThr 1) encBits (c, allMasks c.1)).length +
          ((allMasks c.1).length + 1) * ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length +
            listMax (fun bs => (encBits bs).length) (allMasks c.1) + 1) ^ df) ≤
        (32 * 2 ^ df + 32) * B0 := by
      have h1 : (ACC0Thr.AccThrCircuit.encAccThr 1 c).length ≤ B0 :=
        (by dsimp only [E]; omega : _ ≤ E).trans
          ((Nat.le_self_pow (by dsimp only [C0]; omega) E).trans (Nat.le_mul_of_pos_left _ h2n1))
      have h2 : E ^ dn ≤ B0 :=
        (Nat.pow_le_pow_right hE1 (by dsimp only [C0]; omega)).trans (Nat.le_mul_of_pos_left _ h2n1)
      have h3 : 2 ^ c.1 * (c.1 + 1) ^ dm ≤ B0 :=
        Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left hc1_le dm).trans
          (Nat.pow_le_pow_right hE1 (by dsimp only [C0]; omega)))
      have h4 : (encStateStream (ACC0Thr.AccThrCircuit.encAccThr 1) encBits
          (c, allMasks c.1)).length ≤ 6 * B0 := by
        rw [encStateStream, length_encProd]
        dsimp only
        have hlm := length_encList_le encBits (allMasks c.1) (b := c.1) fun bs hbs => by
          rw [encBits_apply, mem_allMasks_length hbs]
        rw [hall_len] at hlm
        have hmul : 2 ^ c.1 * (2 * c.1 + 1) ≤ 2 * B0 := by
          have : 2 * c.1 + 1 ≤ 2 * E ^ C0 :=
            (by omega : 2 * c.1 + 1 ≤ 2 * E).trans
              (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by dsimp only [C0]; omega) E))
          calc 2 ^ c.1 * (2 * c.1 + 1) ≤ (2 ^ c.1 + 1) * (2 * E ^ C0) :=
                Nat.mul_le_mul (Nat.le_succ _) this
            _ = 2 * B0 := by dsimp only [B0]; ring
        omega
      have h5 : ((allMasks c.1).length + 1) * ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length +
          listMax (fun bs => (encBits bs).length) (allMasks c.1) + 1) ^ df ≤ 2 ^ df * B0 := by
        rw [hall_len]
        have hbase : (ACC0Thr.AccThrCircuit.encAccThr 1 c).length +
            listMax (fun bs => (encBits bs).length) (allMasks c.1) + 1 ≤ 2 * E := by
          dsimp only [E]; omega
        calc _ ≤ (2 ^ c.1 + 1) * (2 * E) ^ df :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase df)
          _ = 2 ^ df * ((2 ^ c.1 + 1) * E ^ df) := by rw [Nat.mul_pow]; ring
          _ ≤ 2 ^ df * B0 := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right hE1 (by dsimp only [C0]; omega)))
      have : (32 * 2 ^ df + 32) * B0 = 32 * (2 ^ df * B0) + 32 * B0 := by ring
      dsimp only [E] at h2 ⊢
      omega
    have hB0_pow : B0 ^ (dl + 1) ≤ (2 ^ c.1 + 1) ^ C * E ^ C := by
      dsimp only [B0]
      rw [Nat.mul_pow, ← pow_mul]
      exact Nat.mul_le_mul
        (Nat.pow_le_pow_right h2n1 (by
          have h1 : 1 ≤ C0 := by dsimp only [C0]; omega
          have h2 : dl + 1 ≤ C0 * (dl + 2) :=
            (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ h1)
          dsimp only [C]; omega))
        (Nat.pow_le_pow_right hE1 (by
          have := Nat.mul_le_mul_left C0 (by omega : dl + 1 ≤ dl + 2)
          dsimp only [C]; omega))
    have hlen_out :
        (encList encBool ((allMasks c.1).flatMap fun bs =>
          if evalAccThrRaw m c bs then [true] else [])).length + 1 ≤
          (2 * c_l + 4) * ((32 * 2 ^ df + 32) * B0) := by
      have hl := hc_l c
      dsimp only [Function.comp_apply] at hl
      have h1 : (encList encBool ((allMasks c.1).flatMap fun bs =>
          if evalAccThrRaw m c bs then [true] else [])).length ≤
          c_l * ((32 * 2 ^ df + 32) * B0 + 1) :=
        hl.trans (Nat.mul_le_mul_left c_l (Nat.add_le_add_right hT0 1))
      have hpos : 1 ≤ (32 * 2 ^ df + 32) * B0 := Nat.mul_pos (by omega) hB0_pos
      have hcl_le : c_l ≤ c_l * ((32 * 2 ^ df + 32) * B0) := Nat.le_mul_of_pos_right c_l hpos
      have hcm : c_l * ((32 * 2 ^ df + 32) * B0 + 1) =
          c_l * ((32 * 2 ^ df + 32) * B0) + c_l := by ring
      have hsp : (2 * c_l + 4) * ((32 * 2 ^ df + 32) * B0) =
          2 * (c_l * ((32 * 2 ^ df + 32) * B0)) + 4 * ((32 * 2 ^ df + 32) * B0) := by ring
      omega
    have hpow_out :
        ((encList encBool ((allMasks c.1).flatMap fun bs =>
          if evalAccThrRaw m c bs then [true] else [])).length + 1) ^ dl ≤
          (2 * c_l + 4) ^ (dl + 1) * (32 * 2 ^ df + 32) ^ (dl + 1) *
            ((2 ^ c.1 + 1) ^ C * E ^ C) := by
      calc _ ≤ ((2 * c_l + 4) * ((32 * 2 ^ df + 32) * B0)) ^ dl := Nat.pow_le_pow_left hlen_out dl
        _ = (2 * c_l + 4) ^ dl * (32 * 2 ^ df + 32) ^ dl * B0 ^ dl := by
            rw [Nat.mul_pow, Nat.mul_pow]; ring
        _ ≤ (2 * c_l + 4) ^ (dl + 1) * (32 * 2 ^ df + 32) ^ (dl + 1) *
              ((2 ^ c.1 + 1) ^ C * E ^ C) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
              (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)))
              ((Nat.pow_le_pow_right hB0_pos (Nat.le_succ _)).trans hB0_pow)
    have hB0_le_C : B0 ≤ (2 ^ c.1 + 1) ^ C * E ^ C :=
      (Nat.le_self_pow (Nat.succ_ne_zero _) B0).trans hB0_pow
    have h32_le : 32 * 2 ^ df + 32 ≤ (2 * c_l + 4) ^ (dl + 1) * (32 * 2 ^ df + 32) ^ (dl + 1) :=
      (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))
    have h1_T0 : (32 * 2 ^ df + 32) * B0 ≤
        (2 * c_l + 4) ^ (dl + 1) * (32 * 2 ^ df + 32) ^ (dl + 1) * ((2 ^ c.1 + 1) ^ C * E ^ C) :=
      Nat.mul_le_mul h32_le hB0_le_C
    dsimp only [Function.comp_apply]
    have hbig :
        (16 * (2 * c_l + 4) ^ (dl + 1) * (32 * 2 ^ df + 32) ^ (dl + 1) + 64) *
          ((2 ^ c.1 + 1) ^ C * E ^ C + 1) =
        16 * ((2 * c_l + 4) ^ (dl + 1) * (32 * 2 ^ df + 32) ^ (dl + 1) *
            ((2 ^ c.1 + 1) ^ C * E ^ C)) +
          64 * ((2 ^ c.1 + 1) ^ C * E ^ C) +
          (16 * (2 * c_l + 4) ^ (dl + 1) * (32 * 2 ^ df + 32) ^ (dl + 1) + 64) := by ring
    dsimp only [E] at hbig h1_T0 hpow_out ⊢
    omega

/-! #### Section 1D: Single-pass batched radix-sort leaf-table builder (`buildLeafTablesFast`) -/

private structure RankItem where
  isRight : Bool
  gateIdx : ℕ
  sortVal : ℕ
  xyBits : List Bool
  gBits : List Bool
  deriving DecidableEq

private enc_structure encRankItem : RankItem where
  isRight : encBool, gateIdx : encNat, sortVal : encNat, xyBits : encBits, gBits : encBits

private structure RankScanSt where
  hasPrev : Bool
  prevJ : ℕ
  prevVal : ℕ
  totalL : ℕ
  prevBucketL : ℕ
  h : ℕ
  kB : ℕ
  deriving DecidableEq

private enc_structure encRankScanSt : RankScanSt where
  hasPrev : encBool, prevJ : encNat, prevVal : encNat, totalL : encNat,
  prevBucketL : encNat, h : encUnary, kB : encUnary

private structure GroupTabSt where
  blockLen : ℕ
  pos : ℕ
  acc : List Bool
  deriving DecidableEq

private enc_structure encGroupTabSt : GroupTabSt where
  blockLen : encNat, pos : encNat, acc : encBits

private def maxThrBits (gs : List IntLTFCode) : ℕ :=
  gs.foldl (fun acc g =>
    max acc (max g.threshold.natAbs.size
      (g.weights.foldl (fun a w => max a w.natAbs.size) 0))) 0

private def buildLeftItems (h W kB : ℕ) (twoPowW : ℤ) (gs : List IntLTFCode) :
    List (List Bool × RankItem) :=
  (allMasks h).flatMap fun x =>
    gs.zipIdx.map fun p =>
      let val := (weightedBitSum p.1.weights x + twoPowW).toNat
      (BitString.lowBits (W + 1) val ++ BitString.lowBits kB p.2, ⟨false, p.2, val, x, []⟩)

private def buildRightItems (h r W kB : ℕ) (twoPowW : ℤ) (gs : List IntLTFCode) :
    List (List Bool × RankItem) :=
  let masksR := allMasks r
  (allMasks h).flatMap fun y =>
    masksR.flatMap fun γ =>
      gs.zipIdx.map fun p =>
        let t := p.1.threshold - weightedBitSum (p.1.weights.drop h) y -
          weightedBitSum (p.1.weights.drop (h + h)) γ
        let val := (t + twoPowW).toNat
        (BitString.lowBits (W + 1) val ++ BitString.lowBits kB p.2, ⟨true, p.2, val, y, γ⟩)

private def rankScanNext (st : RankScanSt) (item : List Bool × RankItem) : RankScanSt :=
  let p := item.2
  let sameJ := st.hasPrev && (p.gateIdx == st.prevJ)
  let totBefore := if sameJ then st.totalL else 0
  let rk := if sameJ && (p.sortVal == st.prevVal) then st.prevBucketL else totBefore
  let tot' := if p.isRight then totBefore else totBefore + 1
  ⟨true, p.gateIdx, p.sortVal, tot', rk, st.h, st.kB⟩

private def rankScanEmitL (st : RankScanSt) (item : List Bool × RankItem) :
    List (List Bool × (List Bool × List Bool)) :=
  let p := item.2
  let sameJ := st.hasPrev && (p.gateIdx == st.prevJ)
  let totBefore := if sameJ then st.totalL else 0
  let rk := if sameJ && (p.sortVal == st.prevVal) then st.prevBucketL else totBefore
  if p.isRight then []
  else [(BitString.lowBits st.kB p.gateIdx ++ p.xyBits,
    (p.xyBits, BitString.lowBits (st.h + 1) rk))]

private def rankScanEmitR (st : RankScanSt) (item : List Bool × RankItem) :
    List (List Bool × (List Bool × List Bool)) :=
  let p := item.2
  let sameJ := st.hasPrev && (p.gateIdx == st.prevJ)
  let totBefore := if sameJ then st.totalL else 0
  let rk := if sameJ && (p.sortVal == st.prevVal) then st.prevBucketL else totBefore
  if p.isRight then
    [(BitString.lowBits st.kB p.gateIdx ++ p.gBits ++ p.xyBits,
      (p.xyBits, BitString.lowBits (st.h + 1) rk))]
  else []

private def rankScanL :
    RankScanSt → List (List Bool × RankItem) → List (List Bool × (List Bool × List Bool))
  | _, [] => []
  | st, item :: rest => rankScanEmitL st item ++ rankScanL (rankScanNext st item) rest

private def rankScanR :
    RankScanSt → List (List Bool × RankItem) → List (List Bool × (List Bool × List Bool))
  | _, [] => []
  | st, item :: rest => rankScanEmitR st item ++ rankScanR (rankScanNext st item) rest

private def groupTabNext (st : GroupTabSt)
    (item : List Bool × (List Bool × List Bool)) : GroupTabSt :=
  let acc' := if st.pos == 0 then item.2.1 ++ item.2.2 else st.acc ++ item.2.2
  if decide (st.blockLen ≤ st.pos + 1) then ⟨st.blockLen, 0, []⟩
  else ⟨st.blockLen, st.pos + 1, acc'⟩

private def groupTabEmit (st : GroupTabSt)
    (item : List Bool × (List Bool × List Bool)) : List (List Bool) :=
  let acc' := if st.pos == 0 then item.2.1 ++ item.2.2 else st.acc ++ item.2.2
  if decide (st.blockLen ≤ st.pos + 1) then [acc'] else []

private def groupTabRun :
    GroupTabSt → List (List Bool × (List Bool × List Bool)) → List (List Bool)
  | _, [] => []
  | st, item :: rest => groupTabEmit st item ++ groupTabRun (groupTabNext st item) rest

/-- Single-pass batched radix-sort leaf table builder across all bottom LTF gates simultaneously. -/
private def buildLeafTablesFast (h r : ℕ) (gs : List IntLTFCode) :
    List (List Bool) × List (List Bool) :=
  if gs.isEmpty then (allMasks h, allMasks h)
  else
    let k := gs.length
    let kB := k.size
    let W := maxThrBits gs + (h + h + r) + 2
    let twoPowW : ℤ := ((2 ^ W : ℕ) : ℤ)
    let comb := buildLeftItems h W kB twoPowW gs ++ buildRightItems h r W kB twoPowW gs
    let sorted := radixSortLSB (W + 1 + kB) comb
    let initSt : RankScanSt := ⟨false, 0, 0, 0, 0, h, kB⟩
    let leftRanked := rankScanL initSt sorted
    let rightRanked := rankScanR initSt sorted
    let leftSorted := radixSortLSB (kB + h) leftRanked
    let rightSorted := radixSortLSB (kB + r + h) rightRanked
    (groupTabRun ⟨k, 0, []⟩ leftSorted, groupTabRun ⟨2 ^ r * k, 0, []⟩ rightSorted)

private def bitsToBS (k : ℕ) (bs : List Bool) : BitString k := fun i => bs.getD i.val false

private theorem bitsToBS_lowBits (k j : ℕ) (hj : j < 2 ^ k) :
    bitsToBS k (BitString.lowBits k j) = (BitString.equivFin k).symm ⟨j, hj⟩ := by
  funext i
  simp [bitsToBS, BitString.lowBits, List.getD_eq_getElem?_getD, BitString.equivFin_symm_apply]

private theorem foldl_max_ge_init {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    a ≤ l.foldl (fun acc x => max acc (f x)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons _ _ ih => exact (le_max_left _ _).trans (ih _)

private theorem le_foldl_max_mem {α : Type*} (f : α → ℕ) {l : List α} {x : α} (hx : x ∈ l)
    (a : ℕ) : f x ≤ l.foldl (fun acc y => max acc (f y)) a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact (le_max_right _ _).trans (foldl_max_ge_init f ys _)
    · exact ih hx' _

private theorem foldl_max_le_bound {α : Type*} (f : α → ℕ) (l : List α) {a B : ℕ}
    (ha : a ≤ B) (hl : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc x => max acc (f x)) a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max_le ha (hl x List.mem_cons_self)) fun y hy => hl y (List.mem_cons_of_mem _ hy)

private theorem length_mem_le_encList {α : Type*} (enc : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [encList_cons, List.length_append, length_delimit]
    rcases List.mem_cons.1 hx with rfl | ht
    · omega
    · have := ih ht; omega

private theorem maxThrBits_le_encList (gs : List IntLTFCode) :
    maxThrBits gs ≤ (encList encIntLTFCode gs).length := by
  refine foldl_max_le_bound _ gs (Nat.zero_le _) fun g hg => ?_
  have hg_len : (encIntLTFCode g).length ≤ (encList encIntLTFCode gs).length :=
    length_mem_le_encList encIntLTFCode hg
  have hth : g.threshold.natAbs.size ≤ (encIntLTFCode g).length := by
    rw [encIntLTFCode_apply, encIntLTFCodeFields, length_encProd, length_encIntBin]
    dsimp only; omega
  have hws : g.weights.foldl (fun a w => max a w.natAbs.size) 0 ≤ (encIntLTFCode g).length := by
    refine foldl_max_le_bound _ g.weights (Nat.zero_le _) fun w hw => ?_
    have hw_len : (encIntBin w).length ≤ (encList encIntBin g.weights).length :=
      length_mem_le_encList encIntBin hw
    rw [length_encIntBin] at hw_len
    rw [encIntLTFCode_apply, encIntLTFCodeFields, length_encProd]; dsimp only
    omega
  exact max_le (hth.trans hg_len) (hws.trans hg_len)

private theorem natAbs_weightedBitSum_lt (ws : List ℤ) (bs : List Bool) (B : ℕ)
    (hws : ∀ w ∈ ws, w.natAbs.size ≤ B) :
    (weightedBitSum ws bs).natAbs < 2 ^ (B + bs.length) := by
  rw [weightedBitSum_eq_sum]
  have hterm : ∀ i : Fin bs.length,
      (ws.getD i.val 0 * ((bs.getD i.val false).toNat : ℤ)).natAbs < 2 ^ B := by
    intro i
    cases bs.getD i.val false
    · simp
    · simp only [Bool.toNat_true, Int.natCast_one, mul_one, List.getD_eq_getElem?_getD]
      cases hw : ws[i.val]? with
      | none => simp
      | some w =>
        exact (Nat.lt_size_self w.natAbs).trans_le
          (Nat.pow_le_pow_right (by decide) (hws w (List.mem_of_getElem? hw)))
  have hsum := Int.natAbs_sum_le (Finset.univ : Finset (Fin bs.length))
    (fun i => ws.getD i.val 0 * ((bs.getD i.val false).toNat : ℤ))
  have hcard : ∑ i : Fin bs.length,
      (ws.getD i.val 0 * ((bs.getD i.val false).toNat : ℤ)).natAbs ≤ bs.length * (2 ^ B - 1) := by
    calc _ ≤ ∑ _i : Fin bs.length, (2 ^ B - 1) :=
          Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hterm i)
      _ = bs.length * (2 ^ B - 1) := by simp
  rw [pow_add, Nat.mul_comm (2 ^ B)]
  calc _ ≤ bs.length * (2 ^ B - 1) := hsum.trans hcard
    _ ≤ bs.length * 2 ^ B := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ < 2 ^ bs.length * 2 ^ B := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos B)

private theorem shift_bounds_of_mem_gs {gs : List IntLTFCode} {g : IntLTFCode}
    (hg : g ∈ gs) {h r : ℕ}
    {xBs yBs gBs : List Bool} (hx : xBs.length = h) (hy : yBs.length = h) (hgb : gBs.length = r) :
    let W := maxThrBits gs + (h + h + r) + 2
    let twoPowW : ℤ := ((2 ^ W : ℕ) : ℤ)
    let α := weightedBitSum g.weights xBs
    let t := g.threshold - weightedBitSum (g.weights.drop h) yBs -
      weightedBitSum (g.weights.drop (h + h)) gBs
    0 ≤ α + twoPowW ∧ (α + twoPowW).toNat < 2 ^ (W + 1) ∧
    0 ≤ t + twoPowW ∧ (t + twoPowW).toNat < 2 ^ (W + 1) := by
  intro W twoPowW α t
  set B := maxThrBits gs
  have hg_bd : max g.threshold.natAbs.size
      (g.weights.foldl (fun a w => max a w.natAbs.size) 0) ≤ B :=
    le_foldl_max_mem (fun g : IntLTFCode => max g.threshold.natAbs.size
      (g.weights.foldl (fun a w => max a w.natAbs.size) 0)) hg 0
  have hth_bd : g.threshold.natAbs < 2 ^ B :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans hg_bd))
  have hw_bd : ∀ w ∈ g.weights, w.natAbs.size ≤ B := fun w hw =>
    (le_foldl_max_mem (fun z : ℤ => z.natAbs.size) hw 0).trans ((le_max_right _ _).trans hg_bd)
  have hα_lt : α.natAbs < 2 ^ (B + h) := by
    have := natAbs_weightedBitSum_lt g.weights xBs B hw_bd; rwa [hx] at this
  have hβ_lt : (weightedBitSum (g.weights.drop h) yBs).natAbs < 2 ^ (B + h) := by
    have := natAbs_weightedBitSum_lt (g.weights.drop h) yBs B
      fun w hw => hw_bd w (List.mem_of_mem_drop hw)
    rwa [hy] at this
  have hδ_lt : (weightedBitSum (g.weights.drop (h + h)) gBs).natAbs < 2 ^ (B + r) := by
    have := natAbs_weightedBitSum_lt (g.weights.drop (h + h)) gBs B
      fun w hw => hw_bd w (List.mem_of_mem_drop hw)
    rwa [hgb] at this
  have h2Bh : 2 ^ (B + h) ≤ 2 ^ (B + (h + h + r)) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2Br : 2 ^ (B + r) ≤ 2 ^ (B + (h + h + r)) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2B : 2 ^ B ≤ 2 ^ (B + (h + h + r)) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2W : 2 ^ W = 4 * 2 ^ (B + (h + h + r)) := by
    dsimp only [W]; rw [pow_add]; ring
  have hα_W : α.natAbs < 2 ^ W := by omega
  have ht_W : t.natAbs < 2 ^ W := by
    have h1 : t.natAbs ≤ g.threshold.natAbs +
        (weightedBitSum (g.weights.drop h) yBs).natAbs +
        (weightedBitSum (g.weights.drop (h + h)) gBs).natAbs := by
      dsimp only [t]; omega
    omega
  have hα_nn : 0 ≤ α + twoPowW := by dsimp only [twoPowW]; omega
  have ht_nn : 0 ≤ t + twoPowW := by dsimp only [twoPowW]; omega
  have h2W1 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [pow_succ']
  refine ⟨hα_nn, ?_, ht_nn, ?_⟩ <;> (dsimp only [twoPowW] at *; omega)

private theorem weightedBitSum_drop_eq (ws : List ℤ) (off : ℕ) {k : ℕ} {bs : List Bool}
    (hbs : bs.length = k) :
    weightedBitSum (ws.drop off) bs =
      ∑ i : Fin k, ws.getD (off + i.val) 0 * ((bitsToBS k bs i).toNat : ℤ) := by
  subst hbs
  rw [weightedBitSum_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, bitsToBS]

private theorem range_mul_eq_flatMap (A B : ℕ) :
    List.range (B * A) =
      (List.range B).flatMap fun j => (List.range A).map fun v => v + A * j := by
  induction B with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, List.range_add, List.range_succ, List.flatMap_append, ih,
      List.flatMap_singleton]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    ring

private theorem rankScanL_append (st : RankScanSt) (a b : List (List Bool × RankItem)) :
    rankScanL st (a ++ b) = rankScanL st a ++ rankScanL (a.foldl rankScanNext st) b := by
  induction a generalizing st with
  | nil => rfl
  | cons x xs ih => simp [rankScanL, List.foldl_cons, ih, List.append_assoc]

private theorem rankScanR_append (st : RankScanSt) (a b : List (List Bool × RankItem)) :
    rankScanR st (a ++ b) = rankScanR st a ++ rankScanR (a.foldl rankScanNext st) b := by
  induction a generalizing st with
  | nil => rfl
  | cons x xs ih => simp [rankScanR, List.foldl_cons, ih, List.append_assoc]

private theorem zipIdx_eq_map_range {α : Type*} (l : List α) (d : α) :
    l.zipIdx = (List.range l.length).map fun i => (l.getD i d, i) := by
  refine List.ext_getElem (by simp only [List.length_zipIdx, List.length_map, List.length_range])
    fun i hi _ => by
      have hil : i < l.length := by simpa only [List.length_zipIdx] using hi
      simp only [List.getElem_zipIdx, zero_add, List.getElem_map, List.getElem_range,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]

private theorem foldl_rankScanNext_h_kB (xs : List (List Bool × RankItem)) (st : RankScanSt) :
    (xs.foldl rankScanNext st).h = st.h ∧ (xs.foldl rankScanNext st).kB = st.kB := by
  induction xs generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih => simp only [List.foldl_cons]; exact ih (rankScanNext st x)

private theorem rankScan_bucket (st : RankScanSt) (j v : ℕ) (B : List (List Bool × RankItem))
    (hB : ∀ p ∈ B, p.2.gateIdx = j ∧ p.2.sortVal = v)
    (hprev : st.hasPrev = true → st.prevJ < j ∨ (st.prevJ = j ∧ st.prevVal < v)) :
    let tot0 := if st.hasPrev && (j == st.prevJ) then st.totalL else 0
    rankScanL st B = (B.filter (!·.2.isRight)).map (fun item =>
      (BitString.lowBits st.kB j ++ item.2.xyBits,
        (item.2.xyBits, BitString.lowBits (st.h + 1) tot0))) ∧
    rankScanR st B = (B.filter (·.2.isRight)).map (fun item =>
      (BitString.lowBits st.kB j ++ item.2.gBits ++ item.2.xyBits,
        (item.2.xyBits, BitString.lowBits (st.h + 1) tot0))) ∧
    ((B.foldl rankScanNext st).hasPrev = true →
      (B.foldl rankScanNext st).prevJ < j ∨
        ((B.foldl rankScanNext st).prevJ = j ∧ (B.foldl rankScanNext st).prevVal < v + 1)) ∧
    (if (B.foldl rankScanNext st).hasPrev && (j == (B.foldl rankScanNext st).prevJ)
      then (B.foldl rankScanNext st).totalL else 0) =
      tot0 + (B.filter (!·.2.isRight)).length := by
  intro tot0
  have hsame : ∀ (tot : ℕ) (xs : List (List Bool × RankItem)),
      (∀ p ∈ xs, p.2.gateIdx = j ∧ p.2.sortVal = v) →
      let st1 : RankScanSt := ⟨true, j, v, tot, tot0, st.h, st.kB⟩
      rankScanL st1 xs = (xs.filter (!·.2.isRight)).map (fun item =>
        (BitString.lowBits st.kB j ++ item.2.xyBits,
          (item.2.xyBits, BitString.lowBits (st.h + 1) tot0))) ∧
      rankScanR st1 xs = (xs.filter (·.2.isRight)).map (fun item =>
        (BitString.lowBits st.kB j ++ item.2.gBits ++ item.2.xyBits,
          (item.2.xyBits, BitString.lowBits (st.h + 1) tot0))) ∧
      xs.foldl rankScanNext st1 =
        ⟨true, j, v, tot + (xs.filter (!·.2.isRight)).length, tot0, st.h, st.kB⟩ := by
    intro tot xs
    induction xs generalizing tot with
    | nil => intro _; simp only [rankScanL, rankScanR, List.filter_nil, List.map_nil,
        List.length_nil, add_zero, List.foldl_nil, and_self]
    | cons x rest ih =>
      intro hxs
      obtain ⟨hxj, hxv⟩ := hxs x List.mem_cons_self
      have hrest : ∀ p ∈ rest, p.2.gateIdx = j ∧ p.2.sortVal = v :=
        fun p hp => hxs p (List.mem_cons_of_mem _ hp)
      cases hxr : x.2.isRight
      · have hnxt : rankScanNext ⟨true, j, v, tot, tot0, st.h, st.kB⟩ x =
            ⟨true, j, v, tot + 1, tot0, st.h, st.kB⟩ := by
          simp only [rankScanNext, hxj, hxv, hxr, beq_self_eq_true, Bool.and_self, ↓reduceIte,
            Bool.false_eq_true]
        obtain ⟨ihL, ihR, ihS⟩ := ih (tot + 1) hrest
        simp only [rankScanL, rankScanR, rankScanEmitL, rankScanEmitR, hxj, hxv, hxr,
          beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.false_eq_true, List.singleton_append,
          List.nil_append, List.filter_cons, Bool.not_false, List.map_cons, List.length_cons,
          List.foldl_cons, hnxt]
        rw [ihL, ihR, ihS]
        refine ⟨rfl, rfl, ?_⟩
        congr 1; omega
      · have hnxt : rankScanNext ⟨true, j, v, tot, tot0, st.h, st.kB⟩ x =
            ⟨true, j, v, tot, tot0, st.h, st.kB⟩ := by
          simp only [rankScanNext, hxj, hxv, hxr, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        obtain ⟨ihL, ihR, ihS⟩ := ih tot hrest
        simp only [rankScanL, rankScanR, rankScanEmitL, rankScanEmitR, hxj, hxv, hxr,
          beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
          List.singleton_append, List.nil_append, List.filter_cons, List.map_cons, List.foldl_cons,
          hnxt]
        rw [ihL, ihR, ihS]
        exact ⟨rfl, rfl, rfl⟩
  cases B with
  | nil =>
    simp only [rankScanL, rankScanR, List.foldl_nil, List.filter_nil, List.map_nil,
      List.length_nil, add_zero]
    refine ⟨trivial, trivial, fun hp => ?_, rfl⟩
    rcases hprev hp with hlt | ⟨h1, h2⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨h1, Nat.lt_succ_of_lt h2⟩
  | cons a t =>
    obtain ⟨haj, hav⟩ := hB a List.mem_cons_self
    have ht : ∀ p ∈ t, p.2.gateIdx = j ∧ p.2.sortVal = v :=
      fun p hp => hB p (List.mem_cons_of_mem _ hp)
    have hnf : (st.hasPrev && (j == st.prevJ) && (v == st.prevVal)) = false :=
      Bool.eq_false_iff.2 fun hc => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hprev hc.1.1 with hlt | ⟨_, hlt⟩ <;> omega
    cases har : a.2.isRight
    · have hnxt : rankScanNext st a =
          ⟨true, j, v, tot0 + 1, tot0, st.h, st.kB⟩ := by
        simp only [rankScanNext, haj, hav, har, hnf, Bool.false_eq_true, ↓reduceIte, tot0]
      obtain ⟨ihL, ihR, ihS⟩ := hsame (tot0 + 1) t ht
      simp only [rankScanL, rankScanR, rankScanEmitL, rankScanEmitR, haj, hav, har, hnf,
        Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.nil_append, List.filter_cons,
        Bool.not_false, List.map_cons, List.length_cons, List.foldl_cons, hnxt]
      rw [ihL, ihR, ihS]
      refine ⟨rfl, rfl, fun _ => Or.inr ⟨rfl, Nat.lt_succ_self v⟩, ?_⟩
      simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]; omega
    · have hnxt : rankScanNext st a =
          ⟨true, j, v, tot0, tot0, st.h, st.kB⟩ := by
        simp only [rankScanNext, haj, hav, har, hnf, Bool.false_eq_true, ↓reduceIte, tot0]
      obtain ⟨ihL, ihR, ihS⟩ := hsame tot0 t ht
      simp only [rankScanL, rankScanR, rankScanEmitL, rankScanEmitR, haj, hav, har, hnf,
        Bool.false_eq_true, ↓reduceIte, Bool.not_true, List.singleton_append, List.nil_append,
        List.filter_cons, List.map_cons, List.foldl_cons, hnxt]
      rw [ihL, ihR, ihS]
      refine ⟨rfl, rfl, fun _ => Or.inr ⟨rfl, Nat.lt_succ_self v⟩, ?_⟩
      simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]

private theorem rankScan_buckets (comb : List (List Bool × RankItem)) (h kB K V : ℕ) :
    let rkOf (j v : ℕ) : ℕ :=
      (comb.filter fun p => p.2.gateIdx == j && !p.2.isRight && decide (p.2.sortVal < v)).length
    let seg := (List.range K).flatMap fun j =>
      (List.range V).flatMap fun v =>
        comb.filter fun p => p.2.gateIdx == j && p.2.sortVal == v
    rankScanL ⟨false, 0, 0, 0, 0, h, kB⟩ seg = ((List.range K).flatMap fun j =>
      (List.range V).flatMap fun v =>
        ((comb.filter fun p => p.2.gateIdx == j && p.2.sortVal == v).filter
          (!·.2.isRight)).map fun item =>
            (BitString.lowBits kB j ++ item.2.xyBits,
              (item.2.xyBits, BitString.lowBits (h + 1) (rkOf j v)))) ∧
    rankScanR ⟨false, 0, 0, 0, 0, h, kB⟩ seg = ((List.range K).flatMap fun j =>
      (List.range V).flatMap fun v =>
        ((comb.filter fun p => p.2.gateIdx == j && p.2.sortVal == v).filter
          (·.2.isRight)).map fun item =>
            (BitString.lowBits kB j ++ item.2.gBits ++ item.2.xyBits,
              (item.2.xyBits, BitString.lowBits (h + 1) (rkOf j v)))) := by
  intro rkOf
  have hscan_j : ∀ (j : ℕ) (st : RankScanSt),
      st.h = h → st.kB = kB → (st.hasPrev = true → st.prevJ < j) → ∀ N,
        let seg := (List.range N).flatMap fun v =>
          comb.filter fun p => p.2.gateIdx == j && p.2.sortVal == v
        rankScanL st seg = ((List.range N).flatMap fun v =>
          ((comb.filter fun p => p.2.gateIdx == j && p.2.sortVal == v).filter
            (!·.2.isRight)).map fun item =>
              (BitString.lowBits kB j ++ item.2.xyBits,
                (item.2.xyBits, BitString.lowBits (h + 1) (rkOf j v)))) ∧
        rankScanR st seg = ((List.range N).flatMap fun v =>
          ((comb.filter fun p => p.2.gateIdx == j && p.2.sortVal == v).filter
            (·.2.isRight)).map fun item =>
              (BitString.lowBits kB j ++ item.2.gBits ++ item.2.xyBits,
                (item.2.xyBits, BitString.lowBits (h + 1) (rkOf j v)))) ∧
        ((seg.foldl rankScanNext st).hasPrev = true →
          (seg.foldl rankScanNext st).prevJ < j ∨
            ((seg.foldl rankScanNext st).prevJ = j ∧
              (seg.foldl rankScanNext st).prevVal < N)) ∧
        (if (seg.foldl rankScanNext st).hasPrev && (j == (seg.foldl rankScanNext st).prevJ)
          then (seg.foldl rankScanNext st).totalL else 0) = rkOf j N := by
    intro j st hsh hsk hprev N
    induction N with
    | zero =>
      have hrk0 : rkOf j 0 = 0 := by
        dsimp only [rkOf]
        rw [List.filter_eq_nil_iff.2 fun _ _ => by simp only [Nat.not_lt_zero, decide_false,
          Bool.and_false, Bool.false_eq_true, not_false_eq_true], List.length_nil]
      have hnotJ : (st.hasPrev && (j == st.prevJ)) = false := by
        cases hp : st.hasPrev
        · rfl
        · simp only [Bool.true_and, beq_eq_false_iff_ne]; have := hprev hp; omega
      refine ⟨by simp only [List.range_zero, List.flatMap_nil, rankScanL],
        by simp only [List.range_zero, List.flatMap_nil, rankScanR],
        fun hp => Or.inl (hprev hp), ?_⟩
      simp only [List.range_zero, List.flatMap_nil, List.foldl_nil, hnotJ, Bool.false_eq_true,
        ↓reduceIte, hrk0]
    | succ v ih =>
      obtain ⟨ihL, ihR, ihP, ihT⟩ := ih
      set segPrev := (List.range v).flatMap fun u =>
        comb.filter fun p => p.2.gateIdx == j && p.2.sortVal == u
      set B := comb.filter fun p => p.2.gateIdx == j && p.2.sortVal == v
      set st1 := segPrev.foldl rankScanNext st
      have hst1 := foldl_rankScanNext_h_kB segPrev st
      obtain ⟨hbL, hbR, hbP, hbT⟩ := rankScan_bucket st1 j v B
        (fun p hp => by
          simpa only [Bool.and_eq_true, beq_iff_eq] using (List.mem_filter.1 hp).2) ihP
      have hrk_succ : rkOf j (v + 1) = rkOf j v + (B.filter (!·.2.isRight)).length := by
        dsimp only [rkOf, B]
        rw [List.length_eq_length_filter_add (fun p => decide (p.2.sortVal < v))]
        congr 1
        · rw [List.filter_filter]; congr 1; refine List.filter_congr fun p _ => ?_
          rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun ⟨hlt, ⟨hj, hr⟩, _⟩ => ⟨⟨hj, hr⟩, hlt⟩,
            fun ⟨⟨hj, hr⟩, hlt⟩ => ⟨hlt, ⟨hj, hr⟩, by omega⟩⟩
        · rw [List.filter_filter, List.filter_filter]; congr 1
          refine List.filter_congr fun p _ => ?_
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
            decide_eq_false_iff_not]
          exact ⟨fun ⟨hnl, ⟨hj, hr⟩, hlt⟩ => ⟨hr, hj, by omega⟩,
            fun ⟨hr, hj, hv⟩ => ⟨by omega, ⟨hj, hr⟩, by omega⟩⟩
      dsimp only
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, rankScanL_append,
        rankScanR_append, List.foldl_append, ihL, ihR]
      dsimp only [segPrev, st1, B] at hbL hbR hbP hbT ihT ⊢
      rw [ihT] at hbT
      rw [hbL, hbR, hst1.1.trans hsh, hst1.2.trans hsk, ihT]
      simp only [List.flatMap_append, List.flatMap_singleton]
      exact ⟨trivial, trivial, hbP, hrk_succ ▸ hbT⟩
  have hscan_all : ∀ J,
      let seg := (List.range J).flatMap fun j =>
        (List.range V).flatMap fun v =>
          comb.filter fun p => p.2.gateIdx == j && p.2.sortVal == v
      rankScanL ⟨false, 0, 0, 0, 0, h, kB⟩ seg = ((List.range J).flatMap fun j =>
        (List.range V).flatMap fun v =>
          ((comb.filter fun p => p.2.gateIdx == j && p.2.sortVal == v).filter
            (!·.2.isRight)).map fun item =>
              (BitString.lowBits kB j ++ item.2.xyBits,
                (item.2.xyBits, BitString.lowBits (h + 1) (rkOf j v)))) ∧
      rankScanR ⟨false, 0, 0, 0, 0, h, kB⟩ seg = ((List.range J).flatMap fun j =>
        (List.range V).flatMap fun v =>
          ((comb.filter fun p => p.2.gateIdx == j && p.2.sortVal == v).filter
            (·.2.isRight)).map fun item =>
              (BitString.lowBits kB j ++ item.2.gBits ++ item.2.xyBits,
                (item.2.xyBits, BitString.lowBits (h + 1) (rkOf j v)))) ∧
      ((seg.foldl rankScanNext ⟨false, 0, 0, 0, 0, h, kB⟩).hasPrev = true →
        (seg.foldl rankScanNext ⟨false, 0, 0, 0, 0, h, kB⟩).prevJ < J) := by
    intro J
    induction J with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, rankScanL, rankScanR, List.foldl_nil,
        Bool.false_eq_true, IsEmpty.forall_iff, and_self]
    | succ j ih =>
      obtain ⟨ihL, ihR, ihP⟩ := ih
      have hhk := foldl_rankScanNext_h_kB ((List.range j).flatMap fun j =>
        (List.range V).flatMap fun v =>
          comb.filter fun p => p.2.gateIdx == j && p.2.sortVal == v) ⟨false, 0, 0, 0, 0, h, kB⟩
      obtain ⟨sL, sR, sP, _⟩ := hscan_j j _ hhk.1 hhk.2 ihP V
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        rankScanL_append, rankScanR_append, List.foldl_append, ihL, ihR, sL, sR]
      refine ⟨trivial, trivial, fun hp => ?_⟩
      rcases sP hp with h1 | ⟨h1, _⟩ <;> omega
  obtain ⟨hL, hR, _⟩ := hscan_all K
  exact ⟨hL, hR⟩

private theorem radixSortLSB_pairwise {α : Type*} (k : ℕ) (l : List (List Bool × α)) :
    (radixSortLSB k l).Pairwise (fun p q => evalBits k p.1 ≤ evalBits k q.1) := by
  rw [radixSortLSB_eq, List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine List.pairwise_iff_getElem.2 fun a b ha hb _ => ?_
    have hpa : evalBits k (l.filter (fun p => evalBits k p.1 == i))[a].1 = i := by
      simpa only [beq_iff_eq] using (List.mem_filter.1 (List.getElem_mem ha)).2
    have hpb : evalBits k (l.filter (fun p => evalBits k p.1 == i))[b].1 = i := by
      simpa only [beq_iff_eq] using (List.mem_filter.1 (List.getElem_mem hb)).2
    omega
  · refine List.pairwise_lt_range.imp fun {i j} hij p hp q hq => ?_
    have hpi : evalBits k p.1 = i := by simpa only [beq_iff_eq] using (List.mem_filter.1 hp).2
    have hqj : evalBits k q.1 = j := by simpa only [beq_iff_eq] using (List.mem_filter.1 hq).2
    omega

private theorem radixSortLSB_eq_of_perm_pairwise {α : Type*} (b : ℕ)
    {L₁ L₂ : List (List Bool × α)} (hp : L₁.Perm L₂)
    (hpw : L₂.Pairwise fun p q => evalBits b p.1 < evalBits b q.1) :
    radixSortLSB b L₁ = L₂ := by
  have hperm_rs : (radixSortLSB b L₁).Perm L₂ := (perm_radixSortLSB b L₁).trans hp
  have hnd_keys : ((radixSortLSB b L₁).map fun p => evalBits b p.1).Nodup :=
    (hperm_rs.map _).nodup_iff.2
      (List.nodup_iff_pairwise_ne.2 ((List.pairwise_map.2 hpw).imp Nat.ne_of_lt))
  have hpw_rs : (radixSortLSB b L₁).Pairwise fun p q => evalBits b p.1 < evalBits b q.1 :=
    ((radixSortLSB_pairwise b L₁).and
      (List.pairwise_map.1 (List.nodup_iff_pairwise_ne.1 hnd_keys))).imp
      fun h => lt_of_le_of_ne h.1 h.2
  exact hperm_rs.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _))
    hpw_rs hpw

private theorem pairwise_flatMap_range_bucket {α : Type*} (N S base : ℕ)
    (f : ℕ → List α) (key : α → ℕ)
    (hinner : ∀ x < N, (f x).Pairwise fun p q => key p < key q)
    (hbound : ∀ x < N, ∀ p ∈ f x, base + S * x ≤ key p ∧ key p < base + S * (x + 1)) :
    ((List.range N).flatMap f).Pairwise fun p q => key p < key q := by
  rw [List.pairwise_flatMap]
  refine ⟨fun x hx => hinner x (List.mem_range.1 hx),
    List.Pairwise.imp_of_mem (fun {x₁ x₂} hx₁ hx₂ hlt p hp q hq => ?_)
      List.pairwise_lt_range⟩
  have h1 := (hbound x₁ (List.mem_range.1 hx₁) p hp).2
  have h2 := (hbound x₂ (List.mem_range.1 hx₂) q hq).1
  have h3 : S * (x₁ + 1) ≤ S * x₂ := Nat.mul_le_mul_left S hlt
  omega

private theorem groupTabRun_blocks (blockLen : ℕ) (hbl : 0 < blockLen)
    (blocks : List (List Bool × List (List Bool × List Bool)))
    (hlen : ∀ b ∈ blocks, b.2.length = blockLen) :
    groupTabRun ⟨blockLen, 0, []⟩
      (blocks.flatMap fun b => b.2.map fun p => (p.1, (b.1, p.2))) =
    blocks.map fun b => b.1 ++ (b.2.map Prod.snd).flatten := by
  have hone : ∀ (prefixBits : List Bool) (ps : List (List Bool × List Bool))
      (pos : ℕ) (acc : List Bool) (rest : List (List Bool × (List Bool × List Bool))),
      pos + ps.length = blockLen →
      (pos = 0 → acc = []) →
      (0 < ps.length) →
      groupTabRun ⟨blockLen, pos, acc⟩
        ((ps.map fun p => (p.1, (prefixBits, p.2))) ++ rest) =
        ((if pos = 0 then prefixBits else acc) ++ (ps.map Prod.snd).flatten) ::
          groupTabRun ⟨blockLen, 0, []⟩ rest := by
    intro pref ps
    induction ps with
    | nil => intro _ _ _ _ _ hpos; simp at hpos
    | cons p t ih =>
      intro pos acc rest hsum h0 _
      cases t with
      | nil =>
        have hlast : blockLen ≤ pos + 1 := by simp at hsum; omega
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.flatten_cons, List.flatten_nil, List.append_nil, groupTabRun, groupTabEmit,
          groupTabNext, hlast, decide_true, ↓reduceIte]
        by_cases hp0 : pos = 0 <;> simp [hp0]
      | cons p' t' =>
        have hne : ¬ blockLen ≤ pos + 1 := by simp at hsum; omega
        rw [List.map_cons, List.cons_append, groupTabRun, groupTabEmit, groupTabNext]
        simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        have hih := ih (pos + 1)
          (if (pos == 0) = true then pref ++ p.2 else acc ++ p.2) rest
          (by simp at hsum ⊢; omega) (by intro h; omega) (by simp)
        rw [hih]
        congr 1
        by_cases hp0 : pos = 0 <;> simp [hp0, List.append_assoc]
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.2.length = blockLen := hlen b List.mem_cons_self
    simp only [List.flatMap_cons, List.map_cons]
    rw [hone b.1 b.2 0 [] _ (by omega) (fun _ => rfl) (by omega)]
    simp [ih fun b' hb' => hlen b' (List.mem_cons_of_mem _ hb')]

/-- Exact correspondence between `buildLeafTablesFast` and `splitLeftLeaves`/`splitRightLeaves`. -/
private theorem buildLeafTablesFast_eq {h r : ℕ} (C : ACC0Thr.AccThrCircuit (h + h + r) 1) :
    buildLeafTablesFast h r C.thr =
      (List.ofFn fun xIdx : Fin (2 ^ h) =>
          List.ofFn (C.splitLeftLeaves ((BitString.equivFin h).symm xIdx)),
       List.ofFn fun yIdx : Fin (2 ^ h) =>
          List.ofFn (C.splitRightLeaves ((BitString.equivFin h).symm yIdx))) := by
  dsimp only [buildLeafTablesFast]
  by_cases hne : C.thr.isEmpty = true
  · have hgs : C.thr.length = 0 := by rw [List.isEmpty_iff.1 hne]; rfl
    simp only [hne, ↓reduceIte, Prod.mk.injEq]
    have hzero {m : ℕ} (f : Fin h → Bool) (g : Fin m → Bool) (hm : m = 0) :
        List.ofFn (Fin.append f g) = List.ofFn f := by
      subst hm
      simp only [List.ofFn_fin_append, List.ofFn_zero, List.append_nil]
    have hall : allMasks h =
        List.ofFn fun i : Fin (2 ^ h) => List.ofFn ((BitString.equivFin h).symm i) := by
      rw [allMasks_eq, List.map_range_eq_ofFn]
      exact congrArg List.ofFn (funext fun i => BitString.lowBits_eq_ofFn_equivFin_symm h i)
    rw [hall]
    dsimp only [ACC0Thr.AccThrCircuit.splitLeftLeaves, ACC0Thr.AccThrCircuit.splitRightLeaves]
    constructor <;>
    · refine congrArg List.ofFn (funext fun i => (hzero _ _ ?_).symm)
      rw [hgs]; ring
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]
    set k := C.thr.length
    have hk_pos : 0 < k :=
      List.length_pos_of_ne_nil fun h0 => hne (by simp only [h0, List.isEmpty_nil])
    set kB := k.size
    have hk_lt : k < 2 ^ kB := Nat.lt_size_self k
    set W := maxThrBits C.thr + (h + h + r) + 2
    set twoPowW : ℤ := ((2 ^ W : ℕ) : ℤ)
    set L_it := buildLeftItems h W kB twoPowW C.thr
    set R_it := buildRightItems h r W kB twoPowW C.thr
    set comb := L_it ++ R_it
    set sorted := radixSortLSB (W + 1 + kB) comb
    have hL_isRight : ∀ p ∈ L_it, p.2.isRight = false := by
      intro p hp
      dsimp only [L_it, buildLeftItems] at hp
      obtain ⟨_, _, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; rfl
    have hR_isRight : ∀ p ∈ R_it, p.2.isRight = true := by
      intro p hp
      dsimp only [R_it, buildRightItems] at hp
      obtain ⟨_, _, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨_, _, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; rfl
    -- 1. Key evaluation for every item in `comb`.
    have hzip_mem : ∀ {p : IntLTFCode × ℕ}, p ∈ C.thr.zipIdx → p.2 < k ∧ p.1 ∈ C.thr := by
      intro p hp
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hp
      have hidx_k : idx < k := by simpa only [k, List.length_zipIdx] using hidx
      simp only [List.getElem_zipIdx, zero_add] at hget
      subst hget
      exact ⟨hidx_k, List.getElem_mem hidx_k⟩
    have hkey (idx val : ℕ) (hidx : idx < k) (hval : val < 2 ^ (W + 1)) :
        evalBits (W + 1 + kB) (BitString.lowBits (W + 1) val ++ BitString.lowBits kB idx) =
          val + 2 ^ (W + 1) * idx := by
      rw [evalBits_append kB (BitString.length_lowBits _ _),
        evalBits_lowBits (W + 1) _ hval, evalBits_lowBits kB idx (hidx.trans hk_lt)]
    have hcomb_eval : ∀ p ∈ comb,
        p.2.gateIdx < k ∧ p.2.sortVal < 2 ^ (W + 1) ∧
        evalBits (W + 1 + kB) p.1 = p.2.sortVal + 2 ^ (W + 1) * p.2.gateIdx := by
      intro p hp
      rcases List.mem_append.1 hp with hL | hR
      · dsimp only [L_it, buildLeftItems] at hL
        obtain ⟨x, hx, hL⟩ := List.mem_flatMap.1 hL
        obtain ⟨⟨g, j⟩, hgj, rfl⟩ := List.mem_map.1 hL
        obtain ⟨hj, hg⟩ := hzip_mem hgj
        have hxlen : x.length = h := mem_allMasks_length hx
        have hvl := (shift_bounds_of_mem_gs hg hxlen hxlen (BitString.length_lowBits r 0)).2.1
        exact ⟨hj, hvl, hkey j _ hj hvl⟩
      · dsimp only [R_it, buildRightItems] at hR
        obtain ⟨y, hy, hR⟩ := List.mem_flatMap.1 hR
        obtain ⟨γ, hγ, hR⟩ := List.mem_flatMap.1 hR
        obtain ⟨⟨g, j⟩, hgj, rfl⟩ := List.mem_map.1 hR
        obtain ⟨hj, hg⟩ := hzip_mem hgj
        have hvr := (shift_bounds_of_mem_gs hg (mem_allMasks_length hy) (mem_allMasks_length hy)
          (mem_allMasks_length hγ)).2.2.2
        exact ⟨hj, hvr, hkey j _ hj hvr⟩
    -- 2. Rewrite `sorted` as nested `(j, v)` buckets.
    have hsorted_eq : sorted =
        (List.range (2 ^ kB)).flatMap fun j =>
          (List.range (2 ^ (W + 1))).flatMap fun v =>
            comb.filter fun p => p.2.gateIdx == j && p.2.sortVal == v := by
      dsimp only [sorted]
      rw [radixSortLSB_eq, pow_add, Nat.mul_comm (2 ^ (W + 1)), range_mul_eq_flatMap,
        List.flatMap_assoc]
      refine List.flatMap_congr fun j _ => ?_
      rw [List.flatMap_map]
      refine List.flatMap_congr fun v hv => ?_
      have hv_lt : v < 2 ^ (W + 1) := List.mem_range.1 hv
      refine List.filter_congr fun p hp => ?_
      obtain ⟨_, hvp, hev⟩ := hcomb_eval p hp
      rw [hev, Bool.eq_iff_iff, beq_iff_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      constructor
      · intro h
        have hgate : p.2.gateIdx = j := by
          rcases lt_trichotomy p.2.gateIdx j with hlt | rfl | hlt
          · have := Nat.mul_le_mul_left (2 ^ (W + 1)) hlt
            rw [Nat.mul_succ] at this; omega
          · rfl
          · have := Nat.mul_le_mul_left (2 ^ (W + 1)) hlt
            rw [Nat.mul_succ] at this; omega
        exact ⟨hgate, by rw [hgate] at h; omega⟩
      · rintro ⟨rfl, rfl⟩; rfl
    -- 3. Exact characterization of `rankScanL` and `rankScanR` on `sorted`.
    let rkOf (j v : ℕ) : ℕ :=
      (comb.filter fun p => p.2.gateIdx == j && !p.2.isRight && decide (p.2.sortVal < v)).length
    obtain ⟨hLR_eq, hRR_eq⟩ := rankScan_buckets comb h kB (2 ^ kB) (2 ^ (W + 1))
    -- 4. Connect `rkOf j v` to `rankBelow (C.leftSum ⟨j, hj⟩)`.
    have hzip_eq : C.thr.zipIdx = (List.range k).map fun j => (C.thr.getD j ⟨[], 0⟩, j) :=
      zipIdx_eq_map_range C.thr ⟨[], 0⟩
    have hws_leftSum (j : Fin k) (u : Fin (2 ^ h)) :
        weightedBitSum (C.thr.get j).weights (BitString.lowBits h u.val) =
          C.leftSum j ((BitString.equivFin h).symm u) := by
      have h1 := weightedBitSum_drop_eq (C.thr.get j).weights 0 (BitString.length_lowBits h u.val)
      simp only [List.drop_zero, zero_add, bitsToBS_lowBits h u.val u.isLt] at h1
      exact h1
    have hrk_eq_rankBelow (j : Fin k) (t : ℤ) (ht_nn : 0 ≤ t + twoPowW) :
        rkOf j.val (t + twoPowW).toNat = rankBelow (C.leftSum j) t := by
      dsimp only [rkOf, comb]
      have hR_nil : (R_it.filter fun p => p.2.gateIdx == j.val && !p.2.isRight &&
          decide (p.2.sortVal < (t + twoPowW).toNat)) = [] :=
        List.filter_eq_nil_iff.2 fun p hp => by simp [hR_isRight p hp]
      rw [List.filter_append, hR_nil, List.append_nil]
      dsimp only [L_it, buildLeftItems]
      rw [allMasks_eq, List.flatMap_map, List.filter_flatMap, List.length_flatMap]
      have hone_x (xIdx : ℕ) :
          ((C.thr.zipIdx.map fun p =>
            let val := (weightedBitSum p.1.weights (BitString.lowBits h xIdx) + twoPowW).toNat
            (BitString.lowBits (W + 1) val ++ BitString.lowBits kB p.2,
              (⟨false, p.2, val, BitString.lowBits h xIdx, []⟩ : RankItem))).filter
            fun q => q.2.gateIdx == j.val && !q.2.isRight &&
              decide (q.2.sortVal < (t + twoPowW).toNat)).length =
          if (weightedBitSum (C.thr.get j).weights (BitString.lowBits h xIdx) +
              twoPowW).toNat < (t + twoPowW).toNat then 1 else 0 := by
        have hzip_f : (C.thr.zipIdx.filter fun p => p.2 == j.val) = [(C.thr.get j, j.val)] := by
          rw [hzip_eq, List.filter_map]
          dsimp only [Function.comp_def]
          rw [list_range_filter_unique (N := k) (k := j.val) j.isLt
            (fun idx => idx == j.val) (beq_self_eq_true _) fun _ _ hne => beq_eq_false_iff_ne.2 hne]
          simp only [List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem j.isLt, Option.getD_some, List.get_eq_getElem]
        have hflt_eq : (C.thr.zipIdx.filter fun p =>
            p.2 == j.val && !false &&
              decide ((weightedBitSum p.1.weights (BitString.lowBits h xIdx) +
                twoPowW).toNat < (t + twoPowW).toNat)) =
          (C.thr.zipIdx.filter fun p => p.2 == j.val).filter fun p =>
            decide ((weightedBitSum p.1.weights (BitString.lowBits h xIdx) +
              twoPowW).toNat < (t + twoPowW).toNat) := by
          rw [List.filter_filter]
          refine List.filter_congr fun p _ => by rw [Bool.not_false, Bool.and_true, Bool.and_comm]
        rw [List.filter_map, List.length_map]
        dsimp only [Function.comp_def]
        rw [hflt_eq, hzip_f, List.filter_cons, List.filter_nil]
        by_cases hlt : (weightedBitSum (C.thr.get j).weights (BitString.lowBits h xIdx) +
            twoPowW).toNat < (t + twoPowW).toNat
        · simp only [hlt, decide_true, ↓reduceIte, List.length_singleton]
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      rw [List.map_congr_left fun xIdx _ => hone_x xIdx, List.sum_map_range, rankBelow,
        Finset.card_filter, ← Fintype.sum_equiv (BitString.equivFin h).symm _ _ fun _ => rfl]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hws := hws_leftSum j u
      have hlen_x := BitString.length_lowBits h u.val
      have hα_nn := (shift_bounds_of_mem_gs (List.get_mem C.thr j) hlen_x hlen_x
        (BitString.length_lowBits r 0)).1
      rw [hws] at hα_nn ⊢
      by_cases hc : C.leftSum j ((BitString.equivFin h).symm u) < t
      · have : (C.leftSum j ((BitString.equivFin h).symm u) + twoPowW).toNat <
            (t + twoPowW).toNat := by dsimp only [twoPowW, W] at hα_nn ht_nn ⊢; omega
        simp only [this, ↓reduceIte, hc]
      · have : ¬ (C.leftSum j ((BitString.equivFin h).symm u) + twoPowW).toNat <
            (t + twoPowW).toNat := by dsimp only [twoPowW, W] at hα_nn ht_nn ⊢; omega
        simp only [this, ↓reduceIte, hc]
    -- 5. Express `leftRanked` and `rightRanked` as permutations of the canonical ranked lists.
    have hperm_sorted : sorted.Perm comb := perm_radixSortLSB (W + 1 + kB) comb
    have hperm_filter (p : List Bool × RankItem → Bool) :
        ((List.range (2 ^ kB)).flatMap fun j => (List.range (2 ^ (W + 1))).flatMap fun v =>
          (comb.filter fun q => q.2.gateIdx == j && q.2.sortVal == v).filter p).Perm
          (comb.filter p) := by
      have h1 : ((List.range (2 ^ kB)).flatMap fun j => (List.range (2 ^ (W + 1))).flatMap fun v =>
          (comb.filter fun q => q.2.gateIdx == j && q.2.sortVal == v).filter p) =
          sorted.filter p := by
        rw [hsorted_eq, List.filter_flatMap]
        refine List.flatMap_congr fun j _ => ?_
        rw [List.filter_flatMap]
      exact h1 ▸ hperm_sorted.filter p
    have hbucket_map {α : Type} (p : List Bool × RankItem → Bool)
        (f : ℕ → ℕ → (List Bool × RankItem) → α) :
        ((List.range (2 ^ kB)).flatMap fun j => (List.range (2 ^ (W + 1))).flatMap fun v =>
          ((comb.filter fun q => q.2.gateIdx == j && q.2.sortVal == v).filter p).map
            fun item => f j v item) =
        ((List.range (2 ^ kB)).flatMap fun j => (List.range (2 ^ (W + 1))).flatMap fun v =>
          (comb.filter fun q => q.2.gateIdx == j && q.2.sortVal == v).filter p).map
            fun item => f item.2.gateIdx item.2.sortVal item := by
      rw [List.map_flatMap]
      refine List.flatMap_congr fun j _ => ?_
      rw [List.map_flatMap]
      refine List.flatMap_congr fun v _ => List.map_congr_left fun item hi => ?_
      have hfilt := (List.mem_filter.1 (List.mem_filter.1 hi).1).2
      simp only [Bool.and_eq_true, beq_iff_eq] at hfilt
      rw [hfilt.1, hfilt.2]
    have hL_perm :
        (rankScanL ⟨false, 0, 0, 0, 0, h, kB⟩ sorted).Perm
          (L_it.map fun item =>
            (BitString.lowBits kB item.2.gateIdx ++ item.2.xyBits,
              (item.2.xyBits,
                BitString.lowBits (h + 1) (rkOf item.2.gateIdx item.2.sortVal)))) := by
      rw [hsorted_eq, hLR_eq, hbucket_map (!·.2.isRight)]
      have hflt_L : comb.filter (!·.2.isRight) = L_it := by
        dsimp only [comb]
        rw [List.filter_append,
          List.filter_eq_self.2 (fun p hp => by simp only [hL_isRight p hp, Bool.not_false]),
          List.filter_eq_nil_iff.2 (fun p hp => by simp only [hR_isRight p hp, Bool.not_true,
            Bool.false_eq_true, not_false_eq_true]),
          List.append_nil]
      exact ((hperm_filter (!·.2.isRight)).trans (by rw [hflt_L])).map _
    have hR_perm :
        (rankScanR ⟨false, 0, 0, 0, 0, h, kB⟩ sorted).Perm
          (R_it.map fun item =>
            (BitString.lowBits kB item.2.gateIdx ++ item.2.gBits ++ item.2.xyBits,
              (item.2.xyBits,
                BitString.lowBits (h + 1) (rkOf item.2.gateIdx item.2.sortVal)))) := by
      rw [hsorted_eq, hRR_eq, hbucket_map (·.2.isRight)]
      have hflt_R : comb.filter (·.2.isRight) = R_it := by
        dsimp only [comb]
        rw [List.filter_append,
          List.filter_eq_nil_iff.2 (fun p hp => by simp only [hL_isRight p hp,
            Bool.false_eq_true, not_false_eq_true]),
          List.filter_eq_self.2 (fun p hp => hR_isRight p hp),
          List.nil_append]
      exact ((hperm_filter (·.2.isRight)).trans (by rw [hflt_R])).map _
    -- 6. Canonical sorted Left and Right lists.
    let leftVal (xIdx j : ℕ) : ℕ :=
      (weightedBitSum (C.thr.getD j ⟨[], 0⟩).weights (BitString.lowBits h xIdx) + twoPowW).toNat
    let leftCanon : List (List Bool × (List Bool × List Bool)) :=
      (List.range (2 ^ h)).flatMap fun xIdx => (List.range k).map fun j =>
        let xBs := BitString.lowBits h xIdx
        (BitString.lowBits kB j ++ xBs, (xBs, BitString.lowBits (h + 1) (rkOf j (leftVal xIdx j))))
    let rightVal (yIdx gIdx j : ℕ) : ℕ :=
      let g := C.thr.getD j ⟨[], 0⟩
      let t := g.threshold - weightedBitSum (g.weights.drop h) (BitString.lowBits h yIdx) -
        weightedBitSum (g.weights.drop (h + h)) (BitString.lowBits r gIdx)
      (t + twoPowW).toNat
    let rightCanon : List (List Bool × (List Bool × List Bool)) :=
      (List.range (2 ^ h)).flatMap fun yIdx =>
        (List.range (2 ^ r)).flatMap fun gIdx =>
          (List.range k).map fun j =>
            (BitString.lowBits kB j ++ BitString.lowBits r gIdx ++ BitString.lowBits h yIdx,
              (BitString.lowBits h yIdx, BitString.lowBits (h + 1) (rkOf j (rightVal yIdx gIdx j))))
    have hL_mapped :
        (L_it.map fun item =>
          (BitString.lowBits kB item.2.gateIdx ++ item.2.xyBits,
            (item.2.xyBits, BitString.lowBits (h + 1) (rkOf item.2.gateIdx item.2.sortVal)))) =
          leftCanon := by
      dsimp only [L_it, buildLeftItems, leftCanon, leftVal]
      rw [allMasks_eq, hzip_eq, List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun xIdx _ => by simp only [List.map_map, Function.comp_def]
    have hL_pw : leftCanon.Pairwise fun p q => evalBits (kB + h) p.1 < evalBits (kB + h) q.1 := by
      refine pairwise_flatMap_range_bucket (2 ^ h) (2 ^ kB) 0 _ _ (fun x hx => ?_)
        (fun x hx p hp => ?_)
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {j₁ j₂} hj₁ hj₂ hlt => ?_) List.pairwise_lt_range
        rw [evalBits_append h (BitString.length_lowBits _ _),
          evalBits_append h (BitString.length_lowBits _ _),
          evalBits_lowBits kB j₁ ((List.mem_range.1 hj₁).trans hk_lt),
          evalBits_lowBits kB j₂ ((List.mem_range.1 hj₂).trans hk_lt),
          evalBits_lowBits h x hx]
        omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
        have hjk : j < k := List.mem_range.1 hj
        rw [evalBits_append h (BitString.length_lowBits _ _),
          evalBits_lowBits kB j (hjk.trans hk_lt), evalBits_lowBits h x hx, Nat.mul_add, mul_one]
        have := hjk.trans hk_lt
        omega
    have hL_sorted :
        radixSortLSB (kB + h) (rankScanL ⟨false, 0, 0, 0, 0, h, kB⟩ sorted) = leftCanon :=
      radixSortLSB_eq_of_perm_pairwise (kB + h) (hL_perm.trans (by rw [hL_mapped])) hL_pw
    have hR_mapped :
        (R_it.map fun item =>
          (BitString.lowBits kB item.2.gateIdx ++ item.2.gBits ++ item.2.xyBits,
            (item.2.xyBits, BitString.lowBits (h + 1) (rkOf item.2.gateIdx item.2.sortVal)))) =
          rightCanon := by
      dsimp only [R_it, buildRightItems, rightCanon, rightVal]
      rw [allMasks_eq, allMasks_eq, hzip_eq, List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun yIdx _ => ?_
      rw [List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun gIdx _ => by simp only [List.map_map, Function.comp_def]
    have hR_key (yIdx gIdx j : ℕ) (hy : yIdx < 2 ^ h) (hg : gIdx < 2 ^ r) (hj : j < k) :
        evalBits (kB + r + h)
          (BitString.lowBits kB j ++ BitString.lowBits r gIdx ++ BitString.lowBits h yIdx) =
          j + 2 ^ kB * (gIdx + 2 ^ r * yIdx) := by
      rw [evalBits_append h (by simp only [List.length_append, BitString.length_lowBits]),
        evalBits_append r (BitString.length_lowBits _ _),
        evalBits_lowBits kB j (hj.trans hk_lt), evalBits_lowBits r gIdx hg,
        evalBits_lowBits h yIdx hy, pow_add]
      ring
    have hR_pw :
        rightCanon.Pairwise fun p q => evalBits (kB + r + h) p.1 < evalBits (kB + r + h) q.1 := by
      refine pairwise_flatMap_range_bucket (2 ^ h) (2 ^ (kB + r)) 0 _ _ (fun y hy => ?_)
        (fun y hy p hp => ?_)
      · refine pairwise_flatMap_range_bucket (2 ^ r) (2 ^ kB) (2 ^ (kB + r) * y) _ _
          (fun g hg => ?_) (fun g hg p hp => ?_)
        · rw [List.pairwise_map]
          refine List.Pairwise.imp_of_mem (fun {j₁ j₂} hj₁ hj₂ hlt => ?_) List.pairwise_lt_range
          rw [hR_key y g j₁ hy hg (List.mem_range.1 hj₁),
            hR_key y g j₂ hy hg (List.mem_range.1 hj₂)]
          omega
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
          have hjk : j < k := List.mem_range.1 hj
          rw [hR_key y g j hy hg hjk]
          have h1 : j < 2 ^ kB := hjk.trans hk_lt
          have h2 : 2 ^ (kB + r) * y = 2 ^ kB * (2 ^ r * y) := by rw [pow_add, mul_assoc]
          rw [h2, Nat.mul_succ, Nat.mul_add]; omega
      · obtain ⟨g, hg, hp⟩ := List.mem_flatMap.1 hp
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
        have hgr : g < 2 ^ r := List.mem_range.1 hg
        have hjk : j < k := List.mem_range.1 hj
        rw [hR_key y g j hy hgr hjk]
        have h1 : j < 2 ^ kB := hjk.trans hk_lt
        have h2 : 2 ^ (kB + r) = 2 ^ kB * 2 ^ r := pow_add 2 kB r
        have h3 : 2 ^ kB * (g + 1) ≤ 2 ^ kB * 2 ^ r := Nat.mul_le_mul_left _ hgr
        rw [Nat.mul_succ] at h3
        rw [h2, Nat.mul_succ, Nat.mul_add, mul_assoc]
        omega
    have hR_sorted :
        radixSortLSB (kB + r + h) (rankScanR ⟨false, 0, 0, 0, 0, h, kB⟩ sorted) = rightCanon :=
      radixSortLSB_eq_of_perm_pairwise (kB + r + h) (hR_perm.trans (by rw [hR_mapped])) hR_pw
    -- 7. Finish both tables via `groupTabRun_blocks`.
    rw [hL_sorted, hR_sorted]
    have hflatten_lowBits (m width : ℕ) (hw : 0 < width) (valOf : ℕ → ℕ) :
        ((List.range m).map fun j => BitString.lowBits width (valOf j)).flatten =
          List.ofFn fun p : Fin (m * width) => (valOf (p.val / width)).testBit (p.val % width) := by
      rw [← List.flatMap_def, ← List.map_coe_finRange_eq_range, List.flatMap_map]
      simp only [BitString.lowBits_eq_ofFn]
      rw [List.flatMap_ofFn_prod]
      refine congrArg List.ofFn (funext fun p => ?_)
      have hsym : finProdFinEquiv.symm p =
          (⟨p.val / width, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.isLt (mul_comm _ _))⟩,
           ⟨p.val % width, Nat.mod_lt p.val hw⟩) := by
        apply finProdFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext; simp only [finProdFinEquiv, Equiv.coe_fn_mk]
        exact (Nat.div_add_mod p.val width).symm.trans (by rw [Nat.mul_comm, Nat.add_comm])
      rw [hsym]
    simp only [Prod.mk.injEq]
    constructor
    · -- Left table
      let Lblocks : List (List Bool × List (List Bool × List Bool)) :=
        (List.range (2 ^ h)).map fun xIdx =>
          let xBs := BitString.lowBits h xIdx
          (xBs, (List.range k).map fun j =>
            (BitString.lowBits kB j ++ xBs, BitString.lowBits (h + 1) (rkOf j (leftVal xIdx j))))
      have hL_eq : leftCanon = Lblocks.flatMap fun b => b.2.map fun p => (p.1, (b.1, p.2)) := by
        dsimp only [leftCanon, Lblocks]
        rw [List.flatMap_map]
        refine List.flatMap_congr fun xIdx _ => by simp only [List.map_map, Function.comp_def]
      rw [hL_eq, groupTabRun_blocks k hk_pos Lblocks (fun b hb => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb; simp only [List.length_map, List.length_range])]
      dsimp only [Lblocks]
      rw [List.map_map, List.map_range_eq_ofFn]
      refine congrArg List.ofFn (funext fun xIdx => ?_)
      simp only [Function.comp_apply, List.map_map, Function.comp_def]
      rw [hflatten_lowBits k (h + 1) (Nat.succ_pos h),
        BitString.lowBits_eq_ofFn_equivFin_symm h xIdx]
      dsimp only [ACC0Thr.AccThrCircuit.splitLeftLeaves]
      rw [List.ofFn_fin_append]
      congr 1
      refine congrArg List.ofFn (funext fun p => ?_)
      have hj_lt : p.val / (h + 1) < k :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.isLt (mul_comm _ _))
      let jf : Fin k := ⟨p.val / (h + 1), hj_lt⟩
      have hgetD : C.thr.getD jf.val ⟨[], 0⟩ = C.thr.get jf := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem jf.isLt]; rfl
      have hws := hws_leftSum jf xIdx
      have hbd := shift_bounds_of_mem_gs (List.get_mem C.thr jf)
        (BitString.length_lowBits h xIdx.val) (BitString.length_lowBits h xIdx.val)
        (BitString.length_lowBits r 0)
      have hrk := hrk_eq_rankBelow jf (C.leftSum jf ((BitString.equivFin h).symm xIdx))
        (by rw [← hws]; exact hbd.1)
      dsimp only [leftVal]
      rw [hgetD, hws, hrk]
    · -- Right table
      let Rblocks : List (List Bool × List (List Bool × List Bool)) :=
        (List.range (2 ^ h)).map fun yIdx =>
          (BitString.lowBits h yIdx, (List.range (2 ^ r)).flatMap fun gIdx =>
            (List.range k).map fun j =>
              (BitString.lowBits kB j ++ BitString.lowBits r gIdx ++ BitString.lowBits h yIdx,
                BitString.lowBits (h + 1) (rkOf j (rightVal yIdx gIdx j))))
      have hR_eq : rightCanon = Rblocks.flatMap fun b => b.2.map fun p => (p.1, (b.1, p.2)) := by
        dsimp only [rightCanon, Rblocks]
        rw [List.flatMap_map]
        refine List.flatMap_congr fun yIdx _ => by
          rw [List.map_flatMap]
          refine List.flatMap_congr fun gIdx _ => by simp only [List.map_map, Function.comp_def]
      have hR_blen : ∀ b ∈ Rblocks, b.2.length = 2 ^ r * k := by
        intro b hb
        obtain ⟨yIdx, _, rfl⟩ := List.mem_map.1 hb
        rw [List.length_flatMap]
        have hm : ((List.range (2 ^ r)).map fun gIdx =>
            ((List.range k).map fun j =>
              (BitString.lowBits kB j ++ BitString.lowBits r gIdx ++ BitString.lowBits h yIdx,
                BitString.lowBits (h + 1) (rkOf j (rightVal yIdx gIdx j)))).length) =
            List.replicate (2 ^ r) k :=
          List.ext_getElem
            (by simp only [List.length_map, List.length_range, List.length_replicate])
            fun i _ _ => by simp only [List.getElem_map, List.length_map, List.length_range,
              List.getElem_replicate]
        rw [hm, List.sum_replicate, smul_eq_mul]
      rw [hR_eq, groupTabRun_blocks (2 ^ r * k) (Nat.mul_pos (Nat.two_pow_pos r) hk_pos) Rblocks
        hR_blen]
      dsimp only [Rblocks]
      rw [List.map_map, List.map_range_eq_ofFn]
      refine congrArg List.ofFn (funext fun yIdx => ?_)
      dsimp only [Function.comp_apply]
      rw [List.map_flatMap, List.flatMap_def, List.flatten_flatten, List.map_map,
        ← List.flatMap_def]
      dsimp only [Function.comp_def]
      rw [List.flatMap_congr fun gIdx _ =>
        (congrArg List.flatten List.map_map).trans
          (hflatten_lowBits k (h + 1) (Nat.succ_pos h) fun j => rkOf j (rightVal yIdx.val gIdx j))]
      rw [← List.map_coe_finRange_eq_range, List.flatMap_map, List.flatMap_ofFn_prod,
        BitString.lowBits_eq_ofFn_equivFin_symm h yIdx]
      dsimp only [ACC0Thr.AccThrCircuit.splitRightLeaves]
      rw [List.ofFn_fin_append]
      congr 1
      refine congrArg List.ofFn (funext fun p => ?_)
      rcases hpair : finProdFinEquiv.symm p with ⟨gIdxF, qbF⟩
      dsimp only
      have hj_lt : qbF.val / (h + 1) < k :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq qbF.isLt (mul_comm _ _))
      let jf : Fin k := ⟨qbF.val / (h + 1), hj_lt⟩
      have hgetD : C.thr.getD jf.val ⟨[], 0⟩ = C.thr.get jf := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem jf.isLt]; rfl
      have hlen_y := BitString.length_lowBits h yIdx.val
      have hlen_g := BitString.length_lowBits r gIdxF.val
      have hrt : (C.thr.get jf).threshold -
          weightedBitSum ((C.thr.get jf).weights.drop h) (BitString.lowBits h yIdx.val) -
          weightedBitSum ((C.thr.get jf).weights.drop (h + h)) (BitString.lowBits r gIdxF.val) =
          C.rightThreshold jf ((BitString.equivFin h).symm yIdx)
            ((BitString.equivFin r).symm gIdxF) := by
        rw [weightedBitSum_drop_eq _ h hlen_y, weightedBitSum_drop_eq _ (h + h) hlen_g,
          bitsToBS_lowBits h yIdx.val yIdx.isLt, bitsToBS_lowBits r gIdxF.val gIdxF.isLt]
        rfl
      have hbd := shift_bounds_of_mem_gs (List.get_mem C.thr jf) hlen_y hlen_y hlen_g
      have hrk := hrk_eq_rankBelow jf
        (C.rightThreshold jf ((BitString.equivFin h).symm yIdx) ((BitString.equivFin r).symm gIdxF))
        (by rw [← hrt]; exact hbd.2.2.1)
      dsimp only [rightVal]
      rw [hgetD, hrt, hrk]

private theorem buildLeafTablesFast_shape (p_root : ℕ) (c : Σ n, ACC0Thr.AccThrCircuit n 1) :
    let h := splitH p_root c.1
    let r := splitR p_root c.1
    let L_in := h + c.2.thr.length * (h + 1)
    let R_in := h + 2 ^ r * (c.2.thr.length * (h + 1))
    let tabs := buildLeafTablesFast h r c.2.thr
    tabs.1.length = 2 ^ h ∧ tabs.2.length = 2 ^ h ∧
    (∀ row ∈ tabs.1, row.length = L_in) ∧ (∀ row ∈ tabs.2, row.length = R_in) := by
  set h := splitH p_root c.1
  set r := splitR p_root c.1
  set C' : ACC0Thr.AccThrCircuit (h + h + r) 1 := castAccThr (splitH_add_splitR p_root c.1).symm c.2
  have hthr : C'.thr = c.2.thr := castAccThr_thr _ _
  have heq := buildLeafTablesFast_eq C'
  dsimp only
  rw [← hthr, heq]
  refine ⟨by simp, by simp, fun row hrow => ?_, fun row hrow => ?_⟩
  · rw [List.mem_ofFn] at hrow; obtain ⟨_, rfl⟩ := hrow; simp
  · rw [List.mem_ofFn] at hrow; obtain ⟨_, rfl⟩ := hrow; simp

private abbrev LeafTabIn := (ℕ × ℕ) × List IntLTFCode
private abbrev encLeafTabIn : LeafTabIn ↪ List Bool :=
  encProd (encProd encUnary encUnary) (encList encIntLTFCode)
private abbrev encRankElem : (List Bool × RankItem) ↪ List Bool := encProd encBits encRankItem
private abbrev encRankOut : (List Bool × (List Bool × List Bool)) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

private def leafTabPoly (q : LeafTabIn) : ℕ :=
  (encList encIntLTFCode q.2).length + 2 ^ q.1.2 + q.1.1 + q.1.2 + 1

private theorem leafTabPoly_pos (q : LeafTabIn) : 1 ≤ leafTabPoly q := Nat.succ_pos _

private theorem leafTabPoly_bounds (q : LeafTabIn) :
    (encList encIntLTFCode q.2).length ≤ leafTabPoly q ∧ 2 ^ q.1.2 ≤ leafTabPoly q ∧
    q.1.1 ≤ leafTabPoly q ∧ q.1.2 ≤ leafTabPoly q ∧ q.1.1 + 1 ≤ leafTabPoly q ∧
    q.1.2 + 1 ≤ leafTabPoly q ∧ 1 ≤ leafTabPoly q := by
  dsimp only [leafTabPoly]
  have : 1 ≤ 2 ^ q.1.2 := Nat.two_pow_pos _
  omega

private theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (M : ℕ)
    (h : ∀ a ∈ l, (f a).length = M) : (l.flatMap f).length = l.length * M := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb), List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem encLeafTabIn_len_le (q : LeafTabIn) :
    (encLeafTabIn q).length + 1 ≤ 6 * leafTabPoly q := by
  have h1 : (encLeafTabIn q).length =
      2 * (2 * q.1.1 + 1 + q.1.2) + 1 + (encList encIntLTFCode q.2).length := by
    dsimp only [encLeafTabIn]
    rw [length_encProd, length_encProd, encUnary_apply, encUnary_apply, List.length_replicate,
      List.length_replicate]
  have h2r : 1 ≤ 2 ^ q.1.2 := Nat.two_pow_pos _
  dsimp only [leafTabPoly]
  omega

private theorem liftPoly_leafTabIn {β : Type} {encB : β ↪ List Bool} {f : LeafTabIn → β}
    (hf : ComputableInPolyTime f encLeafTabIn encB) :
    ∃ d, ComputableInO f encLeafTabIn encB
      (fun q => leafTabPoly q ^ d) (fun q => leafTabPoly q ^ d) := by
  obtain ⟨d, _, hdeg⟩ := hf.exists_degree
  have hbd (q : LeafTabIn) : ((encLeafTabIn q).length + 1) ^ d ≤
      (6 ^ d + 1) * (leafTabPoly q ^ d + 1) :=
    ((Nat.pow_le_pow_left (encLeafTabIn_len_le q) d).trans_eq
      (Nat.mul_pow 6 (leafTabPoly q) d)).trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  exact ⟨d, hdeg.inO.mono (6 ^ d + 1) hbd hbd⟩

private theorem computableInPolyTime_maxThrBits :
    ComputableInPolyTime maxThrBits (encList encIntLTFCode) encUnary := by
  have hmaxU : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
      (encProd encUnary encUnary) encUnary :=
    ((unary_le' (fst encUnary encUnary) (snd encUnary encUnary)).ite
      (snd encUnary encUnary) (fst encUnary encUnary)).of_enc_eq fun p => congrArg encUnary (by
        by_cases h : p.1 ≤ p.2 <;> simp [h, Nat.le_of_not_le])
  have hwsMax : ComputableInPolyTime
      (fun ws : List ℤ => ws.foldl (fun a w => max a w.natAbs.size) 0)
      (encList encIntBin) encUnary := by
    have hstep : ComputableInPolyTime (fun p : ℕ × ℤ => max p.1 p.2.natAbs.size)
        (encProd encUnary encIntBin) encUnary :=
      hmaxU.comp ((fst _ _).prod (binary_size.comp (intBin_natAbs.comp (snd _ _))))
    refine foldl' id' (const 0) hstep (B := fun ws => (encList encIntBin ws).length) .self
      fun ws i _ => ?_
    rw [encUnary_apply, List.length_replicate]
    refine foldl_max_le_bound _ (ws.take i) (Nat.zero_le _) fun w hw => ?_
    have := length_mem_le_encList encIntBin (List.mem_of_mem_take hw)
    rw [length_encIntBin] at this; omega
  have hgateB : ComputableInPolyTime
      (fun g : IntLTFCode => max g.threshold.natAbs.size
        (g.weights.foldl (fun a w => max a w.natAbs.size) 0))
      encIntLTFCode encUnary := by
    have hunp : ComputableInPolyTime (fun g : IntLTFCode => (g.weights, g.threshold))
        encIntLTFCode (encProd (encList encIntBin) encIntBin) := of_eq fun _ => rfl
    have hth := binary_size.comp (intBin_natAbs.comp hunp.snd')
    exact hmaxU.comp (hth.prod (hwsMax.comp hunp.fst'))
  have hstep : ComputableInPolyTime
      (fun p : ℕ × IntLTFCode => max p.1 (max p.2.threshold.natAbs.size
        (p.2.weights.foldl (fun a w => max a w.natAbs.size) 0)))
      (encProd encUnary encIntLTFCode) encUnary :=
    hmaxU.comp ((fst _ _).prod (hgateB.comp (snd _ _)))
  refine foldl' id' (const 0) hstep (B := fun gs => (encList encIntLTFCode gs).length) .self
    fun gs i _ => ?_
  rw [encUnary_apply, List.length_replicate]
  refine foldl_max_le_bound _ (gs.take i) (Nat.zero_le _) fun g hg => ?_
  have hg_len := length_mem_le_encList encIntLTFCode (List.mem_of_mem_take hg)
  have hth : g.threshold.natAbs.size ≤ (encIntLTFCode g).length := by
    rw [encIntLTFCode_apply, encIntLTFCodeFields, length_encProd, length_encIntBin]
    dsimp only; omega
  have hws : g.weights.foldl (fun a w => max a w.natAbs.size) 0 ≤ (encIntLTFCode g).length := by
    refine foldl_max_le_bound _ g.weights (Nat.zero_le _) fun w hw => ?_
    have hw_len := length_mem_le_encList encIntBin hw
    rw [length_encIntBin] at hw_len
    rw [encIntLTFCode_apply, encIntLTFCodeFields, length_encProd]; dsimp only; omega
  exact max_le (hth.trans hg_len) (hws.trans hg_len)

private theorem streamState_rankScan_bounds (st0 : RankScanSt)
    (L : List (List Bool × RankItem)) (j : ℕ) :
    let st := streamState st0 (fun q => rankScanNext q.1 q.2) L j
    st.h = st0.h ∧ st.kB = st0.kB ∧
    st.totalL ≤ st0.totalL + L.length ∧
    st.prevBucketL ≤ max st0.prevBucketL (st0.totalL + L.length) ∧
    (encNat st.prevJ).length ≤ (encNat st0.prevJ).length +
      listMax (fun p => (encRankElem p).length) L ∧
    (encNat st.prevVal).length ≤ (encNat st0.prevVal).length +
      listMax (fun p => (encRankElem p).length) L := by
  have haux : ∀ (xs : List (List Bool × RankItem)),
      (∀ p ∈ xs, p ∈ L) →
      let st := xs.foldl rankScanNext st0
      st.h = st0.h ∧ st.kB = st0.kB ∧
      st.totalL ≤ st0.totalL + xs.length ∧
      st.prevBucketL ≤ max st0.prevBucketL (st0.totalL + xs.length) ∧
      (encNat st.prevJ).length ≤ (encNat st0.prevJ).length +
        listMax (fun p => (encRankElem p).length) L ∧
      (encNat st.prevVal).length ≤ (encNat st0.prevVal).length +
        listMax (fun p => (encRankElem p).length) L := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton xs a ih =>
      intro hsub
      obtain ⟨ihH, ihK, ihT, ihB, ihJ, ihV⟩ := ih fun p hp =>
        hsub p (List.mem_append_left _ hp)
      have ha_len : (encRankElem a).length ≤ listMax (fun p => (encRankElem p).length) L :=
        le_listMax (f := fun p => (encRankElem p).length)
          (hsub a (List.mem_append_right _ List.mem_cons_self))
      have haJ : (encNat a.2.gateIdx).length ≤ (encRankElem a).length := by
        dsimp only [encRankElem]
        rw [length_encProd, encRankItem_apply, encRankItemFields, length_encProd, length_encProd]
        dsimp only; omega
      have haV : (encNat a.2.sortVal).length ≤ (encRankElem a).length := by
        dsimp only [encRankElem]
        rw [length_encProd, encRankItem_apply, encRankItemFields, length_encProd, length_encProd,
          length_encProd]
        dsimp only; omega
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton]
      dsimp only [rankScanNext]
      refine ⟨ihH, ihK, ?_, ?_, by omega, by omega⟩
      · split_ifs <;> omega
      · split_ifs <;> omega
  have h := haux (L.take j) fun p hp => List.mem_of_mem_take hp
  have hlen : (L.take j).length ≤ L.length := by rw [List.length_take]; exact Nat.min_le_right _ _
  exact ⟨h.1, h.2.1, h.2.2.1.trans (by omega), h.2.2.2.1.trans (by omega), h.2.2.2.2.1,
    h.2.2.2.2.2⟩

private theorem computableInPolyTime_rankScanStep :
    ComputableInPolyTime (fun q : RankScanSt × (List Bool × RankItem) => rankScanNext q.1 q.2)
      (encProd encRankScanSt encRankElem) encRankScanSt ∧
    ComputableInPolyTime (fun q : RankScanSt × (List Bool × RankItem) => rankScanEmitL q.1 q.2)
      (encProd encRankScanSt encRankElem) (encList encRankOut) ∧
    ComputableInPolyTime (fun q : RankScanSt × (List Bool × RankItem) => rankScanEmitR q.1 q.2)
      (encProd encRankScanSt encRankElem) (encList encRankOut) := by
  let encIn := encProd encRankScanSt encRankElem
  have hstU : ComputableInPolyTime
      (fun q : RankScanSt × (List Bool × RankItem) =>
        (q.1.hasPrev, (q.1.prevJ, (q.1.prevVal, (q.1.totalL, (q.1.prevBucketL, (q.1.h, q.1.kB)))))))
      encIn (encProd encBool (encProd encNat (encProd encNat (encProd encNat
        (encProd encNat (encProd encUnary encUnary)))))) :=
    (of_eq (encIn := encRankScanSt)
      (encOut := encProd encBool (encProd encNat (encProd encNat (encProd encNat
        (encProd encNat (encProd encUnary encUnary))))))
      (f := fun st : RankScanSt =>
        (st.hasPrev, (st.prevJ, (st.prevVal, (st.totalL, (st.prevBucketL, (st.h, st.kB)))))))
      fun _ => rfl).comp (fst _ _)
  have hitU : ComputableInPolyTime
      (fun q : RankScanSt × (List Bool × RankItem) =>
        (q.2.2.isRight, (q.2.2.gateIdx, (q.2.2.sortVal, (q.2.2.xyBits, q.2.2.gBits)))))
      encIn (encProd encBool (encProd encNat (encProd encNat (encProd encBits encBits)))) :=
    (of_eq (encIn := encRankItem)
      (encOut := encProd encBool (encProd encNat (encProd encNat (encProd encBits encBits))))
      (f := fun it : RankItem => (it.isRight, (it.gateIdx, (it.sortVal, (it.xyBits, it.gBits)))))
      fun _ => rfl).comp ((snd _ _).snd')
  have hhasP := hstU.fst'
  have hprevJ := hstU.snd'.fst'
  have hprevV := hstU.snd'.snd'.fst'
  have htotL := hstU.snd'.snd'.snd'.fst'
  have hprevB := hstU.snd'.snd'.snd'.snd'.fst'
  have hh := hstU.snd'.snd'.snd'.snd'.snd'.fst'
  have hkB := hstU.snd'.snd'.snd'.snd'.snd'.snd'
  have hisR := hitU.fst'
  have hgj := hitU.snd'.fst'
  have hsv := hitU.snd'.snd'.fst'
  have hxy := hitU.snd'.snd'.snd'.fst'
  have hgb := hitU.snd'.snd'.snd'.snd'
  have hsameJ := bool_and' hhasP (decide_eq' hgj hprevJ)
  have htotB := hsameJ.ite htotL (const 0)
  have hsameV := bool_and' hsameJ (decide_eq' hsv hprevV)
  have hrk := hsameV.ite hprevB htotB
  have htot' := hisR.ite htotB (binary_add' htotB (const 1))
  have hbeq (a b : ℕ) : (a == b) = decide (a = b) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
  have hnext : ComputableInPolyTime
      (fun q : RankScanSt × (List Bool × RankItem) => rankScanNext q.1 q.2)
      encIn encRankScanSt :=
    ((const (encOut := encBool) true).prod
        (hgj.prod (hsv.prod (htot'.prod (hrk.prod (hh.prod hkB)))))).of_enc_eq
      (encD := encRankScanSt) fun q => by
        rw [encRankScanSt_apply]
        dsimp only [encRankScanStFields, rankScanNext, Function.comp_apply]
        simp only [hbeq]
  have hlowJ := bitsLow hkB hgj
  have hlowRk := bitsLow (unary_add' hh (const 1)) hrk
  have hemitL : ComputableInPolyTime
      (fun q : RankScanSt × (List Bool × RankItem) => rankScanEmitL q.1 q.2)
      encIn (encList encRankOut) :=
    (hisR.ite (const [])
      (((bitsAppend hlowJ hxy).prod (hxy.prod hlowRk)).cons' (const []))).of_enc_eq
      fun q => congrArg (encList encRankOut) (by
        dsimp only [rankScanEmitL, Function.comp_apply]
        simp only [hbeq])
  have hemitR : ComputableInPolyTime
      (fun q : RankScanSt × (List Bool × RankItem) => rankScanEmitR q.1 q.2)
      encIn (encList encRankOut) :=
    (hisR.ite (((bitsAppend (bitsAppend hlowJ hgb) hxy).prod (hxy.prod hlowRk)).cons' (const []))
      (const [])).of_enc_eq fun q => congrArg (encList encRankOut) (by
        dsimp only [rankScanEmitR, Function.comp_apply]
        simp only [hbeq])
  exact ⟨hnext, hemitL, hemitR⟩

private theorem streamFold_polyBox_le {n lMax c Q d E : ℕ}
    (hQ1 : 1 ≤ Q) (hlM : lMax + 1 ≤ c * Q) :
    (n + 1) * (lMax + 1) ^ d ≤ c ^ d * (E + (n + 1) * Q ^ (d + 1)) ∧
    (lMax + 1) ^ d ≤ c ^ d * (E + (n + 1) * Q ^ (d + 1)) := by
  have hpow : (lMax + 1) ^ d ≤ c ^ d * Q ^ (d + 1) :=
    ((Nat.pow_le_pow_left hlM d).trans_eq (Nat.mul_pow c Q d)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ1 (Nat.le_succ d)))
  have hmul : (n + 1) * (lMax + 1) ^ d ≤ c ^ d * (E + (n + 1) * Q ^ (d + 1)) := by
    calc _ ≤ (n + 1) * (c ^ d * Q ^ (d + 1)) := Nat.mul_le_mul_left _ hpow
      _ = c ^ d * ((n + 1) * Q ^ (d + 1)) := by ring
      _ ≤ c ^ d * (E + (n + 1) * Q ^ (d + 1)) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  exact ⟨hmul, (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans hmul⟩

private theorem computableInO_rankScan (isRightOut : Bool) :
    let fn : RankScanSt × List (List Bool × RankItem) →
        List (List Bool × (List Bool × List Bool)) :=
      fun q => if isRightOut then rankScanR q.1 q.2 else rankScanL q.1 q.2
    ∃ d, ComputableInO fn (encProd encRankScanSt (encList encRankElem)) (encList encRankOut)
      (fun q => (encProd encRankScanSt (encList encRankElem) q).length +
        (q.2.length + 1) * ((encRankScanSt q.1).length + q.2.length.size +
          listMax (fun p => (encRankElem p).length) q.2 + 1) ^ d)
      (fun q => (encProd encRankScanSt (encList encRankElem) q).length +
        (q.2.length + 1) * ((encRankScanSt q.1).length + q.2.length.size +
          listMax (fun p => (encRankElem p).length) q.2 + 1) ^ d) := by
  intro fn
  obtain ⟨hnext, hemitL, hemitR⟩ := computableInPolyTime_rankScanStep
  let emitFn : RankScanSt × (List Bool × RankItem) → List (List Bool × (List Bool × List Bool)) :=
    fun q => if isRightOut then rankScanEmitR q.1 q.2 else rankScanEmitL q.1 q.2
  have hemit : ComputableInPolyTime emitFn (encProd encRankScanSt encRankElem)
      (encList encRankOut) := by cases isRightOut <;> assumption
  have hg : ∀ q : RankScanSt × List (List Bool × RankItem),
      encList encRankOut (fn q) =
        streamEmit (fun r => rankScanNext r.1 r.2)
          (fun r => encList encRankOut (emitFn r)) q.1 q.2 := by
    rintro ⟨st, l⟩
    cases isRightOut
    · induction l generalizing st with
      | nil => rfl
      | cons x xs ih =>
        simp only [fn, emitFn, Bool.false_eq_true, ↓reduceIte, rankScanL, encList_append,
          streamEmit]
        exact congrArg (_ ++ ·) (ih _)
    · induction l generalizing st with
      | nil => rfl
      | cons x xs ih =>
        simp only [fn, emitFn, ↓reduceIte, rankScanR, encList_append, streamEmit]
        exact congrArg (_ ++ ·) (ih _)
  let lMaxFn : RankScanSt × List (List Bool × RankItem) → ℕ := fun q =>
    20 * ((encRankScanSt q.1).length + q.2.length.size +
      listMax (fun p => (encRankElem p).length) q.2 + 1)
  have hS : ∀ (q : RankScanSt × List (List Bool × RankItem)) (j : ℕ), j ≤ q.2.length →
      (encRankScanSt (streamState q.1 (fun r => rankScanNext r.1 r.2) q.2 j)).length ≤
        lMaxFn q := by
    rintro ⟨st0, l⟩ j _
    obtain ⟨hh, hkB, htot, hbk, hJ, hV⟩ := streamState_rankScan_bounds st0 l j
    set st := streamState st0 (fun r => rankScanNext r.1 r.2) l j
    have hst0_dec : (encNat st0.prevJ).length ≤ (encRankScanSt st0).length ∧
        (encNat st0.prevVal).length ≤ (encRankScanSt st0).length ∧
        st0.totalL.size ≤ (encRankScanSt st0).length ∧
        st0.prevBucketL.size ≤ (encRankScanSt st0).length ∧
        st0.h ≤ (encRankScanSt st0).length ∧
        st0.kB ≤ (encRankScanSt st0).length := by
      have hlen_st : (encRankScanSt st0).length =
          2 * (encBool st0.hasPrev).length + 1 +
          (2 * (encNat st0.prevJ).length + 1 +
          (2 * (encNat st0.prevVal).length + 1 +
          (2 * (encNat st0.totalL).length + 1 +
          (2 * (encNat st0.prevBucketL).length + 1 +
          (2 * st0.h + 1 + st0.kB))))) := by
        rw [encRankScanSt_apply, encRankScanStFields, length_encProd, length_encProd,
          length_encProd, length_encProd, length_encProd, length_encProd, encUnary_apply,
          encUnary_apply, List.length_replicate, List.length_replicate]
      have ht_s : (encNat st0.totalL).length = st0.totalL.size := by
        rw [length_encNat_eq_size]
      have hb_s : (encNat st0.prevBucketL).length = st0.prevBucketL.size := by
        rw [length_encNat_eq_size]
      omega
    have htot_len : (encNat st.totalL).length ≤ (encRankScanSt st0).length + l.length.size + 1 := by
      rw [length_encNat_eq_size]
      have h1 := (Nat.size_le_size htot).trans (size_add_le_acc st0.totalL l.length)
      have hmax : max st0.totalL.size l.length.size ≤ (encRankScanSt st0).length + l.length.size :=
        max_le (hst0_dec.2.2.1.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
      omega
    have hbk_len : (encNat st.prevBucketL).length ≤
        (encRankScanSt st0).length + l.length.size + 1 := by
      rw [length_encNat_eq_size]
      have h1 := Nat.size_le_size hbk
      have h2 := size_add_le_acc st0.totalL l.length
      have hmax : max st0.totalL.size l.length.size ≤ (encRankScanSt st0).length + l.length.size :=
        max_le (hst0_dec.2.2.1.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
      rcases le_total st0.prevBucketL (st0.totalL + l.length) with hle | hle
      · rw [max_eq_right hle] at h1; omega
      · rw [max_eq_left hle] at h1; omega
    have hlen_st' : (encRankScanSt st).length =
        2 * (encBool st.hasPrev).length + 1 +
        (2 * (encNat st.prevJ).length + 1 +
        (2 * (encNat st.prevVal).length + 1 +
        (2 * (encNat st.totalL).length + 1 +
        (2 * (encNat st.prevBucketL).length + 1 +
        (2 * st.h + 1 + st.kB))))) := by
      rw [encRankScanSt_apply, encRankScanStFields, length_encProd, length_encProd,
        length_encProd, length_encProd, length_encProd, length_encProd, encUnary_apply,
        encUnary_apply, List.length_replicate, List.length_replicate]
    have hb2 := encBool_length_le_two st.hasPrev
    dsimp only [lMaxFn]; rw [hlen_st', hh, hkB]; omega
  have hA : ∀ (q : RankScanSt × List (List Bool × RankItem)) (j : ℕ) (hj : j < q.2.length),
      (encRankElem q.2[j]).length ≤ lMaxFn q := fun q j hj => by
    have := le_listMax (f := fun p => (encRankElem p).length) (List.getElem_mem hj)
    dsimp only [lMaxFn]; omega
  have hOut : ∃ c', ∀ q : RankScanSt × List (List Bool × RankItem),
      (encList encRankOut (fn q)).length ≤ c' * ((q.2.length + 1) *
        ((encRankScanSt q.1).length + listMax (fun p => (encRankElem p).length) q.2 + 1) + 1) := by
    refine ⟨16, fun q => ?_⟩
    set M := listMax (fun p => (encRankElem p).length) q.2
    have hst_hk : q.1.h ≤ (encRankScanSt q.1).length ∧ q.1.kB ≤ (encRankScanSt q.1).length := by
      have hlen_st : (encRankScanSt q.1).length =
          2 * (encBool q.1.hasPrev).length + 1 +
          (2 * (encNat q.1.prevJ).length + 1 +
          (2 * (encNat q.1.prevVal).length + 1 +
          (2 * (encNat q.1.totalL).length + 1 +
          (2 * (encNat q.1.prevBucketL).length + 1 +
          (2 * q.1.h + 1 + q.1.kB))))) := by
        rw [encRankScanSt_apply, encRankScanStFields, length_encProd, length_encProd,
          length_encProd, length_encProd, length_encProd, length_encProd, encUnary_apply,
          encUnary_apply, List.length_replicate, List.length_replicate]
      omega
    have haux : ∀ (st : RankScanSt) (l : List (List Bool × RankItem)),
        st.h = q.1.h → st.kB = q.1.kB → (∀ p ∈ l, (encRankElem p).length ≤ M) →
        (fn (st, l)).length ≤ l.length ∧
        ∀ e ∈ fn (st, l), (encRankOut e).length ≤ 6 * ((encRankScanSt q.1).length + M + 1) := by
      intro st l
      induction l generalizing st with
      | nil => intro _ _ _; cases isRightOut <;> simp [fn, rankScanL, rankScanR]
      | cons x xs ih =>
        intro hsh hsk hle
        have hx := hle x List.mem_cons_self
        have hxy_gb : x.2.xyBits.length + x.2.gBits.length ≤ M := by
          have h1 : (encRankElem x).length =
              2 * x.1.length + 1 + (2 * (encBool x.2.isRight).length + 1 +
              (2 * (encNat x.2.gateIdx).length + 1 + (2 * (encNat x.2.sortVal).length + 1 +
              (2 * x.2.xyBits.length + 1 + x.2.gBits.length)))) := by
            dsimp only [encRankElem]
            rw [length_encProd, encBits_apply, encRankItem_apply, encRankItemFields,
              length_encProd, length_encProd, length_encProd, length_encProd,
              encBits_apply, encBits_apply]
          omega
        obtain ⟨ihL, ihM⟩ := ih (rankScanNext st x) hsh hsk fun p hp =>
          hle p (List.mem_cons_of_mem _ hp)
        cases isRightOut <;>
          simp only [fn, Bool.false_eq_true, ↓reduceIte] at ihL ihM ⊢ <;>
          dsimp only [rankScanL, rankScanR, rankScanEmitL, rankScanEmitR] at ihL ihM ⊢
        · cases x.2.isRight
          · simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.length_cons,
              List.mem_cons]
            refine ⟨by omega, fun e he => ?_⟩
            rcases he with rfl | he'
            · dsimp only [encRankOut]
              rw [length_encProd, length_encProd, encBits_apply, encBits_apply, encBits_apply,
                List.length_append]
              simp only [BitString.lowBits, List.length_map, List.length_range, hsh, hsk]; omega
            · exact ihM e he'
          · simp only [↓reduceIte, List.nil_append, List.length_cons]; exact ⟨by omega, ihM⟩
        · cases x.2.isRight
          · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons]
            exact ⟨by omega, ihM⟩
          · simp only [↓reduceIte, List.singleton_append, List.length_cons, List.mem_cons]
            refine ⟨by omega, fun e he => ?_⟩
            rcases he with rfl | he'
            · dsimp only [encRankOut]
              rw [length_encProd, length_encProd, encBits_apply, encBits_apply, encBits_apply,
                List.length_append, List.length_append]
              simp only [BitString.lowBits, List.length_map, List.length_range, hsh, hsk]; omega
            · exact ihM e he'
    obtain ⟨hlen, hmem⟩ := haux q.1 q.2 rfl rfl fun p hp =>
      le_listMax (f := fun r => (encRankElem r).length) hp
    have hl := length_encList_le encRankOut (fn q) hmem
    have hmul : (fn q).length * (2 * (6 * ((encRankScanSt q.1).length + M + 1)) + 1) ≤
        16 * ((q.2.length + 1) * ((encRankScanSt q.1).length + M + 1) + 1) := by
      calc _ ≤ (q.2.length + 1) * (16 * ((encRankScanSt q.1).length + M + 1)) :=
            Nat.mul_le_mul (hlen.trans (Nat.le_succ _)) (by omega)
        _ = 16 * ((q.2.length + 1) * ((encRankScanSt q.1).length + M + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 16 (Nat.le_succ _)
    exact hl.trans hmul
  obtain ⟨d_sf, hsf⟩ := ComputableInO.streamFold Prod.fst Prod.snd (fun _ => rfl)
    hnext hemit hg 1
    (fun q j hj => by simpa only [one_mul] using (hS q j hj).trans (Nat.le_succ _))
    (fun q j hj => by simpa only [one_mul] using (hA q j hj).trans (Nat.le_succ _)) hOut
  have hbd (q : RankScanSt × List (List Bool × RankItem)) :
      let Q := (encRankScanSt q.1).length + q.2.length.size +
        listMax (fun p => (encRankElem p).length) q.2 + 1
      let Tq := (encProd encRankScanSt (encList encRankElem) q).length +
        (q.2.length + 1) * Q ^ (d_sf + 1)
      ((encProd encRankScanSt (encList encRankElem) q).length +
          (q.2.length + 1) * (lMaxFn q + 1) ^ d_sf ≤ (2 * 21 ^ d_sf + 4) * (Tq + 1)) ∧
      ((lMaxFn q + 1) ^ d_sf + (q.2.length + 1) *
          ((encRankScanSt q.1).length + listMax (fun p => (encRankElem p).length) q.2 + 1) ≤
          (2 * 21 ^ d_sf + 4) * (Tq + 1)) := by
    intro Q Tq
    obtain ⟨hmul, hpow2⟩ := streamFold_polyBox_le
      (E := (encProd encRankScanSt (encList encRankElem) q).length)
      (n := q.2.length) (lMax := lMaxFn q) (c := 21) (Q := Q) (d := d_sf)
      (Nat.succ_pos _) (by dsimp only [lMaxFn, Q]; omega)
    change (q.2.length + 1) * (lMaxFn q + 1) ^ d_sf ≤ 21 ^ d_sf * Tq at hmul
    change (lMaxFn q + 1) ^ d_sf ≤ 21 ^ d_sf * Tq at hpow2
    have hB : (q.2.length + 1) * ((encRankScanSt q.1).length +
        listMax (fun p => (encRankElem p).length) q.2 + 1) ≤ Tq :=
      (Nat.mul_le_mul_left _ ((by dsimp only [Q]; omega : _ ≤ Q).trans
        (Nat.le_self_pow (Nat.succ_ne_zero _) Q))).trans (Nat.le_add_left _ _)
    have h1 : (encProd encRankScanSt (encList encRankElem) q).length ≤ Tq := Nat.le_add_right _ _
    have hdist : (2 * 21 ^ d_sf + 4) * (Tq + 1) =
        2 * (21 ^ d_sf * Tq) + 4 * Tq + (2 * 21 ^ d_sf + 4) := by ring
    exact ⟨by omega, by omega⟩
  exact ⟨d_sf + 1, hsf.mono (2 * 21 ^ d_sf + 4) (fun q => (hbd q).1) (fun q => (hbd q).2)⟩

private def encGroupTabIn : (ℕ × List (List Bool × (List Bool × List Bool))) ↪ List Bool :=
  ⟨fun q => encStateStream encGroupTabSt encRankOut (⟨q.1, 0, []⟩, q.2), by
    rintro ⟨b₁, l₁⟩ ⟨b₂, l₂⟩ h
    have hp := (encStateStream encGroupTabSt encRankOut).injective h
    exact Prod.ext (congrArg GroupTabSt.blockLen (Prod.mk.inj hp).1) (Prod.mk.inj hp).2⟩

private theorem groupTabRun_state_inv (bl M : ℕ)
    (xs : List (List Bool × (List Bool × List Bool)))
    (hM : ∀ p ∈ xs, (encRankOut p).length ≤ M) :
    let st := xs.foldl groupTabNext ⟨bl, 0, []⟩
    st.blockLen = bl ∧ st.pos ≤ bl ∧ st.acc.length ≤ (st.pos + 1) * M := by
  have hxy (p : List Bool × (List Bool × List Bool)) :
      p.2.1.length + p.2.2.length ≤ (encRankOut p).length := by
    have h1 : (encRankOut p).length =
        2 * p.1.length + 1 + (2 * p.2.1.length + 1 + p.2.2.length) := by
      dsimp only [encRankOut]
      rw [length_encProd, length_encProd, encBits_apply, encBits_apply, encBits_apply]
    omega
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    obtain ⟨ihB, ihP, ihA⟩ := ih fun p hp => hM p (List.mem_append_left _ hp)
    have haXY := (hxy a).trans (hM a (List.mem_append_right _ List.mem_cons_self))
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [groupTabNext]
    by_cases hd : (xs.foldl groupTabNext ⟨bl, 0, []⟩).blockLen ≤
        (xs.foldl groupTabNext ⟨bl, 0, []⟩).pos + 1
    · simp only [hd, decide_true, ↓reduceIte]
      exact ⟨ihB, Nat.zero_le _, Nat.zero_le _⟩
    · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : (xs.foldl groupTabNext ⟨bl, 0, []⟩).pos = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, List.length_append]
        have : M ≤ 2 * M := by omega
        exact ⟨ihB, by omega, by omega⟩
      · have h0f : ((xs.foldl groupTabNext ⟨bl, 0, []⟩).pos == 0) = false :=
          beq_eq_false_iff_ne.2 h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte, List.length_append]
        have hstep : ((xs.foldl groupTabNext ⟨bl, 0, []⟩).pos + 1 + 1) * M =
            ((xs.foldl groupTabNext ⟨bl, 0, []⟩).pos + 1) * M + M := Nat.succ_mul _ _
        exact ⟨ihB, by omega, by omega⟩

private theorem groupTabRun_out_inv (bl M : ℕ) (st : GroupTabSt)
    (xs : List (List Bool × (List Bool × List Bool)))
    (hbl : st.blockLen = bl) (hpos : st.pos ≤ bl) (hacc : st.acc.length ≤ (st.pos + 1) * M)
    (hM : ∀ p ∈ xs, (encRankOut p).length ≤ M) :
    (groupTabRun st xs).length ≤ xs.length ∧
    ∀ bs ∈ groupTabRun st xs, bs.length ≤ (bl + 2) * M := by
  have hxy (p : List Bool × (List Bool × List Bool)) :
      p.2.1.length + p.2.2.length ≤ (encRankOut p).length := by
    have h1 : (encRankOut p).length =
        2 * p.1.length + 1 + (2 * p.2.1.length + 1 + p.2.2.length) := by
      dsimp only [encRankOut]
      rw [length_encProd, length_encProd, encBits_apply, encBits_apply, encBits_apply]
    omega
  induction xs generalizing st with
  | nil => simp [groupTabRun]
  | cons a t ih =>
    have haXY := (hxy a).trans (hM a List.mem_cons_self)
    have hacc'_le : (if (st.pos == 0) = true then a.2.1 ++ a.2.2 else st.acc ++ a.2.2).length ≤
        (bl + 2) * M := by
      split_ifs with h0
      · rw [List.length_append]
        have : M ≤ (bl + 2) * M := Nat.le_mul_of_pos_left M (by omega)
        omega
      · rw [List.length_append]
        have h2 : (st.pos + 1) * M + M ≤ (bl + 2) * M := by
          have := Nat.mul_le_mul_right M (by omega : st.pos + 2 ≤ bl + 2)
          rw [show st.pos + 2 = (st.pos + 1) + 1 by omega, Nat.succ_mul] at this
          exact this
        omega
    have htM : ∀ p ∈ t, (encRankOut p).length ≤ M := fun p hp => hM p (List.mem_cons_of_mem _ hp)
    dsimp only [groupTabRun, groupTabEmit, groupTabNext]
    by_cases hd : st.blockLen ≤ st.pos + 1
    · simp only [hd, decide_true, ↓reduceIte, List.singleton_append, List.length_cons,
        List.mem_cons]
      obtain ⟨ihL, ihM⟩ := ih ⟨st.blockLen, 0, []⟩ hbl (Nat.zero_le _) (Nat.zero_le _) htM
      refine ⟨by omega, fun bs hbs => ?_⟩
      rcases hbs with rfl | hbs'
      · exact hacc'_le
      · exact ihM bs hbs'
    · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      have hpos' : st.pos + 1 ≤ bl := by omega
      have hacc' : (if (st.pos == 0) = true then a.2.1 ++ a.2.2 else st.acc ++ a.2.2).length ≤
          (st.pos + 1 + 1) * M := by
        split_ifs with h0
        · rw [List.length_append]
          have : M ≤ (st.pos + 1 + 1) * M := Nat.le_mul_of_pos_left M (by omega)
          omega
        · rw [List.length_append, Nat.succ_mul]; omega
      obtain ⟨ihL, ihM⟩ := ih ⟨st.blockLen, st.pos + 1, _⟩ hbl hpos' hacc' htM
      exact ⟨by rw [List.length_cons]; exact ihL.trans (Nat.le_succ _), ihM⟩

private theorem computableInPolyTime_groupTabStep :
    ComputableInPolyTime
      (fun q : GroupTabSt × (List Bool × (List Bool × List Bool)) => groupTabNext q.1 q.2)
      (encProd encGroupTabSt encRankOut) encGroupTabSt ∧
    ComputableInPolyTime
      (fun q : GroupTabSt × (List Bool × (List Bool × List Bool)) => groupTabEmit q.1 q.2)
      (encProd encGroupTabSt encRankOut) (encList encBits) := by
  let encStep := encProd encGroupTabSt encRankOut
  have hstU : ComputableInPolyTime
      (fun q : GroupTabSt × (List Bool × (List Bool × List Bool)) =>
        (q.1.blockLen, (q.1.pos, q.1.acc)))
      encStep (encProd encNat (encProd encNat encBits)) :=
    (of_eq (encIn := encGroupTabSt) (encOut := encProd encNat (encProd encNat encBits))
      (f := fun st : GroupTabSt => (st.blockLen, (st.pos, st.acc))) fun _ => rfl).comp (fst _ _)
  have hbl := hstU.fst'
  have hpos := hstU.snd'.fst'
  have hacc := hstU.snd'.snd'
  have hxy := (snd encGroupTabSt encRankOut).snd'.fst'
  have hrk := (snd encGroupTabSt encRankOut).snd'.snd'
  have hpos1 := binary_add' hpos (const 1)
  have hacc' := (decide_eq' hpos (const 0)).ite (bitsAppend hxy hrk) (bitsAppend hacc hrk)
  have hdone := binary_le' hbl hpos1
  have hnext : ComputableInPolyTime
      (fun q : GroupTabSt × (List Bool × (List Bool × List Bool)) => groupTabNext q.1 q.2)
      encStep encGroupTabSt := by
    have hst1 : ComputableInPolyTime
        (fun q : GroupTabSt × (List Bool × (List Bool × List Bool)) =>
          (⟨q.1.blockLen, 0, []⟩ : GroupTabSt)) encStep encGroupTabSt :=
      (hbl.prod ((const 0).prod (const ([] : List Bool)))).of_enc_eq (encD := encGroupTabSt)
        fun _ => rfl
    have hst2 : ComputableInPolyTime
        (fun q : GroupTabSt × (List Bool × (List Bool × List Bool)) =>
          (⟨q.1.blockLen, q.1.pos + 1,
            if decide (q.1.pos = 0) then q.2.2.1 ++ q.2.2.2 else q.1.acc ++ q.2.2.2⟩ : GroupTabSt))
        encStep encGroupTabSt :=
      (hbl.prod (hpos1.prod hacc')).of_enc_eq (encD := encGroupTabSt) fun _ => rfl
    exact (hdone.ite hst1 hst2).of_enc_eq fun q =>
      congrArg encGroupTabSt (by
        dsimp only [groupTabNext, Function.comp_apply]
        simp only [decide_eq_true_eq, beq_iff_eq])
  have hemit : ComputableInPolyTime
      (fun q : GroupTabSt × (List Bool × (List Bool × List Bool)) => groupTabEmit q.1 q.2)
      encStep (encList encBits) :=
    (hdone.ite (hacc'.cons' (const [])) (const [])).of_enc_eq fun q =>
      congrArg (encList encBits) (by
        dsimp only [groupTabEmit, Function.comp_apply]
        simp only [decide_eq_true_eq, beq_iff_eq])
  exact ⟨hnext, hemit⟩

private theorem computableInO_groupTabPrep :
    let encIn := encProd encNat (encList encRankOut)
    ComputableInO id encIn encGroupTabIn
      (fun q => (encIn q).length + 4) (fun q => (encIn q).length + 4) := by
  intro encIn
  have h0 : ComputableInO (fun _ : ℕ × List (List Bool × (List Bool × List Bool)) => (0 : ℕ))
      encIn encNat (fun q => (encIn q).length) (fun q => (encIn q).length) :=
    ComputableInO.const (0 : ℕ)
  have hnil : ComputableInO
      (fun _ : ℕ × List (List Bool × (List Bool × List Bool)) => ([] : List Bool))
      encIn encBits (fun q => (encIn q).length) (fun q => (encIn q).length) :=
    ComputableInO.const ([] : List Bool)
  have hfst := ComputableInO.fst encNat (encList encRankOut)
  have hsnd := ComputableInO.snd encNat (encList encRankOut)
  have hst : ComputableInO (fun q : ℕ × List (List Bool × (List Bool × List Bool)) =>
      (⟨q.1, 0, []⟩ : GroupTabSt)) encIn encGroupTabSt
      (fun q => (encIn q).length + 4) (fun q => (encIn q).length + 4) := by
    have h1 : ComputableInO (fun q : ℕ × List (List Bool × (List Bool × List Bool)) =>
        (⟨q.1, 0, []⟩ : GroupTabSt)) encIn encGroupTabSt _ _ :=
      (hfst.prod (h0.prod hnil)).of_enc_eq fun _ => rfl
    have hbdT (q : ℕ × List (List Bool × (List Bool × List Bool))) :
        (encIn q).length + ((encIn q).length + (encIn q).length) ≤
          4 * ((encIn q).length + 4 + 1) := by omega
    exact h1.mono 4 hbdT hbdT
  have hbd2 (q : ℕ × List (List Bool × (List Bool × List Bool))) :
      (encIn q).length + 4 + (encIn q).length ≤ 2 * ((encIn q).length + 4 + 1) := by omega
  exact ((hst.prod hsnd).mono 2 hbd2 hbd2).of_enc_eq fun _ => rfl

private theorem computableInO_groupTabRun :
    ∃ d, ComputableInO
      (fun q : ℕ × List (List Bool × (List Bool × List Bool)) => groupTabRun ⟨q.1, 0, []⟩ q.2)
      (encProd encNat (encList encRankOut)) (encList encBits)
      (fun q => (encProd encNat (encList encRankOut) q).length +
        (q.2.length + 1) * ((encNat q.1).length +
          (q.1 + 1) * (listMax (fun p => (encRankOut p).length) q.2 + 1) + 1) ^ d)
      (fun q => (encProd encNat (encList encRankOut) q).length +
        (q.2.length + 1) * ((encNat q.1).length +
          (q.1 + 1) * (listMax (fun p => (encRankOut p).length) q.2 + 1) + 1) ^ d) := by
  let encIn := encProd encNat (encList encRankOut)
  obtain ⟨hnext, hemit⟩ := computableInPolyTime_groupTabStep
  have hg : ∀ q : ℕ × List (List Bool × (List Bool × List Bool)),
      encList encBits (groupTabRun ⟨q.1, 0, []⟩ q.2) =
        streamEmit (fun r => groupTabNext r.1 r.2)
          (fun r => encList encBits (groupTabEmit r.1 r.2)) ⟨q.1, 0, []⟩ q.2 := by
    rintro ⟨bl, l⟩
    have haux : ∀ (st : GroupTabSt) (xs : List (List Bool × (List Bool × List Bool))),
        encList encBits (groupTabRun st xs) =
          streamEmit (fun r => groupTabNext r.1 r.2)
            (fun r => encList encBits (groupTabEmit r.1 r.2)) st xs := by
      intro st xs
      induction xs generalizing st with
      | nil => rfl
      | cons x t ih => simp only [groupTabRun, encList_append, streamEmit, ih]
    exact haux ⟨bl, 0, []⟩ l
  let lMaxI : ℕ × List (List Bool × (List Bool × List Bool)) → ℕ := fun q =>
    8 * ((encNat q.1).length + (q.1 + 1) * (listMax (fun p => (encRankOut p).length) q.2 + 1) + 1)
  have hS : ∀ (q : ℕ × List (List Bool × (List Bool × List Bool))) (j : ℕ), j ≤ q.2.length →
      (encGroupTabSt (streamState ⟨q.1, 0, []⟩ (fun r => groupTabNext r.1 r.2) q.2 j)).length ≤
        lMaxI q := by
    rintro ⟨bl, l⟩ j _
    set M := listMax (fun p => (encRankOut p).length) l
    obtain ⟨hbl', hpos', hacc'⟩ := groupTabRun_state_inv bl M (l.take j) fun p hp =>
      le_listMax (f := fun r => (encRankOut r).length) (List.mem_of_mem_take hp)
    set st := streamState ⟨bl, 0, []⟩ (fun r => groupTabNext r.1 r.2) l j
    have hpos_len : (encNat st.pos).length ≤ (encNat bl).length := by
      rw [length_encNat_eq_size, length_encNat_eq_size]
      exact Nat.size_le_size hpos'
    have hacc_le : st.acc.length ≤ (bl + 1) * (M + 1) :=
      hacc'.trans (Nat.mul_le_mul (Nat.add_le_add_right hpos' 1) (Nat.le_succ M))
    have hst_len : (encGroupTabSt st).length =
        2 * (encNat st.blockLen).length + 1 + (2 * (encNat st.pos).length + 1 + st.acc.length) := by
      rw [encGroupTabSt_apply, encGroupTabStFields, length_encProd, length_encProd, encBits_apply]
    dsimp only [lMaxI, M] at hacc_le ⊢
    change (encGroupTabSt st).length ≤ _
    rw [hst_len]
    have hbl'' : st.blockLen = bl := hbl'
    rw [hbl'']; omega
  have hA : ∀ (q : ℕ × List (List Bool × (List Bool × List Bool))) (j : ℕ) (hj : j < q.2.length),
      (encRankOut q.2[j]).length ≤ lMaxI q := fun q j hj => by
    have hm := le_listMax (f := fun p => (encRankOut p).length) (List.getElem_mem hj)
    have h1 : listMax (fun p => (encRankOut p).length) q.2 + 1 ≤
        (q.1 + 1) * (listMax (fun p => (encRankOut p).length) q.2 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos q.1)
    dsimp only [lMaxI]; omega
  have hOut : ∃ c', ∀ q : ℕ × List (List Bool × (List Bool × List Bool)),
      (encList encBits (groupTabRun ⟨q.1, 0, []⟩ q.2)).length ≤
        c' * ((q.2.length + 1) * ((q.1 + 1) *
          (listMax (fun p => (encRankOut p).length) q.2 + 1) + 1) + 1) := by
    refine ⟨6, fun q => ?_⟩
    set M := listMax (fun p => (encRankOut p).length) q.2
    obtain ⟨hlen, hmem⟩ := groupTabRun_out_inv q.1 M ⟨q.1, 0, []⟩ q.2 rfl (Nat.zero_le _)
      (Nat.zero_le _) fun p hp => le_listMax (f := fun r => (encRankOut r).length) hp
    have hl := length_encList_le encBits (groupTabRun ⟨q.1, 0, []⟩ q.2) (b := (q.1 + 2) * M)
      fun bs hbs => by rw [encBits_apply]; exact hmem bs hbs
    have h2m : 2 * ((q.1 + 2) * M) + 1 ≤ 6 * ((q.1 + 1) * (M + 1) + 1) := by
      have h1 : (q.1 + 2) * M ≤ 2 * ((q.1 + 1) * (M + 1)) := by
        calc _ ≤ (2 * (q.1 + 1)) * (M + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ M)
          _ = _ := by ring
      omega
    calc _ ≤ (q.2.length + 1) * (6 * ((q.1 + 1) * (M + 1) + 1)) :=
          hl.trans (Nat.mul_le_mul (hlen.trans (Nat.le_succ _)) h2m)
      _ = 6 * ((q.2.length + 1) * ((q.1 + 1) * (M + 1) + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 6 (Nat.le_succ _)
  obtain ⟨d_sf, hsf⟩ := ComputableInO.streamFold (encIn := encGroupTabIn)
    (fun q => (⟨q.1, 0, []⟩ : GroupTabSt)) Prod.snd (fun _ => rfl) hnext hemit hg 1
    (fun q j hj => by simpa only [one_mul] using (hS q j hj).trans (Nat.le_succ _))
    (fun q j hj => by simpa only [one_mul] using (hA q j hj).trans (Nat.le_succ _)) hOut
  have hprep : ComputableInO id encIn encGroupTabIn
      (fun q => (encIn q).length + 4) (fun q => (encIn q).length + 4) :=
    computableInO_groupTabPrep
  have hcomp := hsf.comp hprep
  have hbd (q : ℕ × List (List Bool × (List Bool × List Bool))) :
      let Q := (encNat q.1).length +
        (q.1 + 1) * (listMax (fun p => (encRankOut p).length) q.2 + 1) + 1
      let Tq := (encIn q).length + (q.2.length + 1) * Q ^ (d_sf + 1)
      ((encIn q).length + 4 + ((encGroupTabIn q).length + (q.2.length + 1) * (lMaxI q + 1) ^ d_sf) ≤
        (16 * 9 ^ d_sf + 32) * (Tq + 1)) ∧
      ((encIn q).length + 4 + ((lMaxI q + 1) ^ d_sf +
        (q.2.length + 1) * ((q.1 + 1) * (listMax (fun p => (encRankOut p).length) q.2 + 1) + 1)) ≤
        (16 * 9 ^ d_sf + 32) * (Tq + 1)) := by
    intro Q Tq
    obtain ⟨hmul, hpow2⟩ := streamFold_polyBox_le (E := (encIn q).length)
      (n := q.2.length) (lMax := lMaxI q) (c := 9) (Q := Q) (d := d_sf)
      (Nat.succ_pos _) (by dsimp only [lMaxI, Q]; omega)
    change (q.2.length + 1) * (lMaxI q + 1) ^ d_sf ≤ 9 ^ d_sf * Tq at hmul
    change (lMaxI q + 1) ^ d_sf ≤ 9 ^ d_sf * Tq at hpow2
    have hG_len : (encGroupTabIn q).length ≤ 4 * (encIn q).length + 16 := by
      have h1 : (encGroupTabIn q).length =
          2 * (2 * (encNat q.1).length + 1 + (2 * (encNat 0).length + 1 + 0)) + 1 +
            (encList encRankOut q.2).length := by
        change (encProd encGroupTabSt (encList encRankOut) (⟨q.1, 0, []⟩, q.2)).length = _
        rw [length_encProd, encGroupTabSt_apply, encGroupTabStFields, length_encProd,
          length_encProd, encBits_apply, List.length_nil]
      have h0 : (encNat 0).length = 0 := by rw [length_encNat_eq_size, Nat.size_zero]
      have h2 : (encIn q).length =
          2 * (encNat q.1).length + 1 + (encList encRankOut q.2).length := by
        dsimp only [encIn]; rw [length_encProd]
      omega
    have hB : (q.2.length + 1) * ((q.1 + 1) *
        (listMax (fun p => (encRankOut p).length) q.2 + 1) + 1) ≤
        Tq :=
      (Nat.mul_le_mul_left _ ((by dsimp only [Q]; omega : _ ≤ Q).trans
        (Nat.le_self_pow (Nat.succ_ne_zero _) Q))).trans (Nat.le_add_left _ _)
    have h1 : (encIn q).length ≤ Tq := Nat.le_add_right _ _
    have hdist : (16 * 9 ^ d_sf + 32) * (Tq + 1) =
        16 * (9 ^ d_sf * Tq) + 32 * Tq + (16 * 9 ^ d_sf + 32) := by ring
    exact ⟨by omega, by omega⟩
  exact ⟨d_sf + 1, hcomp.mono (16 * 9 ^ d_sf + 32) (fun q => (hbd q).1) (fun q => (hbd q).2)⟩

private theorem computableInO_masksH_leaf :
    ∃ d, ComputableInO (fun q : LeafTabIn => allMasks q.1.1) encLeafTabIn (encList encBits)
      (fun q => 2 ^ q.1.1 * leafTabPoly q ^ d) (fun q => 2 ^ q.1.1 * leafTabPoly q ^ d) := by
  have hh_b : ComputableInPolyTime (fun q : LeafTabIn => q.1.1) encLeafTabIn encNat :=
    unary_to_binary.comp (fst _ _).fst'
  obtain ⟨dh, hhO⟩ := liftPoly_leafTabIn hh_b
  obtain ⟨dm, hall⟩ := computableInO_allMasks
  let d := max dh dm + 1
  have hbd (q : LeafTabIn) :
      leafTabPoly q ^ dh + 2 ^ q.1.1 * (q.1.1 + 1) ^ dm ≤
        4 * (2 ^ q.1.1 * leafTabPoly q ^ d + 1) := by
    have h2h : 1 ≤ 2 ^ q.1.1 := Nat.two_pow_pos _
    have hhP : q.1.1 + 1 ≤ leafTabPoly q := (leafTabPoly_bounds q).2.2.2.2.1
    have h1 : leafTabPoly q ^ dh ≤ 2 ^ q.1.1 * leafTabPoly q ^ d :=
      (Nat.pow_le_pow_right (leafTabPoly_pos q) (by dsimp only [d]; omega)).trans
        (Nat.le_mul_of_pos_left _ h2h)
    have h2 : 2 ^ q.1.1 * (q.1.1 + 1) ^ dm ≤ 2 ^ q.1.1 * leafTabPoly q ^ d :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hhP dm).trans
        (Nat.pow_le_pow_right (leafTabPoly_pos q) (by dsimp only [d]; omega)))
    omega
  exact ⟨d, (hall.comp hhO).mono 4 hbd hbd⟩

private theorem computableInO_masksR_leaf :
    ∃ d, ComputableInO (fun q : LeafTabIn => allMasks q.1.2) encLeafTabIn (encList encBits)
      (fun q => leafTabPoly q ^ d) (fun q => leafTabPoly q ^ d) := by
  have hr_b : ComputableInPolyTime (fun q : LeafTabIn => q.1.2) encLeafTabIn encNat :=
    unary_to_binary.comp (fst _ _).snd'
  obtain ⟨dr, hrO⟩ := liftPoly_leafTabIn hr_b
  obtain ⟨dm, hall⟩ := computableInO_allMasks
  let d := max dr (dm + 1) + 1
  have hbd (q : LeafTabIn) :
      leafTabPoly q ^ dr + 2 ^ q.1.2 * (q.1.2 + 1) ^ dm ≤ 4 * (leafTabPoly q ^ d + 1) := by
    have hrP : q.1.2 + 1 ≤ leafTabPoly q := (leafTabPoly_bounds q).2.2.2.2.2.1
    have h2rP : 2 ^ q.1.2 ≤ leafTabPoly q := (leafTabPoly_bounds q).2.1
    have h1 : leafTabPoly q ^ dr ≤ leafTabPoly q ^ d :=
      Nat.pow_le_pow_right (leafTabPoly_pos q) (by dsimp only [d]; omega)
    have h2 : 2 ^ q.1.2 * (q.1.2 + 1) ^ dm ≤ leafTabPoly q ^ d :=
      ((Nat.mul_le_mul h2rP (Nat.pow_le_pow_left hrP dm)).trans_eq (by rw [pow_succ'])).trans
        (Nat.pow_le_pow_right (leafTabPoly_pos q) (by dsimp only [d]; omega))
    omega
  exact ⟨d, (hall.comp hrO).mono 4 hbd hbd⟩

private def leafCombFn (q : LeafTabIn) : List (List Bool × RankItem) :=
  let W := maxThrBits q.2 + (q.1.1 + q.1.1 + q.1.2) + 2
  buildLeftItems q.1.1 W q.2.length.size ((2 ^ W : ℕ) : ℤ) q.2 ++
    buildRightItems q.1.1 q.1.2 W q.2.length.size ((2 ^ W : ℕ) : ℤ) q.2

private def leafSortedFn (q : LeafTabIn) : List (List Bool × RankItem) :=
  radixSortLSB (maxThrBits q.2 + (q.1.1 + q.1.1 + q.1.2) + 2 + 1 + q.2.length.size) (leafCombFn q)

private theorem leafCombFn_shape (q : LeafTabIn) :
    (leafCombFn q).length ≤ 2 * 2 ^ q.1.1 * leafTabPoly q ^ 2 ∧
    ∀ p ∈ leafCombFn q, (encRankElem p).length ≤ 100 * leafTabPoly q ∧
      p.2.xyBits.length ≤ q.1.1 ∧ p.2.gBits.length ≤ q.1.2 := by
  set h := q.1.1; set r := q.1.2; set k := q.2.length
  set W := maxThrBits q.2 + (h + h + r) + 2
  set kB := k.size
  obtain ⟨hgsP, h2rP, hhP, hrP, _, _, hP1⟩ := leafTabPoly_bounds q
  have hkP : k ≤ leafTabPoly q := (length_le_length_encList encIntLTFCode q.2).trans hgsP
  have hkBP : kB ≤ leafTabPoly q := (Nat.size_le_self k).trans hkP
  have hWP : W ≤ 6 * leafTabPoly q := by
    have := maxThrBits_le_encList q.2; dsimp only [W]; omega
  have hLlen : (buildLeftItems h W kB ((2 ^ W : ℕ) : ℤ) q.2).length = 2 ^ h * k := by
    dsimp only [buildLeftItems]
    rw [length_flatMap_const (allMasks h) _ k (fun _ _ => by simp [k]), allMasks_eq]
    simp
  have hRlen : (buildRightItems h r W kB ((2 ^ W : ℕ) : ℤ) q.2).length = 2 ^ h * (2 ^ r * k) := by
    dsimp only [buildRightItems]
    rw [length_flatMap_const (allMasks h) _ (2 ^ r * k) (fun y _ => by
      rw [length_flatMap_const (allMasks r) _ k (fun _ _ => by simp [k]), allMasks_eq]; simp),
      allMasks_eq]
    simp
  constructor
  · dsimp only [leafCombFn]
    rw [List.length_append, hLlen, hRlen]
    have h1 : k ≤ leafTabPoly q ^ 2 := hkP.trans (Nat.le_self_pow (by decide) _)
    have h2 : 2 ^ r * k ≤ leafTabPoly q ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (leafTabPoly_bounds q).2.1 hkP
    have h3 : 2 ^ h * k ≤ 2 ^ h * leafTabPoly q ^ 2 := Nat.mul_le_mul_left _ h1
    have h4 : 2 ^ h * (2 ^ r * k) ≤ 2 ^ h * leafTabPoly q ^ 2 := Nat.mul_le_mul_left _ h2
    have hcm : 2 * 2 ^ h * leafTabPoly q ^ 2 = 2 * (2 ^ h * leafTabPoly q ^ 2) := by ring
    omega
  · intro p hp
    dsimp only [leafCombFn] at hp; rw [List.mem_append] at hp
    rcases hp with hL | hR
    · dsimp only [buildLeftItems] at hL
      rw [List.mem_flatMap] at hL; obtain ⟨x, hx, hL⟩ := hL
      rw [List.mem_map] at hL; obtain ⟨⟨g, j⟩, hgj, rfl⟩ := hL
      rw [List.mem_iff_getElem] at hgj; obtain ⟨idx, hidx, hget⟩ := hgj
      have hidx_k : idx < k := by simpa [k] using hidx
      simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hget
      obtain ⟨rfl, rfl⟩ := hget
      have hxlen : x.length = h := mem_allMasks_length hx
      have hbd := shift_bounds_of_mem_gs (List.getElem_mem hidx_k) hxlen hxlen
        (by simp [BitString.lowBits] : (BitString.lowBits r 0).length = r)
      have hval_sz : ((weightedBitSum q.2[idx].weights x + ((2 ^ W : ℕ) : ℤ)).toNat).size ≤ W + 1 :=
        Nat.size_le.2 hbd.2.1
      have hj_sz : idx.size ≤ kB := Nat.size_le_size hidx_k.le
      refine ⟨?_, hxlen.le, Nat.zero_le _⟩
      dsimp only [encRankElem]
      rw [length_encProd, encBits_apply, List.length_append, encRankItem_apply, encRankItemFields,
        length_encProd, length_encProd, length_encProd, length_encProd,
        length_encNat_eq_size, length_encNat_eq_size, encBits_apply, encBits_apply]
      dsimp only; rw [hxlen]
      have hb2 := encBool_length_le_two false
      simp only [BitString.lowBits, List.length_map, List.length_range, List.length_nil]
      dsimp only [W, h, r, kB, k] at hval_sz hj_sz hWP hkBP hhP hrP ⊢
      omega
    · dsimp only [buildRightItems] at hR
      rw [List.mem_flatMap] at hR; obtain ⟨y, hy, hR⟩ := hR
      rw [List.mem_flatMap] at hR; obtain ⟨γ, hγ, hR⟩ := hR
      rw [List.mem_map] at hR; obtain ⟨⟨g, j⟩, hgj, rfl⟩ := hR
      rw [List.mem_iff_getElem] at hgj; obtain ⟨idx, hidx, hget⟩ := hgj
      have hidx_k : idx < k := by simpa [k] using hidx
      simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hget
      obtain ⟨rfl, rfl⟩ := hget
      have hylen : y.length = h := mem_allMasks_length hy
      have hγlen : γ.length = r := mem_allMasks_length hγ
      have hbd := shift_bounds_of_mem_gs (List.getElem_mem hidx_k) hylen hylen hγlen
      have hval_sz : ((q.2[idx].threshold - weightedBitSum (q.2[idx].weights.drop h) y -
          weightedBitSum (q.2[idx].weights.drop (h + h)) γ + ((2 ^ W : ℕ) : ℤ)).toNat).size ≤
          W + 1 := Nat.size_le.2 hbd.2.2.2
      have hj_sz : idx.size ≤ kB := Nat.size_le_size hidx_k.le
      refine ⟨?_, hylen.le, hγlen.le⟩
      dsimp only [encRankElem]
      rw [length_encProd, encBits_apply, List.length_append, encRankItem_apply, encRankItemFields,
        length_encProd, length_encProd, length_encProd, length_encProd,
        length_encNat_eq_size, length_encNat_eq_size, encBits_apply, encBits_apply]
      dsimp only; rw [hylen, hγlen]
      have hb2 := encBool_length_le_two true
      simp only [BitString.lowBits, List.length_map, List.length_range]
      dsimp only [W, h, r, kB, k] at hval_sz hj_sz hWP hkBP hhP hrP ⊢
      omega

private theorem computableInO_leafCombFn :
    ∃ d, ComputableInO leafCombFn encLeafTabIn (encList encRankElem)
      (fun q => 2 ^ q.1.1 * leafTabPoly q ^ d) (fun q => 2 ^ q.1.1 * leafTabPoly q ^ d) := by
  have hh_u : ComputableInPolyTime (fun q : LeafTabIn => q.1.1) encLeafTabIn encUnary :=
    (fst _ _).fst'
  have hr_u : ComputableInPolyTime (fun q : LeafTabIn => q.1.2) encLeafTabIn encUnary :=
    (fst _ _).snd'
  have hgs : ComputableInPolyTime (fun q : LeafTabIn => q.2) encLeafTabIn (encList encIntLTFCode) :=
    snd _ _
  have hkB_u : ComputableInPolyTime (fun q : LeafTabIn => q.2.length.size) encLeafTabIn encUnary :=
    binary_size.comp (unary_to_binary.comp ((length_list encIntLTFCode).comp hgs))
  have hW_u : ComputableInPolyTime
      (fun q : LeafTabIn => maxThrBits q.2 + (q.1.1 + q.1.1 + q.1.2) + 2) encLeafTabIn encUnary :=
    unary_add' (unary_add' (computableInPolyTime_maxThrBits.comp hgs)
      (unary_add' (unary_add' hh_u hh_u) hr_u)) (const 2)
  have h2W : ComputableInPolyTime
      (fun q : LeafTabIn => ((2 ^ (maxThrBits q.2 + (q.1.1 + q.1.1 + q.1.2) + 2) : ℕ) : ℤ))
      encLeafTabIn encIntBin := intBin_natCast.comp (binary_two_pow.comp hW_u)
  obtain ⟨dMH, hMH⟩ := computableInO_masksH_leaf
  obtain ⟨dMR, hMR⟩ := computableInO_masksR_leaf
  -- Left items
  have hemitL : ComputableInPolyTime
      (fun p : LeafTabIn × List Bool =>
        let W := maxThrBits p.1.2 + (p.1.1.1 + p.1.1.1 + p.1.1.2) + 2
        let twoPowW : ℤ := ((2 ^ W : ℕ) : ℤ)
        let kB := p.1.2.length.size
        p.1.2.zipIdx.map fun gj =>
          let val := (weightedBitSum gj.1.weights p.2 + twoPowW).toNat
          (BitString.lowBits (W + 1) val ++ BitString.lowBits kB gj.2,
            (⟨false, gj.2, val, p.2, []⟩ : RankItem)))
      (encProd encLeafTabIn encBits) (encList encRankElem) := by
    let encP := encProd encLeafTabIn encBits
    have hq := fst encLeafTabIn encBits
    have hx := snd encLeafTabIn encBits
    have hzip := (zipIdx encIntLTFCode).comp (hgs.comp hq)
    have hr1 := fst encP (encProd encIntLTFCode encUnary)
    have hr2 := snd encP (encProd encIntLTFCode encUnary)
    have hW1 := unary_add' (hW_u.comp (hq.comp hr1)) (const 1)
    have hkB' := hkB_u.comp (hq.comp hr1)
    have h2W' := h2W.comp (hq.comp hr1)
    have hx' := hx.comp hr1
    have hltfU : ComputableInPolyTime
        (fun r : (LeafTabIn × List Bool) × (IntLTFCode × ℕ) => (r.2.1.weights, r.2.1.threshold))
        (encProd encP (encProd encIntLTFCode encUnary)) (encProd (encList encIntBin) encIntBin) :=
      (of_eq (encIn := encIntLTFCode) (encOut := encProd (encList encIntBin) encIntBin)
        (f := fun g : IntLTFCode => (g.weights, g.threshold)) fun _ => rfl).comp hr2.fst'
    have hj := unary_to_binary.comp hr2.snd'
    have hval := intBin_toNat.comp
      (intBin_add' (computableInPolyTime_weightedBitSum.comp (hltfU.fst'.prod hx')) h2W')
    have hkey := bitsAppend (bitsLow hW1 hval) (bitsLow hkB' hj)
    have hpay : ComputableInPolyTime
        (fun r : (LeafTabIn × List Bool) × (IntLTFCode × ℕ) =>
          (⟨false, r.2.2, (weightedBitSum r.2.1.weights r.1.2 +
            ((2 ^ (maxThrBits r.1.1.2 + (r.1.1.1.1 + r.1.1.1.1 + r.1.1.1.2) + 2) : ℕ) : ℤ)).toNat,
            r.1.2, []⟩ : RankItem))
        (encProd encP (encProd encIntLTFCode encUnary)) encRankItem :=
      ((const false).prod (hj.prod (hval.prod (hx'.prod (const ([] : List Bool)))))).of_enc_eq
        fun _ => rfl
    exact mapWith (hkey.prod hpay) id' hzip
  obtain ⟨dfL, hfmL⟩ := computableInO_streamFlatMapWith _ hemitL
  have hLO := (hfmL.comp ((ComputableInO.id' (encMid := encLeafTabIn)).prod hMH)).of_enc_eq
    (f := fun q : LeafTabIn =>
      let W := maxThrBits q.2 + (q.1.1 + q.1.1 + q.1.2) + 2
      buildLeftItems q.1.1 W q.2.length.size ((2 ^ W : ℕ) : ℤ) q.2) fun _ => rfl
  -- Right items
  let encQR := encProd encLeafTabIn (encList encBits)
  have hemitR : ComputableInPolyTime
      (fun p : (LeafTabIn × List (List Bool)) × List Bool =>
        let W := maxThrBits p.1.1.2 + (p.1.1.1.1 + p.1.1.1.1 + p.1.1.1.2) + 2
        let twoPowW : ℤ := ((2 ^ W : ℕ) : ℤ)
        let kB := p.1.1.2.length.size
        p.1.2.flatMap fun γ =>
          p.1.1.2.zipIdx.map fun gj =>
            let t := gj.1.threshold - weightedBitSum (gj.1.weights.drop p.1.1.1.1) p.2 -
              weightedBitSum (gj.1.weights.drop (p.1.1.1.1 + p.1.1.1.1)) γ
            let val := (t + twoPowW).toNat
            (BitString.lowBits (W + 1) val ++ BitString.lowBits kB gj.2,
              (⟨true, gj.2, val, p.2, γ⟩ : RankItem)))
      (encProd encQR encBits) (encList encRankElem) := by
    let encP := encProd encQR encBits
    have hqr := fst encQR encBits
    have hy := snd encQR encBits
    have hq := hqr.fst'
    let encA := encProd encP encBits
    have ha1 := fst encP encBits
    have hγ := snd encP encBits
    have hqA := hq.comp ha1
    have hzipA := (zipIdx encIntLTFCode).comp (hgs.comp hqA)
    have hr1 := fst encA (encProd encIntLTFCode encUnary)
    have hr2 := snd encA (encProd encIntLTFCode encUnary)
    have hqR := hqA.comp hr1
    have hhR := hh_u.comp hqR
    have hW1 := unary_add' (hW_u.comp hqR) (const 1)
    have hkB' := hkB_u.comp hqR
    have h2W' := h2W.comp hqR
    have hy' := (hy.comp ha1).comp hr1
    have hγ' := hγ.comp hr1
    have hltfU : ComputableInPolyTime
        (fun r : (((LeafTabIn × List (List Bool)) × List Bool) × List Bool) × (IntLTFCode × ℕ) =>
          (r.2.1.weights, r.2.1.threshold))
        (encProd encA (encProd encIntLTFCode encUnary)) (encProd (encList encIntBin) encIntBin) :=
      (of_eq (encIn := encIntLTFCode) (encOut := encProd (encList encIntBin) encIntBin)
        (f := fun g : IntLTFCode => (g.weights, g.threshold)) fun _ => rfl).comp hr2.fst'
    have hj := unary_to_binary.comp hr2.snd'
    have hβ := computableInPolyTime_weightedBitSum.comp
      ((listDropWithInput hltfU.fst' hhR).prod hy')
    have hδ := computableInPolyTime_weightedBitSum.comp
      ((listDropWithInput hltfU.fst' (unary_add' hhR hhR)).prod hγ')
    have ht := intBin_sub' (intBin_sub' hltfU.snd' hβ) hδ
    have hval := intBin_toNat.comp (intBin_add' ht h2W')
    have hkey := bitsAppend (bitsLow hW1 hval) (bitsLow hkB' hj)
    have hpay : ComputableInPolyTime
        (fun r : (((LeafTabIn × List (List Bool)) × List Bool) × List Bool) × (IntLTFCode × ℕ) =>
          (⟨true, r.2.2, (r.2.1.threshold -
            weightedBitSum (r.2.1.weights.drop r.1.1.1.1.1.1) r.1.1.2 -
            weightedBitSum (r.2.1.weights.drop (r.1.1.1.1.1.1 + r.1.1.1.1.1.1)) r.1.2 +
            ((2 ^ (maxThrBits r.1.1.1.1.2 +
              (r.1.1.1.1.1.1 + r.1.1.1.1.1.1 + r.1.1.1.1.1.2) + 2) : ℕ) : ℤ)).toNat,
            r.1.1.2, r.1.2⟩ : RankItem))
        (encProd encA (encProd encIntLTFCode encUnary)) encRankItem :=
      ((const true).prod (hj.prod (hval.prod (hy'.prod hγ')))).of_enc_eq fun _ => rfl
    exact flatMapWith (mapWith (hkey.prod hpay) id' hzipA) id' hqr.snd'
  obtain ⟨dfR, hfmR⟩ := computableInO_streamFlatMapWith _ hemitR
  have hRO := (hfmR.comp
    (((ComputableInO.id' (encMid := encLeafTabIn)).prod hMR).prod hMH)).of_enc_eq
    (f := fun q : LeafTabIn =>
      let W := maxThrBits q.2 + (q.1.1 + q.1.1 + q.1.2) + 2
      buildRightItems q.1.1 q.1.2 W q.2.length.size ((2 ^ W : ℕ) : ℤ) q.2) fun _ => rfl
  have hcomb := ComputableInO.listAppend' hLO hRO
  let d := max (max dMH dMR) (max (dfL + 2) (2 * dfR + 4)) + 3
  have hbd (q : LeafTabIn) :
      ((encLeafTabIn q).length + 2 ^ q.1.1 * leafTabPoly q ^ dMH +
        ((encStateStream encLeafTabIn encBits (q, allMasks q.1.1)).length +
          ((allMasks q.1.1).length + 1) * ((encLeafTabIn q).length +
            listMax (fun bs => (encBits bs).length) (allMasks q.1.1) + 1) ^ dfL)) +
      ((encLeafTabIn q).length + leafTabPoly q ^ dMR + 2 ^ q.1.1 * leafTabPoly q ^ dMH +
        ((encStateStream encQR encBits ((q, allMasks q.1.2), allMasks q.1.1)).length +
          ((allMasks q.1.1).length + 1) * ((encQR (q, allMasks q.1.2)).length +
            listMax (fun bs => (encBits bs).length) (allMasks q.1.1) + 1) ^ dfR)) ≤
      (16 * (8 ^ dfL + 16 ^ dfR) + 128) * (2 ^ q.1.1 * leafTabPoly q ^ d + 1) := by
    have h2h : 1 ≤ 2 ^ q.1.1 := Nat.two_pow_pos _
    have hP1 := leafTabPoly_pos q
    have hPsq : leafTabPoly q ≤ leafTabPoly q ^ 2 := Nat.le_self_pow (by decide) _
    have hallH : (allMasks q.1.1).length = 2 ^ q.1.1 := by rw [allMasks_eq]; simp
    have hallR : (allMasks q.1.2).length = 2 ^ q.1.2 := by rw [allMasks_eq]; simp
    have hmaxH : listMax (fun bs => (encBits bs).length) (allMasks q.1.1) ≤ q.1.1 :=
      listMax_le fun bs hbs => by rw [encBits_apply, mem_allMasks_length hbs]
    have hlenH : (encList encBits (allMasks q.1.1)).length ≤
        3 * (2 ^ q.1.1 * leafTabPoly q ^ d) := by
      have h1 := length_encList_le encBits (allMasks q.1.1) (b := q.1.1) fun bs hbs => by
        rw [encBits_apply, mem_allMasks_length hbs]
      rw [hallH] at h1
      have h2 : 2 * q.1.1 + 1 ≤ 3 * leafTabPoly q ^ d :=
        (by dsimp only [leafTabPoly]; omega : _ ≤ 3 * leafTabPoly q).trans
          (Nat.mul_le_mul_left 3 (Nat.le_self_pow (by dsimp only [d]; omega) _))
      calc _ ≤ 2 ^ q.1.1 * (3 * leafTabPoly q ^ d) := h1.trans (Nat.mul_le_mul_left _ h2)
        _ = _ := by ring
    have hqr_len : (encQR (q, allMasks q.1.2)).length ≤ 15 * leafTabPoly q ^ 2 := by
      dsimp only [encQR]; rw [length_encProd]; dsimp only
      have h1 := length_encList_le encBits (allMasks q.1.2) (b := q.1.2) fun bs hbs => by
        rw [encBits_apply, mem_allMasks_length hbs]
      rw [hallR] at h1
      have h2 : 2 ^ q.1.2 * (2 * q.1.2 + 1) ≤ 3 * leafTabPoly q ^ 2 := by
        calc _ ≤ leafTabPoly q * (3 * leafTabPoly q) :=
              Nat.mul_le_mul (by obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := leafTabPoly_bounds q; omega)
                (by obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := leafTabPoly_bounds q; omega)
          _ = 3 * leafTabPoly q ^ 2 := by ring
      have hq1 := encLeafTabIn_len_le q
      omega
    have hq_le : (encLeafTabIn q).length ≤ 6 * (2 ^ q.1.1 * leafTabPoly q ^ d) :=
      (by have := encLeafTabIn_len_le q; omega : _ ≤ 6 * leafTabPoly q).trans
        (Nat.mul_le_mul_left 6 ((Nat.le_self_pow (by dsimp only [d]; omega) _).trans
          (Nat.le_mul_of_pos_left _ h2h)))
    have hstL : (encStateStream encLeafTabIn encBits (q, allMasks q.1.1)).length ≤
        16 * (2 ^ q.1.1 * leafTabPoly q ^ d) := by
      rw [encStateStream, length_encProd]; dsimp only
      have hX1 : 1 ≤ 2 ^ q.1.1 * leafTabPoly q ^ d := Nat.mul_pos h2h (Nat.pow_pos hP1)
      omega
    have hstR : (encStateStream encQR encBits ((q, allMasks q.1.2), allMasks q.1.1)).length ≤
        36 * (2 ^ q.1.1 * leafTabPoly q ^ d) := by
      rw [encStateStream, length_encProd]; dsimp only
      have h1 : 15 * leafTabPoly q ^ 2 ≤ 15 * (2 ^ q.1.1 * leafTabPoly q ^ d) :=
        Nat.mul_le_mul_left 15 ((Nat.pow_le_pow_right hP1 (by dsimp only [d]; omega)).trans
          (Nat.le_mul_of_pos_left _ h2h))
      omega
    have hfmL_bd : ((allMasks q.1.1).length + 1) * ((encLeafTabIn q).length +
        listMax (fun bs => (encBits bs).length) (allMasks q.1.1) + 1) ^ dfL ≤
        2 * 8 ^ dfL * (2 ^ q.1.1 * leafTabPoly q ^ d) := by
      rw [hallH]
      have hb : (encLeafTabIn q).length + listMax (fun bs => (encBits bs).length) (allMasks q.1.1) +
          1 ≤ 8 * leafTabPoly q := by
        have := encLeafTabIn_len_le q; have := leafTabPoly_bounds q; omega
      have hp := (Nat.pow_le_pow_left hb dfL).trans_eq (Nat.mul_pow 8 (leafTabPoly q) dfL)
      calc _ ≤ (2 * 2 ^ q.1.1) * (8 ^ dfL * leafTabPoly q ^ dfL) := Nat.mul_le_mul (by omega) hp
        _ = 2 * 8 ^ dfL * (2 ^ q.1.1 * leafTabPoly q ^ dfL) := by ring
        _ ≤ 2 * 8 ^ dfL * (2 ^ q.1.1 * leafTabPoly q ^ d) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right hP1 (by dsimp only [d]; omega)))
    have hfmR_bd : ((allMasks q.1.1).length + 1) * ((encQR (q, allMasks q.1.2)).length +
        listMax (fun bs => (encBits bs).length) (allMasks q.1.1) + 1) ^ dfR ≤
        2 * 16 ^ dfR * (2 ^ q.1.1 * leafTabPoly q ^ d) := by
      rw [hallH]
      have hb : (encQR (q, allMasks q.1.2)).length +
          listMax (fun bs => (encBits bs).length) (allMasks q.1.1) + 1 ≤
            16 * leafTabPoly q ^ 2 := by
        have := leafTabPoly_bounds q; omega
      have hp : ((encQR (q, allMasks q.1.2)).length +
          listMax (fun bs => (encBits bs).length) (allMasks q.1.1) + 1) ^ dfR ≤
          16 ^ dfR * leafTabPoly q ^ (2 * dfR) := by
        calc _ ≤ (16 * leafTabPoly q ^ 2) ^ dfR := Nat.pow_le_pow_left hb dfR
          _ = 16 ^ dfR * (leafTabPoly q ^ 2) ^ dfR := Nat.mul_pow _ _ _
          _ = 16 ^ dfR * leafTabPoly q ^ (2 * dfR) := by rw [← pow_mul]
      calc _ ≤ (2 * 2 ^ q.1.1) * (16 ^ dfR * leafTabPoly q ^ (2 * dfR)) :=
            Nat.mul_le_mul (by omega) hp
        _ = 2 * 16 ^ dfR * (2 ^ q.1.1 * leafTabPoly q ^ (2 * dfR)) := by ring
        _ ≤ 2 * 16 ^ dfR * (2 ^ q.1.1 * leafTabPoly q ^ d) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right hP1 (by dsimp only [d]; omega)))
    have hMH_le : 2 ^ q.1.1 * leafTabPoly q ^ dMH ≤ 2 ^ q.1.1 * leafTabPoly q ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by dsimp only [d]; omega))
    have hMR_le : leafTabPoly q ^ dMR ≤ 2 ^ q.1.1 * leafTabPoly q ^ d :=
      (Nat.pow_le_pow_right hP1 (by dsimp only [d]; omega)).trans (Nat.le_mul_of_pos_left _ h2h)
    set X := 2 ^ q.1.1 * leafTabPoly q ^ d
    have hdist : (16 * (8 ^ dfL + 16 ^ dfR) + 128) * (X + 1) =
        16 * (8 ^ dfL * X) + 16 * (16 ^ dfR * X) + 128 * X + (16 * (8 ^ dfL + 16 ^ dfR) + 128) := by
      ring
    have h28 : 2 * 8 ^ dfL * X = 2 * (8 ^ dfL * X) := by ring
    have h216 : 2 * 16 ^ dfR * X = 2 * (16 ^ dfR * X) := by ring
    omega
  exact ⟨d, hcomb.mono (16 * (8 ^ dfL + 16 ^ dfR) + 128) hbd hbd⟩

private theorem computableInO_leafSortedFn :
    ∃ d, ComputableInO leafSortedFn encLeafTabIn (encList encRankElem)
      (fun q => 2 ^ q.1.1 * leafTabPoly q ^ d) (fun q => 2 ^ q.1.1 * leafTabPoly q ^ d) := by
  have hh_u : ComputableInPolyTime (fun q : LeafTabIn => q.1.1) encLeafTabIn encUnary :=
    (fst _ _).fst'
  have hr_u : ComputableInPolyTime (fun q : LeafTabIn => q.1.2) encLeafTabIn encUnary :=
    (fst _ _).snd'
  have hgs : ComputableInPolyTime (fun q : LeafTabIn => q.2) encLeafTabIn (encList encIntLTFCode) :=
    snd _ _
  have hW_u := unary_add' (unary_add' (computableInPolyTime_maxThrBits.comp hgs)
    (unary_add' (unary_add' hh_u hh_u) hr_u)) (const 2)
  have hkB_b := unary_to_binary.comp (binary_size.comp (unary_to_binary.comp
    ((length_list encIntLTFCode).comp hgs)))
  have hW1kB_b : ComputableInPolyTime
      (fun q : LeafTabIn => maxThrBits q.2 + (q.1.1 + q.1.1 + q.1.2) + 2 + 1 + q.2.length.size)
      encLeafTabIn encNat := binary_add' (binary_add' (unary_to_binary.comp hW_u) (const 1)) hkB_b
  obtain ⟨dB, hBO⟩ := liftPoly_leafTabIn hW1kB_b
  obtain ⟨dC, hCO⟩ := computableInO_leafCombFn
  obtain ⟨drs, hrs⟩ := computableInO_radixSortLSB hBO hCO (M := fun q => 100 * leafTabPoly q)
    fun q p hp => ((leafCombFn_shape q).2 p hp).1
  let d := max (max dB dC) (drs + 4) + 2
  have hbd (q : LeafTabIn) :
      let b := maxThrBits q.2 + (q.1.1 + q.1.1 + q.1.2) + 2 + 1 + q.2.length.size
      let X := 2 ^ q.1.1 * leafTabPoly q ^ d
      ((encLeafTabIn q).length + leafTabPoly q ^ dB + 2 ^ q.1.1 * leafTabPoly q ^ dC +
        (b + 1) * (((leafCombFn q).length + 1) *
          ((encNat b).length + 100 * leafTabPoly q + 1) ^ drs +
          1) ≤ (100 * 120 ^ drs + 400) * (X + 1)) ∧
      (leafTabPoly q ^ dB + 2 ^ q.1.1 * leafTabPoly q ^ dC +
        ((leafCombFn q).length + 1) * (100 * leafTabPoly q + 1) +
        ((encNat b).length + 100 * leafTabPoly q + 1) ^ drs ≤
        (100 * 120 ^ drs + 400) * (X + 1)) := by
    intro b X
    have h2h : 1 ≤ 2 ^ q.1.1 := Nat.two_pow_pos _
    have hP1 := leafTabPoly_pos q
    have hb_le : b ≤ 6 * leafTabPoly q := by
      have h1 := maxThrBits_le_encList q.2
      have h2 : q.2.length.size ≤ leafTabPoly q :=
        (Nat.size_le_self _).trans ((length_le_length_encList encIntLTFCode q.2).trans
          (by obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := leafTabPoly_bounds q; omega))
      obtain ⟨hL, _, hh, hr, _, _, hP1p⟩ := leafTabPoly_bounds q; dsimp only [b]; omega
    have hb_enc : (encNat b).length ≤ 6 * leafTabPoly q := by
      rw [length_encNat_eq_size]; exact (Nat.size_le_self _).trans hb_le
    have hM : ((encNat b).length + 100 * leafTabPoly q + 1) ^ drs ≤
        120 ^ drs * leafTabPoly q ^ drs :=
      (Nat.pow_le_pow_left (by omega : _ ≤ 120 * leafTabPoly q) drs).trans_eq (Nat.mul_pow _ _ _)
    have hclen := (leafCombFn_shape q).1
    have h1 : (leafCombFn q).length + 1 ≤ 3 * (2 ^ q.1.1 * leafTabPoly q ^ 2) := by
      have : 1 ≤ 2 ^ q.1.1 * leafTabPoly q ^ 2 := Nat.mul_pos h2h (Nat.pow_pos hP1)
      have hcm : 2 * 2 ^ q.1.1 * leafTabPoly q ^ 2 =
          2 * (2 ^ q.1.1 * leafTabPoly q ^ 2) := by ring
      omega
    have hmain : (b + 1) * (((leafCombFn q).length + 1) *
        ((encNat b).length + 100 * leafTabPoly q + 1) ^ drs + 1) ≤ 28 * (120 ^ drs * X) := by
      have h2 : ((leafCombFn q).length + 1) * ((encNat b).length + 100 * leafTabPoly q + 1) ^ drs +
          1 ≤ 4 * (120 ^ drs * (2 ^ q.1.1 * leafTabPoly q ^ (drs + 2))) := by
        have h3 : ((leafCombFn q).length + 1) *
            ((encNat b).length + 100 * leafTabPoly q + 1) ^ drs ≤
            3 * (120 ^ drs * (2 ^ q.1.1 * leafTabPoly q ^ (drs + 2))) := by
          calc _ ≤ (3 * (2 ^ q.1.1 * leafTabPoly q ^ 2)) * (120 ^ drs * leafTabPoly q ^ drs) :=
                Nat.mul_le_mul h1 hM
            _ = 3 * 120 ^ drs * (2 ^ q.1.1 * (leafTabPoly q ^ 2 * leafTabPoly q ^ drs)) := by ring
            _ = 3 * (120 ^ drs * (2 ^ q.1.1 * leafTabPoly q ^ (drs + 2))) := by
                rw [← pow_add, Nat.add_comm 2]; ring
        have hpos : 1 ≤ 120 ^ drs * (2 ^ q.1.1 * leafTabPoly q ^ (drs + 2)) :=
          Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.mul_pos h2h (Nat.pow_pos hP1))
        omega
      calc _ ≤ (7 * leafTabPoly q) * (4 * (120 ^ drs * (2 ^ q.1.1 * leafTabPoly q ^ (drs + 2)))) :=
            Nat.mul_le_mul (by omega) h2
        _ = 28 * (120 ^ drs * (2 ^ q.1.1 * (leafTabPoly q * leafTabPoly q ^ (drs + 2)))) := by ring
        _ = 28 * (120 ^ drs * (2 ^ q.1.1 * leafTabPoly q ^ (drs + 3))) := by rw [← pow_succ']
        _ ≤ 28 * (120 ^ drs * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by dsimp only [d]; omega))))
    have hsp1 : ((leafCombFn q).length + 1) * (100 * leafTabPoly q + 1) ≤ 303 * X := by
      calc _ ≤ (3 * (2 ^ q.1.1 * leafTabPoly q ^ 2)) * (101 * leafTabPoly q) :=
            Nat.mul_le_mul h1 (by omega)
        _ = 303 * (2 ^ q.1.1 * (leafTabPoly q ^ 2 * leafTabPoly q)) := by ring
        _ = 303 * (2 ^ q.1.1 * leafTabPoly q ^ 3) := by rw [← pow_succ]
        _ ≤ 303 * X := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hP1 (by dsimp only [d]; omega)))
    have hq1 : (encLeafTabIn q).length ≤ 6 * X :=
      (by have := encLeafTabIn_len_le q; omega : _ ≤ 6 * leafTabPoly q).trans
        (Nat.mul_le_mul_left 6 ((Nat.le_self_pow (by dsimp only [d]; omega) _).trans
          (Nat.le_mul_of_pos_left _ h2h)))
    have hB1 : leafTabPoly q ^ dB ≤ X :=
      (Nat.pow_le_pow_right hP1 (by dsimp only [d]; omega)).trans (Nat.le_mul_of_pos_left _ h2h)
    have hC1 : 2 ^ q.1.1 * leafTabPoly q ^ dC ≤ X :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by dsimp only [d]; omega))
    have hM_le : 120 ^ drs * leafTabPoly q ^ drs ≤ 120 ^ drs * X :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hP1 (by dsimp only [d]; omega)).trans
        (Nat.le_mul_of_pos_left _ h2h))
    have h120 : 1 ≤ 120 ^ drs := Nat.one_le_pow _ _ (by decide)
    have hM_X : ((encNat b).length + 100 * leafTabPoly q + 1) ^ drs ≤ 120 ^ drs * X :=
      hM.trans hM_le
    have hdist : (100 * 120 ^ drs + 400) * (X + 1) =
        100 * (120 ^ drs * X) + 400 * X + (100 * 120 ^ drs + 400) := by ring
    exact ⟨by omega, by omega⟩
  exact ⟨d, hrs.mono (100 * 120 ^ drs + 400) (fun q => (hbd q).1) (fun q => (hbd q).2)⟩

private theorem computableInO_leafRanked (isR : Bool) :
    let outFn (q : LeafTabIn) :=
      if isR then rankScanR ⟨false, 0, 0, 0, 0, q.1.1, q.2.length.size⟩ (leafSortedFn q)
      else rankScanL ⟨false, 0, 0, 0, 0, q.1.1, q.2.length.size⟩ (leafSortedFn q)
    (∀ q, (outFn q).length ≤ 2 * 2 ^ q.1.1 * leafTabPoly q ^ 2 ∧
      ∀ e ∈ outFn q, (encRankOut e).length ≤ 20 * leafTabPoly q) ∧
    ∃ d, ComputableInO outFn encLeafTabIn (encList encRankOut)
      (fun q => 2 ^ q.1.1 * leafTabPoly q ^ d) (fun q => 2 ^ q.1.1 * leafTabPoly q ^ d) := by
  intro outFn
  constructor
  · intro q
    have hperm : (leafSortedFn q).Perm (leafCombFn q) := perm_radixSortLSB _ _
    have hslen : (leafSortedFn q).length ≤ 2 * 2 ^ q.1.1 * leafTabPoly q ^ 2 := by
      rw [hperm.length_eq]; exact (leafCombFn_shape q).1
    have hsmem : ∀ p ∈ leafSortedFn q, p.2.xyBits.length ≤ q.1.1 ∧ p.2.gBits.length ≤ q.1.2 :=
      fun p hp => ((leafCombFn_shape q).2 p (hperm.subset hp)).2
    have hkBP : q.2.length.size ≤ leafTabPoly q :=
      (Nat.size_le_self _).trans ((length_le_length_encList encIntLTFCode q.2).trans
        (by obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := leafTabPoly_bounds q; omega))
    have haux : ∀ (st : RankScanSt) (l : List (List Bool × RankItem)),
        st.h = q.1.1 → st.kB = q.2.length.size →
        (∀ p ∈ l, p.2.xyBits.length ≤ q.1.1 ∧ p.2.gBits.length ≤ q.1.2) →
        let o := if isR then rankScanR st l else rankScanL st l
        o.length ≤ l.length ∧ ∀ e ∈ o, (encRankOut e).length ≤ 20 * leafTabPoly q := by
      intro st l
      induction l generalizing st with
      | nil => intro _ _ _; cases isR <;> simp [rankScanL, rankScanR]
      | cons x xs ih =>
        intro hsh hsk hbd
        obtain ⟨hxy, hgb⟩ := hbd x List.mem_cons_self
        obtain ⟨ihL, ihM⟩ := ih (rankScanNext st x) hsh hsk fun p hp =>
          hbd p (List.mem_cons_of_mem _ hp)
        cases isR <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at ihL ihM ⊢ <;>
          dsimp only [rankScanL, rankScanR, rankScanEmitL, rankScanEmitR] at ihL ihM ⊢
        · cases x.2.isRight
          · simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.length_cons,
              List.mem_cons]
            refine ⟨by omega, fun e he => ?_⟩
            rcases he with rfl | he'
            · have hlen_o (v : ℕ) :
                (encRankOut (BitString.lowBits st.kB x.2.gateIdx ++ x.2.xyBits,
                  (x.2.xyBits, BitString.lowBits (st.h + 1) v))).length =
                  2 * (st.kB + x.2.xyBits.length) + 1 +
                    (2 * x.2.xyBits.length + 1 + (st.h + 1)) := by
                dsimp only [encRankOut]
                rw [length_encProd, length_encProd, encBits_apply, encBits_apply, encBits_apply,
                  List.length_append]
                simp only [BitString.lowBits, List.length_map, List.length_range]
              rw [hlen_o, hsh, hsk]
              obtain ⟨_, _, hh, _, _, _, h1⟩ := leafTabPoly_bounds q; omega
            · exact ihM e he'
          · simp only [↓reduceIte, List.nil_append, List.length_cons]; exact ⟨by omega, ihM⟩
        · cases x.2.isRight
          · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons]
            exact ⟨by omega, ihM⟩
          · simp only [↓reduceIte, List.singleton_append, List.length_cons, List.mem_cons]
            refine ⟨by omega, fun e he => ?_⟩
            rcases he with rfl | he'
            · have hlen_o (v : ℕ) :
                (encRankOut (BitString.lowBits st.kB x.2.gateIdx ++ x.2.gBits ++ x.2.xyBits,
                  (x.2.xyBits, BitString.lowBits (st.h + 1) v))).length =
                  2 * (st.kB + x.2.gBits.length + x.2.xyBits.length) + 1 +
                    (2 * x.2.xyBits.length + 1 + (st.h + 1)) := by
                dsimp only [encRankOut]
                rw [length_encProd, length_encProd, encBits_apply, encBits_apply, encBits_apply,
                  List.length_append, List.length_append]
                simp only [BitString.lowBits, List.length_map, List.length_range]
              rw [hlen_o, hsh, hsk]
              obtain ⟨_, _, hh, hr, _, _, h1⟩ := leafTabPoly_bounds q; omega
            · exact ihM e he'
    obtain ⟨hl, hm⟩ :=
      haux ⟨false, 0, 0, 0, 0, q.1.1, q.2.length.size⟩ (leafSortedFn q) rfl rfl hsmem
    exact ⟨hl.trans hslen, hm⟩
  · have hh_u : ComputableInPolyTime (fun q : LeafTabIn => q.1.1) encLeafTabIn encUnary :=
      (fst _ _).fst'
    have hkB_u : ComputableInPolyTime
        (fun q : LeafTabIn => q.2.length.size) encLeafTabIn encUnary :=
      binary_size.comp (unary_to_binary.comp ((length_list encIntLTFCode).comp (snd _ _)))
    have hinit_pt : ComputableInPolyTime
        (fun q : LeafTabIn => (⟨false, 0, 0, 0, 0, q.1.1, q.2.length.size⟩ : RankScanSt))
        encLeafTabIn encRankScanSt :=
      ((const false).prod ((const 0).prod ((const 0).prod
        ((const 0).prod ((const 0).prod (hh_u.prod hkB_u)))))).of_enc_eq fun _ => rfl
    obtain ⟨dI, hIO⟩ := liftPoly_leafTabIn hinit_pt
    obtain ⟨dS, hSO⟩ := computableInO_leafSortedFn
    obtain ⟨d_sc, hsc⟩ := computableInO_rankScan isR
    let d := max (max dI dS) (d_sc + 4) + 2
    have hbd (q : LeafTabIn) :
        let st0 : RankScanSt := ⟨false, 0, 0, 0, 0, q.1.1, q.2.length.size⟩
        let X := 2 ^ q.1.1 * leafTabPoly q ^ d
        leafTabPoly q ^ dI + 2 ^ q.1.1 * leafTabPoly q ^ dS +
          ((encProd encRankScanSt (encList encRankElem) (st0, leafSortedFn q)).length +
            ((leafSortedFn q).length + 1) * ((encRankScanSt st0).length +
              (leafSortedFn q).length.size +
              listMax (fun p => (encRankElem p).length) (leafSortedFn q) + 1) ^ d_sc) ≤
          (16 * 130 ^ d_sc + 512) * (X + 1) := by
      intro st0 X
      have h2h : 1 ≤ 2 ^ q.1.1 := Nat.two_pow_pos _
      have hP1 := leafTabPoly_pos q
      have hperm : (leafSortedFn q).Perm (leafCombFn q) := perm_radixSortLSB _ _
      have hslen : (leafSortedFn q).length ≤ 2 * 2 ^ q.1.1 * leafTabPoly q ^ 2 := by
        rw [hperm.length_eq]; exact (leafCombFn_shape q).1
      have hsmem : ∀ p ∈ leafSortedFn q, (encRankElem p).length ≤ 100 * leafTabPoly q :=
        fun p hp => ((leafCombFn_shape q).2 p (hperm.subset hp)).1
      have hsmax : listMax (fun p => (encRankElem p).length) (leafSortedFn q) ≤
          100 * leafTabPoly q := listMax_le hsmem
      have hslen_sz : (leafSortedFn q).length.size ≤ 6 * leafTabPoly q := by
        have h1 : (leafSortedFn q).length < 2 ^ (q.1.1 + 2 * leafTabPoly q + 2) := by
          have hP2 : leafTabPoly q ^ 2 < 2 ^ (2 * leafTabPoly q) := by
            rw [Nat.mul_comm 2, pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
          have heq : 2 ^ (q.1.1 + 2 * leafTabPoly q + 2) =
              4 * 2 ^ q.1.1 * 2 ^ (2 * leafTabPoly q) := by rw [pow_add, pow_add]; ring
          rw [heq]
          have := Nat.mul_lt_mul_of_pos_left hP2 (Nat.mul_pos (by decide : 0 < 2) h2h)
          have h4 : 2 * 2 ^ q.1.1 * 2 ^ (2 * leafTabPoly q) ≤
              4 * 2 ^ q.1.1 * 2 ^ (2 * leafTabPoly q) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          have h3 : 2 * 2 ^ q.1.1 * leafTabPoly q ^ 2 <
              2 * 2 ^ q.1.1 * 2 ^ (2 * leafTabPoly q) := this
          omega
        exact (Nat.size_le.2 h1).trans
          (by obtain ⟨_, _, hh, _, _, _, hP1p⟩ := leafTabPoly_bounds q; omega)
      have hst_len : (encRankScanSt st0).length ≤ 14 * leafTabPoly q := by
        have hlen_st : (encRankScanSt st0).length =
            2 * (encBool false).length + 1 + (2 * (encNat 0).length + 1 +
            (2 * (encNat 0).length + 1 + (2 * (encNat 0).length + 1 +
            (2 * (encNat 0).length + 1 + (2 * q.1.1 + 1 + q.2.length.size))))) := by
          dsimp only [st0]
          rw [encRankScanSt_apply, encRankScanStFields, length_encProd, length_encProd,
            length_encProd, length_encProd, length_encProd, length_encProd, encUnary_apply,
            encUnary_apply, List.length_replicate, List.length_replicate]
        have h0 : (encNat 0).length = 0 := by rw [length_encNat_eq_size, Nat.size_zero]
        have hb2 := encBool_length_le_two false
        have hkB : q.2.length.size ≤ leafTabPoly q :=
          (Nat.size_le_self _).trans ((length_le_length_encList encIntLTFCode q.2).trans
            (leafTabPoly_bounds q).1)
        obtain ⟨_, _, hh, _, _, _, h1⟩ := leafTabPoly_bounds q
        omega
      have hpair_len : (encProd encRankScanSt (encList encRankElem) (st0, leafSortedFn q)).length ≤
          450 * X := by
        rw [length_encProd]; dsimp only
        have hl := length_encList_le encRankElem (leafSortedFn q) hsmem
        have h1 : (leafSortedFn q).length * (2 * (100 * leafTabPoly q) + 1) ≤ 402 * X := by
          calc _ ≤ (2 * 2 ^ q.1.1 * leafTabPoly q ^ 2) * (201 * leafTabPoly q) :=
                Nat.mul_le_mul hslen (by omega)
            _ = 402 * (2 ^ q.1.1 * (leafTabPoly q ^ 2 * leafTabPoly q)) := by ring
            _ = 402 * (2 ^ q.1.1 * leafTabPoly q ^ 3) := by rw [← pow_succ]
            _ ≤ 402 * X := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right hP1 (by dsimp only [d]; omega)))
        have h3 : leafTabPoly q ≤ X :=
          (Nat.le_self_pow (by dsimp only [d]; omega) _).trans (Nat.le_mul_of_pos_left _ h2h)
        omega
      have hsc_term : ((leafSortedFn q).length + 1) * ((encRankScanSt st0).length +
          (leafSortedFn q).length.size +
          listMax (fun p => (encRankElem p).length) (leafSortedFn q) + 1) ^ d_sc ≤
          3 * (130 ^ d_sc * X) := by
        have h1 : (leafSortedFn q).length + 1 ≤ 3 * (2 ^ q.1.1 * leafTabPoly q ^ 2) := by
          have : 1 ≤ 2 ^ q.1.1 * leafTabPoly q ^ 2 := Nat.mul_pos h2h (Nat.pow_pos hP1)
          have hcm : 2 * 2 ^ q.1.1 * leafTabPoly q ^ 2 =
              2 * (2 ^ q.1.1 * leafTabPoly q ^ 2) := by ring
          omega
        have hbase : (encRankScanSt st0).length + (leafSortedFn q).length.size +
            listMax (fun p => (encRankElem p).length) (leafSortedFn q) + 1 ≤
              130 * leafTabPoly q := by
          omega
        have hp := (Nat.pow_le_pow_left hbase d_sc).trans_eq
          (Nat.mul_pow 130 (leafTabPoly q) d_sc)
        calc _ ≤ (3 * (2 ^ q.1.1 * leafTabPoly q ^ 2)) * (130 ^ d_sc * leafTabPoly q ^ d_sc) :=
              Nat.mul_le_mul h1 hp
          _ = 3 * (130 ^ d_sc * (2 ^ q.1.1 * (leafTabPoly q ^ 2 * leafTabPoly q ^ d_sc))) := by ring
          _ = 3 * (130 ^ d_sc * (2 ^ q.1.1 * leafTabPoly q ^ (d_sc + 2))) := by
              rw [← pow_add, Nat.add_comm 2]
          _ ≤ 3 * (130 ^ d_sc * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by dsimp only [d]; omega))))
      have hI1 : leafTabPoly q ^ dI ≤ X :=
        (Nat.pow_le_pow_right hP1 (by dsimp only [d]; omega)).trans (Nat.le_mul_of_pos_left _ h2h)
      have hS1 : 2 ^ q.1.1 * leafTabPoly q ^ dS ≤ X :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by dsimp only [d]; omega))
      have hdist : (16 * 130 ^ d_sc + 512) * (X + 1) =
          16 * (130 ^ d_sc * X) + 512 * X + (16 * 130 ^ d_sc + 512) := by ring
      omega
    exact ⟨d, (hsc.comp (hIO.prod hSO)).mono (16 * 130 ^ d_sc + 512) hbd hbd⟩

private theorem computableInO_sortAndGroupTab (bFn blFn : LeafTabIn → ℕ)
    (lstFn : LeafTabIn → List (List Bool × (List Bool × List Bool)))
    (hbO : ∃ db, ComputableInO bFn encLeafTabIn encNat
      (fun q => leafTabPoly q ^ db) (fun q => leafTabPoly q ^ db))
    (hblO : ∃ dbl, ComputableInO blFn encLeafTabIn encNat
      (fun q => leafTabPoly q ^ dbl) (fun q => leafTabPoly q ^ dbl))
    (hlO : ∃ dl, ComputableInO lstFn encLeafTabIn (encList encRankOut)
      (fun q => 2 ^ q.1.1 * leafTabPoly q ^ dl) (fun q => 2 ^ q.1.1 * leafTabPoly q ^ dl))
    (hb_le : ∀ q, bFn q ≤ 4 * leafTabPoly q) (hbl_le : ∀ q, blFn q ≤ leafTabPoly q ^ 2)
    (hshape : ∀ q, (lstFn q).length ≤ 2 * 2 ^ q.1.1 * leafTabPoly q ^ 2 ∧
      ∀ e ∈ lstFn q, (encRankOut e).length ≤ 20 * leafTabPoly q) :
    ∃ D, ComputableInO
      (fun q : LeafTabIn => groupTabRun ⟨blFn q, 0, []⟩ (radixSortLSB (bFn q) (lstFn q)))
      encLeafTabIn (encList encBits)
      (fun q => 2 ^ q.1.1 * leafTabPoly q ^ D) (fun q => 2 ^ q.1.1 * leafTabPoly q ^ D) := by
  obtain ⟨db, hbo⟩ := hbO
  obtain ⟨dbl, hblo⟩ := hblO
  obtain ⟨dl, hlo⟩ := hlO
  obtain ⟨drs, hrs⟩ := computableInO_radixSortLSB hbo hlo (M := fun q => 20 * leafTabPoly q)
    fun q e he => (hshape q).2 e he
  let dRS := max (max db dl) (drs + 4) + 2
  have hrs_bd (q : LeafTabIn) :
      let X := 2 ^ q.1.1 * leafTabPoly q ^ dRS
      ((encLeafTabIn q).length + leafTabPoly q ^ db + 2 ^ q.1.1 * leafTabPoly q ^ dl +
        (bFn q + 1) * (((lstFn q).length + 1) *
          ((encNat (bFn q)).length + 20 * leafTabPoly q + 1) ^ drs + 1) ≤
        (100 * 30 ^ drs + 200) * (X + 1)) ∧
      (leafTabPoly q ^ db + 2 ^ q.1.1 * leafTabPoly q ^ dl +
        ((lstFn q).length + 1) * (20 * leafTabPoly q + 1) +
        ((encNat (bFn q)).length + 20 * leafTabPoly q + 1) ^ drs ≤
        (100 * 30 ^ drs + 200) * (X + 1)) := by
    intro X
    have h2h : 1 ≤ 2 ^ q.1.1 := Nat.two_pow_pos _
    have hP1 := leafTabPoly_pos q
    have hbe : (encNat (bFn q)).length ≤ 4 * leafTabPoly q := by
      rw [length_encNat_eq_size]; exact (Nat.size_le_self _).trans (hb_le q)
    have hM : ((encNat (bFn q)).length + 20 * leafTabPoly q + 1) ^ drs ≤
        30 ^ drs * leafTabPoly q ^ drs :=
      (Nat.pow_le_pow_left (by omega : _ ≤ 30 * leafTabPoly q) drs).trans_eq (Nat.mul_pow _ _ _)
    have h1 : (lstFn q).length + 1 ≤ 3 * (2 ^ q.1.1 * leafTabPoly q ^ 2) := by
      have := (hshape q).1
      have : 1 ≤ 2 ^ q.1.1 * leafTabPoly q ^ 2 := Nat.mul_pos h2h (Nat.pow_pos hP1)
      have hcm : 2 * 2 ^ q.1.1 * leafTabPoly q ^ 2 =
          2 * (2 ^ q.1.1 * leafTabPoly q ^ 2) := by ring
      omega
    have hmain : (bFn q + 1) * (((lstFn q).length + 1) *
        ((encNat (bFn q)).length + 20 * leafTabPoly q + 1) ^ drs + 1) ≤ 20 * (30 ^ drs * X) := by
      have h2 : ((lstFn q).length + 1) * ((encNat (bFn q)).length + 20 * leafTabPoly q + 1) ^ drs +
          1 ≤ 4 * (30 ^ drs * (2 ^ q.1.1 * leafTabPoly q ^ (drs + 2))) := by
        have h3 : ((lstFn q).length + 1) *
            ((encNat (bFn q)).length + 20 * leafTabPoly q + 1) ^ drs ≤
            3 * (30 ^ drs * (2 ^ q.1.1 * leafTabPoly q ^ (drs + 2))) := by
          calc _ ≤ (3 * (2 ^ q.1.1 * leafTabPoly q ^ 2)) * (30 ^ drs * leafTabPoly q ^ drs) :=
                Nat.mul_le_mul h1 hM
            _ = 3 * 30 ^ drs * (2 ^ q.1.1 * (leafTabPoly q ^ 2 * leafTabPoly q ^ drs)) := by ring
            _ = 3 * (30 ^ drs * (2 ^ q.1.1 * leafTabPoly q ^ (drs + 2))) := by
                rw [← pow_add, Nat.add_comm 2]; ring
        have hpos : 1 ≤ 30 ^ drs * (2 ^ q.1.1 * leafTabPoly q ^ (drs + 2)) :=
          Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.mul_pos h2h (Nat.pow_pos hP1))
        omega
      calc _ ≤ (5 * leafTabPoly q) * (4 * (30 ^ drs * (2 ^ q.1.1 * leafTabPoly q ^ (drs + 2)))) :=
            Nat.mul_le_mul (by have := hb_le q; omega) h2
        _ = 20 * (30 ^ drs * (2 ^ q.1.1 * (leafTabPoly q * leafTabPoly q ^ (drs + 2)))) := by ring
        _ = 20 * (30 ^ drs * (2 ^ q.1.1 * leafTabPoly q ^ (drs + 3))) := by rw [← pow_succ']
        _ ≤ 20 * (30 ^ drs * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by dsimp only [dRS]; omega))))
    have hsp1 : ((lstFn q).length + 1) * (20 * leafTabPoly q + 1) ≤ 63 * X := by
      calc _ ≤ (3 * (2 ^ q.1.1 * leafTabPoly q ^ 2)) * (21 * leafTabPoly q) :=
            Nat.mul_le_mul h1 (by omega)
        _ = 63 * (2 ^ q.1.1 * (leafTabPoly q ^ 2 * leafTabPoly q)) := by ring
        _ = 63 * (2 ^ q.1.1 * leafTabPoly q ^ 3) := by rw [← pow_succ]
        _ ≤ 63 * X := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hP1 (by dsimp only [dRS]; omega)))
    have hq1 : (encLeafTabIn q).length ≤ 6 * X :=
      (by have := encLeafTabIn_len_le q; omega : _ ≤ 6 * leafTabPoly q).trans
        (Nat.mul_le_mul_left 6 ((Nat.le_self_pow (by dsimp only [dRS]; omega) _).trans
          (Nat.le_mul_of_pos_left _ h2h)))
    have hb1 : leafTabPoly q ^ db ≤ X :=
      (Nat.pow_le_pow_right hP1 (by dsimp only [dRS]; omega)).trans (Nat.le_mul_of_pos_left _ h2h)
    have hl1 : 2 ^ q.1.1 * leafTabPoly q ^ dl ≤ X :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by dsimp only [dRS]; omega))
    have hM_le : 30 ^ drs * leafTabPoly q ^ drs ≤ 30 ^ drs * X :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hP1 (by dsimp only [dRS]; omega)).trans
        (Nat.le_mul_of_pos_left _ h2h))
    have hM_X : ((encNat (bFn q)).length + 20 * leafTabPoly q + 1) ^ drs ≤ 30 ^ drs * X :=
      hM.trans hM_le
    have hdist : (100 * 30 ^ drs + 200) * (X + 1) =
        100 * (30 ^ drs * X) + 200 * X + (100 * 30 ^ drs + 200) := by ring
    exact ⟨by omega, by omega⟩
  have hRSO := hrs.mono (100 * 30 ^ drs + 200) (fun q => (hrs_bd q).1) (fun q => (hrs_bd q).2)
  obtain ⟨dG, hGO⟩ := computableInO_groupTabRun
  let D := max (max dbl dRS) (3 * dG + 4) + 2
  have hg_bd (q : LeafTabIn) :
      let rsL := radixSortLSB (bFn q) (lstFn q)
      let X := 2 ^ q.1.1 * leafTabPoly q ^ D
      leafTabPoly q ^ dbl + 2 ^ q.1.1 * leafTabPoly q ^ dRS +
        ((encProd encNat (encList encRankOut) (blFn q, rsL)).length +
          (rsL.length + 1) * ((encNat (blFn q)).length +
            (blFn q + 1) * (listMax (fun p => (encRankOut p).length) rsL + 1) + 1) ^ dG) ≤
        (16 * 50 ^ dG + 200) * (X + 1) := by
    intro rsL X
    have h2h : 1 ≤ 2 ^ q.1.1 := Nat.two_pow_pos _
    have hP1 := leafTabPoly_pos q
    have hperm : rsL.Perm (lstFn q) := perm_radixSortLSB _ _
    have hrslen : rsL.length ≤ 2 * 2 ^ q.1.1 * leafTabPoly q ^ 2 := by
      rw [hperm.length_eq]; exact (hshape q).1
    have hrsmem : ∀ e ∈ rsL, (encRankOut e).length ≤ 20 * leafTabPoly q := fun e he =>
      (hshape q).2 e (hperm.subset he)
    have hrsmax : listMax (fun e => (encRankOut e).length) rsL ≤ 20 * leafTabPoly q :=
      listMax_le hrsmem
    have hbl_enc : (encNat (blFn q)).length ≤ leafTabPoly q ^ 2 := by
      rw [length_encNat_eq_size]; exact (Nat.size_le_self _).trans (hbl_le q)
    have hPcu : leafTabPoly q ^ 2 ≤ leafTabPoly q ^ 3 := Nat.pow_le_pow_right hP1 (by decide)
    have hbase : (encNat (blFn q)).length + (blFn q + 1) *
        (listMax (fun e => (encRankOut e).length) rsL + 1) + 1 ≤ 50 * leafTabPoly q ^ 3 := by
      have h1 : (blFn q + 1) * (listMax (fun e => (encRankOut e).length) rsL + 1) ≤
          42 * leafTabPoly q ^ 3 := by
        calc _ ≤ (2 * leafTabPoly q ^ 2) * (21 * leafTabPoly q) :=
              Nat.mul_le_mul
                (by have := hbl_le q; have : 1 ≤ leafTabPoly q ^ 2 := Nat.pow_pos hP1; omega)
                (by omega)
          _ = 42 * (leafTabPoly q ^ 2 * leafTabPoly q) := by ring
          _ = 42 * leafTabPoly q ^ 3 := by rw [← pow_succ]
      have : 1 ≤ leafTabPoly q ^ 3 := Nat.pow_pos hP1; omega
    have hmain : (rsL.length + 1) * ((encNat (blFn q)).length + (blFn q + 1) *
        (listMax (fun e => (encRankOut e).length) rsL + 1) + 1) ^ dG ≤ 3 * (50 ^ dG * X) := by
      have h1 : rsL.length + 1 ≤ 3 * (2 ^ q.1.1 * leafTabPoly q ^ 2) := by
        have : 1 ≤ 2 ^ q.1.1 * leafTabPoly q ^ 2 := Nat.mul_pos h2h (Nat.pow_pos hP1)
        have hcm : 2 * 2 ^ q.1.1 * leafTabPoly q ^ 2 = 2 * (2 ^ q.1.1 * leafTabPoly q ^ 2) := by
          ring
        omega
      have hp : ((encNat (blFn q)).length + (blFn q + 1) *
          (listMax (fun e => (encRankOut e).length) rsL + 1) + 1) ^ dG ≤
          50 ^ dG * leafTabPoly q ^ (3 * dG) := by
        calc _ ≤ (50 * leafTabPoly q ^ 3) ^ dG := Nat.pow_le_pow_left hbase dG
          _ = 50 ^ dG * (leafTabPoly q ^ 3) ^ dG := Nat.mul_pow _ _ _
          _ = 50 ^ dG * leafTabPoly q ^ (3 * dG) := by rw [← pow_mul]
      calc _ ≤ (3 * (2 ^ q.1.1 * leafTabPoly q ^ 2)) * (50 ^ dG * leafTabPoly q ^ (3 * dG)) :=
            Nat.mul_le_mul h1 hp
        _ = 3 * (50 ^ dG * (2 ^ q.1.1 * (leafTabPoly q ^ 2 * leafTabPoly q ^ (3 * dG)))) := by ring
        _ = 3 * (50 ^ dG * (2 ^ q.1.1 * leafTabPoly q ^ (3 * dG + 2))) := by
            rw [← pow_add, Nat.add_comm 2]
        _ ≤ 3 * (50 ^ dG * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by dsimp only [D]; omega))))
    have hpair_len : (encProd encNat (encList encRankOut) (blFn q, rsL)).length ≤ 100 * X := by
      rw [length_encProd]; dsimp only
      have hl := length_encList_le encRankOut rsL hrsmem
      have h1 : rsL.length * (2 * (20 * leafTabPoly q) + 1) ≤ 82 * X := by
        calc _ ≤ (2 * 2 ^ q.1.1 * leafTabPoly q ^ 2) * (41 * leafTabPoly q) :=
              Nat.mul_le_mul hrslen (by omega)
          _ = 82 * (2 ^ q.1.1 * (leafTabPoly q ^ 2 * leafTabPoly q)) := by ring
          _ = 82 * (2 ^ q.1.1 * leafTabPoly q ^ 3) := by rw [← pow_succ]
          _ ≤ 82 * X := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right hP1 (by dsimp only [D]; omega)))
      have h3 : leafTabPoly q ^ 2 ≤ X :=
        (Nat.pow_le_pow_right hP1 (by dsimp only [D]; omega)).trans (Nat.le_mul_of_pos_left _ h2h)
      have hX1 : 1 ≤ X := Nat.mul_pos h2h (Nat.pow_pos hP1)
      omega
    have hbl1 : leafTabPoly q ^ dbl ≤ X :=
      (Nat.pow_le_pow_right hP1 (by dsimp only [D]; omega)).trans (Nat.le_mul_of_pos_left _ h2h)
    have hRS1 : 2 ^ q.1.1 * leafTabPoly q ^ dRS ≤ X :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by dsimp only [D]; omega))
    have hdist : (16 * 50 ^ dG + 200) * (X + 1) =
        16 * (50 ^ dG * X) + 200 * X + (16 * 50 ^ dG + 200) := by ring
    omega
  exact ⟨D, (hGO.comp (hblo.prod hRSO)).mono (16 * 50 ^ dG + 200) hg_bd hg_bd⟩

private theorem computableInO_buildLeafTablesFast :
    ∃ D, ComputableInO (fun q : LeafTabIn => buildLeafTablesFast q.1.1 q.1.2 q.2)
      encLeafTabIn (encProd (encList encBits) (encList encBits))
      (fun q => 2 ^ q.1.1 * leafTabPoly q ^ D) (fun q => 2 ^ q.1.1 * leafTabPoly q ^ D) := by
  have hh_u : ComputableInPolyTime (fun q : LeafTabIn => q.1.1) encLeafTabIn encUnary :=
    (fst _ _).fst'
  have hr_u : ComputableInPolyTime (fun q : LeafTabIn => q.1.2) encLeafTabIn encUnary :=
    (fst _ _).snd'
  have hgs : ComputableInPolyTime (fun q : LeafTabIn => q.2) encLeafTabIn (encList encIntLTFCode) :=
    snd _ _
  have hh_b := unary_to_binary.comp hh_u
  have hr_b := unary_to_binary.comp hr_u
  have hk_b := unary_to_binary.comp ((length_list encIntLTFCode).comp hgs)
  have hkB_b := unary_to_binary.comp (binary_size.comp hk_b)
  have h2rk_b := binary_mul' (binary_two_pow.comp hr_u) hk_b
  obtain ⟨hshL, dScL, hScLO⟩ := computableInO_leafRanked false
  obtain ⟨hshR, dScR, hScRO⟩ := computableInO_leafRanked true
  obtain ⟨dLT, hLTO⟩ := computableInO_sortAndGroupTab
    (fun q => q.2.length.size + q.1.1) (fun q => q.2.length)
    (fun q => rankScanL ⟨false, 0, 0, 0, 0, q.1.1, q.2.length.size⟩ (leafSortedFn q))
    (liftPoly_leafTabIn (binary_add' hkB_b hh_b)) (liftPoly_leafTabIn hk_b) ⟨dScL, hScLO⟩
    (fun q => by
      have hkB : q.2.length.size ≤ leafTabPoly q :=
        (Nat.size_le_self _).trans ((length_le_length_encList encIntLTFCode q.2).trans
          (by obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := leafTabPoly_bounds q; omega))
      have := leafTabPoly_bounds q; omega)
    (fun q => ((length_le_length_encList encIntLTFCode q.2).trans (leafTabPoly_bounds q).1).trans
      (Nat.le_self_pow (by decide) _)) hshL
  obtain ⟨dRT, hRTO⟩ := computableInO_sortAndGroupTab
    (fun q => q.2.length.size + q.1.2 + q.1.1) (fun q => 2 ^ q.1.2 * q.2.length)
    (fun q => rankScanR ⟨false, 0, 0, 0, 0, q.1.1, q.2.length.size⟩ (leafSortedFn q))
    (liftPoly_leafTabIn (binary_add' (binary_add' hkB_b hr_b) hh_b)) (liftPoly_leafTabIn h2rk_b)
    ⟨dScR, hScRO⟩
    (fun q => by
      have hkB : q.2.length.size ≤ leafTabPoly q :=
        (Nat.size_le_self _).trans ((length_le_length_encList encIntLTFCode q.2).trans
          (by obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := leafTabPoly_bounds q; omega))
      have := leafTabPoly_bounds q; omega)
    (fun q => by
      rw [sq]
      exact Nat.mul_le_mul (leafTabPoly_bounds q).2.1
        ((length_le_length_encList encIntLTFCode q.2).trans (leafTabPoly_bounds q).1)) hshR
  obtain ⟨dMH, hMH⟩ := computableInO_masksH_leaf
  obtain ⟨dEmp, hEmpO⟩ := liftPoly_leafTabIn ((listIsEmpty' encIntLTFCode).comp hgs)
  have hfull := (hEmpO.ite (hMH.prod hMH) (hLTO.prod hRTO)).of_enc_eq
    (f := fun q : LeafTabIn => buildLeafTablesFast q.1.1 q.1.2 q.2) fun q => by
      rfl
  let D := max dEmp (max dMH (max dLT dRT)) + 1
  have hbd (q : LeafTabIn) :
      leafTabPoly q ^ dEmp + (if q.2.isEmpty = true then
        2 ^ q.1.1 * leafTabPoly q ^ dMH + 2 ^ q.1.1 * leafTabPoly q ^ dMH
      else 2 ^ q.1.1 * leafTabPoly q ^ dLT + 2 ^ q.1.1 * leafTabPoly q ^ dRT) ≤
      8 * (2 ^ q.1.1 * leafTabPoly q ^ D + 1) := by
    have h2h : 1 ≤ 2 ^ q.1.1 := Nat.two_pow_pos _
    have hP1 := leafTabPoly_pos q
    have hE : leafTabPoly q ^ dEmp ≤ 2 ^ q.1.1 * leafTabPoly q ^ D :=
      (Nat.pow_le_pow_right hP1 (by dsimp only [D]; omega)).trans (Nat.le_mul_of_pos_left _ h2h)
    have h1 : 2 ^ q.1.1 * leafTabPoly q ^ dMH ≤ 2 ^ q.1.1 * leafTabPoly q ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by dsimp only [D]; omega))
    have h2 : 2 ^ q.1.1 * leafTabPoly q ^ dLT ≤ 2 ^ q.1.1 * leafTabPoly q ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by dsimp only [D]; omega))
    have h3 : 2 ^ q.1.1 * leafTabPoly q ^ dRT ≤ 2 ^ q.1.1 * leafTabPoly q ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by dsimp only [D]; omega))
    split_ifs <;> omega
  exact ⟨D, hfull.mono 8 hbd hbd⟩

/-! #### Section 1E: Rectangular integer matrix multiplication instance (`buildRectMMInst`) -/

private def maskMatches (mask row : List Bool) : Bool :=
  (List.zipWith (fun m b => !m || b) mask row).foldl (· && ·) true

private theorem foldl_and_eq_true_iff_acc (l : List Bool) (b : Bool) :
    l.foldl (· && ·) b = true ↔ b = true ∧ ∀ x ∈ l, x = true := by
  induction l generalizing b with
  | nil => simp
  | cons a t ih => rw [List.foldl_cons, ih, Bool.and_eq_true, List.forall_mem_cons, and_assoc]

private theorem maskMatches_eq_true_iff (mask row : List Bool) (hlen : mask.length = row.length) :
    maskMatches mask row = true ↔
      ∀ i : Fin row.length, mask.getD i.val false = true → row.getD i.val false = true := by
  rw [maskMatches, foldl_and_eq_true_iff_acc]
  simp only [true_and]
  constructor
  · intro hall i hi
    have hlt : i.val < (List.zipWith (fun m b => !m || b) mask row).length := by
      rw [List.length_zipWith, hlen, min_self]; exact i.isLt
    have hmem := hall _ (List.getElem_mem hlt)
    rw [List.getElem_zipWith] at hmem
    have him : i.val < mask.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem him,
      List.getElem?_eq_getElem i.isLt, Option.getD_some] at hi ⊢
    rw [hi] at hmem
    simpa using hmem
  · intro hall x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hjr : j < row.length := by rw [List.length_zipWith, hlen, min_self] at hj; exact hj
    have hjm : j < mask.length := by omega
    rw [List.getElem_zipWith]
    cases hm : mask[j]'hjm
    · simp
    · have h1 : mask.getD j false = true := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm, hm]
      have h2 := hall ⟨j, hjr⟩ h1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr, Option.getD_some] at h2
      simp [h2]

private def buildMatX (leftGates leftTab : List (List Bool)) : List ℤ :=
  leftTab.flatMap fun xRow =>
    leftGates.map fun gL => if maskMatches gL xRow then (1 : ℤ) else 0

private def buildYTagged (rightGatesKeyed : List (List Bool × List Bool))
    (rightTab : List (List Bool)) : List (List Bool × ℤ) :=
  rightTab.flatMap fun yRow =>
    rightGatesKeyed.map fun p => (p.2, if maskMatches p.1 yRow then (1 : ℤ) else 0)

private def buildMatY (rightGates : List (List Bool)) (rightTab : List (List Bool)) : List ℤ :=
  let keyed := rightGates.zipIdx.map fun p => (p.1, Nat.bits p.2)
  (radixSortLSB rightGates.length.size (buildYTagged keyed rightTab)).map Prod.snd

private def buildRectMMInst (h L_in : ℕ) (inst : SymAnd.SymAndInstance)
    (leftTab rightTab : List (List Bool)) : RectMatMulInput :=
  let leftGates := inst.gates.map (List.take L_in)
  let rightGates := inst.gates.map (List.drop L_in)
  ⟨2 ^ h, inst.gates.length, buildMatX leftGates leftTab, buildMatY rightGates rightTab⟩

private abbrev BuildMMInput :=
  (ℕ × ℕ) × (SymAnd.SymAndInstance × (List (List Bool) × List (List Bool)))

private abbrev encBuildMMInput : BuildMMInput ↪ List Bool :=
  encProd (encProd encUnary encUnary)
    (encProd SymAnd.encSymAndInstance (encProd (encList encBits) (encList encBits)))

private def buildMMWidth (q : BuildMMInput) : ℕ :=
  q.1.1 + q.1.2 + (SymAnd.encSymAndInstance q.2.1).length +
    listMax (fun bs => (encBits bs).length) q.2.2.1 +
    listMax (fun bs => (encBits bs).length) q.2.2.2 + 1

private def buildMMLen (q : BuildMMInput) : ℕ :=
  (encBuildMMInput q).length +
    (q.2.2.1.length + q.2.2.2.length + 1) * (q.2.1.gates.length + 1)

private theorem getElem_flatMap_const_len_acc {α β : Type*} (l : List α) (f : α → List β) (M : ℕ)
    (hM : 0 < M) (hlen : ∀ a ∈ l, (f a).length = M) (idx : ℕ)
    (hidx : idx < (l.flatMap f).length) :
    (l.flatMap f)[idx] =
      (f (l[idx / M]'(by
        have hfl : (l.flatMap f).length = l.length * M := by
          rw [List.length_flatMap]
          have hm : l.map (fun a => (f a).length) = List.replicate l.length M :=
            List.ext_getElem (by simp) fun i hi _ => by
              simp only [List.getElem_map, List.getElem_replicate]
              exact hlen _ (List.getElem_mem (by simpa using hi))
          rw [hm, List.sum_replicate, smul_eq_mul]
        rw [hfl] at hidx
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm]))))[idx % M]'(by
          rw [hlen _ (List.getElem_mem _)]; exact Nat.mod_lt idx hM) := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a t ih =>
    have ha : (f a).length = M := hlen a List.mem_cons_self
    simp only [List.flatMap_cons] at hidx ⊢
    by_cases hlt : idx < M
    · rw [List.getElem_append_left (by omega)]
      simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    · rw [List.getElem_append_right (by omega)]
      have hidx' : idx - M < (t.flatMap f).length := by rw [List.length_append, ha] at hidx; omega
      have hih := ih (fun b hb => hlen b (List.mem_cons_of_mem _ hb)) (idx - M) hidx'
      have hd : idx / M = (idx - M) / M + 1 := by
        have h1 : idx = (idx - M) + M := by omega
        conv_lhs => rw [h1, Nat.add_div_right _ hM]
      have hm : idx % M = (idx - M) % M := by
        have h1 : idx = (idx - M) + M := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
      simp only [ha, hih, hd, hm, List.getElem_cons_succ]

private theorem buildRectMMInst_spec {h L_in R_in : ℕ} (inst : SymAnd.SymAndInstance)
    (hn : inst.n = L_in + R_in) (hgates : ∀ g ∈ inst.gates, g.length = inst.n)
    (leftTab rightTab : List (List Bool))
    (hLlen : leftTab.length = 2 ^ h) (hRlen : rightTab.length = 2 ^ h)
    (hLrows : ∀ row ∈ leftTab, row.length = L_in)
    (hRrows : ∀ row ∈ rightTab, row.length = R_in) :
    let I := buildRectMMInst h L_in inst leftTab rightTab
    I.N = 2 ^ h ∧ I.D = inst.gates.length ∧
    I.A.length = I.N * I.D ∧ I.B.length = I.D * I.N ∧
    maxEntryBits I ≤ 1 ∧
    ∀ (xIdx yIdx : Fin (2 ^ h)) (out : ℕ → Bool),
      (rectMatMul I).getD (xIdx.val * 2 ^ h + yIdx.val) 0 =
        (((inst.toSymAnd out).count
          (hn.symm ▸ Fin.append (bitsToBS L_in (leftTab[xIdx.val]'(by omega)))
            (bitsToBS R_in (rightTab[yIdx.val]'(by omega))))) : ℤ) := by
  intro I
  set lG := inst.gates.map (List.take L_in)
  set rG := inst.gates.map (List.drop L_in)
  set D := inst.gates.length
  have hlG_len : lG.length = D := List.length_map _
  have hrG_len : rG.length = D := List.length_map _
  have hX_len : (buildMatX lG leftTab).length = 2 ^ h * D := by
    dsimp only [buildMatX]
    rw [List.length_flatMap]
    have hm : leftTab.map (fun xRow =>
        (lG.map fun gL => if maskMatches gL xRow then (1 : ℤ) else 0).length) =
        List.replicate (2 ^ h) D :=
      List.ext_getElem (by simp [hLlen]) fun _ _ _ => by simp [hlG_len]
    rw [hm, List.sum_replicate, smul_eq_mul]
  have hY_len : (buildMatY rG rightTab).length = D * 2 ^ h := by
    dsimp only [buildMatY, buildYTagged]
    rw [List.length_map, (perm_radixSortLSB _ _).length_eq, List.length_flatMap]
    have hm : rightTab.map (fun yRow =>
        ((rG.zipIdx.map fun p => (p.1, Nat.bits p.2)).map fun p =>
          (p.2, if maskMatches p.1 yRow then (1 : ℤ) else 0)).length) =
        List.replicate (2 ^ h) D :=
      List.ext_getElem (by simp [hRlen]) fun _ _ _ => by simp [hrG_len]
    rw [hm, List.sum_replicate, smul_eq_mul, mul_comm]
  have hX_mem : ∀ z ∈ buildMatX lG leftTab, z = 0 ∨ z = 1 := by
    intro z hz; dsimp only [buildMatX] at hz
    rw [List.mem_flatMap] at hz; obtain ⟨_, _, hz⟩ := hz
    rw [List.mem_map] at hz; obtain ⟨_, _, rfl⟩ := hz
    split_ifs <;> simp
  have hY_mem : ∀ z ∈ buildMatY rG rightTab, z = 0 ∨ z = 1 := by
    intro z hz; dsimp only [buildMatY] at hz
    rw [List.mem_map] at hz; obtain ⟨p, hp, rfl⟩ := hz
    have hp' := (perm_radixSortLSB _ _).subset hp
    dsimp only [buildYTagged] at hp'
    rw [List.mem_flatMap] at hp'; obtain ⟨_, _, hp'⟩ := hp'
    rw [List.mem_map] at hp'; obtain ⟨_, _, rfl⟩ := hp'
    split_ifs <;> simp
  have hmaxB : maxEntryBits I ≤ 1 := by
    dsimp only [maxEntryBits, I, buildRectMMInst]
    exact max_le
      (listMax_le fun z hz => by rcases hX_mem z hz with rfl | rfl <;> decide)
      (listMax_le fun z hz => by rcases hY_mem z hz with rfl | rfl <;> decide)
  have hX_get (xIdx : Fin (2 ^ h)) (k : Fin D) :
      (buildMatX lG leftTab).getD (xIdx.val * D + k.val) 0 =
        if maskMatches (lG[k.val]'(by omega)) (leftTab[xIdx.val]'(by omega)) then 1 else 0 := by
    have hD_pos : 0 < D := Nat.pos_of_ne_zero (by have := k.isLt; omega)
    have hlt : xIdx.val * D + k.val <
        (leftTab.flatMap fun xRow =>
          lG.map fun gL => if maskMatches gL xRow then (1 : ℤ) else 0).length := by
      change xIdx.val * D + k.val < (buildMatX lG leftTab).length
      rw [hX_len]; have := Nat.mul_le_mul_right D xIdx.isLt; nlinarith [k.isLt]
    dsimp only [buildMatX]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [getElem_flatMap_const_len_acc leftTab
      (fun xRow => lG.map fun gL => if maskMatches gL xRow then (1 : ℤ) else 0) D hD_pos
      (fun _ _ => by simp [hlG_len])]
    have hd : (xIdx.val * D + k.val) / D = xIdx.val := by
      rw [mul_comm, Nat.mul_add_div hD_pos, Nat.div_eq_of_lt k.isLt, add_zero]
    have hm : (xIdx.val * D + k.val) % D = k.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    simp only [List.getElem_map, hd, hm]
  have hY_eq : buildMatY rG rightTab =
      (List.range D).flatMap fun k =>
        rightTab.map fun yRow => if maskMatches (rG.getD k []) yRow then (1 : ℤ) else 0 := by
    dsimp only [buildMatY, buildYTagged]
    rw [radixSortLSB_eq, List.map_flatMap]
    have hsplit : List.range (2 ^ rG.length.size) =
        List.range D ++ (List.range (2 ^ D.size - D)).map (D + ·) := by
      rw [hrG_len]
      conv_lhs => rw [show 2 ^ D.size = D + (2 ^ D.size - D) by
        have := Nat.lt_size_self D; omega, List.range_add]
    rw [hsplit, List.flatMap_append]
    have hhi : (((List.range (2 ^ D.size - D)).map (D + ·)).flatMap fun k =>
        (((rightTab.flatMap fun yRow => (rG.zipIdx.map fun p => (p.1, Nat.bits p.2)).map fun p =>
          (p.2, if maskMatches p.1 yRow then (1 : ℤ) else 0)).filter
          fun p => evalBits rG.length.size p.1 == k).map Prod.snd)) = [] := by
      refine List.flatMap_eq_nil_iff.2 fun k hk => ?_
      rw [List.mem_map] at hk; obtain ⟨t, _, rfl⟩ := hk
      rw [List.map_eq_nil_iff]
      refine List.filter_eq_nil_iff.2 fun p hp => ?_
      rw [List.mem_flatMap] at hp; obtain ⟨_, _, hp⟩ := hp
      rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp
      rw [List.mem_map] at hq; obtain ⟨⟨g0, j⟩, hj, rfl⟩ := hq
      rw [List.mem_iff_getElem] at hj; obtain ⟨idx, hidx, hget⟩ := hj
      have hidx_D : idx < D := by simpa [hrG_len] using hidx
      simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hget
      rw [← hget.2, hrG_len, evalBits_bits D.size idx (hidx_D.trans (Nat.lt_size_self D))]
      simp only [beq_iff_eq]; omega
    rw [hhi, List.append_nil]
    refine List.flatMap_congr fun k hk => ?_
    have hkD : k < D := List.mem_range.1 hk
    rw [List.filter_flatMap, List.map_flatMap]
    have hrow (yRow : List Bool) :
        ((((rG.zipIdx.map fun p => (p.1, Nat.bits p.2)).map fun p =>
          (p.2, if maskMatches p.1 yRow then (1 : ℤ) else 0)).filter
          fun p => evalBits rG.length.size p.1 == k).map Prod.snd) =
        [if maskMatches (rG.getD k []) yRow then (1 : ℤ) else 0] := by
      have hzip : rG.zipIdx = (List.range D).map fun j => (rG.getD j [], j) :=
        hrG_len ▸ zipIdx_eq_map_range rG []
      rw [hzip, List.map_map, List.map_map, List.filter_map, List.map_map]
      have hflt : (List.range D).filter
          (fun j => evalBits rG.length.size (Nat.bits j) == k) = [k] :=
        list_range_filter_unique hkD _
          (by rw [hrG_len, evalBits_bits D.size k (hkD.trans (Nat.lt_size_self D)),
            beq_self_eq_true])
          fun j hj hne => by
            rw [hrG_len, evalBits_bits D.size j (hj.trans (Nat.lt_size_self D)),
              beq_eq_false_iff_ne]; exact hne
      change (List.map _ ((List.range D).filter
        fun j => evalBits rG.length.size (Nat.bits j) == k)) = _
      rw [hflt]; rfl
    rw [List.flatMap_congr fun yRow _ => hrow yRow]
    have hfm_sing {α β : Type} (l : List α) (f : α → β) :
        l.flatMap (fun a => [f a]) = l.map f := by
      induction l with | nil => rfl | cons a t ih => simp [ih]
    exact hfm_sing rightTab _
  have hY_get (k : Fin D) (yIdx : Fin (2 ^ h)) :
      (buildMatY rG rightTab).getD (k.val * 2 ^ h + yIdx.val) 0 =
        if maskMatches (rG[k.val]'(by omega)) (rightTab[yIdx.val]'(by omega)) then 1 else 0 := by
    have hlt : k.val * 2 ^ h + yIdx.val <
        ((List.range D).flatMap fun j => rightTab.map fun yRow =>
          if maskMatches (rG.getD j []) yRow then (1 : ℤ) else 0).length := by
      rw [← hY_eq, hY_len]; have := Nat.mul_le_mul_right (2 ^ h) k.isLt; nlinarith [yIdx.isLt]
    rw [hY_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [getElem_flatMap_const_len_acc (List.range D)
      (fun j => rightTab.map fun yRow => if maskMatches (rG.getD j []) yRow then (1 : ℤ) else 0)
      (2 ^ h) (Nat.two_pow_pos h) (fun _ _ => by simp [hRlen])]
    have hd : (k.val * 2 ^ h + yIdx.val) / 2 ^ h = k.val := by
      rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt yIdx.isLt, add_zero]
    have hm : (k.val * 2 ^ h + yIdx.val) % 2 ^ h = yIdx.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt yIdx.isLt]
    have hk_rG : k.val < rG.length := by omega
    simp only [List.getElem_map, List.getElem_range, hd, hm, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk_rG, Option.getD_some]
  refine ⟨rfl, rfl, hX_len, hY_len, hmaxB, fun xIdx yIdx out => ?_⟩
  have hrm := rectMatMul_eq_mul I ⟨xIdx.val, xIdx.isLt⟩ ⟨yIdx.val, yIdx.isLt⟩
  dsimp only [I, buildRectMMInst] at hrm ⊢
  rw [List.getD_eq_getElem?_getD, hrm, Option.getD_some]
  rw [SymAnd.count_append_eq_sum inst hn out, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hX_get xIdx k, hY_get k yIdx, Nat.cast_mul]
  have hgk_len : (inst.gates[k.val]'k.isLt).length = L_in + R_in :=
    (hgates _ (List.getElem_mem k.isLt)).trans hn
  have hrowL : (leftTab[xIdx.val]'(by omega)).length = L_in := hLrows _ (List.getElem_mem _)
  have hrowR : (rightTab[yIdx.val]'(by omega)).length = R_in := hRrows _ (List.getElem_mem _)
  have hl_eq : maskMatches (lG[k.val]'(by omega)) (leftTab[xIdx.val]'(by omega)) =
      inst.leftAnd L_in k (bitsToBS L_in (leftTab[xIdx.val]'(by omega))) := by
    rw [Bool.eq_iff_iff, maskMatches_eq_true_iff _ _ (by simp [lG, hgk_len, hrowL])]
    dsimp only [SymAnd.SymAndInstance.leftAnd]
    simp only [decide_eq_true_eq]
    constructor
    · intro h i hi
      have h1 := h ⟨i.val, by omega⟩ (by
        simp only [lG, List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt i.isLt]
        simpa only [List.get_eq_getElem, List.getD_eq_getElem?_getD] using hi)
      simpa [bitsToBS] using h1
    · intro h i hi
      have hiL : i.val < L_in := by omega
      have h1 := h ⟨i.val, hiL⟩ (by
        simp only [lG, List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt hiL] at hi
        simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD] using hi)
      simpa [bitsToBS] using h1
  have hr_eq : maskMatches (rG[k.val]'(by omega)) (rightTab[yIdx.val]'(by omega)) =
      inst.rightAnd L_in R_in k (bitsToBS R_in (rightTab[yIdx.val]'(by omega))) := by
    rw [Bool.eq_iff_iff, maskMatches_eq_true_iff _ _ (by simp [rG, hgk_len, hrowR])]
    dsimp only [SymAnd.SymAndInstance.rightAnd]
    simp only [decide_eq_true_eq]
    constructor
    · intro h i hi
      have h1 := h ⟨i.val, by omega⟩ (by
        simp only [rG, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_drop]
        simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD] using hi)
      simpa [bitsToBS] using h1
    · intro h i hi
      have hiR : i.val < R_in := by omega
      have h1 := h ⟨i.val, hiR⟩ (by
        simp only [rG, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_drop] at hi
        simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD] using hi)
      simpa [bitsToBS] using h1
  rw [hl_eq, hr_eq]
  cases inst.leftAnd L_in k _ <;> cases inst.rightAnd L_in R_in k _ <;> rfl

private theorem computableInPolyTime_maskMatches :
    ComputableInPolyTime (fun p : List Bool × List Bool => maskMatches p.1 p.2)
      (encProd encBits encBits) encBool :=
  bitsFoldlWithInput (· && ·)
    (bitsZipWithInput (fun m b => !m || b) (fst encBits encBits) (snd encBits encBits))
    (const true)

private theorem computableInO_buildRectMMInst :
    ∃ D, ComputableInO
      (fun q : BuildMMInput => buildRectMMInst q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      encBuildMMInput encRectMatMulInput
      (fun q => buildMMLen q * buildMMWidth q ^ D)
      (fun q => buildMMLen q * buildMMWidth q ^ D) := by
  let encQ := encBuildMMInput
  have hW1 (q : BuildMMInput) : 1 ≤ buildMMWidth q := Nat.succ_pos _
  have hL1 (q : BuildMMInput) : 1 ≤ buildMMLen q := by
    dsimp only [buildMMLen]
    have h1 : 1 ≤ (q.2.2.1.length + q.2.2.2.length + 1) * (q.2.1.gates.length + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  -- 1. Linear extractors of components of `BuildMMInput`.
  have hhO : ComputableInO (fun q : BuildMMInput => q.1.1) encQ encUnary
      (fun q => (encQ q).length) (fun q => (encQ q).length) :=
    (ComputableInO.fst _ _).fst'
  have hLinO : ComputableInO (fun q : BuildMMInput => q.1.2) encQ encUnary
      (fun q => (encQ q).length) (fun q => (encQ q).length) :=
    (ComputableInO.fst _ _).snd'
  have hinstO : ComputableInO (fun q : BuildMMInput => q.2.1) encQ SymAnd.encSymAndInstance
      (fun q => (encQ q).length) (fun q => (encQ q).length) :=
    (ComputableInO.snd _ _).fst'
  have hltabO : ComputableInO (fun q : BuildMMInput => q.2.2.1) encQ (encList encBits)
      (fun q => (encQ q).length) (fun q => (encQ q).length) :=
    (ComputableInO.snd _ _).snd'.fst'
  have hrtabO : ComputableInO (fun q : BuildMMInput => q.2.2.2) encQ (encList encBits)
      (fun q => (encQ q).length) (fun q => (encQ q).length) :=
    (ComputableInO.snd _ _).snd'.snd'
  have hmeta_pt : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × SymAnd.SymAndInstance =>
        ((2 ^ p.1.1, p.2.gates.length),
          (p.2.gates.length.size,
            (p.2.gates.map (List.take p.1.2),
              (p.2.gates.map (List.drop p.1.2)).zipIdx.map fun g => (g.1, Nat.bits g.2)))))
      (encProd (encProd encUnary encUnary) SymAnd.encSymAndInstance)
      (encProd (encProd encNat encNat)
        (encProd encNat (encProd (encList encBits) (encList (encProd encBits encBits))))) := by
    let encM := encProd (encProd encUnary encUnary) SymAnd.encSymAndInstance
    have hp1 := fst (encProd encUnary encUnary) SymAnd.encSymAndInstance
    have hp2 := snd (encProd encUnary encUnary) SymAnd.encSymAndInstance
    have hh := hp1.fst'
    have hL := hp1.snd'
    have hgs : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × SymAnd.SymAndInstance => p.2.gates) encM (encList encBits) :=
      ((snd encUnary (encList encBits)).comp
        (of_eq (encIn := SymAnd.encSymAndInstance)
          (encOut := encProd encUnary (encList encBits))
          (f := fun inst : SymAnd.SymAndInstance => (inst.n, inst.gates)) fun _ => rfl)).comp hp2
    have hD_u := (length_list encBits).comp hgs
    have hD_b := unary_to_binary.comp hD_u
    have hDsz := unary_to_binary.comp (binary_size.comp hD_b)
    have hlG := mapWith (bitsTakeWithInput (snd _ _) (fst _ _)) hL hgs
    have hrG := mapWith (bitsDropWithInput (snd _ _) (fst _ _)) hL hgs
    have hkeyed : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × SymAnd.SymAndInstance =>
          (p.2.gates.map (List.drop p.1.2)).zipIdx.map fun g => (g.1, Nat.bits g.2))
        encM (encList (encProd encBits encBits)) :=
      ((fst encBits encUnary).prod
        (natBits.comp (unary_to_binary.comp (snd encBits encUnary)))).map.comp
        ((zipIdx encBits).comp hrG)
    exact ((binary_two_pow.comp hh).prod hD_b).prod (hDsz.prod (hlG.prod hkeyed))
  obtain ⟨dm, _, hmDeg⟩ := hmeta_pt.exists_degree
  have hmetaO := hmDeg.inO.comp ((ComputableInO.fst _ _).prod hinstO)
  have hmeta_in_len (q : BuildMMInput) :
      (encProd (encProd encUnary encUnary) SymAnd.encSymAndInstance (q.1, q.2.1)).length + 1 ≤
        8 * buildMMWidth q := by
    rw [length_encProd, length_encProd, encUnary_apply, encUnary_apply, List.length_replicate,
      List.length_replicate]
    dsimp only [buildMMWidth]; omega
  -- 2. `buildMatX` via `computableInO_streamFlatMapWith`.
  have hrowX_pt : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool =>
        p.1.map fun gL => if maskMatches gL p.2 then (1 : ℤ) else 0)
      (encProd (encList encBits) encBits) (encList encIntBin) :=
    mapWith ((computableInPolyTime_maskMatches.comp ((snd _ _).prod (fst _ _))).ite
      (const (1 : ℤ)) (const (0 : ℤ))) (snd _ _) (fst _ _)
  obtain ⟨dX, hXO⟩ := computableInO_streamFlatMapWith _ hrowX_pt
  have hmatXO := hXO.comp (hmetaO.snd'.snd'.fst'.prod hltabO)
  -- 3. `buildMatY` via `streamFlatMapWith` + `radixSortLSB` + `streamMap`.
  have hrowY_pt : ComputableInPolyTime
      (fun p : List (List Bool × List Bool) × List Bool =>
        p.1.map fun g => (g.2, if maskMatches g.1 p.2 then (1 : ℤ) else 0))
      (encProd (encList (encProd encBits encBits)) encBits)
      (encList (encProd encBits encIntBin)) := by
    have hbody : ComputableInPolyTime
        (fun r : List Bool × (List Bool × List Bool) =>
          (r.2.2, if maskMatches r.2.1 r.1 then (1 : ℤ) else 0))
        (encProd encBits (encProd encBits encBits)) (encProd encBits encIntBin) :=
      (snd _ _).snd'.prod
        ((computableInPolyTime_maskMatches.comp ((snd _ _).fst'.prod (fst _ _))).ite
          (const (1 : ℤ)) (const (0 : ℤ)))
    exact mapWith hbody (snd _ _) (fst _ _)
  obtain ⟨dY, hYO⟩ := computableInO_streamFlatMapWith _ hrowY_pt
  have htagYO := hYO.comp (hmetaO.snd'.snd'.snd'.prod hrtabO)
  have htagY_bound (q : BuildMMInput) :
      let keyed := (q.2.1.gates.map (List.drop q.1.2)).zipIdx.map fun g => (g.1, Nat.bits g.2)
      (buildYTagged keyed q.2.2.2).length = q.2.2.2.length * q.2.1.gates.length ∧
      ∀ p ∈ buildYTagged keyed q.2.2.2,
        (encProd encBits encIntBin p).length ≤ 6 * buildMMWidth q := by
    intro keyed
    have hk_len : keyed.length = q.2.1.gates.length := by simp [keyed]
    constructor
    · dsimp only [buildYTagged]
      exact length_flatMap_const q.2.2.2 _ q.2.1.gates.length fun _ _ => by simp [hk_len]
    · intro p hp
      dsimp only [buildYTagged] at hp
      rw [List.mem_flatMap] at hp; obtain ⟨yRow, _, hp⟩ := hp
      rw [List.mem_map] at hp; obtain ⟨g, hg, rfl⟩ := hp
      rw [List.mem_map] at hg; obtain ⟨⟨g0, j⟩, hj, rfl⟩ := hg
      rw [List.mem_iff_getElem] at hj; obtain ⟨idx, hidx, hget⟩ := hj
      have hidx_D : idx < q.2.1.gates.length := by simpa using hidx
      simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hget
      dsimp only
      rw [← hget.2, length_encProd, encBits_apply, length_encIntBin]
      dsimp only
      rw [Nat.size_eq_bits_len]
      have hsz_j : idx.size ≤ q.2.1.gates.length := (Nat.size_le_self _).trans hidx_D.le
      have hD_le : q.2.1.gates.length ≤ (SymAnd.encSymAndInstance q.2.1).length := by
        rw [SymAnd.encSymAndInstance_apply, SymAnd.encSymAndInstanceFields, length_encProd]
        have := length_le_length_encList encBits q.2.1.gates; dsimp only; omega
      have hval_sz : (if maskMatches g0 yRow then (1 : ℤ) else 0).natAbs.size ≤ 1 := by
        split_ifs <;> decide
      dsimp only [buildMMWidth]; omega
  obtain ⟨drs, hrs⟩ := computableInO_radixSortLSB hmetaO.snd'.fst' htagYO
    (M := fun q => 6 * buildMMWidth q) fun q p hp => (htagY_bound q).2 p hp
  obtain ⟨dmap, hmap⟩ := ComputableInO.streamMap (encA := encProd encBits encIntBin)
    (encB := encIntBin) (f := Prod.snd) (snd _ _)
  have hmatYO := hmap.comp hrs
  -- 4. Pack `RectMatMulInput`.
  have hfull : ComputableInO
      (fun q : BuildMMInput => buildRectMMInst q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      encQ encRectMatMulInput _ _ :=
    ((hmetaO.fst'.fst'.prod (hmetaO.fst'.snd'.prod (hmatXO.prod hmatYO))).of_enc_eq
      (encC := encRectMatMulInput) fun q => by
        rw [encRectMatMulInput_apply]
        dsimp only [encRectMatMulInputFields, buildRectMMInst, buildMatX, buildMatY,
          buildYTagged, Function.comp_apply]
        simp only [List.length_map])
  -- Bound all components by `C * buildMMLen q * buildMMWidth q ^ D`.
  have hmeta_out_le (q : BuildMMInput) :
      let lG := q.2.1.gates.map (List.take q.1.2)
      let keyed := (q.2.1.gates.map (List.drop q.1.2)).zipIdx.map fun g => (g.1, Nat.bits g.2)
      (encList encBits lG).length ≤ 4 * buildMMWidth q ^ 2 ∧
      (encList (encProd encBits encBits) keyed).length ≤ 16 * buildMMWidth q ^ 2 := by
    have hD_le : q.2.1.gates.length ≤ buildMMWidth q := by
      have h1 : q.2.1.gates.length ≤ (SymAnd.encSymAndInstance q.2.1).length := by
        rw [SymAnd.encSymAndInstance_apply, SymAnd.encSymAndInstanceFields, length_encProd]
        have := length_le_length_encList encBits q.2.1.gates; dsimp only; omega
      dsimp only [buildMMWidth]; omega
    have hg_le : ∀ g ∈ q.2.1.gates, g.length ≤ buildMMWidth q := fun g hg => by
      have h1 : g.length ≤ (SymAnd.encSymAndInstance q.2.1).length := by
        rw [SymAnd.encSymAndInstance_apply, SymAnd.encSymAndInstanceFields, length_encProd]
        have := length_mem_le_encList encBits hg; rw [encBits_apply] at this; dsimp only; omega
      dsimp only [buildMMWidth]; omega
    constructor
    · have hl := length_encList_le encBits (q.2.1.gates.map (List.take q.1.2))
        (b := buildMMWidth q) fun bs hbs => by
          rw [List.mem_map] at hbs; obtain ⟨g, hg, rfl⟩ := hbs
          rw [encBits_apply, List.length_take]
          exact (Nat.min_le_right _ _).trans (hg_le g hg)
      rw [List.length_map] at hl
      calc _ ≤ buildMMWidth q * (2 * buildMMWidth q + 1) := Nat.mul_le_mul hD_le le_rfl |> hl.trans
        _ ≤ buildMMWidth q * (4 * buildMMWidth q) := Nat.mul_le_mul_left _ (by have := hW1 q; omega)
        _ = 4 * buildMMWidth q ^ 2 := by ring
    · have hl := length_encList_le (encProd encBits encBits)
        ((q.2.1.gates.map (List.drop q.1.2)).zipIdx.map fun g => (g.1, Nat.bits g.2))
        (b := 4 * buildMMWidth q) fun p hp => by
          rw [List.mem_map] at hp; obtain ⟨⟨g, j⟩, hj, rfl⟩ := hp
          rw [List.mem_iff_getElem] at hj; obtain ⟨idx, hidx, hget⟩ := hj
          have hidx_D : idx < q.2.1.gates.length := by simpa using hidx
          simp only [List.getElem_zipIdx, List.getElem_map, zero_add, Prod.mk.injEq] at hget
          rw [length_encProd, encBits_apply, encBits_apply]; dsimp only
          rw [← hget.1, ← hget.2, List.length_drop, Nat.size_eq_bits_len]
          have h1 := hg_le _ (List.getElem_mem hidx_D)
          have h2 : idx.size ≤ buildMMWidth q := (Nat.size_le_self _).trans (hidx_D.le.trans hD_le)
          have := hW1 q; omega
      rw [List.length_map, List.length_zipIdx, List.length_map] at hl
      calc _ ≤ buildMMWidth q * (2 * (4 * buildMMWidth q) + 1) :=
            hl.trans (Nat.mul_le_mul hD_le le_rfl)
        _ ≤ buildMMWidth q * (16 * buildMMWidth q) :=
            Nat.mul_le_mul_left _ (by have := hW1 q; omega)
        _ = 16 * buildMMWidth q ^ 2 := by ring
  let D := max (max dm (max (2 * dX + 2) (2 * dY + 2))) (max (drs + 2) (dmap + 2)) + 2
  refine ⟨D, hfull.mono (100 * (8 ^ dm + 20 ^ dX + 20 ^ dY + 10 ^ drs + 10 ^ dmap) + 400)
    (fun q => ?_) (fun q => ?_)⟩
  all_goals
    set W := buildMMWidth q
    set L := buildMMLen q
    have hWpos : 1 ≤ W := hW1 q
    have hLpos : 1 ≤ L := hL1 q
    have hWsq : W ≤ W ^ 2 := Nat.le_self_pow (by decide) W
    have hWD : W ≤ W ^ D := Nat.le_self_pow (by dsimp only [D]; omega) W
    have hW2D : W ^ 2 ≤ W ^ D := Nat.pow_le_pow_right hWpos (by dsimp only [D]; omega)
    have hencQ_le : (encBuildMMInput q).length ≤ L * W ^ D :=
      (by dsimp only [L, buildMMLen]; omega : _ ≤ L).trans
        (Nat.le_mul_of_pos_right L (Nat.pow_pos hWpos))
    have hmeta_bd : ((encProd (encProd encUnary encUnary) SymAnd.encSymAndInstance
        (q.1, q.2.1)).length + 1) ^ dm ≤ 8 ^ dm * (L * W ^ D) := by
      have hp := (Nat.pow_le_pow_left (hmeta_in_len q) dm).trans_eq (Nat.mul_pow 8 W dm)
      exact hp.trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right hWpos (by dsimp only [D]; omega)).trans
          (Nat.le_mul_of_pos_left _ hLpos)))
    have hXlen_le : q.2.2.1.length + 1 ≤ L := by
      dsimp only [L, buildMMLen]
      have : q.2.2.1.length + 1 ≤
          (q.2.2.1.length + q.2.2.2.length + 1) * (q.2.1.gates.length + 1) :=
        (by omega : q.2.2.1.length + 1 ≤ q.2.2.1.length + q.2.2.2.length + 1).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      omega
    have hYlen_le : q.2.2.2.length + 1 ≤ L := by
      dsimp only [L, buildMMLen]
      have : q.2.2.2.length + 1 ≤
          (q.2.2.1.length + q.2.2.2.length + 1) * (q.2.1.gates.length + 1) :=
        (by omega : q.2.2.2.length + 1 ≤ q.2.2.1.length + q.2.2.2.length + 1).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      omega
    have htag_len_le : (buildYTagged ((q.2.1.gates.map (List.drop q.1.2)).zipIdx.map
        fun g => (g.1, Nat.bits g.2)) q.2.2.2).length + 1 ≤ L := by
      rw [(htagY_bound q).1]
      dsimp only [L, buildMMLen]
      have h1 : q.2.2.2.length * q.2.1.gates.length + 1 ≤
          (q.2.2.1.length + q.2.2.2.length + 1) * (q.2.1.gates.length + 1) := by
        have := Nat.mul_le_mul (by omega : q.2.2.2.length ≤ q.2.2.1.length + q.2.2.2.length)
          (le_refl q.2.1.gates.length)
        have hmul : (q.2.2.1.length + q.2.2.2.length + 1) * (q.2.1.gates.length + 1) =
            (q.2.2.1.length + q.2.2.2.length) * q.2.1.gates.length +
            (q.2.2.1.length + q.2.2.2.length) + q.2.1.gates.length + 1 := by ring
        omega
      omega
    obtain ⟨hlG_len, hkey_len⟩ := hmeta_out_le q
    have hltab_enc : (encList encBits q.2.2.1).length ≤ (encBuildMMInput q).length := by
      rw [encBuildMMInput, length_encProd, length_encProd, length_encProd, length_encProd]; omega
    have hrtab_enc : (encList encBits q.2.2.2).length ≤ (encBuildMMInput q).length := by
      rw [encBuildMMInput, length_encProd, length_encProd, length_encProd, length_encProd]; omega
    have hstX_len : (encStateStream (encList encBits) encBits
        (q.2.1.gates.map (List.take q.1.2), q.2.2.1)).length ≤ 10 * (L * W ^ D) := by
      rw [encStateStream, length_encProd]; dsimp only
      have h1 : W ^ 2 ≤ L * W ^ D := hW2D.trans (Nat.le_mul_of_pos_left _ hLpos)
      have hLW1 : 1 ≤ L * W ^ D := Nat.mul_pos hLpos (Nat.pow_pos hWpos)
      have hW_eq : buildMMWidth q = W := rfl
      rw [hW_eq] at hlG_len; omega
    have hstY_len : (encStateStream (encList (encProd encBits encBits)) encBits
        ((q.2.1.gates.map (List.drop q.1.2)).zipIdx.map fun g => (g.1, Nat.bits g.2),
          q.2.2.2)).length ≤ 34 * (L * W ^ D) := by
      rw [encStateStream, length_encProd]; dsimp only
      have h1 : W ^ 2 ≤ L * W ^ D := hW2D.trans (Nat.le_mul_of_pos_left _ hLpos)
      have hLW1 : 1 ≤ L * W ^ D := Nat.mul_pos hLpos (Nat.pow_pos hWpos)
      have hW_eq : buildMMWidth q = W := rfl
      rw [hW_eq] at hkey_len; omega
    have hfm_bound {m_len b_len d_f : ℕ} (hm : m_len ≤ L) (hb : b_len ≤ 20 * W ^ 2)
        (hd : 2 * d_f ≤ D) : m_len * b_len ^ d_f ≤ 20 ^ d_f * (L * W ^ D) := by
      have hp : b_len ^ d_f ≤ 20 ^ d_f * W ^ (2 * d_f) := by
        calc _ ≤ (20 * W ^ 2) ^ d_f := Nat.pow_le_pow_left hb d_f
          _ = 20 ^ d_f * (W ^ 2) ^ d_f := Nat.mul_pow _ _ _
          _ = 20 ^ d_f * W ^ (2 * d_f) := by rw [← pow_mul]
      calc _ ≤ L * (20 ^ d_f * W ^ (2 * d_f)) := Nat.mul_le_mul hm hp
        _ = 20 ^ d_f * (L * W ^ (2 * d_f)) := by ring
        _ ≤ 20 ^ d_f * (L * W ^ D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hWpos hd))
    have hX_fm : (q.2.2.1.length + 1) *
        ((encList encBits (q.2.1.gates.map (List.take q.1.2))).length +
        listMax (fun bs => (encBits bs).length) q.2.2.1 + 1) ^ dX ≤ 20 ^ dX * (L * W ^ D) :=
      hfm_bound hXlen_le (by
        have : listMax (fun bs => (encBits bs).length) q.2.2.1 ≤ W := by
          dsimp only [W, buildMMWidth]; omega
        dsimp only [W] at hWsq hWpos this ⊢; omega) (by dsimp only [D]; omega)
    have hY_fm : (q.2.2.2.length + 1) * ((encList (encProd encBits encBits)
        ((q.2.1.gates.map (List.drop q.1.2)).zipIdx.map fun g => (g.1, Nat.bits g.2))).length +
        listMax (fun bs => (encBits bs).length) q.2.2.2 + 1) ^ dY ≤ 20 ^ dY * (L * W ^ D) :=
      hfm_bound hYlen_le (by
        have : listMax (fun bs => (encBits bs).length) q.2.2.2 ≤ W := by
          dsimp only [W, buildMMWidth]; omega
        dsimp only [W] at hWsq hWpos this ⊢; omega) (by dsimp only [D]; omega)
    have hDsz_le : q.2.1.gates.length.size ≤ W := by
      have h1 : q.2.1.gates.length ≤ (SymAnd.encSymAndInstance q.2.1).length := by
        rw [SymAnd.encSymAndInstance_apply, SymAnd.encSymAndInstanceFields, length_encProd]
        have := length_le_length_encList encBits q.2.1.gates; dsimp only; omega
      exact (Nat.size_le_self _).trans (h1.trans (by dsimp only [W, buildMMWidth]; omega))
    have hDsz_enc : (encNat q.2.1.gates.length.size).length ≤ W := by
      rw [length_encNat_eq_size]; exact (Nat.size_le_self _).trans hDsz_le
    have hrs_main : (q.2.1.gates.length.size + 1) * (((buildYTagged
        ((q.2.1.gates.map (List.drop q.1.2)).zipIdx.map fun g => (g.1, Nat.bits g.2))
          q.2.2.2).length + 1) * ((encNat q.2.1.gates.length.size).length + 6 * W + 1) ^ drs + 1) ≤
        4 * 10 ^ drs * (L * W ^ D) := by
      have hM : ((encNat q.2.1.gates.length.size).length + 6 * W + 1) ^ drs ≤ 10 ^ drs * W ^ drs :=
        (Nat.pow_le_pow_left (by omega : _ ≤ 10 * W) drs).trans_eq (Nat.mul_pow 10 W drs)
      have h1 : ((buildYTagged
          ((q.2.1.gates.map (List.drop q.1.2)).zipIdx.map fun g => (g.1, Nat.bits g.2))
            q.2.2.2).length + 1) * ((encNat q.2.1.gates.length.size).length + 6 * W + 1) ^ drs + 1 ≤
          2 * 10 ^ drs * (L * W ^ drs) := by
        have h2 := Nat.mul_le_mul htag_len_le hM
        have hpos : 1 ≤ 10 ^ drs * (L * W ^ drs) :=
          Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.mul_pos hLpos (Nat.pow_pos hWpos))
        have hcomm : L * (10 ^ drs * W ^ drs) = 10 ^ drs * (L * W ^ drs) := by ring
        have h2c : 2 * 10 ^ drs * (L * W ^ drs) = 2 * (10 ^ drs * (L * W ^ drs)) := by ring
        omega
      calc _ ≤ (2 * W) * (2 * 10 ^ drs * (L * W ^ drs)) := Nat.mul_le_mul (by omega) h1
        _ = 4 * 10 ^ drs * (L * (W * W ^ drs)) := by ring
        _ = 4 * 10 ^ drs * (L * W ^ (drs + 1)) := by rw [← pow_succ']
        _ ≤ 4 * 10 ^ drs * (L * W ^ D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right hWpos (by dsimp only [D]; omega)))
    have hrs_sp1 : ((buildYTagged ((q.2.1.gates.map (List.drop q.1.2)).zipIdx.map
        fun g => (g.1, Nat.bits g.2)) q.2.2.2).length + 1) * (6 * W + 1) ≤ 7 * (L * W ^ D) := by
      calc _ ≤ L * (7 * W) := Nat.mul_le_mul htag_len_le (by omega)
        _ = 7 * (L * W) := by ring
        _ ≤ 7 * (L * W ^ D) := Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left L hWD)
    have hrs_sp2 : ((encNat q.2.1.gates.length.size).length + 6 * W + 1) ^ drs ≤
        10 ^ drs * (L * W ^ D) :=
      ((Nat.pow_le_pow_left (by omega : _ ≤ 10 * W) drs).trans_eq (Nat.mul_pow 10 W drs)).trans
        (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hWpos (by dsimp only [D]; omega)).trans
          (Nat.le_mul_of_pos_left _ hLpos)))
    set rsY := radixSortLSB q.2.1.gates.length.size
      (buildYTagged ((q.2.1.gates.map (List.drop q.1.2)).zipIdx.map fun g => (g.1, Nat.bits g.2))
        q.2.2.2)
    have hrsY_perm : rsY.Perm (buildYTagged ((q.2.1.gates.map (List.drop q.1.2)).zipIdx.map
        fun g => (g.1, Nat.bits g.2)) q.2.2.2) := perm_radixSortLSB _ _
    have hrsY_len : rsY.length + 1 ≤ L := by rw [hrsY_perm.length_eq]; exact htag_len_le
    have hrsY_mem : ∀ p ∈ rsY, (encProd encBits encIntBin p).length ≤ 6 * W := fun p hp =>
      (htagY_bound q).2 p (hrsY_perm.subset hp)
    have hrsY_enc : (encList (encProd encBits encIntBin) rsY).length ≤ 13 * (L * W ^ D) := by
      have hl := length_encList_le (encProd encBits encIntBin) rsY hrsY_mem
      calc _ ≤ L * (13 * W) := Nat.mul_le_mul (by omega) (by omega) |> hl.trans
        _ = 13 * (L * W) := by ring
        _ ≤ 13 * (L * W ^ D) := Nat.mul_le_mul_left 13 (Nat.mul_le_mul_left L hWD)
    have hmap_bd : (rsY.length + 1) *
        (listMax (fun p => (encProd encBits encIntBin p).length) rsY + 1) ^ dmap ≤
        10 ^ dmap * (L * W ^ D) := by
      have hm : listMax (fun p => (encProd encBits encIntBin p).length) rsY + 1 ≤ 10 * W := by
        have := listMax_le hrsY_mem; omega
      have hp := (Nat.pow_le_pow_left hm dmap).trans_eq (Nat.mul_pow 10 W dmap)
      calc _ ≤ L * (10 ^ dmap * W ^ dmap) := Nat.mul_le_mul hrsY_len hp
        _ = 10 ^ dmap * (L * W ^ dmap) := by ring
        _ ≤ 10 ^ dmap * (L * W ^ D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right hWpos (by dsimp only [D]; omega)))
    set X := L * W ^ D
    have h1a : 1 ≤ 8 ^ dm := Nat.one_le_pow _ _ (by decide)
    have h1b : 1 ≤ 20 ^ dX := Nat.one_le_pow _ _ (by decide)
    have h1c : 1 ≤ 20 ^ dY := Nat.one_le_pow _ _ (by decide)
    have h1d : 1 ≤ 10 ^ drs := Nat.one_le_pow _ _ (by decide)
    have h1e : 1 ≤ 10 ^ dmap := Nat.one_le_pow _ _ (by decide)
    have hdist : (100 * (8 ^ dm + 20 ^ dX + 20 ^ dY + 10 ^ drs + 10 ^ dmap) + 400) * (X + 1) =
        100 * (8 ^ dm * X) + 100 * (20 ^ dX * X) + 100 * (20 ^ dY * X) +
        100 * (10 ^ drs * X) + 100 * (10 ^ dmap * X) + 400 * X +
        (100 * (8 ^ dm + 20 ^ dX + 20 ^ dY + 10 ^ drs + 10 ^ dmap) + 400) := by ring
    have h410 : 4 * 10 ^ drs * X = 4 * (10 ^ drs * X) := by ring
    dsimp only [Function.comp_apply, encQ]
    dsimp only [buildYTagged, rsY] at htag_len_le hrs_main hrs_sp1 hrsY_enc hmap_bd ⊢
    have henc_eq : (encProd (encProd encUnary encUnary)
        (encProd SymAnd.encSymAndInstance (encProd (encList encBits) (encList encBits))) q).length =
        (encBuildMMInput q).length := rfl
    rw [henc_eq]
    omega


/-! #### Section 1F: Streaming count sum, guard, parameter calculus, and `#(ACC⁰ ∘ THR)-SAT` -/

private def sumIntStep (st : (SymAnd.SymCountParam × ℕ) × ℕ) (z : ℤ) :
    (SymAnd.SymCountParam × ℕ) × ℕ :=
  ((st.1.1, st.1.2 - 1), st.2 + st.1.1.decodeCount z.toNat)

private def sumIntEmit (st : (SymAnd.SymCountParam × ℕ) × ℕ) (z : ℤ) : List ℕ :=
  if st.1.2 = 1 then [st.2 + st.1.1.decodeCount z.toNat] else []

private def sumIntExec : ((SymAnd.SymCountParam × ℕ) × ℕ) → List ℤ → List ℕ
  | _, [] => []
  | st, z :: zs => sumIntEmit st z ++ sumIntExec (sumIntStep st z) zs

private theorem encList_sumIntExec (r : ((SymAnd.SymCountParam × ℕ) × ℕ) × List ℤ) :
    encList encNat (sumIntExec r.1 r.2) =
      streamEmit (fun q : ((SymAnd.SymCountParam × ℕ) × ℕ) × ℤ => sumIntStep q.1 q.2)
        (fun q => encList encNat (sumIntEmit q.1 q.2)) r.1 r.2 := by
  rcases r with ⟨st, l⟩
  induction l generalizing st with
  | nil => rfl
  | cons z zs ih => simp only [sumIntExec, encList_append, streamEmit, ih]

private theorem sumIntExec_eq_singleton (p : SymAnd.SymCountParam) (acc : ℕ) (l : List ℤ)
    (hl : 0 < l.length) :
    sumIntExec ((p, l.length), acc) l = [l.foldl (fun a z => a + p.decodeCount z.toNat) acc] := by
  induction l generalizing acc with
  | nil => simp at hl
  | cons z zs ih =>
    cases zs with
    | nil =>
      simp only [sumIntExec, sumIntEmit, List.length_singleton, ↓reduceIte, List.append_nil,
        List.foldl_cons, List.foldl_nil]
    | cons z' zs' =>
      have hne : (z :: z' :: zs').length ≠ 1 := by simp
      rw [sumIntExec, sumIntEmit, ite_eq_right hne, List.nil_append, sumIntStep,
        List.length_cons, Nat.add_sub_cancel, List.foldl_cons]
      exact ih (acc + p.decodeCount z.toNat) (Nat.succ_pos _)

private theorem streamState_sumIntStep (p : SymAnd.SymCountParam) (rem acc : ℕ) (l : List ℤ)
    (j : ℕ) :
    streamState ((p, rem), acc) (fun q => sumIntStep q.1 q.2) l j =
      ((p, rem - (l.take j).length),
        (l.take j).foldl (fun a z => a + p.decodeCount z.toNat) acc) := by
  have haux : ∀ (xs : List ℤ) (r a : ℕ),
      xs.foldl sumIntStep ((p, r), a) =
        ((p, r - xs.length), xs.foldl (fun acc z => acc + p.decodeCount z.toNat) a) := by
    intro xs
    induction xs with
    | nil => intro r a; simp
    | cons z zs ih =>
      intro r a
      simp only [List.foldl_cons, sumIntStep, ih, List.length_cons, Nat.sub_sub, Nat.add_comm 1]
  exact haux (l.take j) rem acc

private theorem foldl_decodeInt_le (p : SymAnd.SymCountParam) (l : List ℤ) (acc B : ℕ)
    (hB : ∀ z ∈ l, z.toNat ≤ B) :
    l.foldl (fun a z => a + p.decodeCount z.toNat) acc ≤ acc + l.length * (B + 1) := by
  induction l generalizing acc with
  | nil => simp
  | cons z zs ih =>
    rw [List.foldl_cons, List.length_cons]
    have hz : p.decodeCount z.toNat ≤ B + 1 :=
      (decodeCount_le_acc p z.toNat).trans (Nat.add_le_add_right (hB z List.mem_cons_self) 1)
    have hrec := ih (acc + p.decodeCount z.toNat) fun w hw => hB w (List.mem_cons_of_mem z hw)
    have : (zs.length + 1) * (B + 1) = zs.length * (B + 1) + (B + 1) := Nat.succ_mul _ _
    omega

private theorem sumIntExec_length_and_mem (st : (SymAnd.SymCountParam × ℕ) × ℕ) (l : List ℤ)
    (B : ℕ) (hB : ∀ z ∈ l, z.toNat ≤ B) :
    (sumIntExec st l).length ≤ 1 ∧ ∀ v ∈ sumIntExec st l, v ≤ st.2 + l.length * (B + 1) := by
  have hzero : ∀ (xs : List ℤ) (p : SymAnd.SymCountParam) (a : ℕ),
      sumIntExec ((p, 0), a) xs = [] := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons z zs ih =>
      intro p a
      simp only [sumIntExec, sumIntEmit, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, List.nil_append,
        sumIntStep, Nat.zero_sub, ih]
  induction l generalizing st with
  | nil => exact ⟨by simp [sumIntExec], fun _ h => absurd h List.not_mem_nil⟩
  | cons z zs ih =>
    have hz : st.1.1.decodeCount z.toNat ≤ B + 1 :=
      (decodeCount_le_acc st.1.1 z.toNat).trans
        (Nat.add_le_add_right (hB z List.mem_cons_self) 1)
    by_cases h1 : st.1.2 = 1
    · simp only [sumIntExec, sumIntEmit, h1, ↓reduceIte, sumIntStep, Nat.sub_self, hzero zs,
        List.append_nil, List.length_singleton, le_rfl, List.mem_singleton, true_and]
      rintro _ rfl
      have hmul : 1 * (B + 1) ≤ (zs.length + 1) * (B + 1) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos _)
      simp only [List.length_cons]; omega
    · simp only [sumIntExec, sumIntEmit, h1, ↓reduceIte, List.nil_append]
      obtain ⟨hlen, hmem⟩ := ih (sumIntStep st z) fun w hw => hB w (List.mem_cons_of_mem z hw)
      refine ⟨hlen, fun v hv => ?_⟩
      have hv' := hmem v hv
      simp only [sumIntStep, List.length_cons] at hv' ⊢
      have : (zs.length + 1) * (B + 1) = zs.length * (B + 1) + (B + 1) := Nat.succ_mul _ _
      omega

private abbrev encSumIntS : ((SymAnd.SymCountParam × ℕ) × ℕ) ↪ List Bool :=
  encProd (encProd SymAnd.encSymCountParam encNat) encNat

private abbrev encSumIntR : (((SymAnd.SymCountParam × ℕ) × ℕ) × List ℤ) ↪ List Bool :=
  encProd encSumIntS (encList encIntBin)

private abbrev encSumIntQ : ((SymAnd.SymCountParam × ℕ) × List ℤ) ↪ List Bool :=
  encProd (encProd SymAnd.encSymCountParam encNat) (encList encIntBin)

private theorem computableInPolyTime_sumIntStep :
    ComputableInPolyTime
      (fun q : ((SymAnd.SymCountParam × ℕ) × ℕ) × ℤ => sumIntStep q.1 q.2)
      (encProd encSumIntS encIntBin) encSumIntS ∧
    ComputableInPolyTime
      (fun q : ((SymAnd.SymCountParam × ℕ) × ℕ) × ℤ => sumIntEmit q.1 q.2)
      (encProd encSumIntS encIntBin) (encList encNat) := by
  have hdecInt : ComputableInPolyTime
      (fun pz : SymAnd.SymCountParam × ℤ => pz.1.decodeCount pz.2.toNat)
      (encProd SymAnd.encSymCountParam encIntBin) encNat :=
    SymAnd.SymCountParam.computableInPolyTime_decodeCount.comp
      ((fst SymAnd.encSymCountParam encIntBin).prod
        (intBin_toNat.comp (snd SymAnd.encSymCountParam encIntBin)))
  have hq1 := fst encSumIntS encIntBin
  have hz := snd encSumIntS encIntBin
  have hp := hq1.fst'.fst'
  have hrem := hq1.fst'.snd'
  have hacc := hq1.snd'
  have hrem' := binary_sub' hrem (const 1)
  have hacc' := binary_add' hacc (hdecInt.comp (hp.prod hz))
  have hnext : ComputableInPolyTime
      (fun q : ((SymAnd.SymCountParam × ℕ) × ℕ) × ℤ => sumIntStep q.1 q.2)
      (encProd encSumIntS encIntBin) encSumIntS :=
    ((hp.prod hrem').prod hacc').of_enc_eq fun _ => rfl
  have hcond := decide_eq' hrem (const 1)
  have hsing := cons' hacc' (const [])
  have hemit : ComputableInPolyTime
      (fun q : ((SymAnd.SymCountParam × ℕ) × ℕ) × ℤ => sumIntEmit q.1 q.2)
      (encProd encSumIntS encIntBin) (encList encNat) :=
    (ite hcond hsing (const [])).of_enc_eq fun _ =>
      congrArg (encList encNat) (by simp only [sumIntEmit, Function.comp_apply, decide_eq_true_eq])
  exact ⟨hnext, hemit⟩

private def lMaxSumInt (r : ((SymAnd.SymCountParam × ℕ) × ℕ) × List ℤ) : ℕ :=
  4 * (SymAnd.encSymCountParam r.1.1.1).length + 4 * (encNat r.1.1.2).length +
    4 * (encNat r.1.2).length + 2 * r.2.length.size +
    2 * listMax (fun z => (encIntBin z).length) r.2 + 12

private theorem toNat_le_two_pow_listMax_int (l : List ℤ) (z : ℤ) (hz : z ∈ l) :
    z.toNat ≤ 2 ^ listMax (fun w => (encIntBin w).length) l := by
  have h1 := le_listMax (f := fun w => (encIntBin w).length) hz
  have h2 : z.toNat ≤ z.natAbs := by omega
  have h3 : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self z.natAbs
  rw [length_encIntBin] at h1
  exact h2.trans (h3.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem sumInt_state_le (r : ((SymAnd.SymCountParam × ℕ) × ℕ) × List ℤ) (j : ℕ)
    (_ : j ≤ r.2.length) :
    (encSumIntS (streamState r.1 (fun q => sumIntStep q.1 q.2) r.2 j)).length ≤ lMaxSumInt r := by
  rcases r with ⟨⟨⟨p, rem⟩, acc⟩, l⟩
  rw [streamState_sumIntStep]
  have hrem_le : (encNat (rem - (l.take j).length)).length ≤ (encNat rem).length := by
    rw [length_encNat_eq_size, length_encNat_eq_size]; exact Nat.size_le_size (Nat.sub_le _ _)
  set Mz := listMax (fun z => (encIntBin z).length) l
  have hacc_val := foldl_decodeInt_le p (l.take j) acc (2 ^ Mz) fun z hz =>
    toNat_le_two_pow_listMax_int l z (List.mem_of_mem_take hz)
  have htake_len : (l.take j).length ≤ l.length := by
    rw [List.length_take]; exact Nat.min_le_right _ _
  have hacc_len : (encNat ((l.take j).foldl (fun a z => a + p.decodeCount z.toNat) acc)).length ≤
      (encNat acc).length + l.length.size + Mz + 3 := by
    rw [length_encNat_eq_size, length_encNat_eq_size]
    have h1 := Nat.size_le_size hacc_val
    have h2 := size_add_le_acc acc ((l.take j).length * (2 ^ Mz + 1))
    have h3 := size_mul_le_acc (l.take j).length (2 ^ Mz + 1)
    have h4 : (l.take j).length.size ≤ l.length.size := Nat.size_le_size htake_len
    have h5 : (2 ^ Mz + 1).size ≤ Mz + 2 := by
      rw [Nat.size_le]; have := Nat.one_le_two_pow (n := Mz); rw [pow_succ, pow_succ]; omega
    omega
  dsimp only [encSumIntS, lMaxSumInt]
  rw [length_encProd, length_encProd]; dsimp only; omega

private theorem computableInO_sumIntExec :
    ∃ d_sf, ComputableInO
      (fun r : ((SymAnd.SymCountParam × ℕ) × ℕ) × List ℤ => sumIntExec r.1 r.2)
      encSumIntR (encList encNat)
      (fun r => (encSumIntR r).length +
        (r.2.length + 1) * (lMaxSumInt r + 1) ^ (d_sf + 1) + 1)
      (fun r => (encSumIntR r).length +
        (r.2.length + 1) * (lMaxSumInt r + 1) ^ (d_sf + 1) + 1) := by
  obtain ⟨hnext, hemit⟩ := computableInPolyTime_sumIntStep
  obtain ⟨c_sf, d_sf, hsf⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encIntBin) (encS := encSumIntS) (encB := encNat) (encIn := encSumIntR)
    (init := Prod.fst) (elems := Prod.snd) (fun _ => rfl)
    hnext hemit (g := fun r => sumIntExec r.1 r.2) encList_sumIntExec
    (lMax := lMaxSumInt) sumInt_state_le
    (fun r j hj => by
      have hm := le_listMax (f := fun z => (encIntBin z).length) (List.getElem_mem hj)
      dsimp only [lMaxSumInt]; omega)
  refine ⟨d_sf, ComputableInO.of_bounds hsf (c_sf + 4) (fun r => ?_) (fun r => ?_) (fun r => ?_)⟩
  · have hpow : (lMaxSumInt r + 1) ^ d_sf ≤ (lMaxSumInt r + 1) ^ (d_sf + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
    have hmul := Nat.mul_le_mul_left (r.2.length + 1) hpow
    exact Nat.mul_le_mul (by omega) (by omega)
  · have h1 : (lMaxSumInt r + 1) ^ d_sf ≤ (r.2.length + 1) * (lMaxSumInt r + 1) ^ (d_sf + 1) :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    exact Nat.mul_le_mul (by omega) (by omega)
  · rcases r with ⟨⟨⟨p, rem⟩, acc⟩, l⟩
    set Mz := listMax (fun z => (encIntBin z).length) l
    obtain ⟨hlen, hmem⟩ := sumIntExec_length_and_mem ((p, rem), acc) l (2 ^ Mz)
      (toNat_le_two_pow_listMax_int l)
    have hlist := length_encList_le encNat (sumIntExec ((p, rem), acc) l)
      (b := acc.size + l.length.size + Mz + 3) fun v hv => by
        rw [length_encNat_eq_size]
        have h1 := Nat.size_le_size (hmem v hv)
        dsimp only at h1
        have h2 := size_add_le_acc acc (l.length * (2 ^ Mz + 1))
        have h3 := size_mul_le_acc l.length (2 ^ Mz + 1)
        have h5 : (2 ^ Mz + 1).size ≤ Mz + 2 := by
          rw [Nat.size_le]; have := Nat.one_le_two_pow (n := Mz); rw [pow_succ, pow_succ]; omega
        omega
    have hlmax_ge : acc.size + l.length.size + Mz + 3 ≤ lMaxSumInt (((p, rem), acc), l) := by
      have hacc_enc : (encNat acc).length = acc.size := length_encNat_eq_size acc
      dsimp only [lMaxSumInt, Mz]; rw [hacc_enc]; omega
    have hlpow : lMaxSumInt (((p, rem), acc), l) ≤
        (l.length + 1) * (lMaxSumInt (((p, rem), acc), l) + 1) ^ (d_sf + 1) :=
      (Nat.le_succ _).trans ((Nat.le_self_pow (Nat.succ_ne_zero _) _).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have hlen1 : (sumIntExec ((p, rem), acc) l).length *
        (2 * (acc.size + l.length.size + Mz + 3) + 1) ≤
        2 * lMaxSumInt (((p, rem), acc), l) + 1 := by
      have h1 := Nat.mul_le_mul hlen (by omega :
        2 * (acc.size + l.length.size + Mz + 3) + 1 ≤ 2 * lMaxSumInt (((p, rem), acc), l) + 1)
      simpa only [one_mul] using h1
    have hmul3 : 3 * ((l.length + 1) * (lMaxSumInt (((p, rem), acc), l) + 1) ^ (d_sf + 1) + 1) ≤
        (c_sf + 4) * ((encSumIntR (((p, rem), acc), l)).length +
          (l.length + 1) * (lMaxSumInt (((p, rem), acc), l) + 1) ^ (d_sf + 1) + 1 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3m : 2 * lMaxSumInt (((p, rem), acc), l) + 1 ≤
        3 * ((l.length + 1) * (lMaxSumInt (((p, rem), acc), l) + 1) ^ (d_sf + 1) + 1) := by omega
    exact hlist.trans (hlen1.trans (h3m.trans hmul3))

private theorem computableInO_sumDecodedCountsAt :
    ∃ d, ComputableInO
      (fun q : (SymAnd.SymCountParam × ℕ) × List ℤ => (sumIntExec (q.1, 0) q.2).headD 0)
      encSumIntQ encNat
      (fun q => (encSumIntQ q).length +
        (q.2.length + 1) * ((SymAnd.encSymCountParam q.1.1).length + (encNat q.1.2).length +
          q.2.length.size + listMax (fun z => (encIntBin z).length) q.2 + 1) ^ d)
      (fun q => (encSumIntQ q).length +
        (q.2.length + 1) * ((SymAnd.encSymCountParam q.1.1).length + (encNat q.1.2).length +
          q.2.length.size + listMax (fun z => (encIntBin z).length) q.2 + 1) ^ d) := by
  obtain ⟨d_sf, hsfO⟩ := computableInO_sumIntExec
  have hprep : ComputableInO (fun q : (SymAnd.SymCountParam × ℕ) × List ℤ => ((q.1, 0), q.2))
      encSumIntQ encSumIntR
      (fun q => (encSumIntQ q).length + 4) (fun q => (encSumIntQ q).length + 4) := by
    have h0 : ComputableInO (fun _ : (SymAnd.SymCountParam × ℕ) × List ℤ => (0 : ℕ))
        encSumIntQ encNat (fun q => (encSumIntQ q).length) (fun q => (encSumIntQ q).length) :=
      ComputableInO.const (0 : ℕ)
    have h1 := ((ComputableInO.fst (encProd SymAnd.encSymCountParam encNat)
      (encList encIntBin)).prod h0).prod
      (ComputableInO.snd (encProd SymAnd.encSymCountParam encNat) (encList encIntBin))
    have hbdT (q : (SymAnd.SymCountParam × ℕ) × List ℤ) :
        (encSumIntQ q).length + (encSumIntQ q).length + (encSumIntQ q).length ≤
          4 * ((encSumIntQ q).length + 4 + 1) := by omega
    exact h1.mono 4 hbdT hbdT
  have hhead_pt : ComputableInPolyTime (fun l : List ℕ => l.headD 0) (encList encNat) encNat :=
    listHeadDWithInput id' (const 0)
  obtain ⟨dh, _, hheadDeg⟩ := hhead_pt.exists_degree
  have hfull := hheadDeg.inO.comp (hsfO.comp hprep)
  let d := max (d_sf + 1) dh + 1
  have htoNat_le (l : List ℤ) (z : ℤ) (hz : z ∈ l) :
      z.toNat ≤ 2 ^ listMax (fun w => (encIntBin w).length) l := by
    have h1 := le_listMax (f := fun w => (encIntBin w).length) hz
    have h2 : z.toNat ≤ z.natAbs := by omega
    have h3 : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self z.natAbs
    rw [length_encIntBin] at h1
    exact h2.trans (h3.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hbd (q : (SymAnd.SymCountParam × ℕ) × List ℤ) :
      let lMax := lMaxSumInt ((q.1, 0), q.2)
      let Qp := (SymAnd.encSymCountParam q.1.1).length + (encNat q.1.2).length +
        q.2.length.size + listMax (fun z => (encIntBin z).length) q.2 + 1
      let Tq := (encSumIntQ q).length + (q.2.length + 1) * Qp ^ d
      ((encSumIntQ q).length + 4 + ((encSumIntR ((q.1, 0), q.2)).length +
        (q.2.length + 1) * (lMax + 1) ^ (d_sf + 1) + 1) +
        ((encList encNat (sumIntExec (q.1, 0) q.2)).length + 1) ^ dh ≤
        (16 * 32 ^ d + 64) * (Tq + 1)) := by
    intro lMax Qp Tq
    have hQp1 : 1 ≤ Qp := Nat.succ_pos _
    have henc0 : (encNat 0).length = 0 := by rw [length_encNat_eq_size, Nat.size_zero]
    have hencR_le : (encSumIntR ((q.1, 0), q.2)).length ≤ 2 * (encSumIntQ q).length + 4 := by
      have hq_len : (encSumIntQ q).length =
          2 * (2 * (SymAnd.encSymCountParam q.1.1).length + 1 + (encNat q.1.2).length) + 1 +
          (encList encIntBin q.2).length := by
        dsimp only [encSumIntQ]; rw [length_encProd, length_encProd]
      dsimp only [encSumIntR, encSumIntS]
      rw [length_encProd, length_encProd, length_encProd]; dsimp only; rw [henc0]; omega
    have hlmax_le : lMax + 1 ≤ 20 * Qp := by
      dsimp only [lMax, lMaxSumInt, Qp]; rw [henc0]; omega
    have hstream_le : (q.2.length + 1) * (lMax + 1) ^ (d_sf + 1) ≤ 32 ^ d * Tq := by
      have hp1 : (lMax + 1) ^ (d_sf + 1) ≤ 20 ^ d * Qp ^ d :=
        ((Nat.pow_le_pow_left hlmax_le (d_sf + 1)).trans_eq (Nat.mul_pow _ _ _)).trans
          (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by dsimp only [d]; omega))
            (Nat.pow_le_pow_right hQp1 (by dsimp only [d]; omega)))
      calc _ ≤ (q.2.length + 1) * (20 ^ d * Qp ^ d) := Nat.mul_le_mul_left _ hp1
        _ = 20 ^ d * ((q.2.length + 1) * Qp ^ d) := by ring
        _ ≤ 32 ^ d * Tq := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) d) (Nat.le_add_left _ _)
    set Mz := listMax (fun z => (encIntBin z).length) q.2
    obtain ⟨hlen, hmem⟩ := sumIntExec_length_and_mem (q.1, 0) q.2 (2 ^ Mz) (htoNat_le q.2)
    have hlist_out : (encList encNat (sumIntExec (q.1, 0) q.2)).length + 1 ≤ 32 * Qp := by
      have hlist := length_encList_le encNat (sumIntExec (q.1, 0) q.2)
        (b := q.2.length.size + Mz + 3) fun v hv => by
          rw [length_encNat_eq_size]
          have h1 := Nat.size_le_size (hmem v hv)
          have h3 := size_mul_le_acc q.2.length (2 ^ Mz + 1)
          have h5 : (2 ^ Mz + 1).size ≤ Mz + 2 := by
            rw [Nat.size_le]; have := Nat.one_le_two_pow (n := Mz); rw [pow_succ, pow_succ]; omega
          simp only [zero_add] at h1; omega
      have h1 : (sumIntExec (q.1, 0) q.2).length * (2 * (q.2.length.size + Mz + 3) + 1) ≤
          2 * (q.2.length.size + Mz + 3) + 1 := by
        simpa only [one_mul] using Nat.mul_le_mul_right _ hlen
      have hQp_def : Qp = (SymAnd.encSymCountParam q.1.1).length + (encNat q.1.2).length +
          q.2.length.size + Mz + 1 := rfl
      omega
    have hhead_le : ((encList encNat (sumIntExec (q.1, 0) q.2)).length + 1) ^ dh ≤ 32 ^ d * Tq := by
      have hp1 : ((encList encNat (sumIntExec (q.1, 0) q.2)).length + 1) ^ dh ≤ 32 ^ d * Qp ^ d :=
        ((Nat.pow_le_pow_left hlist_out dh).trans_eq (Nat.mul_pow _ _ _)).trans
          (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by dsimp only [d]; omega))
            (Nat.pow_le_pow_right hQp1 (by dsimp only [d]; omega)))
      exact hp1.trans (Nat.mul_le_mul_left _
        ((Nat.le_mul_of_pos_left _ (Nat.succ_pos q.2.length)).trans (Nat.le_add_left _ _)))
    have hQ_Tq : (encSumIntQ q).length ≤ Tq := Nat.le_add_right _ _
    have hbig : (16 * 32 ^ d + 64) * (Tq + 1) =
        16 * (32 ^ d * Tq) + 64 * Tq + (16 * 32 ^ d + 64) := by ring
    omega
  exact ⟨d, hfull.mono (16 * 32 ^ d + 64) hbd hbd⟩

/-- **Split-branch exact `#(ACC⁰[m] ∘ THR)-SAT` algorithm**: splits `n = h + h + r`, builds the
`2 ^ r`-output leaf circuit `splitMultiLeafOf p_root c`, compiles it via
`SymAnd.compileMultiSumFixed`
by `SymAnd.compileMultiSumFixed`, builds leaf tables via single-pass batched `radixSortLSB`
(`buildLeafTablesFast`) and the `(2 ^ h × D) · (D × 2 ^ h)` rectangular product via `mul`, and
stream-sums `SymCountParam.decodeCount` over all `2 ^ (2 * h)` entries. -/
def splitAccThrSatCount (mul : RectMatMulInput → List ℤ) (d m p_root : ℕ)
    (c : Σ n, ACC0Thr.AccThrCircuit n 1) : ℕ :=
  let h := splitH p_root c.1
  let r := splitR p_root c.1
  let L_in := h + c.2.thr.length * (h + 1)
  let compiled := SymAnd.compileMultiSumFixed (d + 6) m (splitMultiLeafOf p_root c)
  let tabs := buildLeafTablesFast h r c.2.thr
  let mmInst := buildRectMMInst h L_in compiled.1 tabs.1 tabs.2
  (sumIntExec ((compiled.2, 2 ^ (2 * h)), 0) (mul mmInst)).headD 0

/-- **Exact functional correctness of `splitAccThrSatCount`**: for every exact rectangular integer
matrix multiplier `mul`, `m > 0`, `p_root`, and `c` with `c.2.top.depth ≤ d`,
`splitAccThrSatCount mul d m p_root c = c.2.satCount m`. -/
theorem splitAccThrSatCount_eq {mul : RectMatMulInput → List ℤ}
    (hmul : ∀ I, mul I = (rectMatMul I)) (d : ℕ) {m : ℕ} (hm : 0 < m) (p_root : ℕ)
    (c : Σ n, ACC0Thr.AccThrCircuit n 1) (hd : c.2.top.depth ≤ d) :
    splitAccThrSatCount mul d m p_root c = c.2.satCount m := by
  set h := splitH p_root c.1
  set r := splitR p_root c.1
  have heq : h + h + r = c.1 := splitH_add_splitR p_root c.1
  set C' : ACC0Thr.AccThrCircuit (h + h + r) 1 := castAccThr heq.symm c.2
  have hC'_thr : C'.thr = c.2.thr := castAccThr_thr heq.symm c.2
  have hC'_dep : C'.top.depth ≤ d := by rwa [castAccThr_top_depth]
  set L_in := h + C'.thr.length * (h + 1)
  set R_in := h + 2 ^ r * (C'.thr.length * (h + 1))
  set sc : SymAnd.MultiOutACC0 := ⟨L_in + R_in, 2 ^ r, C'.splitMultiLeafCircuit⟩
  have hsc_eq : splitMultiLeafOf p_root c = sc := rfl
  have hdep_sc : sc.circuit.depth ≤ d + 6 :=
    (C'.depth_splitMultiLeafCircuit_le).trans (by omega)
  set compiled := SymAnd.compileMultiSumFixed (d + 6) m sc
  have hbounds := SymAnd.compileMultiSumFixed_bounds (d + 6) hm sc
  dsimp only at hbounds
  obtain ⟨hn, hgates, _, _, _, _⟩ := hbounds
  have htabs_eq := buildLeafTablesFast_eq C'
  have hLtab : (buildLeafTablesFast h r C'.thr).1 =
      List.ofFn fun xIdx : Fin (2 ^ h) =>
        List.ofFn (C'.splitLeftLeaves ((BitString.equivFin h).symm xIdx)) := by rw [htabs_eq]
  have hRtab : (buildLeafTablesFast h r C'.thr).2 =
      List.ofFn fun yIdx : Fin (2 ^ h) =>
        List.ofFn (C'.splitRightLeaves ((BitString.equivFin h).symm yIdx)) := by rw [htabs_eq]
  have hLlen : (buildLeafTablesFast h r C'.thr).1.length = 2 ^ h := by
    rw [hLtab, List.length_ofFn]
  have hRlen : (buildLeafTablesFast h r C'.thr).2.length = 2 ^ h := by
    rw [hRtab, List.length_ofFn]
  have hLrows : ∀ row ∈ (buildLeafTablesFast h r C'.thr).1, row.length = L_in := by
    intro row hrow; rw [hLtab, List.mem_ofFn] at hrow; obtain ⟨_, rfl⟩ := hrow; simp [L_in]
  have hRrows : ∀ row ∈ (buildLeafTablesFast h r C'.thr).2, row.length = R_in := by
    intro row hrow; rw [hRtab, List.mem_ofFn] at hrow; obtain ⟨_, rfl⟩ := hrow; simp [R_in]
  set I := buildRectMMInst h L_in compiled.1
    (buildLeafTablesFast h r C'.thr).1 (buildLeafTablesFast h r C'.thr).2
  have hspec := buildRectMMInst_spec compiled.1 hn (fun g hg => (hgates g hg).trans hn.symm)
    _ _ hLlen hRlen hLrows hRrows
  have hI_prod_len : (rectMatMul I).length = 2 ^ (2 * h) := by
    simp only [length_rectMatMul, I, buildRectMMInst]
    rw [← pow_add, two_mul]
  have hfold_sum : ∀ (l : List ℤ) (init : ℕ),
      l.foldl (fun a z => a + compiled.2.decodeCount z.toNat) init =
        init + (l.map fun z => compiled.2.decodeCount z.toNat).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons z zs ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega
  unfold splitAccThrSatCount
  dsimp only
  rw [hmul, hsc_eq, ← hC'_thr]
  change (sumIntExec ((compiled.2, 2 ^ (2 * h)), 0) (rectMatMul I)).headD 0 = c.2.satCount m
  rw [← hI_prod_len,
    sumIntExec_eq_singleton compiled.2 0 (rectMatMul I)
      (by rw [hI_prod_len]; exact Nat.two_pow_pos _),
    List.headD_cons, hfold_sum, zero_add]
  have hsum_idx : ((rectMatMul I).map fun z => compiled.2.decodeCount z.toNat).sum =
      ∑ p : Fin (2 ^ h * 2 ^ h),
        compiled.2.decodeCount ((rectMatMul I).getD p.val 0).toNat := by
    have hlen' : (rectMatMul I).length = 2 ^ h * 2 ^ h := by rw [hI_prod_len, two_mul, pow_add]
    have hmap_sum : ∀ (l : List ℤ) (f : ℤ → ℕ),
        (l.map f).sum = ∑ k : Fin l.length, f (l.getD k.val 0) := by
      intro l f
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, ih]
        change f a + ∑ k : Fin t.length, f (t.getD k.val 0) =
          ∑ k : Fin (t.length + 1), f ((a :: t).getD k.val 0)
        rw [Fin.sum_univ_succ]; rfl
    rw [hmap_sum]
    refine Finset.sum_bij (fun k _ => ⟨k.val, hlen' ▸ k.isLt⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun q _ => ⟨⟨q.val, hlen'.symm ▸ q.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun _ _ => rfl
  rw [hsum_idx, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hbits_left (xIdx : Fin (2 ^ h)) :
      bitsToBS L_in ((buildLeafTablesFast h r C'.thr).1[xIdx.val]'(by omega)) =
        C'.splitLeftLeaves ((BitString.equivFin h).symm xIdx) := by
    funext i; simp [bitsToBS, hLtab, List.getD_eq_getElem?_getD, L_in, i.isLt]
  have hbits_right (yIdx : Fin (2 ^ h)) :
      bitsToBS R_in ((buildLeafTablesFast h r C'.thr).2[yIdx.val]'(by omega)) =
        C'.splitRightLeaves ((BitString.equivFin h).symm yIdx) := by
    funext i; simp [bitsToBS, hRtab, List.getD_eq_getElem?_getD, R_in, i.isLt]
  have hcell (xIdx yIdx : Fin (2 ^ h)) :
      compiled.2.decodeCount ((rectMatMul I).getD (finProdFinEquiv (xIdx, yIdx)).val 0).toNat =
        ∑ γ : BitString r,
          (C'.eval m (Fin.append (Fin.append ((BitString.equivFin h).symm xIdx)
            ((BitString.equivFin h).symm yIdx)) γ) 0).toNat := by
    have hidx : (finProdFinEquiv (xIdx, yIdx)).val = xIdx.val * 2 ^ h + yIdx.val := by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk]; ring
    rw [hidx, hspec.2.2.2.2.2 xIdx yIdx (fun _ => false), Int.toNat_natCast, hbits_left,
      hbits_right]
    have hdec := SymAnd.decodeCount_compileMultiSumFixed (d + 6) hm sc hdep_sc
      (Fin.append (C'.splitLeftLeaves ((BitString.equivFin h).symm xIdx))
        (C'.splitRightLeaves ((BitString.equivFin h).symm yIdx)))
    exact hdec.trans (C'.sumEval_splitMultiLeafCircuit m _ _)
  rw [Finset.sum_congr rfl fun xIdx _ => Finset.sum_congr rfl fun yIdx _ => hcell xIdx yIdx]
  rw [← castAccThr_satCount m heq.symm c.2, ACC0Thr.AccThrCircuit.satCount_eq_sum]
  have hbij :
      (∑ xIdx : Fin (2 ^ h), ∑ yIdx : Fin (2 ^ h), ∑ γ : BitString r,
        (C'.eval m (Fin.append (Fin.append ((BitString.equivFin h).symm xIdx)
          ((BitString.equivFin h).symm yIdx)) γ) 0).toNat) =
      ∑ x : BitString h, ∑ y : BitString h, ∑ γ : BitString r,
        (C'.eval m (Fin.append (Fin.append x y) γ) 0).toNat := by
    refine Fintype.sum_equiv (BitString.equivFin h).symm _ _ fun xIdx => ?_
    exact Fintype.sum_equiv (BitString.equivFin h).symm _ _ fun _ => rfl
  rw [hbij]
  have hstep1 :
      (∑ x : BitString h, ∑ y : BitString h, ∑ γ : BitString r,
        (C'.eval m (Fin.append (Fin.append x y) γ) 0).toNat) =
      ∑ xy : BitString (h + h), ∑ γ : BitString r,
        (C'.eval m (Fin.append xy γ) 0).toNat := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.appendEquiv h h) _ _ fun ⟨_, _⟩ => rfl
  rw [hstep1, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.appendEquiv (h + h) r) _ _ fun ⟨_, _⟩ => rfl

private theorem computableInO_splitAccThrSatCount
    {mul : RectMatMulInput → List ℤ} {T_mm : RectMatMulInput → ℕ}
    (hmul : ∀ I, mul I = (rectMatMul I))
    (hcomp_mm : ComputableInO mul encRectMatMulInput (encList encIntBin) T_mm T_mm)
    (d m p_root : ℕ) (hp : 0 < p_root) :
    ∃ (C_sp C_c D_tab D_mm d_out : ℕ) (c_spLen c_cLen : ℕ),
      (∀ c : Σ n, ACC0Thr.AccThrCircuit n 1,
        (SymAnd.encMultiOutACC0 (splitMultiLeafOf p_root c)).length ≤
          c_spLen *
            (((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 2 ^ splitR p_root c.1 + 1) ^ C_sp +
              1)) ∧
      (∀ c : Σ n, ACC0Thr.AccThrCircuit n 1,
        let sc := splitMultiLeafOf p_root c
        (encProd SymAnd.encSymAndInstance SymAnd.encSymCountParam
          (SymAnd.compileMultiSumFixed (d + 6) m sc)).length ≤
          c_cLen *
            (((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 2 ^ splitR p_root c.1 + 1) ^ C_sp +
            ((SymAnd.encMultiOutACC0 sc).length + 1) ^ C_c *
              2 ^ (C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^
                (5 ^ ((d + 6) * (m + 2)) + 1)) + 1)) ∧
      ComputableInO (splitAccThrSatCount mul d m p_root) (ACC0Thr.AccThrCircuit.encAccThr 1) encNat
        (fun c =>
          let L := (ACC0Thr.AccThrCircuit.encAccThr 1 c).length
          let h := splitH p_root c.1
          let r := splitR p_root c.1
          let sc := splitMultiLeafOf p_root c
          let comp := SymAnd.compileMultiSumFixed (d + 6) m sc
          let tabs := buildLeafTablesFast h r c.2.thr
          let L_in := h + c.2.thr.length * (h + 1)
          let mmIn : BuildMMInput := ((h, L_in), (comp.1, tabs))
          let mmInst := buildRectMMInst h L_in comp.1 tabs.1 tabs.2
          (L + 2 ^ r + 1) ^ C_sp +
          ((SymAnd.encMultiOutACC0 sc).length + 1) ^ C_c *
            2 ^ (C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^
              (5 ^ ((d + 6) * (m + 2)) + 1)) +
          2 ^ h * (L + 2 ^ r + 1) ^ D_tab +
          buildMMLen mmIn * buildMMWidth mmIn ^ D_mm +
          T_mm mmInst +
          (encSumIntQ ((comp.2, 2 ^ (2 * h)), (rectMatMul mmInst))).length +
          ((rectMatMul mmInst).length + 1) * ((SymAnd.encSymCountParam comp.2).length +
            (encNat (2 ^ (2 * h))).length + (rectMatMul mmInst).length.size +
            listMax (fun z => (encIntBin z).length) (rectMatMul mmInst) + 1) ^ d_out)
        (fun c =>
          let L := (ACC0Thr.AccThrCircuit.encAccThr 1 c).length
          let h := splitH p_root c.1
          let r := splitR p_root c.1
          let sc := splitMultiLeafOf p_root c
          let comp := SymAnd.compileMultiSumFixed (d + 6) m sc
          let tabs := buildLeafTablesFast h r c.2.thr
          let L_in := h + c.2.thr.length * (h + 1)
          let mmIn : BuildMMInput := ((h, L_in), (comp.1, tabs))
          let mmInst := buildRectMMInst h L_in comp.1 tabs.1 tabs.2
          (L + 2 ^ r + 1) ^ C_sp +
          ((SymAnd.encMultiOutACC0 sc).length + 1) ^ C_c *
            2 ^ (C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^
              (5 ^ ((d + 6) * (m + 2)) + 1)) +
          2 ^ h * (L + 2 ^ r + 1) ^ D_tab +
          buildMMLen mmIn * buildMMWidth mmIn ^ D_mm +
          T_mm mmInst +
          (encSumIntQ ((comp.2, 2 ^ (2 * h)), (rectMatMul mmInst))).length +
          ((rectMatMul mmInst).length + 1) * ((SymAnd.encSymCountParam comp.2).length +
            (encNat (2 ^ (2 * h))).length + (rectMatMul mmInst).length.size +
            listMax (fun z => (encIntBin z).length) (rectMatMul mmInst) + 1) ^ d_out) := by
  obtain ⟨C_sp, hsp⟩ := computableInO_splitMultiLeafOf p_root hp
  obtain ⟨c_spLen, hc_spLen⟩ := hsp.length_le
  obtain ⟨C_c, hcomp⟩ := SymAnd.computableInO_compileMultiSumFixed (d + 6) m
  have hstage_comp := hcomp.comp hsp
  obtain ⟨c_cLen, hc_cLen⟩ := hstage_comp.length_le
  have htabIn_pt : ComputableInPolyTime
      (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 => ((splitH p_root c.1, splitR p_root c.1), c.2.thr))
      (ACC0Thr.AccThrCircuit.encAccThr 1) encLeafTabIn :=
    ((computableInPolyTime_splitH_unary p_root hp).prod
      (computableInPolyTime_splitR_unary p_root hp)).prod encAccThr_thr_poly
  have hhL_pt : ComputableInPolyTime
      (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 =>
        (splitH p_root c.1, splitH p_root c.1 + c.2.thr.length * (splitH p_root c.1 + 1)))
      (ACC0Thr.AccThrCircuit.encAccThr 1) (encProd encUnary encUnary) := by
    have hh := computableInPolyTime_splitH_unary p_root hp
    have hk := (length_list encIntLTFCode).comp encAccThr_thr_poly
    exact hh.prod (unary_add.comp (hh.prod
      (unary_mul.comp (hk.prod (unary_add.comp (hh.prod (const 1)))))))
  have h2h_pt : ComputableInPolyTime
      (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 => 2 ^ (2 * splitH p_root c.1))
      (ACC0Thr.AccThrCircuit.encAccThr 1) encNat := by
    have hh := computableInPolyTime_splitH_unary p_root hp
    exact (binary_two_pow.comp (unary_add.comp (hh.prod hh))).of_enc_eq fun c =>
      congrArg encNat (by dsimp only [Function.comp_apply]; rw [two_mul])
  obtain ⟨d_ti, _, hti_deg⟩ := htabIn_pt.exists_degree
  obtain ⟨d_hL, _, hhL_deg⟩ := hhL_pt.exists_degree
  obtain ⟨d_2h, _, h2h_deg⟩ := h2h_pt.exists_degree
  obtain ⟨D_tab0, htab0⟩ := computableInO_buildLeafTablesFast
  have htabs := htab0.comp hti_deg.inO
  have hmmIn : ComputableInO
      (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 =>
        (((splitH p_root c.1, splitH p_root c.1 + c.2.thr.length * (splitH p_root c.1 + 1)),
          ((SymAnd.compileMultiSumFixed (d + 6) m (splitMultiLeafOf p_root c)).1,
            buildLeafTablesFast (splitH p_root c.1) (splitR p_root c.1) c.2.thr)) : BuildMMInput))
      (ACC0Thr.AccThrCircuit.encAccThr 1) encBuildMMInput _ _ :=
    hhL_deg.inO.prod (hstage_comp.fst'.prod htabs)
  obtain ⟨D_mm, hmm_b⟩ := computableInO_buildRectMMInst
  have hmmInst := hmm_b.comp hmmIn
  have hprod := hcomp_mm.comp hmmInst
  have hreadIn := (hstage_comp.snd'.prod h2h_deg.inO).prod hprod
  obtain ⟨d_out, hread⟩ := computableInO_sumDecodedCountsAt
  have hfull : ComputableInO (splitAccThrSatCount mul d m p_root)
      (ACC0Thr.AccThrCircuit.encAccThr 1) encNat _ _ :=
    (hread.comp hreadIn).of_enc_eq fun _ => rfl
  let C_sp' := max C_sp (max d_ti (max d_hL d_2h)) + 1
  let D_tab := max D_tab0 1
  refine ⟨C_sp', C_c, D_tab, D_mm, d_out, c_spLen, c_cLen, fun c => ?_, fun c => ?_, ?_⟩
  · have h1 := hc_spLen c
    have hB1 : 1 ≤ (ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 2 ^ splitR p_root c.1 + 1 :=
      Nat.succ_pos _
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.pow_le_pow_right hB1 (by dsimp only [C_sp']; omega)) 1))
  · have h1 := hc_cLen c
    have hB1 : 1 ≤ (ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 2 ^ splitR p_root c.1 + 1 :=
      Nat.succ_pos _
    have hpow := Nat.pow_le_pow_right hB1 (by dsimp only [C_sp']; omega : C_sp ≤ C_sp')
    dsimp only [Function.comp_apply] at h1
    exact h1.trans (Nat.mul_le_mul_left _ (by omega))
  · have hbd (c : Σ n, ACC0Thr.AccThrCircuit n 1) :
        let L := (ACC0Thr.AccThrCircuit.encAccThr 1 c).length
        let h := splitH p_root c.1
        let r := splitR p_root c.1
        let sc := splitMultiLeafOf p_root c
        let comp := SymAnd.compileMultiSumFixed (d + 6) m sc
        let tabs := buildLeafTablesFast h r c.2.thr
        let L_in := h + c.2.thr.length * (h + 1)
        let mmIn : BuildMMInput := ((h, L_in), (comp.1, tabs))
        let mmInst := buildRectMMInst h L_in comp.1 tabs.1 tabs.2
        let X_sp := (L + 2 ^ r + 1) ^ C_sp'
        let X_c := ((SymAnd.encMultiOutACC0 sc).length + 1) ^ C_c *
          2 ^ (C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^
            (5 ^ ((d + 6) * (m + 2)) + 1))
        let X_tab := 2 ^ h * (L + 2 ^ r + 1) ^ D_tab
        let X_mmB := buildMMLen mmIn * buildMMWidth mmIn ^ D_mm
        let X_mm := T_mm mmInst
        let X_r1 := (encSumIntQ ((comp.2, 2 ^ (2 * h)), (rectMatMul mmInst))).length
        let X_r2 := ((rectMatMul mmInst).length + 1) * ((SymAnd.encSymCountParam comp.2).length +
          (encNat (2 ^ (2 * h))).length + (rectMatMul mmInst).length.size +
          listMax (fun z => (encIntBin z).length) (rectMatMul mmInst) + 1) ^ d_out
        (((L + 2 ^ r + 1) ^ C_sp + X_c + (L + 1) ^ d_2h) +
          (((L + 1) ^ d_hL + ((L + 2 ^ r + 1) ^ C_sp + X_c +
            ((L + 1) ^ d_ti + 2 ^ h * leafTabPoly ((h, r), c.2.thr) ^ D_tab0))) +
            X_mmB + X_mm) + (X_r1 + X_r2) ≤
          (10 * 5 ^ D_tab0 + 24) * (X_sp + X_c + X_tab + X_mmB + X_mm + X_r1 + X_r2 + 1)) := by
      intro L h r sc comp tabs L_in mmIn mmInst X_sp X_c X_tab X_mmB X_mm X_r1 X_r2
      have h2r : 1 ≤ 2 ^ r := Nat.two_pow_pos r
      have hB1 : 1 ≤ L + 2 ^ r + 1 := Nat.succ_pos _
      obtain ⟨_, hgs_le, hn_le, _⟩ := thr_len_le_encAccThr c
      have hh_le : h ≤ L := by have := (splitR_bounds hp c.1).2.2.2; omega
      have hr_le : r ≤ L := by have := splitH_add_splitR p_root c.1; omega
      have hC_sp : (L + 2 ^ r + 1) ^ C_sp ≤ X_sp :=
        Nat.pow_le_pow_right hB1 (by dsimp only [C_sp']; omega)
      have hd_ti : (L + 1) ^ d_ti ≤ X_sp :=
        (Nat.pow_le_pow_left (by omega) d_ti).trans
          (Nat.pow_le_pow_right hB1 (by dsimp only [C_sp']; omega))
      have hd_hL : (L + 1) ^ d_hL ≤ X_sp :=
        (Nat.pow_le_pow_left (by omega) d_hL).trans
          (Nat.pow_le_pow_right hB1 (by dsimp only [C_sp']; omega))
      have hd_2h : (L + 1) ^ d_2h ≤ X_sp :=
        (Nat.pow_le_pow_left (by omega) d_2h).trans
          (Nat.pow_le_pow_right hB1 (by dsimp only [C_sp']; omega))
      have htab_le : 2 ^ h * leafTabPoly ((h, r), c.2.thr) ^ D_tab0 ≤ 5 ^ D_tab0 * X_tab := by
        have hb : leafTabPoly ((h, r), c.2.thr) ≤ 5 * (L + 2 ^ r + 1) := by
          dsimp only [leafTabPoly]; omega
        calc _ ≤ 2 ^ h * (5 * (L + 2 ^ r + 1)) ^ D_tab0 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb D_tab0)
          _ = 5 ^ D_tab0 * (2 ^ h * (L + 2 ^ r + 1) ^ D_tab0) := by rw [Nat.mul_pow]; ring
          _ ≤ 5 ^ D_tab0 * X_tab :=
              Nat.mul_le_mul_left _
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (le_max_left _ _)))
      have h1_5 : 1 ≤ 5 ^ D_tab0 := Nat.one_le_pow _ _ (by decide)
      have hdist : (10 * 5 ^ D_tab0 + 24) * (X_sp + X_c + X_tab + X_mmB + X_mm + X_r1 + X_r2 + 1) =
          (10 * 5 ^ D_tab0 + 24) * X_sp + (10 * 5 ^ D_tab0 + 24) * X_c +
          (10 * 5 ^ D_tab0 + 24) * X_tab + (10 * 5 ^ D_tab0 + 24) * X_mmB +
          (10 * 5 ^ D_tab0 + 24) * X_mm + (10 * 5 ^ D_tab0 + 24) * X_r1 +
          (10 * 5 ^ D_tab0 + 24) * X_r2 + (10 * 5 ^ D_tab0 + 24) := by ring
      have htab10 : 5 ^ D_tab0 * X_tab ≤ (10 * 5 ^ D_tab0 + 24) * X_tab :=
        Nat.mul_le_mul_right X_tab (by omega)
      have hsp24 : 16 * X_sp ≤ (10 * 5 ^ D_tab0 + 24) * X_sp :=
        Nat.mul_le_mul_right X_sp (by omega)
      have hc24 : 10 * X_c ≤ (10 * 5 ^ D_tab0 + 24) * X_c :=
        Nat.mul_le_mul_right X_c (by omega)
      have hmmB24 : 4 * X_mmB ≤ (10 * 5 ^ D_tab0 + 24) * X_mmB :=
        Nat.mul_le_mul_right X_mmB (by omega)
      have hmm24 : 4 * X_mm ≤ (10 * 5 ^ D_tab0 + 24) * X_mm :=
        Nat.mul_le_mul_right X_mm (by omega)
      have hr124 : 4 * X_r1 ≤ (10 * 5 ^ D_tab0 + 24) * X_r1 :=
        Nat.mul_le_mul_right X_r1 (by omega)
      have hr224 : 4 * X_r2 ≤ (10 * 5 ^ D_tab0 + 24) * X_r2 :=
        Nat.mul_le_mul_right X_r2 (by omega)
      omega
    refine hfull.mono (10 * 5 ^ D_tab0 + 24)
      (fun c => by dsimp only [Function.comp_apply]; simp only [hmul]; exact hbd c)
      (fun c => by dsimp only [Function.comp_apply]; simp only [hmul]; exact hbd c)

/-! #### Guard and asymptotic parameter calculus for `#(ACC⁰ ∘ THR)-SAT` -/

private def accThrLenGuard (q : ℕ) (c : Σ n, ACC0Thr.AccThrCircuit n 1) : Bool :=
  decide ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length ≤ 2 ^ (Nat.nthRoot q c.1 + 1))

private theorem accThrLenGuard_of_rpow {q : ℕ} (hq : q ≠ 0) (c : Σ n, ACC0Thr.AccThrCircuit n 1)
    (hsize : ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤
      (2 : ℝ) ^ ((c.1 : ℝ) ^ ((q : ℝ)⁻¹))) :
    accThrLenGuard q c = true := by
  rw [accThrLenGuard, decide_eq_true_eq]
  have hlt : (c.1 : ℝ) ^ ((q : ℝ)⁻¹) < ((Nat.nthRoot q c.1 + 1 : ℕ) : ℝ) := by
    push_cast; exact Real.rpow_lt_natCast_nthRoot_add_one q c.1 hq
  have hreal : ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤
      ((2 ^ (Nat.nthRoot q c.1 + 1) : ℕ) : ℝ) := by
    refine hsize.trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt.le
  exact_mod_cast hreal

private theorem computableInPolyTime_accThrLenGuard (q : ℕ) :
    ComputableInPolyTime (accThrLenGuard q) (ACC0Thr.AccThrCircuit.encAccThr 1) encBool := by
  have hn_u := encAccThr_arity_poly
  have hrt_b := binary_nthRoot' (const q) (unary_to_binary.comp hn_u)
  have hrt_u := binary_to_unary_bounded hrt_b (unary_add' hn_u (const 1)) fun c => by
    by_cases hq : q = 0
    · simp [hq]
    · exact (nthRoot_le_self_acc (Nat.pos_of_ne_zero hq) c.1).trans (Nat.le_succ _)
  have h2pow := binary_two_pow.comp (unary_add' hrt_u (const 1))
  exact binary_le'
    (unary_to_binary.comp (encoding_length (ACC0Thr.AccThrCircuit.encAccThr 1))) h2pow

private theorem pow_le_pow_mul_two_pow_acc {x a ℓ : ℕ} (h : x ≤ a * 2 ^ ℓ) (k : ℕ) :
    x ^ k ≤ a ^ k * 2 ^ (k * ℓ) :=
  (Nat.pow_le_pow_left h k).trans_eq (by rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm ℓ k])

private theorem add_one_pow_le_two_pow_mul_acc (y : ℝ) (K : ℕ) (hy : 0 ≤ y) :
    (y + 1) ^ K ≤ (2 : ℝ) ^ K * (y ^ K + 1) := by
  by_cases h1 : y ≤ 1
  · calc (y + 1) ^ K ≤ (2 : ℝ) ^ K := pow_le_pow_left₀ (by linarith) (by linarith) K
      _ ≤ (2 : ℝ) ^ K * (y ^ K + 1) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hy K])
  · push Not at h1
    calc (y + 1) ^ K ≤ (2 * y) ^ K := pow_le_pow_left₀ (by linarith) (by linarith) K
      _ = (2 : ℝ) ^ K * y ^ K := mul_pow 2 y K
      _ ≤ (2 : ℝ) ^ K * (y ^ K + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem nat_rpow_le_rpow_add_one_acc (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (n : ℝ) ^ a ≤ (n : ℝ) ^ b + 1 := by
  cases n with
  | zero =>
    rw [Nat.cast_zero, Real.zero_rpow ha.ne', Real.zero_rpow (lt_of_lt_of_le ha hab).ne']
    norm_num
  | succ k =>
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact (Real.rpow_le_rpow_of_exponent_le h1 hab).trans (by linarith)

private theorem pow_le_mul_two_rpow_half_rpow_acc (p D : ℕ) (hp : 0 < p) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
      ((n : ℝ) + 1) ^ D ≤ M * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹)) := by
  have hev := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) (by decide) 2 1 1
    (K := (2 * D + 1 : ℝ)) (ε := (p : ℝ)⁻¹) (by positivity) (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let M : ℝ := ((N₀ : ℝ) + 1) ^ D + 1
  refine ⟨M, by positivity, fun n => ?_⟩
  by_cases hn : N₀ ≤ n
  · have hlog := hN₀ n hn
    simp only [pow_one] at hlog
    have h1 : ((n : ℝ) + 1) ^ D ≤ (2 : ℝ) ^ ((D * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) := by
      have hnat : (n + 1) ^ D ≤ 2 ^ (D * (Nat.log 2 (n + 2) + 1)) := by
        have hlt : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
          (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
        calc (n + 1) ^ D ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ D := Nat.pow_le_pow_left hlt D
          _ = 2 ^ (D * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul, mul_comm]
      have hcast : (((n + 1) ^ D : ℕ) : ℝ) ≤ ((2 ^ (D * (Nat.log 2 (n + 2) + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Real.rpow_natCast]
        using hcast
    have hexp : ((D * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹) := by
      have hnn : (0 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) + 1 := by positivity
      push_cast at hlog ⊢; nlinarith
    have h2 := h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp)
    have hM1 : (1 : ℝ) ≤ M := by
      dsimp only [M]; linarith [show (0 : ℝ) ≤ ((N₀ : ℝ) + 1) ^ D by positivity]
    exact h2.trans (le_mul_of_one_le_left (by positivity) hM1)
  · have hlt : n ≤ N₀ := by omega
    have h1 : ((n : ℝ) + 1) ^ D ≤ M := by
      have : ((n : ℝ) + 1) ^ D ≤ ((N₀ : ℝ) + 1) ^ D :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hlt 1) D
      dsimp only [M]; linarith
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith [show (0 : ℝ) < M by positivity]

private theorem two_rpow_half_add_sqrt_le (A B : ℝ) (hA : 0 ≤ A) (p : ℕ) (hp : 2 ≤ p) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
      (2 : ℝ) ^ ((n : ℝ) / 2 + A * (n : ℝ) ^ (1 / 2 : ℝ) + B) ≤
        M * (2 : ℝ) ^ ((n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹)) := by
  have hev1 := Cslib.eventually_mul_rpow_le_rpow (show (1 / 2 : ℝ) < 1 by norm_num) (8 * A)
  have hev2 := Cslib.eventually_mul_rpow_le_rpow
    (show ((p : ℝ)⁻¹ : ℝ) < 1 by rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < p)) 4
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev1
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp hev2
  obtain ⟨N3, hN3⟩ := exists_nat_ge (max 0 (8 * B))
  let N₀ := max (max N1 N2) (max N3 1)
  let M : ℝ := (2 : ℝ) ^ ((N₀ : ℝ) + A * (N₀ : ℝ) ^ (1 / 2 : ℝ) + max B 0 + (N₀ : ℝ) + 1) + 1
  refine ⟨M, by positivity, fun n => ?_⟩
  by_cases hn : N₀ ≤ n
  · have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have h1 := hN1 n hn1
    have h2 := hN2 n hn2
    rw [Real.rpow_one] at h1 h2
    have h3 : 8 * B ≤ (n : ℝ) :=
      (le_max_right 0 (8 * B)).trans (hN3.trans (by exact_mod_cast hn3))
    have hexp : (n : ℝ) / 2 + A * (n : ℝ) ^ (1 / 2 : ℝ) + B ≤
        (n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹) := by linarith
    have hM1 : (1 : ℝ) ≤ M := by
      dsimp only [M]
      have : (0 : ℝ) < (2 : ℝ) ^
          ((N₀ : ℝ) + A * (N₀ : ℝ) ^ (1 / 2 : ℝ) + max B 0 + (N₀ : ℝ) + 1) := by
        positivity
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans
      (le_mul_of_one_le_left (by positivity) hM1)
  · have hlt : n ≤ N₀ := by omega
    have hnr : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hlt
    have h1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (N₀ : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hnr (by norm_num)
    have h2 : (n : ℝ) ^ ((p : ℝ)⁻¹) ≤ (N₀ : ℝ) + 1 :=
      (nat_rpow_le_rpow_add_one_acc n (by positivity)
        (by rw [inv_le_one_iff₀]; right; exact_mod_cast (by omega : 1 ≤ p))).trans
        (by rw [Real.rpow_one]; linarith)
    have hexp : (n : ℝ) / 2 + A * (n : ℝ) ^ (1 / 2 : ℝ) + B ≤
        ((N₀ : ℝ) + A * (N₀ : ℝ) ^ (1 / 2 : ℝ) + max B 0 + (N₀ : ℝ) + 1) +
          ((n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹)) := by
      have hA' : A * (n : ℝ) ^ (1 / 2 : ℝ) ≤ A * (N₀ : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left h1 hA
      have hB' : B ≤ max B 0 := le_max_left B 0
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hpow := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp).trans_eq
      (Real.rpow_add (by norm_num) _ _)
    exact hpow.trans (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (by positivity))

private theorem exists_n0_for_rectMM_guard (B₀c K0 p_root : ℕ) (hp : 2 * K0 + 2 ≤ p_root) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      9 * ((2 * B₀c) ^ K0 * (Nat.nthRoot p_root n + 1) ^ K0) + 18 ≤ splitH p_root n := by
  have hp_pos : 0 < p_root := by omega
  have hK_lt : ((K0 : ℝ) / (p_root : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : K0 < p_root)
  have h1_lt : ((p_root : ℝ)⁻¹ : ℝ) < 1 := by
    rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < p_root)
  let C : ℝ := 36 * ((2 * B₀c : ℝ) ^ K0) * ((2 : ℝ) ^ K0)
  have hev1 := Cslib.eventually_mul_rpow_le_rpow hK_lt (2 * C)
  have hev2 := Cslib.eventually_mul_rpow_le_rpow h1_lt 4
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev1
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp hev2
  obtain ⟨N3, hN3⟩ := exists_nat_ge (max 4 (4 * C + 200))
  refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N3 ≤ n := le_trans (le_max_right _ _) hn
  have h1 := hN1 n hn1
  have h2 := hN2 n hn2
  rw [Real.rpow_one] at h1 h2
  have h3 : 4 * C + 200 ≤ (n : ℝ) := (le_max_right 4 _).trans (hN3.trans (by exact_mod_cast hn3))
  have hrt_r : (Nat.nthRoot p_root n : ℝ) ≤ (n : ℝ) ^ ((p_root : ℝ)⁻¹) :=
    Nat.cast_nthRoot_le_rpow p_root n hp_pos.ne'
  have hpow : ((Nat.nthRoot p_root n : ℝ) + 1) ^ K0 ≤
      (2 : ℝ) ^ K0 * ((n : ℝ) ^ ((K0 : ℝ) / (p_root : ℝ)) + 1) := by
    have hA := (pow_le_pow_left₀ (by positivity) (by linarith :
      (Nat.nthRoot p_root n : ℝ) + 1 ≤ (n : ℝ) ^ ((p_root : ℝ)⁻¹) + 1) K0).trans
      (add_one_pow_le_two_pow_mul_acc _ K0 (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    have hpow_eq : ((n : ℝ) ^ ((p_root : ℝ)⁻¹)) ^ K0 = (n : ℝ) ^ ((K0 : ℝ) / (p_root : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), inv_mul_eq_div]
    rwa [hpow_eq] at hA
  have hreal : ((9 * ((2 * B₀c) ^ K0 * (Nat.nthRoot p_root n + 1) ^ K0) + 18) : ℕ) * 2 + 2 ≤
      n - Nat.nthRoot p_root n := by
    have hR : (((9 * ((2 * B₀c) ^ K0 * (Nat.nthRoot p_root n + 1) ^ K0) + 18) * 2 + 2 : ℕ) : ℝ) ≤
        ((n - Nat.nthRoot p_root n : ℕ) : ℝ) := by
      have hle : Nat.nthRoot p_root n ≤ n := nthRoot_le_self_acc hp_pos n
      rw [Nat.cast_sub hle]
      push_cast
      have hmul : 18 * ((2 * (B₀c : ℝ)) ^ K0 * ((Nat.nthRoot p_root n : ℝ) + 1) ^ K0) ≤
          C * (n : ℝ) ^ ((K0 : ℝ) / (p_root : ℝ)) / 2 + C / 2 := by
        have h1' := mul_le_mul_of_nonneg_left hpow
          (show (0 : ℝ) ≤ 18 * (2 * (B₀c : ℝ)) ^ K0 by positivity)
        calc 18 * ((2 * (B₀c : ℝ)) ^ K0 * ((Nat.nthRoot p_root n : ℝ) + 1) ^ K0)
            = 18 * (2 * (B₀c : ℝ)) ^ K0 * ((Nat.nthRoot p_root n : ℝ) + 1) ^ K0 := by ring
          _ ≤ 18 * (2 * (B₀c : ℝ)) ^ K0 *
                ((2 : ℝ) ^ K0 * ((n : ℝ) ^ ((K0 : ℝ) / (p_root : ℝ)) + 1)) := h1'
          _ = C * (n : ℝ) ^ ((K0 : ℝ) / (p_root : ℝ)) / 2 + C / 2 := by dsimp only [C]; ring
      have h1_c : 2 * (C * (n : ℝ) ^ ((K0 : ℝ) / (p_root : ℝ))) ≤ (n : ℝ) := by
        linarith [mul_assoc (2 : ℝ) C ((n : ℝ) ^ ((K0 : ℝ) / (p_root : ℝ)))]
      have hC0 : (0 : ℝ) ≤ C := by dsimp only [C]; positivity
      linarith
    exact_mod_cast hR
  dsimp only [splitH]; omega

private theorem accThr_mmBuild_bound (p_root K E_c E_all D_mm c_cLen C_c B_base C_env : ℕ)
    (hp : 0 < p_root) (hK2 : 2 ≤ K) (hB128 : 128 ≤ B_base) (hEc : 1 ≤ E_c)
    (hEall : (D_mm + 2) * E_c + 6 ≤ E_all)
    (hCenv : 3 * ((c_cLen + 2) ^ (D_mm + 2) * B_base ^ ((C_c + 2) * (D_mm + 2))) ≤ C_env)
    (c : Σ n, ACC0Thr.AccThrCircuit n 1) (inst : SymAnd.SymAndInstance)
    (hL_le : (ACC0Thr.AccThrCircuit.encAccThr 1 c).length ≤ 2 ^ (Nat.nthRoot p_root c.1 + 1))
    (hcomp_len : (SymAnd.encSymAndInstance inst).length ≤
      3 * c_cLen * B_base ^ (C_c + 1) * 2 ^ (E_c * (Nat.nthRoot p_root c.1 + 1) ^ K)) :
    let h := splitH p_root c.1
    let r := splitR p_root c.1
    let tabs := buildLeafTablesFast h r c.2.thr
    let L_in := h + c.2.thr.length * (h + 1)
    let mmIn : BuildMMInput := ((h, L_in), (inst, tabs))
    buildMMLen mmIn * buildMMWidth mmIn ^ D_mm ≤
      C_env * (2 ^ h * 2 ^ (E_all * (Nat.nthRoot p_root c.1 + 1) ^ K)) := by
  intro h r tabs L_in mmIn
  set ℓ := Nat.nthRoot p_root c.1
  set L := (ACC0Thr.AccThrCircuit.encAccThr 1 c).length
  set W_c := 2 ^ (E_c * (ℓ + 1) ^ K)
  set W_all := 2 ^ (E_all * (ℓ + 1) ^ K)
  obtain ⟨hLlen, hRlen, hLrows, hRrows⟩ := buildLeafTablesFast_shape p_root c
  obtain ⟨hk_le, _, hn_le, _⟩ := thr_len_le_encAccThr c
  obtain ⟨_, hr_le, _, h2h_n⟩ := splitR_bounds hp c.1
  have h2ℓ_pos : 1 ≤ 2 ^ ℓ := Nat.two_pow_pos ℓ
  have h2h_pos : 1 ≤ 2 ^ h := Nat.two_pow_pos h
  have hL_2ℓ : L ≤ 2 * 2 ^ ℓ := by
    have h1 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ']
    have h2 : L ≤ 2 ^ (ℓ + 1) := hL_le
    omega
  have h2r_2ℓ : 2 ^ r ≤ 2 * 2 ^ ℓ :=
    (Nat.pow_le_pow_right (by decide) hr_le).trans_eq (by rw [pow_succ'])
  have hℓ_pow : 3 * ℓ ≤ E_c * (ℓ + 1) ^ K := by
    have h1 : ℓ + 1 ≤ (ℓ + 1) ^ K := Nat.le_self_pow (by omega) (ℓ + 1)
    have h2 : 3 * ℓ ≤ 3 * (ℓ + 1) ^ K := by omega
    -- Wait: E_c could be 1 while 3 * ℓ ≤ 3 * (ℓ+1)^K! Actually `(ℓ+1)^2 ≥ 3*ℓ`? No, at ℓ=1, 4 ≥ 3;
    -- at ℓ=0, 1 ≥ 0; at ℓ≥1, (ℓ+1)^2 = ℓ^2 + 2ℓ + 1 ≥ 3ℓ!
    have hsq : 3 * ℓ ≤ (ℓ + 1) ^ 2 := by
      have : (ℓ + 1) ^ 2 = ℓ * ℓ + 2 * ℓ + 1 := by ring
      nlinarith
    have h2K : (ℓ + 1) ^ 2 ≤ (ℓ + 1) ^ K := Nat.pow_le_pow_right (Nat.succ_pos ℓ) hK2
    exact (hsq.trans h2K).trans (Nat.le_mul_of_pos_left _ hEc)
  have h23ℓ_Wc : 2 ^ (3 * ℓ) ≤ W_c := Nat.pow_le_pow_right (by decide) hℓ_pow
  have hLin_le : L_in ≤ 8 * 2 ^ (3 * ℓ) := by
    have hh_le : h ≤ L := by omega
    have h1 : c.2.thr.length * (h + 1) ≤ (2 * 2 ^ ℓ) * (3 * 2 ^ ℓ) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hpow : 2 ^ (3 * ℓ) = 2 ^ ℓ * (2 ^ ℓ * 2 ^ ℓ) := by
      rw [show 3 * ℓ = ℓ + (ℓ + ℓ) by omega, pow_add, pow_add]
    have hpos : 1 ≤ 2 ^ ℓ * 2 ^ ℓ := Nat.mul_pos h2ℓ_pos h2ℓ_pos
    have h2 : (2 * 2 ^ ℓ) * (3 * 2 ^ ℓ) ≤ 6 * 2 ^ (3 * ℓ) := by
      rw [hpow]; nlinarith
    have h3 : h ≤ 2 * 2 ^ (3 * ℓ) := by
      have : 2 ^ ℓ ≤ 2 ^ (3 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega); omega
    dsimp only [L_in]; omega
  have hRin_le : h + 2 ^ r * (c.2.thr.length * (h + 1)) ≤ 16 * 2 ^ (3 * ℓ) := by
    have hh_le : h ≤ L := by omega
    have hpow : 2 ^ (3 * ℓ) = 2 ^ ℓ * (2 ^ ℓ * 2 ^ ℓ) := by
      rw [show 3 * ℓ = ℓ + (ℓ + ℓ) by omega, pow_add, pow_add]
    have h1 : 2 ^ r * (c.2.thr.length * (h + 1)) ≤
        (2 * 2 ^ ℓ) * ((2 * 2 ^ ℓ) * (3 * 2 ^ ℓ)) :=
      Nat.mul_le_mul h2r_2ℓ (Nat.mul_le_mul (by omega) (by omega))
    have h2 : (2 * 2 ^ ℓ) * ((2 * 2 ^ ℓ) * (3 * 2 ^ ℓ)) = 12 * 2 ^ (3 * ℓ) := by
      rw [hpow]; ring
    have h3 : h ≤ 2 * 2 ^ (3 * ℓ) := by
      have : 2 ^ ℓ ≤ 2 ^ (3 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega); omega
    omega
  have hB1 : 1 ≤ B_base := by omega
  have hWc1 : 1 ≤ W_c := Nat.two_pow_pos _
  have hW_bd : buildMMWidth mmIn ≤ (c_cLen + 2) * B_base ^ (C_c + 2) * W_c := by
    dsimp only [buildMMWidth, mmIn]
    have hmL : listMax (fun bs => (encBits bs).length) tabs.1 ≤ L_in :=
      listMax_le fun row hrow => by rw [encBits_apply]; exact (hLrows row hrow).le
    have hmR : listMax (fun bs => (encBits bs).length) tabs.2 ≤
        h + 2 ^ r * (c.2.thr.length * (h + 1)) :=
      listMax_le fun row hrow => by rw [encBits_apply]; exact (hRrows row hrow).le
    have hh_le : h ≤ 2 * 2 ^ (3 * ℓ) := by
      have : 2 ^ ℓ ≤ 2 ^ (3 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega); omega
    have hsum1 : h + L_in + listMax (fun bs => (encBits bs).length) tabs.1 +
        listMax (fun bs => (encBits bs).length) tabs.2 + 1 ≤ 35 * W_c := by omega
    have hB_pow : B_base ^ (C_c + 1) ≤ B_base ^ (C_c + 2) :=
      Nat.pow_le_pow_right hB1 (Nat.le_succ _)
    have h3B : 3 * c_cLen * B_base ^ (C_c + 1) * W_c + 35 * W_c ≤
        (c_cLen + 2) * B_base ^ (C_c + 2) * W_c := by
      have h1 : 3 * B_base ^ (C_c + 1) ≤ B_base ^ (C_c + 2) := by
        calc 3 * B_base ^ (C_c + 1) ≤ B_base * B_base ^ (C_c + 1) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = B_base ^ (C_c + 2) := by rw [← pow_succ']
      have h2 : 3 * c_cLen * B_base ^ (C_c + 1) ≤ c_cLen * B_base ^ (C_c + 2) := by
        calc 3 * c_cLen * B_base ^ (C_c + 1) = c_cLen * (3 * B_base ^ (C_c + 1)) := by ring
          _ ≤ c_cLen * B_base ^ (C_c + 2) := Nat.mul_le_mul_left _ h1
      have h3 : 35 ≤ 2 * B_base ^ (C_c + 2) := by
        have := Nat.le_self_pow (n := C_c + 2) (Nat.succ_ne_zero _) B_base; omega
      have h4 : (c_cLen + 2) * B_base ^ (C_c + 2) =
          c_cLen * B_base ^ (C_c + 2) + 2 * B_base ^ (C_c + 2) := by ring
      have h5 : 3 * c_cLen * B_base ^ (C_c + 1) + 35 ≤ (c_cLen + 2) * B_base ^ (C_c + 2) := by
        omega
      have h6 := Nat.mul_le_mul_right W_c h5
      rw [Nat.add_mul] at h6; exact h6
    omega
  have hL_bd : buildMMLen mmIn ≤ 3 * ((c_cLen + 2) * B_base ^ (C_c + 2)) * (2 ^ h * W_c) := by
    clear hW_bd
    dsimp only [buildMMLen, mmIn]
    have hD_le : inst.gates.length ≤ (SymAnd.encSymAndInstance inst).length := by
      rw [SymAnd.encSymAndInstance_apply, SymAnd.encSymAndInstanceFields, length_encProd]
      have := length_le_length_encList encBits inst.gates; dsimp only; omega
    have hltab_enc : (encList encBits tabs.1).length ≤ 2 ^ h * (2 * L_in + 1) := by
      have := length_encList_le encBits tabs.1 (b := L_in) fun row hrow => by
        rw [encBits_apply]; exact (hLrows row hrow).le
      rwa [hLlen] at this
    have hrtab_enc : (encList encBits tabs.2).length ≤
        2 ^ h * (2 * (h + 2 ^ r * (c.2.thr.length * (h + 1))) + 1) := by
      have := length_encList_le encBits tabs.2 (b := h + 2 ^ r * (c.2.thr.length * (h + 1)))
        fun row hrow => by rw [encBits_apply]; exact (hRrows row hrow).le
      rwa [hRlen] at this
    have henc_in : (encBuildMMInput mmIn).length ≤
        2 * ((c_cLen + 2) * B_base ^ (C_c + 2)) * (2 ^ h * W_c) := by
      dsimp only [encBuildMMInput, mmIn]
      rw [length_encProd, length_encProd, length_encProd, length_encProd,
        encUnary_apply, encUnary_apply, List.length_replicate, List.length_replicate]
      dsimp only
      have h1 : 2 * L_in + 1 ≤ 17 * W_c := by omega
      have h2 : 2 * (h + 2 ^ r * (c.2.thr.length * (h + 1))) + 1 ≤ 33 * W_c := by omega
      have h3 : 2 * (2 ^ h * (2 * L_in + 1)) + 1 + 2 ^ h * (2 * (h + 2 ^ r * (c.2.thr.length *
          (h + 1))) + 1) ≤ 70 * (2 ^ h * W_c) := by
        have ha : 2 ^ h * (2 * L_in + 1) ≤ 17 * (2 ^ h * W_c) :=
          (Nat.mul_le_mul_left _ h1).trans_eq (by ring)
        have hb : 2 ^ h * (2 * (h + 2 ^ r * (c.2.thr.length * (h + 1))) + 1) ≤
            33 * (2 ^ h * W_c) := (Nat.mul_le_mul_left _ h2).trans_eq (by ring)
        have : 1 ≤ 2 ^ h * W_c := Nat.mul_pos h2h_pos hWc1; omega
      have hh_le : h ≤ 2 * W_c := by
        have : 2 ^ ℓ ≤ 2 ^ (3 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega); omega
      have h4 : 2 * (2 * h + 1 + L_in) + 1 ≤ 27 * (2 ^ h * W_c) := by
        have : W_c ≤ 2 ^ h * W_c := Nat.le_mul_of_pos_left _ h2h_pos
        have : 1 ≤ 2 ^ h * W_c := Nat.mul_pos h2h_pos hWc1; omega
      have h5 : 2 * (SymAnd.encSymAndInstance inst).length + 1 + 1 ≤
          (c_cLen + 1) * B_base ^ (C_c + 2) * (2 ^ h * W_c) := by
        have hB2 : 6 * B_base ^ (C_c + 1) ≤ B_base ^ (C_c + 2) := by
          calc 6 * B_base ^ (C_c + 1) ≤ B_base * B_base ^ (C_c + 1) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = B_base ^ (C_c + 2) := by rw [← pow_succ']
        have h6 : 2 * (3 * c_cLen * B_base ^ (C_c + 1) * W_c) ≤
            c_cLen * B_base ^ (C_c + 2) * (2 ^ h * W_c) := by
          calc _ = c_cLen * (6 * B_base ^ (C_c + 1)) * W_c := by ring
            _ ≤ c_cLen * B_base ^ (C_c + 2) * W_c :=
                Nat.mul_le_mul_right W_c (Nat.mul_le_mul_left c_cLen hB2)
            _ ≤ c_cLen * B_base ^ (C_c + 2) * (2 ^ h * W_c) :=
                Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h2h_pos)
        have h7 : 2 ≤ B_base ^ (C_c + 2) * (2 ^ h * W_c) :=
          (by omega : 2 ≤ B_base).trans ((Nat.le_self_pow (Nat.succ_ne_zero _) B_base).trans
            (Nat.le_mul_of_pos_right _ (Nat.mul_pos h2h_pos hWc1)))
        have h8 : (c_cLen + 1) * B_base ^ (C_c + 2) * (2 ^ h * W_c) =
            c_cLen * B_base ^ (C_c + 2) * (2 ^ h * W_c) + B_base ^ (C_c + 2) * (2 ^ h * W_c) := by
          ring
        have h9' : 2 * (SymAnd.encSymAndInstance inst).length ≤
            c_cLen * B_base ^ (C_c + 2) * (2 ^ h * W_c) :=
          (Nat.mul_le_mul_left 2 hcomp_len).trans h6
        omega
      have h9 : 97 ≤ B_base ^ (C_c + 2) := by
        have := Nat.le_self_pow (n := C_c + 2) (Nat.succ_ne_zero _) B_base; omega
      have h10 : 97 * (2 ^ h * W_c) ≤ B_base ^ (C_c + 2) * (2 ^ h * W_c) :=
        Nat.mul_le_mul_right _ h9
      have h11 : 2 * ((c_cLen + 2) * B_base ^ (C_c + 2)) * (2 ^ h * W_c) =
          (c_cLen + 1) * B_base ^ (C_c + 2) * (2 ^ h * W_c) +
          (c_cLen + 3) * B_base ^ (C_c + 2) * (2 ^ h * W_c) := by ring
      have h12 : B_base ^ (C_c + 2) * (2 ^ h * W_c) ≤
          (c_cLen + 3) * B_base ^ (C_c + 2) * (2 ^ h * W_c) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
      omega
    have hprod_t : (tabs.1.length + tabs.2.length + 1) * (inst.gates.length + 1) ≤
        ((c_cLen + 2) * B_base ^ (C_c + 2)) * (2 ^ h * W_c) := by
      rw [hLlen, hRlen]
      have h1 : 2 ^ h + 2 ^ h + 1 ≤ 3 * 2 ^ h := by omega
      have h2 : inst.gates.length + 1 ≤ (3 * c_cLen * B_base ^ (C_c + 1) + 1) * W_c := by
        rw [Nat.add_mul, one_mul]; omega
      have h3 : 3 * (3 * c_cLen * B_base ^ (C_c + 1) + 1) ≤
          (c_cLen + 2) * B_base ^ (C_c + 2) := by
        have hB2 : 9 * B_base ^ (C_c + 1) ≤ B_base ^ (C_c + 2) := by
          calc 9 * B_base ^ (C_c + 1) ≤ B_base * B_base ^ (C_c + 1) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = B_base ^ (C_c + 2) := by rw [← pow_succ']
        have h4 : 9 * c_cLen * B_base ^ (C_c + 1) ≤ c_cLen * B_base ^ (C_c + 2) := by
          calc _ = c_cLen * (9 * B_base ^ (C_c + 1)) := by ring
            _ ≤ c_cLen * B_base ^ (C_c + 2) := Nat.mul_le_mul_left _ hB2
        have h5 : 3 ≤ 2 * B_base ^ (C_c + 2) := by
          have := Nat.le_self_pow (n := C_c + 2) (Nat.succ_ne_zero _) B_base; omega
        have h6 : (c_cLen + 2) * B_base ^ (C_c + 2) =
            c_cLen * B_base ^ (C_c + 2) + 2 * B_base ^ (C_c + 2) := by ring
        have h3mul : 3 * (3 * c_cLen * B_base ^ (C_c + 1) + 1) =
            9 * c_cLen * B_base ^ (C_c + 1) + 3 := by ring
        omega
      calc _ ≤ (3 * 2 ^ h) * ((3 * c_cLen * B_base ^ (C_c + 1) + 1) * W_c) :=
            Nat.mul_le_mul h1 h2
        _ = 3 * (3 * c_cLen * B_base ^ (C_c + 1) + 1) * (2 ^ h * W_c) := by ring
        _ ≤ ((c_cLen + 2) * B_base ^ (C_c + 2)) * (2 ^ h * W_c) :=
            Nat.mul_le_mul_right _ h3
    have hsum : 2 * ((c_cLen + 2) * B_base ^ (C_c + 2)) * (2 ^ h * W_c) +
        ((c_cLen + 2) * B_base ^ (C_c + 2)) * (2 ^ h * W_c) =
        3 * ((c_cLen + 2) * B_base ^ (C_c + 2)) * (2 ^ h * W_c) := by ring
    dsimp only [mmIn] at henc_in
    omega
  have hpow_W : buildMMWidth mmIn ^ D_mm ≤
      (c_cLen + 2) ^ D_mm * B_base ^ ((C_c + 2) * D_mm) * W_c ^ D_mm := by
    calc _ ≤ ((c_cLen + 2) * B_base ^ (C_c + 2) * W_c) ^ D_mm := Nat.pow_le_pow_left hW_bd D_mm
      _ = (c_cLen + 2) ^ D_mm * B_base ^ ((C_c + 2) * D_mm) * W_c ^ D_mm := by
          rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul]
  have hWc_pow : W_c * W_c ^ D_mm ≤ W_all := by
    dsimp only [W_c, W_all]
    rw [← pow_succ', ← pow_mul]
    refine Nat.pow_le_pow_right (by decide) ?_
    calc E_c * (ℓ + 1) ^ K * (D_mm + 1) = ((D_mm + 1) * E_c) * (ℓ + 1) ^ K := by ring
      _ ≤ E_all * (ℓ + 1) ^ K := Nat.mul_le_mul_right _ (by
          have : (D_mm + 1) * E_c ≤ (D_mm + 2) * E_c := Nat.mul_le_mul_right E_c (by omega)
          omega)
  have hC_fac : 3 * ((c_cLen + 2) ^ (D_mm + 1) * B_base ^ ((C_c + 2) * (D_mm + 1))) ≤ C_env := by
    refine (Nat.mul_le_mul_left 3 (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
      (Nat.pow_le_pow_right hB1 (Nat.mul_le_mul_left _ (Nat.le_succ _))))).trans hCenv
  calc buildMMLen mmIn * buildMMWidth mmIn ^ D_mm
      ≤ (3 * ((c_cLen + 2) * B_base ^ (C_c + 2)) * (2 ^ h * W_c)) *
          ((c_cLen + 2) ^ D_mm * B_base ^ ((C_c + 2) * D_mm) * W_c ^ D_mm) :=
        Nat.mul_le_mul hL_bd hpow_W
    _ = 3 * (((c_cLen + 2) * (c_cLen + 2) ^ D_mm) *
          (B_base ^ (C_c + 2) * B_base ^ ((C_c + 2) * D_mm))) * (2 ^ h * (W_c * W_c ^ D_mm)) := by
        ring
    _ = 3 * ((c_cLen + 2) ^ (D_mm + 1) * B_base ^ ((C_c + 2) * (D_mm + 1))) *
          (2 ^ h * (W_c * W_c ^ D_mm)) := by
        rw [← pow_succ', ← pow_add, show (C_c + 2) + (C_c + 2) * D_mm = (C_c + 2) * (D_mm + 1) by
          ring]
    _ ≤ C_env * (2 ^ h * W_all) := Nat.mul_le_mul hC_fac (Nat.mul_le_mul_left _ hWc_pow)

/-- Pure-`ℕ` envelope for all `2 ^ h`-scale stages of the large-`n` `#(ACC⁰[m] ∘ THR)` pipeline. -/
private theorem accThrSharp_large_n_half_nat
    (d : ℕ) {m : ℕ} (hm : 0 < m) (K0 p_root : ℕ)
    (hK0 : K0 = 5 ^ ((d + 6) * (m + 2))) (hp_pos : 0 < p_root)
    (dg dlt C_sp C_c D_tab D_mm c_spLen c_cLen : ℕ)
    (c : Σ n, ACC0Thr.AccThrCircuit n 1)
    (hspLen : (SymAnd.encMultiOutACC0 (splitMultiLeafOf p_root c)).length ≤
      c_spLen *
        (((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 2 ^ splitR p_root c.1 + 1) ^ C_sp + 1))
    (hcLen :
      let sc := splitMultiLeafOf p_root c
      (encProd SymAnd.encSymAndInstance SymAnd.encSymCountParam
        (SymAnd.compileMultiSumFixed (d + 6) m sc)).length ≤
      c_cLen * (((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 2 ^ splitR p_root c.1 + 1) ^ C_sp +
        ((SymAnd.encMultiOutACC0 sc).length + 1) ^ C_c *
          2 ^ (C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^
            (K0 + 1)) + 1))
    (hL_le : (ACC0Thr.AccThrCircuit.encAccThr 1 c).length ≤ 2 ^ (Nat.nthRoot p_root c.1 + 1))
    (hn0_guard :
      9 * ((2 * (48 * ((m + 1) ^ 2 + 2))) ^ K0 * (Nat.nthRoot p_root c.1 + 1) ^ K0) + 18 ≤
        splitH p_root c.1) :
    let K := K0 + 1
    let E_c := C_c * (3 * C_sp + 16 ^ K + 6) + 3 * (dg + dlt + C_sp + D_tab + 4)
    let E_all := (D_mm + 2) * E_c + 6
    let C_env := 200 * (c_cLen + 2) ^ (D_mm + 2) *
      ((2 * c_spLen + 2) * 8 ^ (C_sp + dg + dlt + D_tab + 2)) ^ ((C_c + 2) * (D_mm + 2)) + 200
    let L := (ACC0Thr.AccThrCircuit.encAccThr 1 c).length
    let ℓ := Nat.nthRoot p_root c.1
    let h := splitH p_root c.1
    let r := splitR p_root c.1
    let sc := splitMultiLeafOf p_root c
    let comp := SymAnd.compileMultiSumFixed (d + 6) m sc
    let tabs := buildLeafTablesFast h r c.2.thr
    let L_in := h + c.2.thr.length * (h + 1)
    let mmIn : BuildMMInput := ((h, L_in), (comp.1, tabs))
    Nat.log 2 (sc.numInputs + sc.circuit.size) + Nat.log 2 (sc.numOutputs + 1) + 4 ≤
      16 * (ℓ + 1) ∧
    (4 * comp.1.gates.length) ^ 9 ≤ 2 ^ h ∧
    (L + 1) ^ dg + (L + 1) ^ dlt + (L + 2 ^ r + 1) ^ C_sp +
      ((SymAnd.encMultiOutACC0 sc).length + 1) ^ C_c *
        2 ^ (C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^ K) +
      2 ^ h * (L + 2 ^ r + 1) ^ D_tab + buildMMLen mmIn * buildMMWidth mmIn ^ D_mm ≤
      6 * (C_env * (2 ^ h * 2 ^ (E_all * (ℓ + 1) ^ K))) := by
  intro K E_c E_all C_env L ℓ h r sc comp tabs L_in mmIn
  have hK2 : 2 ≤ K := by
    have : 1 ≤ K0 := by rw [hK0]; exact Nat.one_le_pow _ _ (by decide)
    dsimp only [K]; omega
  obtain ⟨_, hr_le, _, _⟩ := splitR_bounds hp_pos c.1
  have h2ℓ_pos : 1 ≤ 2 ^ ℓ := Nat.two_pow_pos ℓ
  have h2h_pos : 1 ≤ 2 ^ h := Nat.two_pow_pos h
  have h2r_pos : 1 ≤ 2 ^ r := Nat.two_pow_pos r
  have hL_2ℓ : L ≤ 2 * 2 ^ ℓ := by
    have h1 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ']
    have h2 : L ≤ 2 ^ (ℓ + 1) := hL_le
    omega
  have h2r_2ℓ : 2 ^ r ≤ 2 * 2 ^ ℓ :=
    (Nat.pow_le_pow_right (by decide) hr_le).trans_eq (by rw [pow_succ'])
  have hL2r : L + 2 ^ r + 1 ≤ 5 * 2 ^ ℓ := by omega
  have hℓ_powK : ℓ ≤ (ℓ + 1) ^ K :=
    (Nat.le_succ ℓ).trans (Nat.le_self_pow (by omega) (ℓ + 1))
  obtain ⟨hsc1, hscM, hsc2⟩ := splitMultiLeafOf_size_bounds p_root hp_pos c
  change sc.numInputs ≤ 4 * 2 ^ r * (L + 1) ^ 2 at hsc1
  change sc.numOutputs = 2 ^ r at hscM
  change sc.circuit.size ≤ 20 * 2 ^ r * (L + 1) ^ 2 at hsc2
  have hsc_sum : sc.numInputs + sc.numOutputs + sc.circuit.size + 2 < 2 ^ (3 * ℓ + 10) := by
    have hL1_sq : (L + 1) ^ 2 ≤ 9 * (2 ^ ℓ) ^ 2 := by
      calc (L + 1) ^ 2 ≤ (3 * 2 ^ ℓ) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = _ := by ring
    have hpow3 : 2 ^ (3 * ℓ + 10) = 1024 * (2 ^ ℓ * (2 ^ ℓ) ^ 2) := by
      rw [pow_add, Nat.mul_comm 3 ℓ, pow_mul]; ring
    have hmul : 28 * 2 ^ r * (L + 1) ^ 2 ≤ 504 * (2 ^ ℓ * (2 ^ ℓ) ^ 2) := by
      calc _ ≤ 28 * (2 * 2 ^ ℓ) * (9 * (2 ^ ℓ) ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 28 h2r_2ℓ) hL1_sq
        _ = _ := by ring
    have hpos3 : 1 ≤ 2 ^ ℓ * (2 ^ ℓ) ^ 2 := Nat.mul_pos h2ℓ_pos (Nat.pow_pos h2ℓ_pos)
    have hL1sq_pos : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)
    have h1 : 2 ^ r ≤ 2 ^ r * (L + 1) ^ 2 := Nat.le_mul_of_pos_right _ hL1sq_pos
    have h2 : 1 ≤ 2 ^ r * (L + 1) ^ 2 := Nat.mul_pos h2r_pos hL1sq_pos
    have h28 : 4 * 2 ^ r * (L + 1) ^ 2 + 20 * 2 ^ r * (L + 1) ^ 2 + 4 * (2 ^ r * (L + 1) ^ 2) =
        28 * 2 ^ r * (L + 1) ^ 2 := by ring
    omega
  have hlog_sc : Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2 ≤
      16 * (ℓ + 1) := by
    have h1 : Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) < 3 * ℓ + 10 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by omega)).2 hsc_sum
    omega
  have hℓm_le :
      Nat.log 2 (sc.numInputs + sc.circuit.size) + Nat.log 2 (sc.numOutputs + 1) + 4 ≤
        16 * (ℓ + 1) := by
    have h1 : Nat.log 2 (sc.numInputs + sc.circuit.size) ≤
        Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) :=
      Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (sc.numOutputs + 1) ≤ r + 1 := by
      rw [hscM]
      have hlt2 : 2 ^ r + 1 < 2 ^ (r + 2) := by rw [pow_add]; omega
      exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).2 hlt2)
    have h3 : Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) < 3 * ℓ + 10 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by omega)).2 hsc_sum
    omega
  have hcb := SymAnd.compileMultiSumFixed_bounds (d + 6) hm sc
  dsimp only at hcb
  obtain ⟨_, _, hcomp_len, _, _, _⟩ := hcb
  let B₀c : ℕ := 48 * ((m + 1) ^ 2 + 2)
  have hD_guard : (4 * comp.1.gates.length) ^ 9 ≤ 2 ^ h := by
    set ℓ_m := Nat.log 2 (sc.numInputs + sc.circuit.size) + Nat.log 2 (sc.numOutputs + 1) + 3
    set B₀ := 3 * ((m + 1) ^ 2 + ℓ_m + 1)
    have hB₀_le : B₀ ≤ B₀c * (ℓ + 1) := by
      have hm2 : (m + 1) ^ 2 ≤ (m + 1) ^ 2 * (ℓ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos ℓ)
      have hℓm' : ℓ_m + 1 ≤ 16 * (ℓ + 1) := hℓm_le
      dsimp only [B₀, B₀c]; nlinarith only [hℓm', hm2]
    have h9E : 9 * (2 * B₀) ^ K0 + 18 ≤ h := by
      have h1 : (2 * B₀) ^ K0 ≤ (2 * B₀c) ^ K0 * (ℓ + 1) ^ K0 :=
        (Nat.pow_le_pow_left (by nlinarith only [hB₀_le] : 2 * B₀ ≤ 2 * B₀c * (ℓ + 1))
          K0).trans_eq (Nat.mul_pow _ _ _)
      have h2 := Nat.mul_le_mul_left 9 h1
      dsimp only [B₀c, ℓ] at h2
      omega
    rw [← hK0] at hcomp_len
    calc (4 * comp.1.gates.length) ^ 9
        ≤ (2 ^ 2 * 2 ^ (2 * B₀) ^ K0) ^ 9 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hcomp_len) 9
      _ = 2 ^ (9 * (2 * B₀) ^ K0 + 18) := by rw [← pow_add, ← pow_mul]; congr 1; ring
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) h9E
  set W_c := 2 ^ (E_c * (ℓ + 1) ^ K)
  set W_all := 2 ^ (E_all * (ℓ + 1) ^ K)
  have hW_c_pos : 1 ≤ W_c := Nat.two_pow_pos _
  set B_base := (2 * c_spLen + 2) * 8 ^ (C_sp + dg + dlt + D_tab + 2)
  have hB128 : 128 ≤ B_base := by
    have h8 : 64 ≤ 8 ^ (C_sp + dg + dlt + D_tab + 2) :=
      (by decide : 64 ≤ 8 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact (by decide : 128 ≤ 2 * 64).trans (Nat.mul_le_mul (by omega) h8)
  have hbase_ge1 : 1 ≤ B_base := by omega
  have hpow_sp : ∀ k ≤ C_sp + dg + dlt + D_tab + 2,
      (L + 2 ^ r + 1) ^ k ≤ B_base * W_c := fun k hk => by
    have h1 := pow_le_pow_mul_two_pow_acc hL2r k
    have h2 : 5 ^ k ≤ B_base :=
      ((Nat.pow_le_pow_left (by decide : 5 ≤ 8) k).trans
        (Nat.pow_le_pow_right (by decide) hk)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h3 : k * ℓ ≤ E_c * (ℓ + 1) ^ K :=
      Nat.mul_le_mul (by dsimp only [E_c]; omega) hℓ_powK
    exact h1.trans (Nat.mul_le_mul h2 (Nat.pow_le_pow_right (by decide) h3))
  have hT_g : (L + 1) ^ dg ≤ B_base * W_c :=
    (Nat.pow_le_pow_left (by omega) dg).trans (hpow_sp dg (by omega))
  have hT_lt : (L + 1) ^ dlt ≤ B_base * W_c :=
    (Nat.pow_le_pow_left (by omega) dlt).trans (hpow_sp dlt (by omega))
  have hT_sp0 : (L + 2 ^ r + 1) ^ C_sp ≤ B_base * W_c := hpow_sp C_sp (by omega)
  have hT_tab : 2 ^ h * (L + 2 ^ r + 1) ^ D_tab ≤ 2 ^ h * (B_base * W_c) :=
    Nat.mul_le_mul_left _ (hpow_sp D_tab (by omega))
  have hsc_len : (SymAnd.encMultiOutACC0 sc).length + 1 ≤ B_base * 2 ^ (C_sp * ℓ) := by
    have h2 := pow_le_pow_mul_two_pow_acc hL2r C_sp
    have h5 : 5 ^ C_sp ≤ 8 ^ (C_sp + dg + dlt + D_tab + 2) :=
      (Nat.pow_le_pow_left (by decide : 5 ≤ 8) C_sp).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hpos : 1 ≤ 8 ^ (C_sp + dg + dlt + D_tab + 2) * 2 ^ (C_sp * ℓ) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
    have h3 : (L + 2 ^ r + 1) ^ C_sp + 1 ≤
        2 * (8 ^ (C_sp + dg + dlt + D_tab + 2) * 2 ^ (C_sp * ℓ)) := by
      have := h2.trans (Nat.mul_le_mul_right _ h5); omega
    have h4 := hspLen.trans (Nat.mul_le_mul_left c_spLen h3)
    have hsp_b : B_base * 2 ^ (C_sp * ℓ) =
        (2 * c_spLen + 2) * (8 ^ (C_sp + dg + dlt + D_tab + 2) * 2 ^ (C_sp * ℓ)) := by
      dsimp only [B_base]; ring
    nlinarith only [h4, hpos, hsp_b]
  have hT_comp : ((SymAnd.encMultiOutACC0 sc).length + 1) ^ C_c *
      2 ^ (C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^ K) ≤
      B_base ^ C_c * W_c := by
    have hlog_p : (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^ K ≤
        16 ^ K * (ℓ + 1) ^ K :=
      (Nat.pow_le_pow_left hlog_sc K).trans_eq (Nat.mul_pow _ _ _)
    have hexp : C_c * (C_sp * ℓ) +
        C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^ K ≤
        E_c * (ℓ + 1) ^ K := by
      have h1 : C_c * (C_sp * ℓ) ≤ C_c * (3 * C_sp) * (ℓ + 1) ^ K := by
        calc C_c * (C_sp * ℓ) = C_c * C_sp * ℓ := by ring
          _ ≤ C_c * C_sp * (ℓ + 1) ^ K := Nat.mul_le_mul_left _ hℓ_powK
          _ ≤ C_c * (3 * C_sp) * (ℓ + 1) ^ K :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_c (by omega))
      have h2 : C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^ K ≤
          C_c * 16 ^ K * (ℓ + 1) ^ K := (Nat.mul_le_mul_left C_c hlog_p).trans_eq (by ring)
      have hE : C_c * (3 * C_sp) + C_c * 16 ^ K ≤ E_c := by
        calc C_c * (3 * C_sp) + C_c * 16 ^ K = C_c * (3 * C_sp + 16 ^ K) := by ring
          _ ≤ C_c * (3 * C_sp + 16 ^ K + 6) := Nat.mul_le_mul_left C_c (by omega)
          _ ≤ E_c := by dsimp only [E_c]; omega
      have h3 := Nat.mul_le_mul_right ((ℓ + 1) ^ K) hE
      have hdist : (C_c * (3 * C_sp) + C_c * 16 ^ K) * (ℓ + 1) ^ K =
          C_c * (3 * C_sp) * (ℓ + 1) ^ K + C_c * 16 ^ K * (ℓ + 1) ^ K := by ring
      omega
    calc _ ≤ (B_base ^ C_c * 2 ^ (C_c * (C_sp * ℓ))) *
          2 ^ (C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^ K) :=
          Nat.mul_le_mul_right _ (pow_le_pow_mul_two_pow_acc hsc_len C_c)
      _ = B_base ^ C_c * 2 ^ (C_c * (C_sp * ℓ) +
          C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^ K) := by
          rw [Nat.mul_assoc, ← pow_add 2]
      _ ≤ B_base ^ C_c * W_c :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
  have hcomp_len_enc : (SymAnd.encSymAndInstance comp.1).length ≤
      3 * c_cLen * B_base ^ (C_c + 1) * W_c := by
    have h1 : (SymAnd.encSymAndInstance comp.1).length ≤
        (encProd SymAnd.encSymAndInstance SymAnd.encSymCountParam comp).length := by
      rw [length_encProd]; omega
    have hB_pow : B_base ≤ B_base ^ (C_c + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) B_base
    have hB_c : B_base ^ C_c ≤ B_base ^ (C_c + 1) :=
      Nat.pow_le_pow_right hbase_ge1 (Nat.le_succ _)
    have hpos : 1 ≤ B_base ^ (C_c + 1) * W_c :=
      Nat.mul_pos (Nat.one_le_pow _ _ hbase_ge1) hW_c_pos
    have hsum : (L + 2 ^ r + 1) ^ C_sp +
        ((SymAnd.encMultiOutACC0 sc).length + 1) ^ C_c *
          2 ^ (C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^ K) +
        1 ≤ 3 * (B_base ^ (C_c + 1) * W_c) := by
      have ha := hT_sp0.trans (Nat.mul_le_mul_right W_c hB_pow)
      have hb := hT_comp.trans (Nat.mul_le_mul_right W_c hB_c)
      omega
    exact (h1.trans hcLen).trans ((Nat.mul_le_mul_left c_cLen hsum).trans_eq (by ring))
  have hT_mmB : buildMMLen mmIn * buildMMWidth mmIn ^ D_mm ≤ C_env * (2 ^ h * W_all) :=
    accThr_mmBuild_bound p_root K E_c E_all D_mm c_cLen C_c B_base C_env hp_pos hK2 hB128
      (by dsimp only [E_c]; omega)
      (by dsimp only [E_all]; exact le_rfl)
      (by
        dsimp only [C_env]
        have h3_200 : 3 * ((c_cLen + 2) ^ (D_mm + 2) * B_base ^ ((C_c + 2) * (D_mm + 2))) ≤
            200 * (c_cLen + 2) ^ (D_mm + 2) * B_base ^ ((C_c + 2) * (D_mm + 2)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
        exact h3_200.trans (Nat.le_add_right _ 200))
      c comp.1 hL_le hcomp_len_enc
  have hWc_le : W_c ≤ W_all :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
      (by
        have h1 : E_c ≤ (D_mm + 2) * E_c := Nat.le_mul_of_pos_left E_c (by omega)
        dsimp only [E_all]; omega))
  have hB_le_C : B_base ^ C_c ≤ C_env := by
    have h1 : B_base ^ C_c ≤ B_base ^ ((C_c + 2) * (D_mm + 2)) :=
      Nat.pow_le_pow_right hbase_ge1
        ((by omega : C_c ≤ C_c + 2).trans (Nat.le_mul_of_pos_right _ (by omega)))
    have h2 : 1 ≤ 200 * (c_cLen + 2) ^ (D_mm + 2) :=
      Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    exact (h1.trans (Nat.le_mul_of_pos_left _ h2)).trans (Nat.le_add_right _ 200)
  have hB1_le_C : B_base ≤ C_env :=
    (Nat.le_self_pow (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)) B_base).trans
      (by
        have h2 : 1 ≤ 200 * (c_cLen + 2) ^ (D_mm + 2) :=
          Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
        exact (Nat.le_mul_of_pos_left _ h2).trans (Nat.le_add_right _ 200))
  refine ⟨hℓm_le, hD_guard, ?_⟩
  have hBW : B_base * W_c ≤ C_env * (2 ^ h * W_all) :=
    (Nat.mul_le_mul hB1_le_C hWc_le).trans
      (Nat.mul_le_mul_left C_env (Nat.le_mul_of_pos_left _ h2h_pos))
  have hBcW : B_base ^ C_c * W_c ≤ C_env * (2 ^ h * W_all) :=
    (Nat.mul_le_mul hB_le_C hWc_le).trans
      (Nat.mul_le_mul_left C_env (Nat.le_mul_of_pos_left _ h2h_pos))
  have htabW : 2 ^ h * (B_base * W_c) ≤ C_env * (2 ^ h * W_all) := by
    calc _ = B_base * (2 ^ h * W_c) := by ring
      _ ≤ C_env * (2 ^ h * W_all) := Nat.mul_le_mul hB1_le_C (Nat.mul_le_mul_left _ hWc_le)
  omega

/-- Pure-`ℕ` envelope for the `2 ^ (n - ℓ) * (n + 1) ^ D_poly` stages (`T_mm` + stream sum). -/
private theorem accThrSharp_large_n_poly_nat
    {T_mm : RectMatMulInput → ℕ} {c_mm : ℕ}
    (hbound_mm : ∀ I, I.A.length = I.N * I.D → I.B.length = I.D * I.N →
      (4 * I.D) ^ 9 ≤ I.N →
      T_mm I ≤ c_mm * (I.N ^ 2 + 1) *
        (Nat.log 2 (I.N + 2) + maxEntryBits I + 1) ^ c_mm)
    (d : ℕ) {m : ℕ} (hm : 0 < m) (K p_root d_out : ℕ)
    (hK : K = 5 ^ ((d + 6) * (m + 2)) + 1) (hp_pos : 0 < p_root)
    (c : Σ n, ACC0Thr.AccThrCircuit n 1)
    (hℓm_le :
      Nat.log 2 ((splitMultiLeafOf p_root c).numInputs + (splitMultiLeafOf p_root c).circuit.size) +
        Nat.log 2 ((splitMultiLeafOf p_root c).numOutputs + 1) + 4 ≤
        16 * (Nat.nthRoot p_root c.1 + 1))
    (hD_guard :
      (4 * (SymAnd.compileMultiSumFixed (d + 6) m (splitMultiLeafOf p_root c)).1.gates.length) ^ 9 ≤
        2 ^ splitH p_root c.1) :
    let B₀c := 48 * ((m + 1) ^ 2 + 2)
    let P_const := 160 + (d + 6) * (m + 2) * (2 * ((B₀c + 2) * (2 * B₀c) ^ K + 1) + 1) +
      ((2 * B₀c) ^ K + 1) + 32
    let D_poly := K * (d_out + 2) + c_mm + 2
    let n := c.1
    let ℓ := Nat.nthRoot p_root n
    let h := splitH p_root n
    let r := splitR p_root n
    let sc := splitMultiLeafOf p_root c
    let comp := SymAnd.compileMultiSumFixed (d + 6) m sc
    let tabs := buildLeafTablesFast h r c.2.thr
    let L_in := h + c.2.thr.length * (h + 1)
    let mmInst := buildRectMMInst h L_in comp.1 tabs.1 tabs.2
    T_mm mmInst ≤ c_mm * 4 * 5 ^ c_mm * (2 ^ (n - ℓ) * (n + 1) ^ D_poly) ∧
    (encSumIntQ ((comp.2, 2 ^ (2 * h)), (rectMatMul mmInst))).length +
      ((rectMatMul mmInst).length + 1) * ((SymAnd.encSymCountParam comp.2).length +
        (encNat (2 ^ (2 * h))).length + (rectMatMul mmInst).length.size +
        listMax (fun z => (encIntBin z).length) (rectMatMul mmInst) + 1) ^ d_out ≤
      20 * (P_const + 8) ^ (d_out + 2) * (2 ^ (n - ℓ) * (n + 1) ^ D_poly) := by
  intro B₀c P_const D_poly n ℓ h r sc comp tabs L_in mmInst
  have hℓ_le_n : ℓ ≤ n := nthRoot_le_self_acc hp_pos n
  obtain ⟨_, _, h2h_le, h2h_n⟩ := splitR_bounds hp_pos n
  have hK2 : 2 ≤ K := by
    have : 1 ≤ 5 ^ ((d + 6) * (m + 2)) := Nat.one_le_pow _ _ (by decide)
    omega
  have hcb := SymAnd.compileMultiSumFixed_bounds (d + 6) hm sc
  dsimp only at hcb
  obtain ⟨hcomp_n, hcomp_gates, hcomp_len, hcomp_bits, hcomp_mlen, hcomp_mods⟩ := hcb
  obtain ⟨hLlen, hRlen, hLrows, hRrows⟩ := buildLeafTablesFast_shape p_root c
  set R_in := h + 2 ^ r * (c.2.thr.length * (h + 1))
  have hsc_n : sc.numInputs = L_in + R_in := by
    have hC'_thr : (castAccThr (splitH_add_splitR p_root n).symm c.2).thr = c.2.thr :=
      castAccThr_thr _ _
    dsimp only [sc, splitMultiLeafOf, L_in, R_in, h, r, n]
    simp only [hC'_thr]
  rw [hsc_n] at hcomp_n hcomp_gates
  have hspec := buildRectMMInst_spec comp.1 hcomp_n
    (fun g hg => (hcomp_gates g hg).trans hcomp_n.symm) tabs.1 tabs.2
    hLlen hRlen hLrows hRrows
  obtain ⟨hdimN, hdimD, hXlen, hYlen, hmaxB, hprod_cell⟩ := hspec
  have h2h_pow : (2 ^ h) ^ 2 ≤ 2 ^ (n - ℓ) := by
    rw [← pow_mul, Nat.mul_comm h 2]; exact Nat.pow_le_pow_right (by decide) h2h_le
  constructor
  · have h1 := hbound_mm mmInst hXlen hYlen (by rw [hdimN, hdimD]; exact hD_guard)
    rw [hdimN] at h1
    change T_mm mmInst ≤ c_mm * ((2 ^ h) ^ 2 + 1) *
      (Nat.log 2 (2 ^ h + 2) + maxEntryBits mmInst + 1) ^ c_mm at h1
    have hmaxB' : maxEntryBits mmInst ≤ 1 := hmaxB
    have hlogN : Nat.log 2 (2 ^ h + 2) ≤ h + 2 := by
      have hlt2 : 2 ^ h + 2 < 2 ^ (h + 2) := by
        have : 2 ^ (h + 2) = 4 * 2 ^ h := by rw [pow_add]; ring
        have := Nat.two_pow_pos h; omega
      exact ((Nat.log_lt_iff_lt_pow (by decide) (Nat.succ_ne_zero _)).2 hlt2).le
    have hbase : Nat.log 2 (2 ^ h + 2) + maxEntryBits mmInst + 1 ≤ 5 * (n + 1) := by
      have : h ≤ n := by omega
      omega
    have hpow : (Nat.log 2 (2 ^ h + 2) + maxEntryBits mmInst + 1) ^ c_mm ≤
        5 ^ c_mm * (n + 1) ^ D_poly :=
      ((Nat.pow_le_pow_left hbase c_mm).trans_eq (Nat.mul_pow _ _ _)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n)
          (by dsimp only [D_poly]; omega)))
    have hN2 : (2 ^ h) ^ 2 + 1 ≤ 2 * 2 ^ (n - ℓ) := by
      have := Nat.two_pow_pos (n - ℓ); omega
    calc T_mm mmInst
        ≤ c_mm * (2 * 2 ^ (n - ℓ)) * (5 ^ c_mm * (n + 1) ^ D_poly) :=
          h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left c_mm hN2) hpow)
      _ = c_mm * 2 * 5 ^ c_mm * (2 ^ (n - ℓ) * (n + 1) ^ D_poly) := by ring
      _ ≤ c_mm * 4 * 5 ^ c_mm * (2 ^ (n - ℓ) * (n + 1) ^ D_poly) :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c_mm (by decide)))
  · set K0 := 5 ^ ((d + 6) * (m + 2))
    set ℓ_m := Nat.log 2 (sc.numInputs + sc.circuit.size) + Nat.log 2 (sc.numOutputs + 1) + 3
    set B₀ := 3 * ((m + 1) ^ 2 + ℓ_m + 1)
    have hℓm_le' : ℓ_m + 1 ≤ 16 * (ℓ + 1) := hℓm_le
    have hB0_n : B₀ ≤ B₀c * (n + 1) := by
      have h1 : ℓ + 1 ≤ n + 1 := Nat.add_le_add_right hℓ_le_n 1
      have h2 : (m + 1) ^ 2 ≤ (m + 1) ^ 2 * (ℓ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos ℓ)
      have h3 : B₀ ≤ B₀c * (ℓ + 1) := by dsimp only [B₀, B₀c]; nlinarith only [hℓm_le', h2]
      exact h3.trans (Nat.mul_le_mul_left B₀c h1)
    have hpoly_comp : (SymAnd.encSymCountParam comp.2).length +
        (encNat (2 ^ (2 * h))).length + (2 ^ h * 2 ^ h).size +
        comp.1.gates.length.size + 1 ≤ P_const * (n + 1) ^ K := by
      have h2B0_K : (2 * B₀) ^ K0 ≤ (2 * B₀c) ^ K * (n + 1) ^ K := by
        calc (2 * B₀) ^ K0 ≤ (2 * B₀c * (n + 1)) ^ K0 :=
              Nat.pow_le_pow_left (by nlinarith only [hB0_n]) K0
          _ = (2 * B₀c) ^ K0 * (n + 1) ^ K0 := Nat.mul_pow _ _ _
          _ ≤ (2 * B₀c) ^ K * (n + 1) ^ K :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by dsimp only [B₀c]; omega) (by omega))
                (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
      have hB02_le : B₀ + 2 ≤ (B₀c + 2) * (n + 1) := by
        have : (B₀c + 2) * (n + 1) = B₀c * (n + 1) + 2 * (n + 1) := by ring
        omega
      have hmod_sz : ∀ M ∈ comp.2.mods, M.size ≤ ((B₀c + 2) * (2 * B₀c) ^ K + 1) * (n + 1) ^ K := by
        intro M hM
        have hMle := hcomp_mods M hM
        have hsz : M.size ≤ (B₀ + 2) * (2 * B₀) ^ K0 + 1 :=
          Nat.size_le.2 (hMle.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
        have hprod : (B₀ + 2) * (2 * B₀) ^ K0 ≤ (B₀c + 2) * (2 * B₀c) ^ K * (n + 1) ^ K := by
          have h1 : (2 * B₀) ^ K0 ≤ (2 * B₀c) ^ K0 * (n + 1) ^ K0 :=
            (Nat.pow_le_pow_left (by nlinarith only [hB0_n]) K0).trans_eq (Nat.mul_pow _ _ _)
          calc (B₀ + 2) * (2 * B₀) ^ K0
              ≤ ((B₀c + 2) * (n + 1)) * ((2 * B₀c) ^ K0 * (n + 1) ^ K0) :=
                Nat.mul_le_mul hB02_le h1
            _ = (B₀c + 2) * (2 * B₀c) ^ K0 * (n + 1) ^ K := by
                rw [hK, pow_succ']; ring
            _ ≤ (B₀c + 2) * (2 * B₀c) ^ K * (n + 1) ^ K :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
                  (Nat.pow_le_pow_right (by dsimp only [B₀c]; omega) (by omega)))
        have h1nK : 1 ≤ (n + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos n)
        have hdist : ((B₀c + 2) * (2 * B₀c) ^ K + 1) * (n + 1) ^ K =
            (B₀c + 2) * (2 * B₀c) ^ K * (n + 1) ^ K + (n + 1) ^ K := by ring
        omega
      have hp_len : (SymAnd.encSymCountParam comp.2).length ≤
          2 * comp.2.seedBits + comp.2.mods.length *
            (2 * (((B₀c + 2) * (2 * B₀c) ^ K + 1) * (n + 1) ^ K) + 1) + 1 :=
        length_encSymCountParam_le_acc comp.2 hmod_sz
      have hbits_le : 2 * comp.2.seedBits ≤ 64 * (n + 1) ^ K := by
        have h1 : comp.2.seedBits = 2 * ℓ_m + 2 := hcomp_bits
        have h2 : n + 1 ≤ (n + 1) ^ K := Nat.le_self_pow (by omega) _
        have h3 : ℓ + 1 ≤ n + 1 := Nat.add_le_add_right hℓ_le_n 1
        omega
      have hmods_le : comp.2.mods.length *
          (2 * (((B₀c + 2) * (2 * B₀c) ^ K + 1) * (n + 1) ^ K) + 1) ≤
          (d + 6) * (m + 2) * (2 * ((B₀c + 2) * (2 * B₀c) ^ K + 1) + 1) * (n + 1) ^ K := by
        have h1nK : 1 ≤ (n + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos n)
        have hinner : 2 * (((B₀c + 2) * (2 * B₀c) ^ K + 1) * (n + 1) ^ K) + 1 ≤
            (2 * ((B₀c + 2) * (2 * B₀c) ^ K + 1) + 1) * (n + 1) ^ K := by
          have : (2 * ((B₀c + 2) * (2 * B₀c) ^ K + 1) + 1) * (n + 1) ^ K =
              2 * (((B₀c + 2) * (2 * B₀c) ^ K + 1) * (n + 1) ^ K) + (n + 1) ^ K := by ring
          omega
        exact (Nat.mul_le_mul hcomp_mlen hinner).trans_eq (by ring)
      have hgates_sz : comp.1.gates.length.size ≤ ((2 * B₀c) ^ K + 1) * (n + 1) ^ K := by
        have h1 : comp.1.gates.length.size ≤ (2 * B₀) ^ K0 + 1 :=
          Nat.size_le.2 (hcomp_len.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
        have h1nK : 1 ≤ (n + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos n)
        have hdist : ((2 * B₀c) ^ K + 1) * (n + 1) ^ K =
            (2 * B₀c) ^ K * (n + 1) ^ K + (n + 1) ^ K := by ring
        omega
      have h2h_enc : (encNat (2 ^ (2 * h))).length ≤ 2 * (n + 1) ^ K := by
        rw [length_encNat_eq_size]
        have h1 : (2 ^ (2 * h)).size ≤ 2 * h + 1 :=
          Nat.size_le.2 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
        have h2 : n + 1 ≤ (n + 1) ^ K := Nat.le_self_pow (by omega) _
        omega
      have hprod_sz : (2 ^ h * 2 ^ h).size ≤ 2 * (n + 1) ^ K := by
        rw [← pow_add, ← two_mul]
        have h1 : (2 ^ (2 * h)).size ≤ 2 * h + 1 :=
          Nat.size_le.2 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
        have h2 : n + 1 ≤ (n + 1) ^ K := Nat.le_self_pow (by omega) _
        omega
      have h1nK : 1 ≤ (n + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hPdist : P_const * (n + 1) ^ K =
          160 * (n + 1) ^ K +
          (d + 6) * (m + 2) * (2 * ((B₀c + 2) * (2 * B₀c) ^ K + 1) + 1) * (n + 1) ^ K +
          ((2 * B₀c) ^ K + 1) * (n + 1) ^ K + 32 * (n + 1) ^ K := by
        dsimp only [P_const]; ring
      omega
    have hprod_len : (rectMatMul mmInst).length = 2 ^ h * 2 ^ h := by
      simp [length_rectMatMul, mmInst, buildRectMMInst]
    have hprod_entry : ∀ z ∈ (rectMatMul mmInst),
        (encIntBin z).length ≤ comp.1.gates.length.size + 1 := by
      intro z hz
      rw [List.mem_iff_getElem] at hz
      obtain ⟨idx, hidx, rfl⟩ := hz
      have hidx' : idx < 2 ^ h * 2 ^ h := by rwa [← hprod_len]
      have hx : idx / 2 ^ h < 2 ^ h := Nat.div_lt_of_lt_mul hidx'
      have hy : idx % 2 ^ h < 2 ^ h := Nat.mod_lt idx (Nat.two_pow_pos h)
      have hdm : idx / 2 ^ h * 2 ^ h + idx % 2 ^ h = idx := by
        rw [mul_comm]; exact Nat.div_add_mod idx (2 ^ h)
      have hget := hprod_cell ⟨idx / 2 ^ h, hx⟩ ⟨idx % 2 ^ h, hy⟩ (fun _ => false)
      rw [hdm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hget
      rw [hget, length_encIntBin, Int.natAbs_natCast]
      have hcnt_le := (comp.1.toSymAnd (fun _ => false)).count_le_size
        (hcomp_n.symm ▸ Fin.append (bitsToBS L_in (tabs.1[idx / 2 ^ h]'(hLlen.symm ▸ hx)))
          (bitsToBS R_in (tabs.2[idx % 2 ^ h]'(hRlen.symm ▸ hy))))
      have hcnt_le' : (comp.1.toSymAnd (fun _ => false)).count
          (hcomp_n.symm ▸ Fin.append (bitsToBS L_in (tabs.1[idx / 2 ^ h]'(hLlen.symm ▸ hx)))
            (bitsToBS R_in (tabs.2[idx % 2 ^ h]'(hRlen.symm ▸ hy)))) ≤ comp.1.gates.length := by
        simpa [SymAnd.size, SymAnd.SymAndInstance.toSymAnd] using hcnt_le
      exact Nat.add_le_add_right (Nat.size_le_size hcnt_le') 1
    have hmax_z : listMax (fun z => (encIntBin z).length) (rectMatMul mmInst) ≤
        comp.1.gates.length.size + 1 := listMax_le hprod_entry
    have h1_nK : 1 ≤ (n + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hP_sp : (P_const + 8) * (n + 1) ^ K = P_const * (n + 1) ^ K + 8 * (n + 1) ^ K :=
      Nat.add_mul _ _ _
    have hP_le : (SymAnd.encSymCountParam comp.2).length + (encNat (2 ^ (2 * h))).length +
        (rectMatMul mmInst).length.size +
          listMax (fun z => (encIntBin z).length) (rectMatMul mmInst) + 1 ≤
        (P_const + 8) * (n + 1) ^ K := by
      rw [hprod_len]; omega
    have hlen_p : (rectMatMul mmInst).length + 1 ≤ 2 * 2 ^ (n - ℓ) := by
      rw [hprod_len, ← sq]; have := Nat.two_pow_pos (n - ℓ); omega
    have hKd_le : K * d_out ≤ D_poly := by
      dsimp only [D_poly]; exact (Nat.mul_le_mul_left K (by omega : d_out ≤ d_out + 2)).trans
        (by omega)
    have hK_le : K ≤ D_poly := by
      dsimp only [D_poly]; exact (Nat.le_mul_of_pos_right K (by omega : 0 < d_out + 2)).trans
        (by omega)
    have hterm2 : ((rectMatMul mmInst).length + 1) * ((SymAnd.encSymCountParam comp.2).length +
        (encNat (2 ^ (2 * h))).length + (rectMatMul mmInst).length.size +
        listMax (fun z => (encIntBin z).length) (rectMatMul mmInst) + 1) ^ d_out ≤
        2 * (P_const + 8) ^ (d_out + 2) * (2 ^ (n - ℓ) * (n + 1) ^ D_poly) := by
      calc _ ≤ (2 * 2 ^ (n - ℓ)) * ((P_const + 8) * (n + 1) ^ K) ^ d_out :=
            Nat.mul_le_mul hlen_p (Nat.pow_le_pow_left hP_le d_out)
        _ = 2 * (P_const + 8) ^ d_out * (2 ^ (n - ℓ) * (n + 1) ^ (K * d_out)) := by
            rw [Nat.mul_pow, ← pow_mul]
            rw [Nat.mul_assoc 2, Nat.mul_left_comm (2 ^ (n - ℓ)), ← Nat.mul_assoc 2]
        _ ≤ 2 * (P_const + 8) ^ (d_out + 2) * (2 ^ (n - ℓ) * (n + 1) ^ D_poly) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega)))
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) hKd_le))
    have hterm1 : (encSumIntQ ((comp.2, 2 ^ (2 * h)), (rectMatMul mmInst))).length ≤
        16 * (P_const + 8) ^ (d_out + 2) * (2 ^ (n - ℓ) * (n + 1) ^ D_poly) := by
      dsimp only [encSumIntQ]
      rw [length_encProd, length_encProd]; dsimp only
      have hlist := length_encList_le encIntBin (rectMatMul mmInst) hprod_entry
      have h1 : 2 * (comp.1.gates.length.size + 1) + 1 ≤ 3 * ((P_const + 8) * (n + 1) ^ K) := by
        omega
      have h2 : (rectMatMul mmInst).length * (2 * (comp.1.gates.length.size + 1) + 1) ≤
          3 * (P_const + 8) * (2 ^ (n - ℓ) * (n + 1) ^ K) := by
        rw [hprod_len, ← sq]
        calc _ ≤ 2 ^ (n - ℓ) * (3 * ((P_const + 8) * (n + 1) ^ K)) := Nat.mul_le_mul h2h_pow h1
          _ = 3 * (P_const + 8) * (2 ^ (n - ℓ) * (n + 1) ^ K) := by
              rw [← Nat.mul_assoc 3, Nat.mul_left_comm (2 ^ (n - ℓ))]
      have h3 : (P_const + 8) ≤ (P_const + 8) ^ (d_out + 2) := Nat.le_self_pow (by omega) _
      have h4 : (n + 1) ^ K ≤ (n + 1) ^ D_poly :=
        Nat.pow_le_pow_right (Nat.succ_pos n) hK_le
      have h5 : 2 * (2 * (SymAnd.encSymCountParam comp.2).length + 1 +
          (encNat (2 ^ (2 * h))).length) + 1 ≤
          8 * (P_const + 8) ^ (d_out + 2) * (2 ^ (n - ℓ) * (n + 1) ^ D_poly) := by
        have h6 : 2 * (2 * (SymAnd.encSymCountParam comp.2).length + 1 +
            (encNat (2 ^ (2 * h))).length) + 1 ≤ 8 * ((P_const + 8) * (n + 1) ^ K) := by omega
        exact (h6.trans (Nat.mul_le_mul_left 8
          (Nat.mul_le_mul h3 (h4.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))))).trans_eq
            (Nat.mul_assoc 8 _ _).symm
      have h8 := (hlist.trans h2).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h3)
        (Nat.mul_le_mul_left _ h4))
      set Q_r := (P_const + 8) ^ (d_out + 2) * (2 ^ (n - ℓ) * (n + 1) ^ D_poly)
      have h5' : 2 * (2 * (SymAnd.encSymCountParam comp.2).length + 1 +
          (encNat (2 ^ (2 * h))).length) + 1 ≤ 8 * Q_r := by
        simpa only [Nat.mul_assoc, Q_r] using h5
      have h8' : (encList encIntBin (rectMatMul mmInst)).length ≤ 3 * Q_r := by
        simpa only [Nat.mul_assoc, Q_r] using h8
      rw [Nat.mul_assoc 16]; change _ ≤ 16 * Q_r; omega
    set Q_r := (P_const + 8) ^ (d_out + 2) * (2 ^ (n - ℓ) * (n + 1) ^ D_poly)
    have ht1' : (encSumIntQ ((comp.2, 2 ^ (2 * h)), (rectMatMul mmInst))).length ≤ 16 * Q_r := by
      simpa only [Nat.mul_assoc, Q_r] using hterm1
    have ht2' : ((rectMatMul mmInst).length + 1) * ((SymAnd.encSymCountParam comp.2).length +
        (encNat (2 ^ (2 * h))).length + (rectMatMul mmInst).length.size +
        listMax (fun z => (encIntBin z).length) (rectMatMul mmInst) + 1) ^ d_out ≤ 2 * Q_r := by
      simpa only [Nat.mul_assoc, Q_r] using hterm2
    rw [Nat.mul_assoc 20]; change _ ≤ 20 * Q_r; omega

/-- **Unconditional exact `#(ACC⁰[m] ∘ THR)-SAT` theorem** (after [Williams2014Thr]
and [BeigelTarui1994]): for every fixed top depth `d_tot` and modulus
`m > 0`, there exist `0 < ε < δ < 1`, `c₀ > 0`, and a native `MultiTapeTM` algorithm computing the
exact count `c.2.satCount m` in deterministic time and space `O(2 ^ (n - c₀ * n ^ δ))` on all
`ACC0Thr.AccThrCircuit`s of top depth `≤ d_tot` and encoding length `≤ 2 ^ (n ^ ε)`. -/
theorem exists_acc0Thr_sharpSatCounter :
    ∀ (d_tot m : ℕ), 0 < m →
      ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∃ (countSAT : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ)
          (T : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ),
          ComputableInO countSAT (ACC0Thr.AccThrCircuit.encAccThr 1) encNat T T ∧
          (∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            countSAT c = c.2.satCount m) ∧
          ∃ M : ℕ, ∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M := by
  let mul := rectMatMul
  have hmul : ∀ I, mul I = rectMatMul I := fun _ => rfl
  obtain ⟨c_rmm, hcomp_mm⟩ := computableInO_rectMatMul
  let T_mm := rectMatMulTime c_rmm
  let c_mm : ℕ := max (3 * 12 ^ c_rmm) c_rmm
  have hbound_mm : ∀ I : RectMatMulInput,
      I.A.length = I.N * I.D → I.B.length = I.D * I.N →
      (4 * I.D) ^ 9 ≤ I.N →
      T_mm I ≤ c_mm * (I.N ^ 2 + 1) * (Nat.log 2 (I.N + 2) + maxEntryBits I + 1) ^ c_mm := by
    intro I hL hR hD
    have hreg := rectMatMulTime_le_of_regime c_rmm hD hL.le hR.le
    have hNsz : I.N.size ≤ Nat.log 2 (I.N + 2) + 1 := by
      have hlt : I.N < 2 ^ (Nat.log 2 (I.N + 2) + 1) :=
        (Nat.lt_succ_self I.N).trans ((Nat.lt_succ_self _).trans
          (Nat.lt_pow_succ_log_self one_lt_two (I.N + 2)))
      exact Nat.size_le.2 hlt
    set W := Nat.log 2 (I.N + 2) + maxEntryBits I + 1
    have hWbase : I.N.size + maxEntryBits I + 1 ≤ 2 * W := by dsimp only [W]; omega
    have hWpow : (I.N.size + maxEntryBits I + 1) ^ c_rmm ≤ 2 ^ c_rmm * W ^ c_mm :=
      ((Nat.pow_le_pow_left hWbase c_rmm).trans_eq (Nat.mul_pow _ _ _)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by dsimp only [W]; omega) (le_max_right _ _)))
    calc T_mm I
        ≤ 3 * 6 ^ c_rmm * ((I.N ^ 2 + 1) * (2 ^ c_rmm * W ^ c_mm)) :=
          hreg.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hWpow))
      _ = 3 * 12 ^ c_rmm * (I.N ^ 2 + 1) * W ^ c_mm := by
          have h12 : (6 : ℕ) ^ c_rmm * 2 ^ c_rmm = 12 ^ c_rmm := by rw [← Nat.mul_pow]
          calc _ = 3 * (6 ^ c_rmm * 2 ^ c_rmm) * (I.N ^ 2 + 1) * W ^ c_mm := by ring
            _ = _ := by rw [h12]
      _ ≤ c_mm * (I.N ^ 2 + 1) * W ^ c_mm :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
  intro d m hm
  let K0 : ℕ := 5 ^ ((d + 6) * (m + 2))
  let K : ℕ := K0 + 1
  have hK2 : 2 ≤ K := by have : 1 ≤ K0 := Nat.one_le_pow _ _ (by decide); dsimp only [K]; omega
  let p_root : ℕ := 4 * K + 4
  let q_root : ℕ := 8 * K + 8
  have hp_pos : 0 < p_root := by dsimp only [p_root]; omega
  have hq_pos : 0 < q_root := by dsimp only [q_root]; omega
  have hp_ge2 : 2 ≤ p_root := by dsimp only [p_root]; omega
  have hp_lt_q : p_root < q_root := by dsimp only [p_root, q_root]; omega
  let B₀c : ℕ := 48 * ((m + 1) ^ 2 + 2)
  obtain ⟨n₀, hn₀⟩ := exists_n0_for_rectMM_guard B₀c K0 p_root (by dsimp only [p_root, K]; omega)
  let countSAT : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ := fun c =>
    if accThrLenGuard q_root c then
      if decide (c.1 < n₀) then bruteForceAccThrSatCount m c
      else splitAccThrSatCount mul d m p_root c
    else 0
  obtain ⟨dg, _, hguardDeg⟩ := (computableInPolyTime_accThrLenGuard q_root).exists_degree
  have hlt_pt : ComputableInPolyTime (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 => decide (c.1 < n₀))
      (ACC0Thr.AccThrCircuit.encAccThr 1) encBool :=
    (unary_le' (unary_add.comp (encAccThr_arity_poly.prod (const 1))) (const n₀)).of_enc_eq fun c =>
      congrArg encBool (by
        dsimp only [Function.comp_apply]
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega)
  obtain ⟨dlt, _, hltDeg⟩ := hlt_pt.exists_degree
  obtain ⟨C_bf, hbf⟩ := computableInO_bruteForceAccThrSatCount m
  obtain ⟨C_sp, C_c, D_tab, D_mm, d_out, c_spLen, c_cLen, hspLen, hcLen, hsplit⟩ :=
    computableInO_splitAccThrSatCount hmul hcomp_mm d m p_root hp_pos
  have hinner_ite := hltDeg.inO.ite hbf hsplit
  have houter_ite := hguardDeg.inO.ite hinner_ite (ComputableInO.const (0 : ℕ))
  let T_sp : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ := fun c =>
    let L := (ACC0Thr.AccThrCircuit.encAccThr 1 c).length
    let h := splitH p_root c.1
    let r := splitR p_root c.1
    let sc := splitMultiLeafOf p_root c
    let comp := SymAnd.compileMultiSumFixed (d + 6) m sc
    let tabs := buildLeafTablesFast h r c.2.thr
    let L_in := h + c.2.thr.length * (h + 1)
    let mmIn : BuildMMInput := ((h, L_in), (comp.1, tabs))
    let mmInst := buildRectMMInst h L_in comp.1 tabs.1 tabs.2
    (L + 2 ^ r + 1) ^ C_sp +
    ((SymAnd.encMultiOutACC0 sc).length + 1) ^ C_c *
      2 ^ (C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^ K) +
    2 ^ h * (L + 2 ^ r + 1) ^ D_tab +
    buildMMLen mmIn * buildMMWidth mmIn ^ D_mm +
    T_mm mmInst +
    (encSumIntQ ((comp.2, 2 ^ (2 * h)), (rectMatMul mmInst))).length +
    ((rectMatMul mmInst).length + 1) * ((SymAnd.encSymCountParam comp.2).length +
      (encNat (2 ^ (2 * h))).length + (rectMatMul mmInst).length.size +
      listMax (fun z => (encIntBin z).length) (rectMatMul mmInst) + 1) ^ d_out
  let T : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ := fun c =>
    let L := (ACC0Thr.AccThrCircuit.encAccThr 1 c).length
    (L + 1) ^ dg +
      if accThrLenGuard q_root c then
        (L + 1) ^ dlt +
          if decide (c.1 < n₀) then (2 ^ c.1 + 1) ^ C_bf * (L + 1) ^ C_bf
          else T_sp c
      else L
  have hT_comp : ComputableInO countSAT (ACC0Thr.AccThrCircuit.encAccThr 1) encNat T T := by
    refine (houter_ite.of_enc_eq fun _ => rfl).mono 2 (T' := T) (S' := T)
      (fun c => ?_) (fun c => ?_)
    · dsimp only [T, T_sp, T_mm, K, K0]; split_ifs <;> omega
    · dsimp only [T, T_sp, T_mm, K, K0]; split_ifs <;> omega
  let P_const : ℕ := 160 + (d + 6) * (m + 2) * (2 * ((B₀c + 2) * (2 * B₀c) ^ K + 1) + 1) +
    ((2 * B₀c) ^ K + 1) + 32
  let E_c : ℕ := C_c * (3 * C_sp + 16 ^ K + 6) + 3 * (dg + dlt + C_sp + D_tab + 4)
  let E_all : ℕ := (D_mm + 2) * E_c + 6
  let C_env : ℕ :=
    200 * (c_cLen + 2) ^ (D_mm + 2) * ((2 * c_spLen + 2) * 8 ^ (C_sp + dg + dlt + D_tab + 2)) ^
      ((C_c + 2) * (D_mm + 2)) + 200
  let D_poly : ℕ := K * (d_out + 2) + c_mm + 2
  obtain ⟨M_poly, hM_poly_pos, hM_poly⟩ :=
    pow_le_mul_two_rpow_half_rpow_acc p_root D_poly hp_pos
  let A_real : ℝ := (E_all : ℝ) * (2 : ℝ) ^ K + 1
  let B_real : ℝ := 2 * (E_all : ℝ) * (2 : ℝ) ^ K + 10
  obtain ⟨M_half, hM_half_pos, hM_half⟩ :=
    two_rpow_half_add_sqrt_le A_real B_real (by positivity) p_root hp_ge2
  let M_small : ℕ :=
    (2 ^ (n₀ + 1) + 1) ^ dg + (2 ^ (n₀ + 1) + 1) ^ dlt +
      (2 ^ n₀ + 1) ^ C_bf * (2 ^ (n₀ + 1) + 1) ^ C_bf + 10
  let C_poly_tot : ℝ := (c_mm : ℝ) * 4 * 5 ^ c_mm +
    (20 : ℝ) * ((P_const : ℝ) + 8) ^ (d_out + 2) + 10
  let M_real : ℝ := 10 * (C_env : ℝ) * M_half + 2 * C_poly_tot * M_poly + (M_small : ℝ) + 10
  obtain ⟨M, hM⟩ := exists_nat_ge M_real
  refine ⟨(q_root : ℝ)⁻¹, (p_root : ℝ)⁻¹, (1 / 2 : ℝ), by positivity,
    inv_strictAnti₀ (by positivity) (by exact_mod_cast hp_lt_q),
    by rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < p_root),
    by norm_num, countSAT, T, hT_comp, fun c hd hsize => ?_, ⟨M, fun c _ hsize => ?_⟩⟩
  · have hguard : accThrLenGuard q_root c = true := accThrLenGuard_of_rpow hq_pos.ne' c hsize
    dsimp only [countSAT]
    rw [hguard]; simp only [↓reduceIte]
    split_ifs with hlt
    · exact bruteForceAccThrSatCount_eq m c
    · exact splitAccThrSatCount_eq hmul d hm p_root c hd
  · have hguard : accThrLenGuard q_root c = true := accThrLenGuard_of_rpow hq_pos.ne' c hsize
    have hL_q : (ACC0Thr.AccThrCircuit.encAccThr 1 c).length ≤
        2 ^ (Nat.nthRoot q_root c.1 + 1) := by
      simpa only [accThrLenGuard, decide_eq_true_eq] using hguard
    set n := c.1
    set L := (ACC0Thr.AccThrCircuit.encAccThr 1 c).length
    set ℓ := Nat.nthRoot p_root n
    set h := splitH p_root n
    set r := splitR p_root n
    have hℓ_le_n : ℓ ≤ n := nthRoot_le_self_acc hp_pos n
    have hq_le_ℓ : Nat.nthRoot q_root n ≤ ℓ := nthRoot_anti_acc hp_pos hp_lt_q.le n
    have hL_le : L ≤ 2 ^ (ℓ + 1) :=
      hL_q.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hq_le_ℓ 1))
    set target : ℝ := (2 : ℝ) ^ ((n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) ^ ((p_root : ℝ)⁻¹))
    have htarget_pos : 0 < target := Real.rpow_pos_of_pos (by norm_num) _
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    dsimp only [T]
    rw [hguard]; simp only [↓reduceIte]
    by_cases hlt : c.1 < n₀
    · simp only [hlt, decide_true, ↓reduceIte]
      have hL_sm : L ≤ 2 ^ (n₀ + 1) :=
        hL_le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hT_sm : (L + 1) ^ dg + ((L + 1) ^ dlt + (2 ^ n + 1) ^ C_bf * (L + 1) ^ C_bf) ≤
          M_small := by
        have h1 : (L + 1) ^ dg ≤ (2 ^ (n₀ + 1) + 1) ^ dg := Nat.pow_le_pow_left (by omega) dg
        have h2 : (L + 1) ^ dlt ≤ (2 ^ (n₀ + 1) + 1) ^ dlt := Nat.pow_le_pow_left (by omega) dlt
        have h3 : (2 ^ n + 1) ^ C_bf * (L + 1) ^ C_bf ≤
            (2 ^ n₀ + 1) ^ C_bf * (2 ^ (n₀ + 1) + 1) ^ C_bf :=
          Nat.mul_le_mul
            (Nat.pow_le_pow_left
              (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hlt.le) 1) C_bf)
            (Nat.pow_le_pow_left (by omega) C_bf)
        dsimp only [M_small]; omega
      have hcast :
          (((L + 1) ^ dg + ((L + 1) ^ dlt + (2 ^ n + 1) ^ C_bf * (L + 1) ^ C_bf) : ℕ) : ℝ) ≤
          (M_small : ℝ) := by exact_mod_cast hT_sm
      have hM_ge : (M_small : ℝ) ≤ (M : ℝ) := by
        have : (0 : ℝ) ≤ 10 * (C_env : ℝ) * M_half + 2 * C_poly_tot * M_poly := by positivity
        dsimp only [M_real] at hM; linarith
      nlinarith only [hcast, hM_ge, htarget_pos, hM_nn]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hn_ge : n₀ ≤ n := Nat.le_of_not_lt hlt
      obtain ⟨hℓm_le, hD_guard, hstage_half⟩ :=
        accThrSharp_large_n_half_nat d hm K0 p_root rfl hp_pos dg dlt C_sp C_c D_tab D_mm c_spLen
          c_cLen c (hspLen c) (hcLen c) hL_le (hn₀ n hn_ge)
      obtain ⟨hT_mm_le, hT_read⟩ :=
        accThrSharp_large_n_poly_nat hbound_mm d hm K p_root d_out rfl hp_pos c hℓm_le hD_guard
      have h2h_n : 2 * h ≤ n := (splitR_bounds hp_pos n).2.2.2
      set sc := splitMultiLeafOf p_root c
      set comp := SymAnd.compileMultiSumFixed (d + 6) m sc
      set tabs := buildLeafTablesFast h r c.2.thr
      set L_in := h + c.2.thr.length * (h + 1)
      set mmIn : BuildMMInput := ((h, L_in), (comp.1, tabs))
      set mmInst := buildRectMMInst h L_in comp.1 tabs.1 tabs.2
      set W_all := 2 ^ (E_all * (ℓ + 1) ^ K)
      have hhalf_bound : ((2 ^ h * W_all : ℕ) : ℝ) ≤ M_half * target := by
        have hℓ_rpow : (ℓ : ℝ) ≤ (n : ℝ) ^ ((p_root : ℝ)⁻¹) :=
          Nat.cast_nthRoot_le_rpow p_root n hp_pos.ne'
        have hℓ1_pow : ((ℓ : ℝ) + 1) ^ K ≤
            (2 : ℝ) ^ K * (((n : ℝ) ^ ((p_root : ℝ)⁻¹)) ^ K + 1) :=
          (pow_le_pow_left₀ (by positivity) (by linarith) K).trans
            (add_one_pow_le_two_pow_mul_acc _ K (Real.rpow_nonneg (Nat.cast_nonneg n) _))
        have hrpow_K : ((n : ℝ) ^ ((p_root : ℝ)⁻¹)) ^ K ≤ (n : ℝ) ^ (1 / 2 : ℝ) + 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
          have hpos : (0 : ℝ) < (p_root : ℝ)⁻¹ * (K : ℝ) := by positivity
          have hle : (p_root : ℝ)⁻¹ * (K : ℝ) ≤ 1 / 2 := by
            rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hcast : (2 : ℝ) * (K : ℝ) ≤ (p_root : ℝ) := by
              exact_mod_cast (by dsimp only [p_root]; omega : 2 * K ≤ p_root)
            linarith
          exact nat_rpow_le_rpow_add_one_acc n hpos hle
        have hh_real : (h : ℝ) ≤ (n : ℝ) / 2 := by
          have : (2 * h : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2h_n
          linarith
        have hexp : ((h + E_all * (ℓ + 1) ^ K : ℕ) : ℝ) ≤
            (n : ℝ) / 2 + A_real * (n : ℝ) ^ (1 / 2 : ℝ) + B_real := by
          push_cast
          have hE0 : (0 : ℝ) ≤ (E_all : ℝ) := Nat.cast_nonneg E_all
          have h2K0 : (0 : ℝ) ≤ (2 : ℝ) ^ K := by positivity
          have hn_half : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_nonneg (Nat.cast_nonneg n) _
          have hcomb : ((ℓ : ℝ) + 1) ^ K ≤ (2 : ℝ) ^ K * ((n : ℝ) ^ (1 / 2 : ℝ) + 2) := by
            nlinarith only [hℓ1_pow, hrpow_K, h2K0]
          have hmul := mul_le_mul_of_nonneg_left hcomb hE0
          dsimp only [A_real, B_real]
          nlinarith only [hh_real, hmul, hn_half]
        calc ((2 ^ h * W_all : ℕ) : ℝ) = ((2 ^ (h + E_all * (ℓ + 1) ^ K) : ℕ) : ℝ) := by
              dsimp only [W_all]; rw [← pow_add 2 h]
          _ = (2 : ℝ) ^ ((h + E_all * (ℓ + 1) ^ K : ℕ) : ℝ) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
          _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + A_real * (n : ℝ) ^ (1 / 2 : ℝ) + B_real) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
          _ ≤ M_half * target := hM_half n
      have hpoly_bound : ((2 ^ (n - ℓ) * (n + 1) ^ D_poly : ℕ) : ℝ) ≤ 2 * M_poly * target := by
        have hlt_r := Real.rpow_lt_natCast_nthRoot_add_one p_root n hp_pos.ne'
        have hsub : ((n - ℓ : ℕ) : ℝ) ≤ (n : ℝ) - (n : ℝ) ^ ((p_root : ℝ)⁻¹) + 1 := by
          rw [Nat.cast_sub hℓ_le_n]; linarith
        have h2sub : ((2 ^ (n - ℓ) : ℕ) : ℝ) ≤
            2 * (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ ((p_root : ℝ)⁻¹)) := by
          calc ((2 ^ (n - ℓ) : ℕ) : ℝ) = (2 : ℝ) ^ ((n - ℓ : ℕ) : ℝ) := by
                rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
            _ ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ ((p_root : ℝ)⁻¹) + 1) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsub
            _ = 2 * (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ ((p_root : ℝ)⁻¹)) := by
                rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
        have hadd : (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ ((p_root : ℝ)⁻¹)) *
            (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ ((p_root : ℝ)⁻¹)) = target := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        have hmp := hM_poly n
        push_cast
        calc ((2 : ℝ) ^ (n - ℓ)) * (((n : ℝ) + 1) ^ D_poly)
            ≤ (2 * (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ ((p_root : ℝ)⁻¹))) *
              (M_poly * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ ((p_root : ℝ)⁻¹))) := by
              have h2s : (2 : ℝ) ^ (n - ℓ) ≤
                  2 * (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ ((p_root : ℝ)⁻¹)) := by
                simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2sub
              exact mul_le_mul h2s hmp (by positivity) (by positivity)
          _ = 2 * M_poly * target := by rw [← hadd]; ring
      have hsum_real : (((L + 1) ^ dg + ((L + 1) ^ dlt + T_sp c) : ℕ) : ℝ) ≤
          (6 * (C_env : ℝ) * M_half + 2 * C_poly_tot * M_poly) * target := by
        have hpartA : (((L + 1) ^ dg + (L + 1) ^ dlt + (L + 2 ^ r + 1) ^ C_sp +
            ((SymAnd.encMultiOutACC0 sc).length + 1) ^ C_c *
              2 ^ (C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^
                K) +
            2 ^ h * (L + 2 ^ r + 1) ^ D_tab + buildMMLen mmIn * buildMMWidth mmIn ^ D_mm : ℕ) : ℝ) ≤
            6 * (C_env : ℝ) * M_half * target := by
          have h1 : (((L + 1) ^ dg + (L + 1) ^ dlt + (L + 2 ^ r + 1) ^ C_sp +
              ((SymAnd.encMultiOutACC0 sc).length + 1) ^ C_c *
                2 ^ (C_c * (Nat.log 2 (sc.numInputs + sc.numOutputs + sc.circuit.size + 2) + 2) ^
                  K) +
              2 ^ h * (L + 2 ^ r + 1) ^ D_tab +
              buildMMLen mmIn * buildMMWidth mmIn ^ D_mm : ℕ) : ℝ) ≤
              6 * (C_env : ℝ) * ((2 ^ h * W_all : ℕ) : ℝ) := by
            have hcast := Nat.cast_le (α := ℝ).2 hstage_half
            exact hcast.trans_eq (by
              dsimp only [C_env, h, n]
              rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc])
          have hC0 : (0 : ℝ) ≤ (C_env : ℝ) := Nat.cast_nonneg C_env
          nlinarith only [h1, hhalf_bound, hC0]
        have hpartB : ((T_mm mmInst +
            (encSumIntQ ((comp.2, 2 ^ (2 * h)), (rectMatMul mmInst))).length +
            ((rectMatMul mmInst).length + 1) * ((SymAnd.encSymCountParam comp.2).length +
              (encNat (2 ^ (2 * h))).length + (rectMatMul mmInst).length.size +
              listMax (fun z => (encIntBin z).length) (rectMatMul mmInst) + 1) ^ d_out : ℕ) : ℝ) ≤
            2 * C_poly_tot * M_poly * target := by
          have h1 : ((T_mm mmInst : ℕ) : ℝ) ≤
              ((c_mm : ℝ) * 4 * 5 ^ c_mm) * ((2 ^ (n - ℓ) * (n + 1) ^ D_poly : ℕ) : ℝ) := by
            exact_mod_cast hT_mm_le
          have h2 : (((encSumIntQ ((comp.2, 2 ^ (2 * h)), (rectMatMul mmInst))).length +
              ((rectMatMul mmInst).length + 1) * ((SymAnd.encSymCountParam comp.2).length +
                (encNat (2 ^ (2 * h))).length + (rectMatMul mmInst).length.size +
                listMax (fun z => (encIntBin z).length) (rectMatMul mmInst) + 1) ^ d_out : ℕ) : ℝ) ≤
              ((20 : ℝ) * ((P_const : ℝ) + 8) ^ (d_out + 2)) *
                ((2 ^ (n - ℓ) * (n + 1) ^ D_poly : ℕ) : ℝ) := by exact_mod_cast hT_read
          have hsumB : ((T_mm mmInst +
              (encSumIntQ ((comp.2, 2 ^ (2 * h)), (rectMatMul mmInst))).length +
              ((rectMatMul mmInst).length + 1) * ((SymAnd.encSymCountParam comp.2).length +
                (encNat (2 ^ (2 * h))).length + (rectMatMul mmInst).length.size +
                listMax (fun z => (encIntBin z).length) (rectMatMul mmInst) + 1) ^ d_out : ℕ) : ℝ) ≤
              C_poly_tot * ((2 ^ (n - ℓ) * (n + 1) ^ D_poly : ℕ) : ℝ) := by
            have hnn : (0 : ℝ) ≤ ((2 ^ (n - ℓ) * (n + 1) ^ D_poly : ℕ) : ℝ) := by positivity
            dsimp only [C_poly_tot]
            push_cast at h1 h2 hnn ⊢
            nlinarith only [h1, h2, hnn]
          have hC0 : (0 : ℝ) ≤ C_poly_tot := by dsimp only [C_poly_tot]; positivity
          nlinarith only [hsumB, hpoly_bound, hC0]
        dsimp only [T_sp]
        push_cast at hpartA hpartB ⊢
        linarith only [hpartA, hpartB]
      have hM_ge : 6 * (C_env : ℝ) * M_half + 2 * C_poly_tot * M_poly ≤ (M : ℝ) := by
        have hnn1 : (0 : ℝ) ≤ (C_env : ℝ) * M_half := by positivity
        have hnn2 : (0 : ℝ) ≤ (M_small : ℝ) := Nat.cast_nonneg M_small
        dsimp only [M_real] at hM; linarith
      nlinarith only [hsum_real, hM_ge, htarget_pos, hM_nn]

end SharpSatInternals


/-! ### Section 2: `AND_r ∘ (ACC⁰ ∘ THR)` and `ℤ`-Linear `#SAT` -/

section AndAndIntLinearSharpSAT

/-- Unvalidated serialized `(thr, topCode)` specification of a single-output `ACC0Thr.AccThrCircuit`
(total semantics: malformed top codes evaluate to `false`). -/
structure AccThrRawSpec where
  /-- Bottom layer of integer-weight linear threshold gates. -/
  thr : List IntLTFCode
  /-- Serialized top `Unbounded.extSignature` circuit code. -/
  topCode : List (Unbounded.ExtOp × List ℕ) × List ℕ
  deriving DecidableEq

/-- Binary encoding of `AccThrRawSpec`: framed `encList encIntLTFCode` paired with
`Circuit.encCode Unbounded.encExtOp`. -/
enc_structure encAccThrRawSpec : AccThrRawSpec where
  thr : (encList encIntLTFCode),
  topCode : (Circuit.encCode Unbounded.encExtOp)

/-- Named binary-tape encoding for `AND_r ∘ (ACC⁰ ∘ THR)` `#SAT` queries `(n, specs)` with unary
input count `n` and framed list of raw `AccThrRawSpec` circuits. -/
abbrev encAndAccThrQuery : (ℕ × List AccThrRawSpec) ↪ List Bool :=
  encProd encUnary (encList encAccThrRawSpec)

/-- Validate `spec` at primary input arity `n`, returning `some ⟨n, C⟩` when `spec.topCode` is a
valid single-output `Unbounded.extSignature` circuit on `n + spec.thr.length` inputs. -/
@[expose] def AccThrRawSpec.toOptCircuit (n : ℕ) (spec : AccThrRawSpec) :
    Option (Σ k, ACC0Thr.AccThrCircuit k 1) :=
  (Circuit.ofCode (σ := Unbounded.extSignature) (n + spec.thr.length) 1 spec.topCode).map fun top =>
    ⟨n, ⟨spec.thr, top⟩⟩

/-- Pointwise evaluation of `spec : AccThrRawSpec` on `x : BitString n` under modulus `m`
(`false` if malformed). -/
@[expose] def AccThrRawSpec.eval (m n : ℕ) (spec : AccThrRawSpec) (x : BitString n) : Bool :=
  match Circuit.ofCode (σ := Unbounded.extSignature) (n + spec.thr.length) 1 spec.topCode with
  | some top => (⟨spec.thr, top⟩ : ACC0Thr.AccThrCircuit n 1).eval m x 0
  | none => false

/-- Exact satisfying-assignment count of `spec : AccThrRawSpec` on `n` inputs under modulus `m`. -/
@[expose] def AccThrRawSpec.satCount (m n : ℕ) (spec : AccThrRawSpec) : ℕ :=
  (Finset.univ.filter fun x : BitString n => spec.eval m n x = true).card

/-- Exact count of inputs `x : BitString n` simultaneously satisfying every `AccThrRawSpec` in
`specs` under modulus `m`. -/
@[expose] def andCountAccThr (m n : ℕ) (specs : List AccThrRawSpec) : ℕ :=
  (Finset.univ.filter fun x : BitString n => specs.all fun s => s.eval m n x).card

/-- Code-level conjunction of a list of raw `AccThrRawSpec` circuits sharing `n` primary inputs:
concatenates their bottom LTF layers, rewires each top circuit's LTF inputs to its contiguous
slice, and joins the outputs under one top `AND` gate. -/
@[expose] def andRawAccThrSpecs (n : ℕ) (specs : List AccThrRawSpec) : AccThrRawSpec :=
  let allThr := specs.flatMap AccThrRawSpec.thr
  let nIn := n + allThr.length
  let rewired := specs.zipIdx.map fun p =>
    let off := ((specs.take p.2).flatMap AccThrRawSpec.thr).length
    Circuit.compCode nIn p.1.topCode
      ([], List.range n ++ (List.range p.1.thr.length).map (fun j => n + off + j))
  let piCode := Circuit.appendCodes nIn rewired
  let andCode : List (Unbounded.ExtOp × List ℕ) × List ℕ :=
    ([(.ac (.and specs.length), List.range specs.length)], [specs.length])
  ⟨allThr, Circuit.compCode nIn andCode piCode⟩

private theorem validAccThrTop_iff {n : ℕ} (spec : AccThrRawSpec) :
    (codeCheck Unbounded.extSignature (n + spec.thr.length) spec.topCode.1 &&
        decide (spec.topCode.2.length = 1) &&
        spec.topCode.2.all (· < n + spec.thr.length + spec.topCode.1.length)) = true ↔
      (Circuit.ofCode (σ := Unbounded.extSignature)
        (n + spec.thr.length) 1 spec.topCode).isSome := by
  rw [Circuit.isSome_ofCode_iff, Bool.and_eq_true, Bool.and_eq_true, codeCheck_eq_true_iff,
    decide_eq_true_eq, List.all_eq_true]
  simp only [decide_eq_true_eq, and_assoc]

private theorem extArity_eq_acc (op : Unbounded.ExtOp) :
    Unbounded.extSignature.Arity op = if op.toNat = 0 then 1 else (op.toNat - 1) / 3 := by
  rcases op with (_ | m | m) | m
  · rfl
  · simp [Unbounded.ExtOp.arity, Unbounded.Op.arity, Unbounded.ExtOp.toNat]
  · simp [Unbounded.ExtOp.arity, Unbounded.Op.arity, Unbounded.ExtOp.toNat]; omega
  · simp [Unbounded.ExtOp.arity, Unbounded.ExtOp.toNat]; omega

private theorem computableInPolyTime_extArity_acc :
    ComputableInPolyTime Unbounded.extSignature.Arity Unbounded.encExtOp encNat := by
  have h1 : ComputableInPolyTime (fun op : Unbounded.ExtOp =>
      if op.toNat = 0 then 1 else (op.toNat - 1) / 3) Unbounded.encExtOp encNat := by
    realize_ppt
  exact h1.of_enc_eq fun op => congrArg encNat (extArity_eq_acc op)

/-- Native polynomial-time validation of `(n, spec)` into
`Option (Σ k, ACC0Thr.AccThrCircuit k 1)`. -/
theorem computableInPolyTime_accThrRawSpec_toOptCircuit :
    ComputableInPolyTime (fun p : ℕ × AccThrRawSpec => p.2.toOptCircuit p.1)
      (encProd encUnary encAccThrRawSpec) (encOption (ACC0Thr.AccThrCircuit.encAccThr 1)) := by
  open ComputableInPolyTime in
  let encE := Circuit.encCode Unbounded.encExtOp
  let encP := encProd encUnary encAccThrRawSpec
  have hn : ComputableInPolyTime (fun p : ℕ × AccThrRawSpec => p.1) encP encUnary := fst _ _
  have hspec : ComputableInPolyTime (fun p : ℕ × AccThrRawSpec => p.2) encP encAccThrRawSpec :=
    snd _ _
  have hthr : ComputableInPolyTime (fun p : ℕ × AccThrRawSpec => p.2.thr)
      encP (encList encIntLTFCode) :=
    encAccThrRawSpec_thr_polyTime hspec
  have htop : ComputableInPolyTime (fun p : ℕ × AccThrRawSpec => p.2.topCode) encP encE :=
    encAccThrRawSpec_topCode_polyTime hspec
  have hk : ComputableInPolyTime (fun p : ℕ × AccThrRawSpec => p.2.thr.length) encP encUnary :=
    (length_list encIntLTFCode).comp hthr
  have hnk : ComputableInPolyTime (fun p : ℕ × AccThrRawSpec => p.1 + p.2.thr.length)
      encP encUnary := unary_add' hn hk
  have hck := Circuits.computableInPolyTime_codeCheck computableInPolyTime_extArity_acc
    hnk htop.fst'
  have hlen1 : ComputableInPolyTime (fun p : ℕ × AccThrRawSpec => decide (p.2.topCode.2.length = 1))
      encP encBool := decide_eq' ((length_list encNat).comp htop.snd') (const 1)
  have hlim : ComputableInPolyTime
      (fun p : ℕ × AccThrRawSpec => p.1 + p.2.thr.length + p.2.topCode.1.length) encP encNat :=
    unary_to_binary.comp
      (unary_add' hnk ((length_list (Circuit.encGate Unbounded.encExtOp)).comp htop.fst'))
  have hout : ComputableInPolyTime
      (fun p : ℕ × AccThrRawSpec =>
        p.2.topCode.2.all (· < p.1 + p.2.thr.length + p.2.topCode.1.length)) encP encBool :=
    allWithInput htop.snd' (binary_lt' (snd _ _) (hlim.comp (fst _ _)))
  have hval := bool_and' (bool_and' hck hlen1) hout
  let encRaw := encProd encUnary (encProd (encList encIntLTFCode) (encProd encUnary encE))
  have hraw : ComputableInPolyTime
      (fun p : ℕ × AccThrRawSpec => (p.1, (p.2.thr, (p.1 + p.2.thr.length, p.2.topCode))))
      encP encRaw := hn.prod (hthr.prod (hnk.prod htop))
  refine (hval.ite ((optionSome encRaw).comp hraw) (const none)).of_enc_eq fun p => ?_
  dsimp only [AccThrRawSpec.toOptCircuit, Function.comp_apply]
  have hiff := validAccThrTop_iff (n := p.1) p.2
  cases hof : Circuit.ofCode (σ := Unbounded.extSignature) (p.1 + p.2.thr.length) 1 p.2.topCode with
  | none =>
    have hf : (codeCheck Unbounded.extSignature (p.1 + p.2.thr.length) p.2.topCode.1 &&
        decide (p.2.topCode.2.length = 1) &&
        p.2.topCode.2.all (· < p.1 + p.2.thr.length + p.2.topCode.1.length)) = false := by
      rw [Bool.eq_false_iff]; intro ht; have := hiff.1 ht; simp [hof] at this
    simp [hf]
  | some top =>
    have ht : (codeCheck Unbounded.extSignature (p.1 + p.2.thr.length) p.2.topCode.1 &&
        decide (p.2.topCode.2.length = 1) &&
        p.2.topCode.2.all (· < p.1 + p.2.thr.length + p.2.topCode.1.length)) = true :=
      hiff.2 (by simp [hof])
    simp only [ht, ↓reduceIte, Option.map_some, encOption_some,
      ACC0Thr.AccThrCircuit.encAccThr_apply,
      Unbounded.encExtCircuit, encProd_apply, Circuit.encCircuit_apply,
      Circuit.code_of_ofCode_eq_some hof, encRaw, encE, Circuit.encCode]

private theorem flatMap_getElem_offset (specs : List AccThrRawSpec) {i j : ℕ}
    (hi : i < specs.length) (hj : j < specs[i].thr.length) :
    let allThr := specs.flatMap AccThrRawSpec.thr
    let off := ((specs.take i).flatMap AccThrRawSpec.thr).length
    ∃ hlt : off + j < allThr.length, allThr[off + j]'hlt = specs[i].thr[j]'hj := by
  induction specs generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons s ts ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hj
      refine ⟨by simp only [List.take_zero, List.flatMap_nil, List.length_nil, zero_add,
        List.flatMap_cons, List.length_append]; omega, ?_⟩
      simp only [List.take_zero, List.flatMap_nil, List.length_nil, zero_add, List.flatMap_cons,
        List.getElem_cons_zero]
      exact List.getElem_append_left hj
    | succ i' =>
      have hi' : i' < ts.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨hlt', heq'⟩ := ih hi' hj
      have hlt_b : (List.flatMap AccThrRawSpec.thr (List.take i' ts)).length + j <
          (List.flatMap AccThrRawSpec.thr ts).length := hlt'
      refine ⟨by
        simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
        omega, ?_⟩
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, Nat.add_assoc,
        List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact heq'

/-- Correctness and depth preservation of `andRawAccThrSpecs`: whenever every specification in
`specs` decodes to a valid depth-`≤ d` top circuit, `andRawAccThrSpecs n specs` decodes to a
depth-`≤ d + 1` `ACC0Thr.AccThrCircuit` whose exact `satCount` equals `andCountAccThr m n specs`. -/
theorem andRawAccThrSpecs_spec (m d n : ℕ) (specs : List AccThrRawSpec)
    (hvalid : ∀ s ∈ specs, ∃ top : Circuit Unbounded.extSignature (n + s.thr.length) 1,
      Circuit.ofCode (σ := Unbounded.extSignature) (n + s.thr.length) 1 s.topCode = some top ∧
      top.depth ≤ d) :
    ∃ C : ACC0Thr.AccThrCircuit n 1,
      (andRawAccThrSpecs n specs).toOptCircuit n = some ⟨n, C⟩ ∧
      C.top.depth ≤ d + 1 ∧
      C.satCount m = andCountAccThr m n specs := by
  classical
  have hEx (i : Fin specs.length) :
      ∃ top : Circuit Unbounded.extSignature (n + specs[i.val].thr.length) 1,
        Circuit.ofCode (σ := Unbounded.extSignature) (n + specs[i.val].thr.length) 1
          specs[i.val].topCode = some top ∧ top.depth ≤ d :=
    hvalid specs[i.val] (List.getElem_mem i.isLt)
  choose tops htops_of htops_dep using hEx
  let allThr := specs.flatMap AccThrRawSpec.thr
  let nIn := n + allThr.length
  let off (i : Fin specs.length) : ℕ := ((specs.take i.val).flatMap AccThrRawSpec.thr).length
  have hoff_lt (i : Fin specs.length) (j : Fin specs[i.val].thr.length) :
      off i + j.val < allThr.length := (flatMap_getElem_offset specs i.isLt j.isLt).1
  let w (i : Fin specs.length) : Fin (n + specs[i.val].thr.length) → Fin nIn :=
    Fin.addCases (fun a => Fin.castAdd allThr.length a)
      (fun j => Fin.natAdd n ⟨off i + j.val, hoff_lt i j⟩)
  let compTop (i : Fin specs.length) : Circuit Unbounded.extSignature nIn 1 :=
    (tops i).comp (Circuit.wiring Unbounded.extSignature (w i))
  let topAnd : Circuit Unbounded.extSignature nIn 1 :=
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and specs.length)) id).comp
      (Circuit.pi compTop)
  let C : ACC0Thr.AccThrCircuit n 1 := ⟨allThr, topAnd⟩
  have hwCode (i : Fin specs.length) :
      (Circuit.wiring Unbounded.extSignature (w i)).code =
        ([], List.range n ++ (List.range specs[i.val].thr.length).map fun j => n + off i + j) := by
    rw [Circuit.code_wiring]
    congr 1
    refine List.ext_getElem (by simp) fun k hk₁ _ => ?_
    simp only [List.length_ofFn] at hk₁
    rw [List.getElem_ofFn]
    by_cases hk : k < n
    · rw [List.getElem_append_left (by simp [hk]), List.getElem_range]
      have hcast : (⟨k, hk₁⟩ : Fin (n + specs[i.val].thr.length)) =
          Fin.castAdd specs[i.val].thr.length ⟨k, hk⟩ := Fin.ext rfl
      simp only [hcast, w, Fin.addCases_left, Fin.val_castAdd]
    · have hk2 : k - n < specs[i.val].thr.length := by omega
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_range, List.getElem_map, List.getElem_range]
      have hcast : (⟨k, hk₁⟩ : Fin (n + specs[i.val].thr.length)) =
          Fin.natAdd n ⟨k - n, hk2⟩ := Fin.ext (by dsimp only [Fin.val_natAdd]; omega)
      simp only [hcast, w, Fin.addCases_right, Fin.val_natAdd, Nat.add_assoc]
  have hcode : topAnd.code = (andRawAccThrSpecs n specs).topCode := by
    dsimp only [topAnd, andRawAccThrSpecs]
    rw [Circuit.code_comp, Circuit.code_oneGate, Circuit.code_pi]
    have hand1 : (([(.ac (.and specs.length),
        List.ofFn fun i : Fin specs.length => (id i).val)], [specs.length]) :
          List (Unbounded.ExtOp × List ℕ) × List ℕ) =
        ([(.ac (.and specs.length), List.range specs.length)], [specs.length]) := by
      congr 1; simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      exact List.ext_getElem (by simp) fun j hj _ => by simp
    have hrew : (List.ofFn fun i : Fin specs.length => (compTop i).code) =
        specs.zipIdx.map fun p =>
          let offP := ((specs.take p.2).flatMap AccThrRawSpec.thr).length
          Circuit.compCode nIn p.1.topCode
            ([], List.range n ++ (List.range p.1.thr.length).map fun j => n + offP + j) := by
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
      have hj : j < specs.length := by simpa using hj₁
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zipIdx, zero_add]
      dsimp only [compTop]
      rw [Circuit.code_comp, Circuit.code_of_ofCode_eq_some (htops_of ⟨j, hj⟩), hwCode ⟨j, hj⟩]
    rw [hand1, hrew]
  refine ⟨C, ?_, ?_, ?_⟩
  · dsimp only [AccThrRawSpec.toOptCircuit]
    rw [← hcode]
    change Option.map (fun top => (⟨n, ⟨allThr, top⟩⟩ : Σ k, ACC0Thr.AccThrCircuit k 1))
      (Circuit.ofCode (σ := Unbounded.extSignature) nIn 1 topAnd.code) = some ⟨n, C⟩
    rw [Circuit.ofCode_code]; rfl
  · dsimp only [C, topAnd]
    have h1 := Circuit.depth_comp_le
      (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and specs.length)) id)
      (Circuit.pi compTop)
    have h2 := Circuit.depth_oneGate (σ := Unbounded.extSignature) (.ac (.and specs.length)) id
    have h3 : (Circuit.pi compTop).depth ≤ d := Circuit.depth_pi_le compTop fun i =>
      (Circuit.depth_comp_le (tops i) _).trans
        (by rw [Circuit.depth_wiring, add_zero]; exact htops_dep i)
    omega
  · simp only [ACC0Thr.AccThrCircuit.satCount, andCountAccThr]
    congr 1
    refine Finset.filter_congr fun x _ => ?_
    rw [List.all_eq_true]
    dsimp only [C, ACC0Thr.AccThrCircuit.eval, topAnd]
    rw [Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_and, decide_eq_true_iff]
    constructor
    · intro h s hs
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
      have hci := h ⟨i, hi⟩
      rw [Circuit.eval_pi] at hci; dsimp only [compTop, id] at hci
      rw [Circuit.eval_comp, Circuit.eval_wiring] at hci
      dsimp only [AccThrRawSpec.eval]; rw [htops_of ⟨i, hi⟩]
      dsimp only [ACC0Thr.AccThrCircuit.eval]
      convert hci using 2
      funext idx
      cases idx using Fin.addCases with
      | left a => simp only [Function.comp_apply, w, Fin.addCases_left, Fin.append_left]
      | right j =>
        simp only [Function.comp_apply, w, Fin.addCases_right, Fin.append_right,
          ACC0Thr.AccThrCircuit.thrValues, List.get_eq_getElem]
        exact (flatMap_getElem_offset specs hi j.isLt).2.symm ▸ rfl
    · intro h i
      rw [Circuit.eval_pi]; dsimp only [compTop, id]
      rw [Circuit.eval_comp, Circuit.eval_wiring]
      have hsi := h specs[i.val] (List.getElem_mem i.isLt)
      dsimp only [AccThrRawSpec.eval] at hsi; rw [htops_of i] at hsi
      dsimp only [ACC0Thr.AccThrCircuit.eval] at hsi
      convert hsi using 2
      funext idx
      cases idx using Fin.addCases with
      | left a => simp only [Function.comp_apply, w, Fin.addCases_left, Fin.append_left]
      | right j =>
        simp only [Function.comp_apply, w, Fin.addCases_right, Fin.append_right,
          ACC0Thr.AccThrCircuit.thrValues, List.get_eq_getElem]
        exact (flatMap_getElem_offset specs i.isLt j.isLt).2 ▸ rfl

/-- Native polynomial-time compilation of `andRawAccThrSpecs`. -/
theorem computableInPolyTime_andRawAccThrSpecs :
    ComputableInPolyTime (fun p : ℕ × List AccThrRawSpec => andRawAccThrSpecs p.1 p.2)
      (encProd encUnary (encList encAccThrRawSpec)) encAccThrRawSpec := by
  open ComputableInPolyTime in
  let encE := Circuit.encCode Unbounded.encExtOp
  let encP := encProd encUnary (encList encAccThrRawSpec)
  have hn : ComputableInPolyTime (fun p : ℕ × List AccThrRawSpec => p.1) encP encUnary := fst _ _
  have hspecs : ComputableInPolyTime (fun p : ℕ × List AccThrRawSpec => p.2)
      encP (encList encAccThrRawSpec) := snd _ _
  have hallThr : ComputableInPolyTime
      (fun p : ℕ × List AccThrRawSpec => p.2.flatMap AccThrRawSpec.thr)
      encP (encList encIntLTFCode) :=
    flatMapWith (encAccThrRawSpec_thr_polyTime (snd encUnit encAccThrRawSpec))
      (const (encOut := encUnit) ()) hspecs
  have hnInB : ComputableInPolyTime
      (fun p : ℕ × List AccThrRawSpec => p.1 + (p.2.flatMap AccThrRawSpec.thr).length)
      encP encNat :=
    unary_to_binary.comp (unary_add' hn ((length_list encIntLTFCode).comp hallThr))
  have hzip : ComputableInPolyTime (fun p : ℕ × List AccThrRawSpec => p.2.zipIdx)
      encP (encList (encProd encAccThrRawSpec encUnary)) :=
    (zipIdx encAccThrRawSpec).comp hspecs
  have hrewStep : ComputableInPolyTime
      (fun q : (ℕ × List AccThrRawSpec) × (AccThrRawSpec × ℕ) =>
        let off := ((q.1.2.take q.2.2).flatMap AccThrRawSpec.thr).length
        Circuit.compCode (q.1.1 + (q.1.2.flatMap AccThrRawSpec.thr).length) q.2.1.topCode
          ([], List.range q.1.1 ++ (List.range q.2.1.thr.length).map fun j => q.1.1 + off + j))
      (encProd encP (encProd encAccThrRawSpec encUnary)) encE := by
    let encQ := encProd encP (encProd encAccThrRawSpec encUnary)
    have hq1 : ComputableInPolyTime (fun q : (ℕ × List AccThrRawSpec) × (AccThrRawSpec × ℕ) => q.1)
        encQ encP := fst _ _
    have hq2 : ComputableInPolyTime
        (fun q : (ℕ × List AccThrRawSpec) × (AccThrRawSpec × ℕ) => q.2)
        encQ (encProd encAccThrRawSpec encUnary) := snd _ _
    have hqnU : ComputableInPolyTime
        (fun q : (ℕ × List AccThrRawSpec) × (AccThrRawSpec × ℕ) => q.1.1) encQ encUnary :=
      hn.comp hq1
    have hqnInB : ComputableInPolyTime
        (fun q : (ℕ × List AccThrRawSpec) × (AccThrRawSpec × ℕ) =>
          q.1.1 + (q.1.2.flatMap AccThrRawSpec.thr).length) encQ encNat := hnInB.comp hq1
    have htake : ComputableInPolyTime
        (fun q : (ℕ × List AccThrRawSpec) × (AccThrRawSpec × ℕ) => q.1.2.take q.2.2)
        encQ (encList encAccThrRawSpec) :=
      listTakeWithInput (hspecs.comp hq1) hq2.snd'
    have hoffU : ComputableInPolyTime
        (fun q : (ℕ × List AccThrRawSpec) × (AccThrRawSpec × ℕ) =>
          ((q.1.2.take q.2.2).flatMap AccThrRawSpec.thr).length) encQ encUnary :=
      (length_list encIntLTFCode).comp
        (flatMapWith (encAccThrRawSpec_thr_polyTime (snd encUnit encAccThrRawSpec))
          (const (encOut := encUnit) ()) htake)
    have hbaseB : ComputableInPolyTime
        (fun q : (ℕ × List AccThrRawSpec) × (AccThrRawSpec × ℕ) =>
          q.1.1 + ((q.1.2.take q.2.2).flatMap AccThrRawSpec.thr).length) encQ encNat :=
      unary_to_binary.comp (unary_add' hqnU hoffU)
    have hrngN : ComputableInPolyTime
        (fun q : (ℕ × List AccThrRawSpec) × (AccThrRawSpec × ℕ) => List.range q.1.1)
        encQ (encList encNat) :=
      ((map unary_to_binary).comp (range.comp hqnU)).of_enc_eq fun _ =>
        congrArg (encList encNat) (by simp only [Function.comp_apply, List.map_id'])
    have hrngK : ComputableInPolyTime
        (fun q : (ℕ × List AccThrRawSpec) × (AccThrRawSpec × ℕ) =>
          List.range q.2.1.thr.length) encQ (encList encUnary) :=
      range.comp ((length_list encIntLTFCode).comp (encAccThrRawSpec_thr_polyTime hq2.fst'))
    have hshift : ComputableInPolyTime
        (fun q : (ℕ × List AccThrRawSpec) × (AccThrRawSpec × ℕ) =>
          (List.range q.2.1.thr.length).map fun j =>
            q.1.1 + ((q.1.2.take q.2.2).flatMap AccThrRawSpec.thr).length + j)
        encQ (encList encNat) :=
      mapWithInput hrngK (binary_add' (hbaseB.comp (fst _ _)) (unary_to_binary.comp (snd _ _)))
    have hwires : ComputableInPolyTime
        (fun q : (ℕ × List AccThrRawSpec) × (AccThrRawSpec × ℕ) =>
          (([] : List (Unbounded.ExtOp × List ℕ)),
            List.range q.1.1 ++ (List.range q.2.1.thr.length).map fun j =>
              q.1.1 + ((q.1.2.take q.2.2).flatMap AccThrRawSpec.thr).length + j))
        encQ encE :=
      (const []).prod ((listAppend encNat).comp (hrngN.prod hshift))
    exact Circuit.computableInPolyTime_compCode hqnInB
      (encAccThrRawSpec_topCode_polyTime hq2.fst') hwires
  have hrew : ComputableInPolyTime
      (fun p : ℕ × List AccThrRawSpec => p.2.zipIdx.map fun q =>
        let off := ((p.2.take q.2).flatMap AccThrRawSpec.thr).length
        Circuit.compCode (p.1 + (p.2.flatMap AccThrRawSpec.thr).length) q.1.topCode
          ([], List.range p.1 ++ (List.range q.1.thr.length).map fun j => p.1 + off + j))
      encP (encList encE) := mapWithInput hzip hrewStep
  have hpi := Circuit.computableInPolyTime_appendCodes hnInB hrew
  have hrLenU : ComputableInPolyTime (fun p : ℕ × List AccThrRawSpec => p.2.length) encP encUnary :=
    (length_list encAccThrRawSpec).comp hspecs
  have hrLenB : ComputableInPolyTime (fun p : ℕ × List AccThrRawSpec => p.2.length) encP encNat :=
    unary_to_binary.comp hrLenU
  have hAndOp : ComputableInPolyTime
      (fun k : ℕ => (Unbounded.ExtOp.ac (.and k) : Unbounded.ExtOp)) encUnary Unbounded.encExtOp :=
    ComputableInPolyTime.of_enc_eq (f := fun k : ℕ => 3 * k + 1) (by fun_prop) fun _ => rfl
  have hrngR : ComputableInPolyTime (fun p : ℕ × List AccThrRawSpec => List.range p.2.length)
      encP (encList encNat) :=
    ((map unary_to_binary).comp (range.comp hrLenU)).of_enc_eq fun _ =>
      congrArg (encList encNat) (by simp only [Function.comp_apply, List.map_id'])
  have handCode : ComputableInPolyTime
      (fun p : ℕ × List AccThrRawSpec =>
        (([(.ac (.and p.2.length), List.range p.2.length)] : List (Unbounded.ExtOp × List ℕ)),
          [p.2.length])) encP encE :=
    ((ComputableInPolyTime.cons (Circuit.encGate Unbounded.encExtOp)).comp
      (((hAndOp.comp hrLenU).prod hrngR).prod (const []))).prod
      ((ComputableInPolyTime.cons encNat).comp (hrLenB.prod (const [])))
  have htopComp := Circuit.computableInPolyTime_compCode hnInB handCode hpi
  exact encAccThrRawSpec_mk_polyTime hallThr htopComp

private theorem exists_eventually_poly_two_rpow_le {ε₀ : ℝ} (hε₀ : 0 < ε₀) (C_p d_p : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (C_p : ℝ) * ((2 : ℝ) ^ ((n : ℝ) ^ (ε₀ / (2 * ((d_p : ℝ) + 1)))) + 1) ^ d_p ≤
        (2 : ℝ) ^ ((n : ℝ) ^ ε₀) := by
  let ε : ℝ := ε₀ / (2 * ((d_p : ℝ) + 1))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_lt : ε < ε₀ := by
    dsimp only [ε]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hratio : 0 < ε₀ - ε := sub_pos.2 hε_lt
  have htend1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε₀ - ε)) atTop atTop :=
    (tendsto_rpow_atTop hratio).comp tendsto_natCast_atTop_atTop
  have htend2 : Tendsto (fun n : ℕ => (n : ℝ) ^ ε₀) atTop atTop :=
    (tendsto_rpow_atTop hε₀).comp tendsto_natCast_atTop_atTop
  have hev1 := htend1.eventually_ge_atTop (2 * ((d_p : ℝ) + 1))
  have hev2 := htend2.eventually_ge_atTop (2 * (((C_p + 1) * 2 ^ d_p : ℕ) : ℝ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hev1.and (hev2.and (eventually_ge_atTop 1)))
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨h1, h2, hn1⟩ := hN₀ n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have h1' : (2 * ((d_p : ℝ) + 1)) * (n : ℝ) ^ ε ≤ (n : ℝ) ^ ε₀ := by
    have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnpos.le ε)
    rwa [← Real.rpow_add hnpos, sub_add_cancel] at hm
  have h2ε1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) := Real.one_le_rpow (by norm_num) (by positivity)
  have hbase : (2 : ℝ) ^ ((n : ℝ) ^ ε) + 1 ≤ 2 * (2 : ℝ) ^ ((n : ℝ) ^ ε) := by linarith
  have hpow : ((2 : ℝ) ^ ((n : ℝ) ^ ε) + 1) ^ d_p ≤
      (2 : ℝ) ^ d_p * (2 : ℝ) ^ ((d_p : ℝ) * (n : ℝ) ^ ε) := by
    calc _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) ^ ε)) ^ d_p := pow_le_pow_left₀ (by positivity) hbase d_p
      _ = (2 : ℝ) ^ d_p * ((2 : ℝ) ^ ((n : ℝ) ^ ε)) ^ d_p := mul_pow _ _ _
      _ = (2 : ℝ) ^ d_p * (2 : ℝ) ^ ((d_p : ℝ) * (n : ℝ) ^ ε) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _) d_p, ← Real.rpow_mul (by norm_num),
            mul_comm (d_p : ℝ)]
  have hC2 : ((C_p : ℝ) * (2 : ℝ) ^ d_p) ≤ (2 : ℝ) ^ (((C_p + 1) * 2 ^ d_p : ℕ) : ℝ) := by
    have hnat : C_p * 2 ^ d_p ≤ 2 ^ ((C_p + 1) * 2 ^ d_p) :=
      (Nat.mul_le_mul_right _ (Nat.le_succ C_p)).trans Nat.lt_two_pow_self.le
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  have hexp : (((C_p + 1) * 2 ^ d_p : ℕ) : ℝ) + (d_p : ℝ) * (n : ℝ) ^ ε ≤ (n : ℝ) ^ ε₀ := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ ε := by positivity
    nlinarith only [h1', h2, hnn]
  calc (C_p : ℝ) * ((2 : ℝ) ^ ((n : ℝ) ^ ε) + 1) ^ d_p
      ≤ (C_p : ℝ) * ((2 : ℝ) ^ d_p * (2 : ℝ) ^ ((d_p : ℝ) * (n : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = ((C_p : ℝ) * (2 : ℝ) ^ d_p) * (2 : ℝ) ^ ((d_p : ℝ) * (n : ℝ) ^ ε) := by ring
    _ ≤ (2 : ℝ) ^ (((C_p + 1) * 2 ^ d_p : ℕ) : ℝ) * (2 : ℝ) ^ ((d_p : ℝ) * (n : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_right hC2 (by positivity)
    _ = (2 : ℝ) ^ ((((C_p + 1) * 2 ^ d_p : ℕ) : ℝ) + (d_p : ℝ) * (n : ℝ) ^ ε) :=
        (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε₀) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

private theorem two_rpow_poly_le_savings {ε δ c₀ : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hδ1 : δ < 1) (hc₀ : 0 < c₀) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (c₀ + 2) * (n : ℝ) ^ δ ≤ (n : ℝ) / 2 ∧
      4 * ((K : ℝ) + 2) * (n : ℝ) ^ ε ≤ c₀ * (n : ℝ) ^ δ ∧
      (2 * (2 : ℝ) ^ ((n : ℝ) ^ ε)) ^ K ≤ (2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ) := by
  have hsub1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - δ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hδ1)).comp tendsto_natCast_atTop_atTop
  have hsub2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ - ε)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hεδ)).comp tendsto_natCast_atTop_atTop
  have hevA := hsub1.eventually_ge_atTop (2 * (c₀ + 2))
  have hevB := hsub2.eventually_ge_atTop (4 * ((K : ℝ) + 2) / c₀)
  have hevC := (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    |>.eventually_ge_atTop ((K : ℝ) + 2)
  filter_upwards [hevA, hevB, hevC, eventually_ge_atTop 1] with n hA hB hC hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have h2n_ge : (c₀ + 2) * (n : ℝ) ^ δ ≤ (n : ℝ) / 2 := by
    have hm := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hnpos.le δ)
    rw [← Real.rpow_add hnpos, sub_add_cancel, Real.rpow_one, mul_assoc] at hm; linarith
  have h4K : 4 * ((K : ℝ) + 2) * (n : ℝ) ^ ε ≤ c₀ * (n : ℝ) ^ δ := by
    have hm := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hnpos.le ε)
    rw [← Real.rpow_add hnpos, sub_add_cancel] at hm
    have hm2 := mul_le_mul_of_nonneg_left hm hc₀.le
    have hcancel : c₀ * (4 * ((K : ℝ) + 2) / c₀ * (n : ℝ) ^ ε) =
        4 * ((K : ℝ) + 2) * (n : ℝ) ^ ε := by field_simp [hc₀.ne']
    linarith
  refine ⟨h2n_ge, h4K, ?_⟩
  have hexp : (K : ℝ) + (K : ℝ) * (n : ℝ) ^ ε ≤ (n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ := by
    dsimp only [Function.comp_apply] at hC
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ ε := by positivity
    have hnd : (0 : ℝ) ≤ (n : ℝ) ^ δ := by positivity
    have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
    have hK_le : (K : ℝ) ≤ (n : ℝ) ^ ε := by linarith
    have hK_mul : (K : ℝ) * (n : ℝ) ^ ε ≤ ((K : ℝ) + 2) * (n : ℝ) ^ ε := by nlinarith
    nlinarith only [h2n_ge, h4K, hK_le, hK_mul, hnn, hnd, hc₀]
  calc (2 * (2 : ℝ) ^ ((n : ℝ) ^ ε)) ^ K
      = (2 : ℝ) ^ ((K : ℝ) + (K : ℝ) * (n : ℝ) ^ ε) := by
          rw [mul_pow, ← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_natCast ((2 : ℝ) ^ _) K,
            ← Real.rpow_mul (by norm_num), mul_comm (K : ℝ), ← Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- Polynomial-slack exact `#(ACC⁰[m] ∘ THR)-SAT` counter: absorbs any fixed polynomial blowup
`C_p * (2 ^ (n ^ ε) + 1) ^ d_p` in circuit encoding length using the Section 1 brute-force fallback
for small `n < N₀`. -/
private theorem exists_acc0Thr_sharpSatCounter_polySlack
    (d : ℕ) {m : ℕ} (hm : 0 < m) (C_p d_p : ℕ) :
    ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∃ (countFn : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ) (T : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ),
        ComputableInO countFn (ACC0Thr.AccThrCircuit.encAccThr 1) encNat T T ∧
        (∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d →
          ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤
            (C_p : ℝ) * ((2 : ℝ) ^ ((c.1 : ℝ) ^ ε) + 1) ^ d_p →
          countFn c = c.2.satCount m) ∧
        ∃ M : ℕ, ∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d →
          ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤
            (C_p : ℝ) * ((2 : ℝ) ^ ((c.1 : ℝ) ^ ε) + 1) ^ d_p →
          (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M := by
  obtain ⟨ε₀, δ, c₀, hε₀, hε₀δ, hδ1, hc₀, count₀, T₀, hcntO, hcorr₀, M₀, htime₀⟩ :=
    exists_acc0Thr_sharpSatCounter d m hm
  let ε : ℝ := ε₀ / (2 * ((d_p : ℝ) + 1))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_lt_ε₀ : ε < ε₀ := by
    dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨N₀, hN₀⟩ := exists_eventually_poly_two_rpow_le hε₀ C_p d_p
  have hlt_pt : ComputableInPolyTime (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 => decide (c.1 < N₀))
      (ACC0Thr.AccThrCircuit.encAccThr 1) encBool := by
    open ComputableInPolyTime in
    have har : ComputableInPolyTime (fun c : Σ n, ACC0Thr.AccThrCircuit n 1 => c.1)
        (ACC0Thr.AccThrCircuit.encAccThr 1) encUnary :=
      (fst encUnary _).comp
        ((id' (encIn := ACC0Thr.AccThrCircuit.encAccThr 1)).of_enc_eq fun _ => rfl)
    exact (unary_le' (unary_add.comp (har.prod (const 1))) (const N₀)).of_enc_eq fun c =>
      congrArg encBool (by
        dsimp only [Function.comp_apply]; rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]; omega)
  obtain ⟨dlt, _, hltDeg⟩ := hlt_pt.exists_degree
  obtain ⟨C_bf, hbf⟩ := computableInO_bruteForceAccThrSatCount m
  let countFn : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ := fun c =>
    if decide (c.1 < N₀) then bruteForceAccThrSatCount m c else count₀ c
  have hite := hltDeg.inO.ite hbf hcntO
  let T : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ := fun c =>
    ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 1) ^ dlt +
      if decide (c.1 < N₀) then
        (2 ^ c.1 + 1) ^ C_bf * ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 1) ^ C_bf
      else T₀ c
  have hcomp : ComputableInO countFn (ACC0Thr.AccThrCircuit.encAccThr 1) encNat T T := hite
  -- Absorb `((|enc c| + 1) ^ dlt)` into `O(2 ^ (n - (c₀ / 2) * n ^ δ))`
  let L_small : ℕ := C_p * (2 ^ N₀ + 2) ^ d_p + 2
  have hev_dlt : ∀ᶠ n : ℕ in atTop,
      ((C_p : ℝ) * ((2 : ℝ) ^ ((n : ℝ) ^ ε) + 1) ^ d_p + 1) ^ dlt ≤
        (2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ) := by
    filter_upwards [two_rpow_poly_le_savings hε₀ hε₀δ hδ1 hc₀ dlt,
      eventually_ge_atTop N₀] with n ⟨_, _, hpow⟩ hn
    have hbase : (C_p : ℝ) * ((2 : ℝ) ^ ((n : ℝ) ^ ε) + 1) ^ d_p + 1 ≤
        2 * (2 : ℝ) ^ ((n : ℝ) ^ ε₀) := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε₀) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      linarith [hN₀ n hn]
    exact (pow_le_pow_left₀ (by positivity) hbase dlt).trans hpow
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hev_dlt
  let N_cut := max N₀ N₂
  let L_cut : ℕ := C_p * (2 ^ N_cut + 2) ^ d_p + 2
  let M_fin : ℕ :=
    M₀ + L_cut ^ dlt + (2 ^ N_cut + 1) ^ C_bf * L_cut ^ C_bf + 4
  refine ⟨ε, δ, c₀ / 2, hε_pos, lt_trans hε_lt_ε₀ hε₀δ, hδ1, by positivity,
    countFn, T, hcomp, fun c hd hlen => ?_, M_fin, fun c hd hlen => ?_⟩
  · dsimp only [countFn]
    by_cases hlt : c.1 < N₀
    · simp only [hlt, decide_true, ↓reduceIte]
      exact bruteForceAccThrSatCount_eq m c
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hcorr₀ c hd (hlen.trans (hN₀ c.1 (Nat.le_of_not_lt hlt)))
  · have hlen_le_cut : ∀ (_ : c.1 < N_cut), ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) + 1 ≤
        (L_cut : ℝ) := fun hc => by
      have hε_le1 : ε ≤ 1 := hε_lt_ε₀.le.trans (hε₀δ.le.trans hδ1.le)
      have hpow : (c.1 : ℝ) ^ ε ≤ (N_cut : ℝ) := by
        cases hc0 : c.1 with
        | zero => simp [hε_pos.ne']
        | succ k =>
          have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
          have h2 := Real.rpow_le_rpow_of_exponent_le h1 hε_le1
          rw [Real.rpow_one] at h2
          have h3 : ((k + 1 : ℕ) : ℝ) ≤ (N_cut : ℝ) := by exact_mod_cast (hc0 ▸ hc.le)
          linarith
      have h2pow : (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) ≤ (2 : ℝ) ^ N_cut := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow
      have hsub : ((C_p : ℝ) * ((2 : ℝ) ^ ((c.1 : ℝ) ^ ε) + 1) ^ d_p) ≤
          (C_p : ℝ) * ((2 : ℝ) ^ N_cut + 2) ^ d_p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d_p)
          (Nat.cast_nonneg _)
      dsimp only [L_cut]; push_cast; linarith
    have h2_mono : (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) ≤
        (2 : ℝ) ^ ((c.1 : ℝ) - (c₀ / 2) * (c.1 : ℝ) ^ δ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) c.1) δ])
    dsimp only [T]
    by_cases hlt0 : c.1 < N₀
    · have hcut : c.1 < N_cut := lt_of_lt_of_le hlt0 (le_max_left N₀ N₂)
      simp only [hlt0, decide_true, ↓reduceIte]
      have hL := hlen_le_cut hcut
      have h2c : (2 : ℝ) ^ c.1 + 1 ≤ (2 : ℝ) ^ N_cut + 1 := by
        have : 2 ^ c.1 ≤ 2 ^ N_cut := Nat.pow_le_pow_right two_pos hcut.le
        exact_mod_cast Nat.add_le_add_right this 1
      have hT1 : (((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 1 : ℕ) : ℝ) ^ dlt ≤
          (L_cut : ℝ) ^ dlt :=
        pow_le_pow_left₀ (by positivity) (by push_cast; exact hL) dlt
      have hT2 : ((2 ^ c.1 + 1 : ℕ) : ℝ) ^ C_bf *
          (((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 1 : ℕ) : ℝ) ^ C_bf ≤
          ((2 ^ N_cut + 1 : ℕ) : ℝ) ^ C_bf * (L_cut : ℝ) ^ C_bf :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (by push_cast; exact h2c) C_bf)
          (pow_le_pow_left₀ (by positivity) (by push_cast; exact hL) C_bf)
          (by positivity) (by positivity)
      have hM_ge : (L_cut : ℝ) ^ dlt + ((2 ^ N_cut + 1 : ℕ) : ℝ) ^ C_bf * (L_cut : ℝ) ^ C_bf ≤
          (M_fin : ℝ) := by
        dsimp only [M_fin]; push_cast; linarith [show (0 : ℝ) ≤ (M₀ : ℝ) by positivity]
      have hnn : (0 : ℝ) ≤ (M_fin : ℝ) * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ / 2 * (c.1 : ℝ) ^ δ) := by
        positivity
      push_cast at hT1 hT2 hM_ge ⊢; linarith
    · simp only [hlt0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hge0 : N₀ ≤ c.1 := Nat.le_of_not_lt hlt0
      have ht0 := htime₀ c hd (hlen.trans (hN₀ c.1 hge0))
      have ht0' : (T₀ c : ℝ) ≤ (M₀ : ℝ) * (2 : ℝ) ^ ((c.1 : ℝ) - (c₀ / 2) * (c.1 : ℝ) ^ δ) +
          (M₀ : ℝ) := ht0.trans (add_le_add
        (mul_le_mul_of_nonneg_left h2_mono (Nat.cast_nonneg _)) le_rfl)
      by_cases hlt2 : c.1 < N₂
      · have hL := hlen_le_cut (lt_of_lt_of_le hlt2 (le_max_right N₀ N₂))
        have hT1 : (((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 1 : ℕ) : ℝ) ^ dlt ≤
            (L_cut : ℝ) ^ dlt := pow_le_pow_left₀ (by positivity) (by push_cast; exact hL) dlt
        have hM0 : (M₀ : ℝ) ≤ (M_fin : ℝ) := by
          exact_mod_cast (by dsimp only [M_fin]; omega : M₀ ≤ M_fin)
        have hM1 : (M₀ : ℝ) + (L_cut : ℝ) ^ dlt ≤ (M_fin : ℝ) := by
          dsimp only [M_fin]; push_cast
          linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ N_cut + 1) ^ C_bf * (L_cut : ℝ) ^ C_bf by
            positivity]
        have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) - (c₀ / 2) * (c.1 : ℝ) ^ δ) := by positivity
        push_cast at hT1 hM1 ⊢; nlinarith only [ht0', hT1, hM0, hM1, h2pos]
      · have hT1 : (((ACC0Thr.AccThrCircuit.encAccThr 1 c).length + 1 : ℕ) : ℝ) ^ dlt ≤
            (2 : ℝ) ^ ((c.1 : ℝ) - (c₀ / 2) * (c.1 : ℝ) ^ δ) :=
          (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) dlt).trans
            (hN₂ c.1 (Nat.le_of_not_lt hlt2))
        have hM1 : (M₀ : ℝ) + 1 ≤ (M_fin : ℝ) := by
          dsimp only [M_fin]; push_cast
          linarith [show (0 : ℝ) ≤ (L_cut : ℝ) ^ dlt by positivity,
            show (0 : ℝ) ≤ ((2 : ℝ) ^ N_cut + 1) ^ C_bf * (L_cut : ℝ) ^ C_bf by positivity]
        have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) - (c₀ / 2) * (c.1 : ℝ) ^ δ) := by positivity
        push_cast at hT1 hM1 ⊢; nlinarith only [ht0', hT1, hM1, h2pos]

/-- **Exact native `MultiTapeTM` `#(AND_r ∘ (ACC⁰[m] ∘ THR))-SAT` counter** (for arbitrary list
arity `r`): unconditionally, for every top depth `d` and modulus `m > 0`, counts
`andCountAccThr m n specs` exactly in deterministic time and space `O(2 ^ (n - c₀ * n ^ δ))`
whenever every spec in `specs` has valid top depth `≤ d` and `|enc (n, specs)| ≤ 2 ^ (n ^ ε)`. -/
theorem exists_andAcc0Thr_sharpSatCounter :
    ∀ (d m : ℕ), 0 < m →
      ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∃ (countAnd : ℕ × List AccThrRawSpec → ℕ) (T : ℕ × List AccThrRawSpec → ℕ),
          ComputableInO countAnd encAndAccThrQuery encNat T T ∧
          (∀ p : ℕ × List AccThrRawSpec,
            (∀ s ∈ p.2, ∃ top : Circuit Unbounded.extSignature (p.1 + s.thr.length) 1,
              Circuit.ofCode (σ := Unbounded.extSignature) (p.1 + s.thr.length) 1 s.topCode =
                some top ∧ top.depth ≤ d) →
            ((encAndAccThrQuery p).length : ℝ) ≤ (2 : ℝ) ^ ((p.1 : ℝ) ^ ε) →
            countAnd p = andCountAccThr m p.1 p.2) ∧
          ∃ M : ℕ, ∀ p : ℕ × List AccThrRawSpec,
            (∀ s ∈ p.2, ∃ top : Circuit Unbounded.extSignature (p.1 + s.thr.length) 1,
              Circuit.ofCode (σ := Unbounded.extSignature) (p.1 + s.thr.length) 1 s.topCode =
                some top ∧ top.depth ≤ d) →
            ((encAndAccThrQuery p).length : ℝ) ≤ (2 : ℝ) ^ ((p.1 : ℝ) ^ ε) →
            (T p : ℝ) ≤ M * (2 : ℝ) ^ ((p.1 : ℝ) - c₀ * (p.1 : ℝ) ^ δ) + M := by
  intro d m hm
  let encP := encAndAccThrQuery
  have hbuildP : ComputableInPolyTime
      (fun p : ℕ × List AccThrRawSpec => (andRawAccThrSpecs p.1 p.2).toOptCircuit p.1)
      encP (encOption (ACC0Thr.AccThrCircuit.encAccThr 1)) :=
    computableInPolyTime_accThrRawSpec_toOptCircuit.comp
      ((ComputableInPolyTime.fst encUnary (encList encAccThrRawSpec)).prod
        computableInPolyTime_andRawAccThrSpecs)
  obtain ⟨d_b_t, d_b_l, hbuildDeg⟩ := hbuildP.exists_degree
  obtain ⟨C_b, hCb_len⟩ := hbuildDeg.2
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ1, hc₀, countFn, T_s, hcntO, hcorr_s, M_s, htime_s⟩ :=
    exists_acc0Thr_sharpSatCounter_polySlack (d + 1) hm (C_b + 1) d_b_l
  let defaultC : Σ k, ACC0Thr.AccThrCircuit k 1 :=
    ⟨0, ⟨[], Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 0)) Fin.elim0⟩⟩
  have hisSomeO := (ComputableInDegree.isSome (ACC0Thr.AccThrCircuit.encAccThr 1)).inO_one.comp
    hbuildDeg.inO
  have hgetDO := (ComputableInDegree.getD (enc₁ := ACC0Thr.AccThrCircuit.encAccThr 1)
    (enc := encOption (ACC0Thr.AccThrCircuit.encAccThr 1)) defaultC).inO_one.comp hbuildDeg.inO
  let countAnd (p : ℕ × List AccThrRawSpec) : ℕ :=
    match (andRawAccThrSpecs p.1 p.2).toOptCircuit p.1 with
    | some c => countFn c
    | none => 0
  have hopt_ite : ∀ o : Option (Σ k, ACC0Thr.AccThrCircuit k 1),
      (if o.isSome = true then countFn (o.getD defaultC) else 0) =
        match o with | some c => countFn c | none => 0 := fun o => by cases o <;> rfl
  have hrawO := (hisSomeO.ite (hcntO.comp hgetDO) (ComputableInO.const (0 : ℕ))).of_enc_eq
    (g := countAnd) fun p => congrArg encNat (hopt_ite _).symm
  let d_tot := max d_b_t d_b_l + 1
  let T (p : ℕ × List AccThrRawSpec) : ℕ :=
    ((encP p).length + 1) ^ d_tot +
      match (andRawAccThrSpecs p.1 p.2).toOptCircuit p.1 with
      | some c => T_s c
      | none => 0
  have hbdT (p : ℕ × List AccThrRawSpec) :
      ((encP p).length + 1) ^ d_b_t +
          (encOption (ACC0Thr.AccThrCircuit.encAccThr 1)
            ((andRawAccThrSpecs p.1 p.2).toOptCircuit p.1)).length +
          (if ((andRawAccThrSpecs p.1 p.2).toOptCircuit p.1).isSome = true then
            ((encP p).length + 1) ^ d_b_t +
              (encOption (ACC0Thr.AccThrCircuit.encAccThr 1)
                ((andRawAccThrSpecs p.1 p.2).toOptCircuit p.1)).length +
              T_s (((andRawAccThrSpecs p.1 p.2).toOptCircuit p.1).getD defaultC)
          else (encP p).length) ≤
        (4 * C_b + 16) * (T p + 1) := by
    set Lp := (encP p).length + 1
    have hLp1 : 1 ≤ Lp := Nat.succ_pos _
    have h1 : Lp ^ d_b_t ≤ Lp ^ d_tot := Nat.pow_le_pow_right hLp1 (by dsimp only [d_tot]; omega)
    have h2 : Lp ^ d_b_l ≤ Lp ^ d_tot := Nat.pow_le_pow_right hLp1 (by dsimp only [d_tot]; omega)
    have h3 : Lp ≤ Lp ^ d_tot := Nat.le_self_pow (by dsimp only [d_tot]; omega) Lp
    have hopt : (encOption (ACC0Thr.AccThrCircuit.encAccThr 1)
        ((andRawAccThrSpecs p.1 p.2).toOptCircuit p.1)).length ≤ C_b * Lp ^ d_tot :=
      (hCb_len p).trans (Nat.mul_le_mul_left C_b h2)
    dsimp only [T]
    rw [show (encP p).length + 1 = Lp from rfl]
    have hLp_len : (encP p).length ≤ Lp := Nat.le_succ _
    cases ho : (andRawAccThrSpecs p.1 p.2).toOptCircuit p.1 with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [ho] at hopt
      have hdist : (4 * C_b + 16) * (Lp ^ d_tot + 1) =
          4 * (C_b * Lp ^ d_tot) + 16 * Lp ^ d_tot + (4 * C_b + 16) := by ring
      omega
    | some c =>
      simp only [Option.isSome_some, Option.getD_some, ↓reduceIte]
      rw [ho] at hopt
      have hKT : T_s c ≤ (4 * C_b + 16) * T_s c := Nat.le_mul_of_pos_left _ (by omega)
      have hdist : (4 * C_b + 16) * (Lp ^ d_tot + T_s c + 1) =
          4 * (C_b * Lp ^ d_tot) + 16 * Lp ^ d_tot + (4 * C_b + 16) * T_s c +
            (4 * C_b + 16) := by ring
      omega
  have hcomp : ComputableInO countAnd encP encNat T T := hrawO.mono (4 * C_b + 16) hbdT hbdT
  -- Absorb `((|enc p| + 1) ^ d_tot)` into `O(2 ^ (n - (c₀ / 2) * n ^ δ))`
  have hev_p : ∀ᶠ n : ℕ in atTop,
      ((2 : ℝ) ^ ((n : ℝ) ^ ε) + 1) ^ d_tot ≤ (2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ) := by
    filter_upwards [two_rpow_poly_le_savings hε hεδ hδ1 hc₀ d_tot] with n ⟨_, _, hpow⟩
    have hbase : (2 : ℝ) ^ ((n : ℝ) ^ ε) + 1 ≤ 2 * (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
      linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ε)]
    exact (pow_le_pow_left₀ (by positivity) hbase d_tot).trans hpow
  obtain ⟨N_p, hN_p⟩ := eventually_atTop.1 hev_p
  let M_fin : ℕ := M_s + (2 ^ N_p + 2) ^ d_tot + 4
  have hvalid_enc (p : ℕ × List AccThrRawSpec) {C : ACC0Thr.AccThrCircuit p.1 1}
      (hopt : (andRawAccThrSpecs p.1 p.2).toOptCircuit p.1 = some ⟨p.1, C⟩)
      (hlen : ((encAndAccThrQuery p).length : ℝ) ≤ (2 : ℝ) ^ ((p.1 : ℝ) ^ ε)) :
      ((ACC0Thr.AccThrCircuit.encAccThr 1 ⟨p.1, C⟩).length : ℝ) ≤
        ((C_b + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ ((p.1 : ℝ) ^ ε) + 1) ^ d_b_l := by
    have h1 : (ACC0Thr.AccThrCircuit.encAccThr 1 ⟨p.1, C⟩).length ≤
        C_b * ((encP p).length + 1) ^ d_b_l := by
      have ho := hCb_len p; dsimp only at ho
      rw [hopt, encOption_some, List.length_cons] at ho; omega
    have h2 : ((ACC0Thr.AccThrCircuit.encAccThr 1 ⟨p.1, C⟩).length : ℝ) ≤
        (C_b : ℝ) * ((encP p).length + 1 : ℝ) ^ d_b_l := by exact_mod_cast h1
    have h3 : ((encP p).length + 1 : ℝ) ^ d_b_l ≤ ((2 : ℝ) ^ ((p.1 : ℝ) ^ ε) + 1) ^ d_b_l :=
      pow_le_pow_left₀ (by positivity) (by linarith) d_b_l
    have h4 : (C_b : ℝ) ≤ ((C_b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ C_b
    exact h2.trans (mul_le_mul h4 h3 (by positivity) (by positivity))
  refine ⟨ε, δ, c₀ / 2, hε, hεδ, hδ1, by positivity, countAnd, T, hcomp,
    fun p hvalid hlen => ?_, M_fin, fun p hvalid hlen => ?_⟩
  · obtain ⟨C, hopt, hdep, hsat⟩ := andRawAccThrSpecs_spec m d p.1 p.2 hvalid
    dsimp only [countAnd]; rw [hopt]
    exact (hcorr_s ⟨p.1, C⟩ hdep (hvalid_enc p hopt hlen)).trans hsat
  · obtain ⟨C, hopt, hdep, _⟩ := andRawAccThrSpecs_spec m d p.1 p.2 hvalid
    have ht_s := htime_s ⟨p.1, C⟩ hdep (hvalid_enc p hopt hlen)
    have h2_mono : (2 : ℝ) ^ ((p.1 : ℝ) - c₀ * (p.1 : ℝ) ^ δ) ≤
        (2 : ℝ) ^ ((p.1 : ℝ) - (c₀ / 2) * (p.1 : ℝ) ^ δ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) p.1) δ])
    have hts' : (T_s ⟨p.1, C⟩ : ℝ) ≤
        (M_s : ℝ) * (2 : ℝ) ^ ((p.1 : ℝ) - (c₀ / 2) * (p.1 : ℝ) ^ δ) + (M_s : ℝ) :=
      ht_s.trans (add_le_add (mul_le_mul_of_nonneg_left h2_mono (Nat.cast_nonneg _)) le_rfl)
    dsimp only [T]; rw [hopt]
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((p.1 : ℝ) - (c₀ / 2) * (p.1 : ℝ) ^ δ) := by positivity
    by_cases hlt : p.1 < N_p
    · have hpow_le : (((encP p).length + 1 : ℕ) : ℝ) ^ d_tot ≤ ((2 ^ N_p + 2 : ℕ) : ℝ) ^ d_tot := by
        have hε1 : ε ≤ 1 := hεδ.le.trans hδ1.le
        have hpe : (p.1 : ℝ) ^ ε ≤ (N_p : ℝ) := by
          cases hp0 : p.1 with
          | zero => simp [hε.ne']
          | succ k =>
            have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
            have h2 := Real.rpow_le_rpow_of_exponent_le h1 hε1
            rw [Real.rpow_one] at h2
            have h3 : ((k + 1 : ℕ) : ℝ) ≤ (N_p : ℝ) := by exact_mod_cast (hp0 ▸ hlt.le)
            linarith
        have h2p : (2 : ℝ) ^ ((p.1 : ℝ) ^ ε) ≤ (2 : ℝ) ^ N_p := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hpe
        refine pow_le_pow_left₀ (by positivity) ?_ d_tot
        push_cast; linarith
      have hM1 : (M_s : ℝ) ≤ (M_fin : ℝ) := by
        exact_mod_cast (by dsimp only [M_fin]; omega : M_s ≤ M_fin)
      have hM2 : (M_s : ℝ) + ((2 ^ N_p + 2 : ℕ) : ℝ) ^ d_tot ≤ (M_fin : ℝ) := by
        dsimp only [M_fin]; push_cast; linarith
      push_cast at hpow_le hM2 ⊢; nlinarith only [hts', hpow_le, hM1, hM2, h2pos]
    · have hpow_le : (((encP p).length + 1 : ℕ) : ℝ) ^ d_tot ≤
          (2 : ℝ) ^ ((p.1 : ℝ) - (c₀ / 2) * (p.1 : ℝ) ^ δ) :=
        (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) d_tot).trans
          (hN_p p.1 (Nat.le_of_not_lt hlt))
      have hM1 : (M_s : ℝ) + 1 ≤ (M_fin : ℝ) := by
        dsimp only [M_fin]; push_cast
        linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ N_p + 2) ^ d_tot by positivity]
      push_cast at hpow_le hM1 ⊢; nlinarith only [hts', hpow_le, hM1, h2pos]

/-- One weighted term `(weight, spec)` of an integer linear combination of `ACC⁰[m] ∘ THR`
circuits (`ℤ-SUM ∘ (ACC⁰[m] ∘ THR)`). -/
structure IntSumAccThrTerm where
  /-- Signed binary integer coefficient (`encIntBin`). -/
  weight : ℤ
  /-- Serialized `AccThrRawSpec` circuit specification. -/
  spec : AccThrRawSpec
  deriving DecidableEq

/-- Binary-tape encoding of `IntSumAccThrTerm`. -/
enc_structure encIntSumAccThrTerm : IntSumAccThrTerm where
  weight : encIntBin,
  spec : encAccThrRawSpec

/-- Integer linear combination of single-output `ACC⁰[m] ∘ THR` circuits on `numInputs` inputs
(`ℤ-SUM ∘ (ACC⁰[m] ∘ THR)`). Malformed terms evaluate to `0` so semantics are total. -/
structure IntSumAccThrInstance where
  /-- Number of primary Boolean inputs (unary). -/
  numInputs : ℕ
  /-- Weighted `ACC⁰[m] ∘ THR` terms. -/
  terms : List IntSumAccThrTerm
  deriving DecidableEq

/-- Binary-tape encoding of `IntSumAccThrInstance`. -/
enc_structure encIntSumAccThrInstance : IntSumAccThrInstance where
  numInputs : encUnary,
  terms : (encList encIntSumAccThrTerm)

/-- Pointwise evaluation of one `IntSumAccThrTerm` at `x : BitString n` under modulus `m`. -/
@[expose] def IntSumAccThrTerm.eval (m n : ℕ) (t : IntSumAccThrTerm) (x : BitString n) : ℤ :=
  t.weight * ((t.spec.eval m n x).toNat : ℤ)

/-- Exact total sum of one `IntSumAccThrTerm` over all `x : BitString n`. -/
@[expose] def IntSumAccThrTerm.satContribution (m n : ℕ) (t : IntSumAccThrTerm) : ℤ :=
  t.weight * (t.spec.satCount m n : ℤ)

/-- Pointwise evaluation of an `IntSumAccThrInstance` at `x : BitString inst.numInputs`. -/
@[expose] def IntSumAccThrInstance.evalAt (m : ℕ) (inst : IntSumAccThrInstance)
    (x : BitString inst.numInputs) : ℤ :=
  (inst.terms.map fun t => t.eval m inst.numInputs x).sum

/-- Total sum of `inst.evalAt m x` over all `x : BitString inst.numInputs`. -/
@[expose] def IntSumAccThrInstance.totalSum (m : ℕ) (inst : IntSumAccThrInstance) : ℤ :=
  ∑ x : BitString inst.numInputs, inst.evalAt m x

/-- Depth bound on every well-formed term of an `IntSumAccThrInstance`. -/
@[expose] def IntSumAccThrInstance.DepthAtMost (d : ℕ) (inst : IntSumAccThrInstance) : Prop :=
  ∀ t ∈ inst.terms, ∀ top : Circuit Unbounded.extSignature (inst.numInputs + t.spec.thr.length) 1,
    Circuit.ofCode (σ := Unbounded.extSignature) (inst.numInputs + t.spec.thr.length) 1
      t.spec.topCode = some top → top.depth ≤ d

private theorem sum_accThrTerm_eval_eq (m n : ℕ) (t : IntSumAccThrTerm) :
    (∑ x : BitString n, t.eval m n x) = t.satContribution m n := by
  dsimp only [IntSumAccThrTerm.eval, IntSumAccThrTerm.satContribution, AccThrRawSpec.satCount]
  rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  cases t.spec.eval m n x <;> rfl

/-- Linearity of `totalSum`: `∑ x, ∑ t, w_t * C_t(x) = ∑ t, w_t * #SAT(C_t)`. -/
theorem IntSumAccThrInstance.totalSum_eq_sum_satContribution (m : ℕ) (inst : IntSumAccThrInstance) :
    inst.totalSum m = (inst.terms.map fun t => t.satContribution m inst.numInputs).sum := by
  dsimp only [IntSumAccThrInstance.totalSum, IntSumAccThrInstance.evalAt]
  induction inst.terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, sum_accThrTerm_eval_eq, ih]

private theorem intSum_mul_env {ε δ c₁ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hδ1 : δ < 1)
    (hc₁ : 0 < c₁) (C_p D_p M_s : ℕ) :
    ∃ M_fin : ℕ, ∀ (n L T : ℕ), (L : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) →
      (T : ℝ) ≤ (C_p : ℝ) * ((L : ℝ) + 1) ^ D_p + ((L : ℝ) + 1) *
        ((M_s : ℝ) * (2 : ℝ) ^ ((n : ℝ) - c₁ * (n : ℝ) ^ δ) + (M_s : ℝ)) →
      (T : ℝ) ≤ (M_fin : ℝ) * (2 : ℝ) ^ ((n : ℝ) - (c₁ / 2) * (n : ℝ) ^ δ) + (M_fin : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (two_rpow_poly_le_savings hε hεδ hδ1 hc₁ D_p)
  let M_fin : ℕ :=
    C_p + 4 * M_s + C_p * (2 ^ N₀ + 2) ^ D_p + (2 ^ N₀ + 2) * (M_s * 2 ^ N₀ + M_s) + 8
  refine ⟨M_fin, fun n L T hL hT => ?_⟩
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (c₁ / 2) * (n : ℝ) ^ δ) := by positivity
  by_cases hlt : n < N₀
  · have hε1 : ε ≤ 1 := hεδ.le.trans hδ1.le
    have hne : (n : ℝ) ^ ε ≤ (N₀ : ℝ) := by
      cases hn0 : n with
      | zero => simp [hε.ne']
      | succ k =>
        have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        have h2 := Real.rpow_le_rpow_of_exponent_le h1 hε1
        rw [Real.rpow_one] at h2
        have h3 : ((k + 1 : ℕ) : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (hn0 ▸ hlt.le)
        linarith
    have hL_le : (L : ℝ) + 1 ≤ (2 : ℝ) ^ N₀ + 2 := by
      have : (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ (2 : ℝ) ^ N₀ := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hne
      linarith
    have h2sub : (2 : ℝ) ^ ((n : ℝ) - c₁ * (n : ℝ) ^ δ) ≤ (2 : ℝ) ^ N₀ := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hlt.le
      linarith [mul_nonneg hc₁.le (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) δ)]
    have hT1 : (C_p : ℝ) * ((L : ℝ) + 1) ^ D_p ≤ (C_p : ℝ) * ((2 : ℝ) ^ N₀ + 2) ^ D_p :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL_le D_p) (Nat.cast_nonneg _)
    have hT2 : ((L : ℝ) + 1) * ((M_s : ℝ) * (2 : ℝ) ^ ((n : ℝ) - c₁ * (n : ℝ) ^ δ) + (M_s : ℝ)) ≤
        ((2 : ℝ) ^ N₀ + 2) * ((M_s : ℝ) * (2 : ℝ) ^ N₀ + (M_s : ℝ)) :=
      mul_le_mul hL_le
        (add_le_add (mul_le_mul_of_nonneg_left h2sub (Nat.cast_nonneg _)) le_rfl)
        (by positivity) (by positivity)
    have hM_ge : (C_p : ℝ) * ((2 : ℝ) ^ N₀ + 2) ^ D_p +
        ((2 : ℝ) ^ N₀ + 2) * ((M_s : ℝ) * (2 : ℝ) ^ N₀ + (M_s : ℝ)) ≤ (M_fin : ℝ) := by
      dsimp only [M_fin]; push_cast
      linarith [show (0 : ℝ) ≤ (C_p : ℝ) + 4 * (M_s : ℝ) by positivity]
    have hMn : (0 : ℝ) ≤ (M_fin : ℝ) * (2 : ℝ) ^ ((n : ℝ) - (c₁ / 2) * (n : ℝ) ^ δ) := by
      positivity
    linarith
  · obtain ⟨h2n_ge, h4d, hpow_base⟩ := hN₀ n (Nat.le_of_not_lt hlt)
    have hL1 : (L : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
      linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ε)]
    have hnn_e : (0 : ℝ) ≤ (n : ℝ) ^ ε := by positivity
    have hnn_d : (0 : ℝ) ≤ (n : ℝ) ^ δ := by positivity
    have hpow : ((L : ℝ) + 1) ^ D_p ≤ (2 : ℝ) ^ ((n : ℝ) - (c₁ / 2) * (n : ℝ) ^ δ) :=
      (pow_le_pow_left₀ (by positivity) hL1 D_p).trans hpow_base
    have h2e_le : (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ (2 : ℝ) ^ ((c₁ / 2) * (n : ℝ) ^ δ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [h4d, hnn_e])
    have hterm1 : ((L : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) - c₁ * (n : ℝ) ^ δ) ≤
        2 * (2 : ℝ) ^ ((n : ℝ) - (c₁ / 2) * (n : ℝ) ^ δ) := by
      have hc : (2 : ℝ) ^ ((c₁ / 2) * (n : ℝ) ^ δ) * (2 : ℝ) ^ ((n : ℝ) - c₁ * (n : ℝ) ^ δ) ≤
          (2 : ℝ) ^ ((n : ℝ) - (c₁ / 2) * (n : ℝ) ^ δ) := by
        rw [← Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc _ ≤ (2 * (2 : ℝ) ^ ((c₁ / 2) * (n : ℝ) ^ δ)) *
            (2 : ℝ) ^ ((n : ℝ) - c₁ * (n : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_right (hL1.trans (by linarith)) (by positivity)
        _ = 2 * ((2 : ℝ) ^ ((c₁ / 2) * (n : ℝ) ^ δ) *
            (2 : ℝ) ^ ((n : ℝ) - c₁ * (n : ℝ) ^ δ)) := by ring
        _ ≤ 2 * (2 : ℝ) ^ ((n : ℝ) - (c₁ / 2) * (n : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_left hc (by norm_num)
    have hterm2 : (L : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ ((n : ℝ) - (c₁ / 2) * (n : ℝ) ^ δ) := by
      have hexp2 : (n : ℝ) ^ ε ≤ (n : ℝ) - (c₁ / 2) * (n : ℝ) ^ δ := by
        have hdnn : (0 : ℝ) ≤ (D_p : ℝ) := Nat.cast_nonneg _
        nlinarith only [h2n_ge, h4d, hnn_e, hnn_d, hdnn, hc₁]
      exact hL1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp2) (by norm_num))
    have hM_ge : (C_p : ℝ) + 4 * (M_s : ℝ) ≤ (M_fin : ℝ) := by
      dsimp only [M_fin]; push_cast
      linarith [show (0 : ℝ) ≤ (C_p : ℝ) * ((2 : ℝ) ^ N₀ + 2) ^ D_p by positivity,
        show (0 : ℝ) ≤ ((2 : ℝ) ^ N₀ + 2) * ((M_s : ℝ) * (2 : ℝ) ^ N₀ + (M_s : ℝ)) by positivity]
    have hCp : (0 : ℝ) ≤ (C_p : ℝ) := Nat.cast_nonneg _
    have hMs : (0 : ℝ) ≤ (M_s : ℝ) := Nat.cast_nonneg _
    have hdist : ((L : ℝ) + 1) * ((M_s : ℝ) * (2 : ℝ) ^ ((n : ℝ) - c₁ * (n : ℝ) ^ δ) + (M_s : ℝ)) =
        (M_s : ℝ) * (((L : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) - c₁ * (n : ℝ) ^ δ)) +
          (M_s : ℝ) * ((L : ℝ) + 1) := by ring
    nlinarith only [hT, hdist, hpow, hterm1, hterm2, hM_ge, hCp, hMs, h2pos]

/-- **Exact native `MultiTapeTM` `ℤ`-linear `#(ACC⁰[m] ∘ THR)-SAT` evaluator**: unconditionally,
for every constant top depth `d` and modulus `m > 0`, computes
`inst.totalSum m = ∑_{x ∈ {0,1}^n} ∑_j w_j · C_j(x)` exactly in deterministic time and space
`O(2 ^ (n - c₀ * n ^ δ))` whenever `inst.DepthAtMost d` and
`|encIntSumAccThrInstance inst| ≤ 2 ^ (n ^ ε)`. -/
theorem exists_intLinearAcc0Thr_sharpSatCounter :
    ∀ (d m : ℕ), 0 < m →
      ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∃ (evalSum : IntSumAccThrInstance → ℤ) (T : IntSumAccThrInstance → ℕ),
          ComputableInO evalSum encIntSumAccThrInstance encIntBin T T ∧
          (∀ inst : IntSumAccThrInstance, inst.DepthAtMost d →
            ((encIntSumAccThrInstance inst).length : ℝ) ≤ (2 : ℝ) ^ ((inst.numInputs : ℝ) ^ ε) →
            evalSum inst = inst.totalSum m) ∧
          ∃ M : ℕ, ∀ inst : IntSumAccThrInstance, inst.DepthAtMost d →
            ((encIntSumAccThrInstance inst).length : ℝ) ≤ (2 : ℝ) ^ ((inst.numInputs : ℝ) ^ ε) →
            (T inst : ℝ) ≤
              M * (2 : ℝ) ^ ((inst.numInputs : ℝ) - c₀ * (inst.numInputs : ℝ) ^ δ) + M := by
  intro d m hm
  let encTermIn := encProd encUnary encIntSumAccThrTerm
  have hoptP : ComputableInPolyTime
      (fun q : ℕ × IntSumAccThrTerm => q.2.spec.toOptCircuit q.1)
      encTermIn (encOption (ACC0Thr.AccThrCircuit.encAccThr 1)) :=
    computableInPolyTime_accThrRawSpec_toOptCircuit.comp
      ((ComputableInPolyTime.fst _ _).prod
        (encIntSumAccThrTerm_spec_polyTime (ComputableInPolyTime.snd _ _)))
  obtain ⟨d_opt_t, d_opt_l, hoptDeg⟩ := hoptP.exists_degree
  obtain ⟨C_opt, hCopt⟩ := hoptDeg.2
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ1, hc₀, countFn, T_s, hcntO, hcorr_s, M_s, htime_s⟩ :=
    exists_acc0Thr_sharpSatCounter_polySlack d hm 8 1
  -- Term evaluator `termVal (n, t) := t.weight * min (countFn c) (2 ^ n)`
  let capCount (c : Σ k, ACC0Thr.AccThrCircuit k 1) : ℕ := min (countFn c) (2 ^ c.1)
  let termVal (q : ℕ × IntSumAccThrTerm) : ℤ :=
    q.2.weight * ((match q.2.spec.toOptCircuit q.1 with
      | some c => capCount c | none => 0 : ℕ) : ℤ)
  let evalSum (inst : IntSumAccThrInstance) : ℤ :=
    (inst.terms.map fun t => termVal (inst.numInputs, t)).sum
  let defaultC : Σ k, ACC0Thr.AccThrCircuit k 1 :=
    ⟨0, ⟨[], Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 0)) Fin.elim0⟩⟩
  have hisSomeO :=
    (ComputableInDegree.isSome (ACC0Thr.AccThrCircuit.encAccThr 1)).inO_one.comp hoptDeg.inO
  have hgetDO := (ComputableInDegree.getD (enc₁ := ACC0Thr.AccThrCircuit.encAccThr 1)
    (enc := encOption (ACC0Thr.AccThrCircuit.encAccThr 1)) defaultC).inO_one.comp hoptDeg.inO
  have hrawCntO := hisSomeO.ite (hcntO.comp hgetDO) (ComputableInO.const (0 : ℕ))
  have htwoP : ComputableInPolyTime (fun q : ℕ × IntSumAccThrTerm => 2 ^ q.1) encTermIn encNat :=
    ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.fst _ _)
  have hwtP : ComputableInPolyTime (fun q : ℕ × IntSumAccThrTerm => q.2.weight)
      encTermIn encIntBin := encIntSumAccThrTerm_weight_polyTime (ComputableInPolyTime.snd _ _)
  have hminP : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2) (encProd encNat encNat) encNat :=
    ((ComputableInPolyTime.binary_le' (ComputableInPolyTime.fst encNat encNat)
      (ComputableInPolyTime.snd encNat encNat)).ite (ComputableInPolyTime.fst encNat encNat)
      (ComputableInPolyTime.snd encNat encNat)).of_enc_eq fun p => congrArg encNat (by
        simp only [decide_eq_true_eq]; split_ifs with h
        · exact Nat.min_eq_left h
        · exact Nat.min_eq_right (Nat.le_of_not_ge h))
  have hmulP : ComputableInPolyTime (fun p : ℤ × ℕ => p.1 * (p.2 : ℤ))
      (encProd encIntBin encNat) encIntBin :=
    ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd _ _))
  obtain ⟨d_two, _, htwoDeg⟩ := htwoP.exists_degree
  obtain ⟨d_wt, _, hwtDeg⟩ := hwtP.exists_degree
  obtain ⟨d_min, _, hminDeg⟩ := hminP.exists_degree
  obtain ⟨d_mul, _, hmulDeg⟩ := hmulP.exists_degree
  obtain ⟨c_cntL, hcntL⟩ := hcntO.length_le
  have hcap_opt : ∀ (n : ℕ) (thr : List IntLTFCode)
      (o : Option (Circuit Unbounded.extSignature (n + thr.length) 1)),
      min (if (o.map fun top =>
            (⟨n, ⟨thr, top⟩⟩ : Σ k, ACC0Thr.AccThrCircuit k 1)).isSome = true then
          countFn ((o.map fun top =>
            (⟨n, ⟨thr, top⟩⟩ : Σ k, ACC0Thr.AccThrCircuit k 1)).getD defaultC)
        else 0) (2 ^ n) =
      match o.map fun top => (⟨n, ⟨thr, top⟩⟩ : Σ k, ACC0Thr.AccThrCircuit k 1) with
      | some c => capCount c | none => 0 := fun _ _ o => by
        cases o with
        | none => simp
        | some top => rfl
  have hcapCntO : ComputableInO
      (fun q : ℕ × IntSumAccThrTerm =>
        match q.2.spec.toOptCircuit q.1 with | some c => capCount c | none => 0)
      encTermIn encNat _ _ :=
    (hminDeg.inO.comp (hrawCntO.prod htwoDeg.inO)).of_enc_eq fun q =>
      congrArg encNat (hcap_opt q.1 q.2.spec.thr _).symm
  have htermO_raw := (hmulDeg.inO.comp (hwtDeg.inO.prod hcapCntO)).of_enc_eq (g := termVal)
    fun _ => rfl
  let D_t := max (max d_opt_t d_opt_l) (max d_two (max d_wt 2)) + 1
  let D_tm := max (D_t + d_min + d_mul + 2) (d_min * 2 + 2)
  let rawT (q : ℕ × IntSumAccThrTerm) : ℕ :=
    match q.2.spec.toOptCircuit q.1 with | some c => T_s c | none => 0
  let rawLen (q : ℕ × IntSumAccThrTerm) : ℕ :=
    (encNat (match q.2.spec.toOptCircuit q.1 with | some c => countFn c | none => 0)).length
  let T_term (q : ℕ × IntSumAccThrTerm) : ℕ :=
    ((encTermIn q).length + rawLen q + 1) ^ D_tm + rawT q
  have hbdTerm (q : ℕ × IntSumAccThrTerm) :
      ((encTermIn q).length + 1) ^ d_wt +
        ((((encTermIn q).length + 1) ^ d_opt_t +
          (encOption (ACC0Thr.AccThrCircuit.encAccThr 1) (q.2.spec.toOptCircuit q.1)).length +
          if (q.2.spec.toOptCircuit q.1).isSome = true then
            ((encTermIn q).length + 1) ^ d_opt_t +
              (encOption (ACC0Thr.AccThrCircuit.encAccThr 1) (q.2.spec.toOptCircuit q.1)).length +
              T_s ((q.2.spec.toOptCircuit q.1).getD defaultC)
          else (encTermIn q).length) +
          ((encTermIn q).length + 1) ^ d_two +
          ((encProd encNat encNat
            (if (q.2.spec.toOptCircuit q.1).isSome = true then
              countFn ((q.2.spec.toOptCircuit q.1).getD defaultC) else 0, 2 ^ q.1)).length + 1) ^
            d_min) +
        ((encProd encIntBin encNat
          (q.2.weight, match q.2.spec.toOptCircuit q.1 with
            | some c => capCount c | none => 0)).length + 1) ^ d_mul ≤
      (4 * C_opt + 12 ^ d_min + 12 ^ d_mul + 32) * (T_term q + 1) := by
    set Lq := (encTermIn q).length + 1
    set Mq := (encTermIn q).length + rawLen q + 1
    have hLq_Mq : Lq ≤ Mq := by dsimp only [Lq, Mq]; omega
    have hMq1 : 1 ≤ Mq := by dsimp only [Mq]; omega
    have hLq_pow : ∀ e ≤ D_t, Lq ^ e ≤ Mq ^ D_tm := fun e he =>
      (Nat.pow_le_pow_left hLq_Mq e).trans
        (Nat.pow_le_pow_right hMq1 (he.trans (by dsimp only [D_tm]; omega)))
    have hopt_l :
        (encOption (ACC0Thr.AccThrCircuit.encAccThr 1) (q.2.spec.toOptCircuit q.1)).length ≤
        C_opt * Mq ^ D_tm :=
      (hCopt q).trans (Nat.mul_le_mul_left _ (hLq_pow d_opt_l (by dsimp only [D_t]; omega)))
    have hq1_le : q.1 ≤ Lq := by
      dsimp only [Lq, encTermIn]; rw [length_encProd, encUnary_apply, List.length_replicate]; omega
    have hwt_le : (encIntBin q.2.weight).length ≤ Lq := by
      dsimp only [Lq, encTermIn]; rw [length_encProd, encIntSumAccThrTerm_apply,
        encIntSumAccThrTermFields, length_encProd]; dsimp only; omega
    have htwo_l : (encNat (2 ^ q.1)).length ≤ Lq + 1 := by
      rw [length_encNat_eq_size, Nat.size_le]
      exact (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hcap_l : (encNat (match q.2.spec.toOptCircuit q.1 with
        | some c => capCount c | none => 0)).length ≤ Lq + 1 := by
      rw [length_encNat_eq_size, Nat.size_le]
      cases h : q.2.spec.toOptCircuit q.1 with
      | none => simp
      | some c =>
        have hcn : c.1 = q.1 := by
          dsimp only [AccThrRawSpec.toOptCircuit] at h
          cases hof : Circuit.ofCode (σ := Unbounded.extSignature) (q.1 + q.2.spec.thr.length) 1
              q.2.spec.topCode with
          | none => simp [hof] at h
          | some top => simp only [hof, Option.map_some, Option.some.injEq] at h; rw [← h]
        have hc_le : capCount c ≤ 2 ^ q.1 := hcn ▸ Nat.min_le_right _ _
        exact hc_le.trans_lt ((Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
    have hmul_p : ((encProd encIntBin encNat
        (q.2.weight, match q.2.spec.toOptCircuit q.1 with
          | some c => capCount c | none => 0)).length + 1) ^ d_mul ≤ 12 ^ d_mul * Mq ^ D_tm := by
      have hb : (encProd encIntBin encNat (q.2.weight, match q.2.spec.toOptCircuit q.1 with
          | some c => capCount c | none => 0)).length + 1 ≤ 12 * Mq := by
        rw [length_encProd]; dsimp only; omega
      calc _ ≤ (12 * Mq) ^ d_mul := Nat.pow_le_pow_left hb d_mul
        _ = 12 ^ d_mul * Mq ^ d_mul := Nat.mul_pow _ _ _
        _ ≤ 12 ^ d_mul * Mq ^ D_tm :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hMq1 (by dsimp only [D_tm]; omega))
    have hmin_p : ((encProd encNat encNat
        (if (q.2.spec.toOptCircuit q.1).isSome = true then
          countFn ((q.2.spec.toOptCircuit q.1).getD defaultC) else 0, 2 ^ q.1)).length + 1) ^
        d_min ≤ 12 ^ d_min * Mq ^ D_tm := by
      have hrl : (encNat (if (q.2.spec.toOptCircuit q.1).isSome = true then
          countFn ((q.2.spec.toOptCircuit q.1).getD defaultC) else 0)).length = rawLen q := by
        dsimp only [rawLen]; cases q.2.spec.toOptCircuit q.1 <;> simp
      have hb : (encProd encNat encNat
          (if (q.2.spec.toOptCircuit q.1).isSome = true then
            countFn ((q.2.spec.toOptCircuit q.1).getD defaultC) else 0, 2 ^ q.1)).length + 1 ≤
          12 * Mq := by rw [length_encProd]; dsimp only; rw [hrl]; dsimp only [Mq]; omega
      calc _ ≤ (12 * Mq) ^ d_min := Nat.pow_le_pow_left hb d_min
        _ = 12 ^ d_min * Mq ^ d_min := Nat.mul_pow _ _ _
        _ ≤ 12 ^ d_min * Mq ^ D_tm :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hMq1 (by dsimp only [D_tm]; omega))
    have h1 := hLq_pow d_wt (by dsimp only [D_t]; omega)
    have h2 := hLq_pow d_opt_t (by dsimp only [D_t]; omega)
    have h3 := hLq_pow d_two (by dsimp only [D_t]; omega)
    have h4 : Mq ≤ Mq ^ D_tm := Nat.le_self_pow (by dsimp only [D_tm]; omega) Mq
    dsimp only [T_term, rawT]
    rw [show (encTermIn q).length + rawLen q + 1 = Mq from rfl]
    have hLq_len : (encTermIn q).length ≤ Mq := by dsimp only [Mq]; omega
    cases ho : q.2.spec.toOptCircuit q.1 with
    | none =>
      rw [ho] at hopt_l hmin_p hmul_p
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] at hmin_p hmul_p ⊢
      have hdist : (4 * C_opt + 12 ^ d_min + 12 ^ d_mul + 32) * (Mq ^ D_tm + 1) =
          4 * (C_opt * Mq ^ D_tm) + 12 ^ d_min * Mq ^ D_tm + 12 ^ d_mul * Mq ^ D_tm +
            32 * Mq ^ D_tm + (4 * C_opt + 12 ^ d_min + 12 ^ d_mul + 32) := by ring
      linarith only [h1, h2, h3, h4, hLq_len, hopt_l, hmin_p, hmul_p, hdist,
        Nat.zero_le (Mq ^ D_tm), Nat.zero_le (C_opt * Mq ^ D_tm),
        Nat.zero_le (4 * C_opt + 12 ^ d_min + 12 ^ d_mul + 32)]
    | some c =>
      rw [ho] at hopt_l hmin_p hmul_p
      simp only [Option.isSome_some, Option.getD_some, ↓reduceIte] at hmin_p hmul_p ⊢
      have hKT : T_s c ≤ (4 * C_opt + 12 ^ d_min + 12 ^ d_mul + 32) * T_s c :=
        Nat.le_mul_of_pos_left _ (Nat.add_pos_right _ (by decide : 0 < 32))
      have hdist : (4 * C_opt + 12 ^ d_min + 12 ^ d_mul + 32) * (Mq ^ D_tm + T_s c + 1) =
          4 * (C_opt * Mq ^ D_tm) + 12 ^ d_min * Mq ^ D_tm + 12 ^ d_mul * Mq ^ D_tm +
            32 * Mq ^ D_tm + (4 * C_opt + 12 ^ d_min + 12 ^ d_mul + 32) * T_s c +
            (4 * C_opt + 12 ^ d_min + 12 ^ d_mul + 32) := by ring
      linarith only [h1, h2, h3, h4, hLq_len, hopt_l, hmin_p, hmul_p, hKT, hdist,
        Nat.zero_le (Mq ^ D_tm), Nat.zero_le (C_opt * Mq ^ D_tm),
        Nat.zero_le (4 * C_opt + 12 ^ d_min + 12 ^ d_mul + 32)]
  have htermO : ComputableInO termVal encTermIn encIntBin T_term T_term :=
    htermO_raw.mono (4 * C_opt + 12 ^ d_min + 12 ^ d_mul + 32) hbdTerm hbdTerm
  -- Map `termVal` over `inst.terms` and sum with `intBin_sum`
  have hnumP : ComputableInPolyTime IntSumAccThrInstance.numInputs
      encIntSumAccThrInstance encUnary :=
    encIntSumAccThrInstance_numInputs_polyTime ComputableInPolyTime.id'
  have htermsP : ComputableInPolyTime IntSumAccThrInstance.terms
      encIntSumAccThrInstance (encList encIntSumAccThrTerm) :=
    encIntSumAccThrInstance_terms_polyTime ComputableInPolyTime.id'
  obtain ⟨d_n, _, hnDeg⟩ := hnumP.exists_degree
  obtain ⟨d_l, _, hlDeg⟩ := htermsP.exists_degree
  have hmapO := ComputableInO.mapWith htermO hnDeg.inO hlDeg.inO
  obtain ⟨d_sum, _, hsumDeg⟩ := ComputableInPolyTime.intBin_sum.exists_degree
  have hfullO := hsumDeg.inO.comp hmapO
  -- Bound encoding length of `termVal (inst.numInputs, t)` unconditionally by `2 * L + 6`
  have hval_len (inst : IntSumAccThrInstance) (t : IntSumAccThrTerm) (ht : t ∈ inst.terms) :
      (encIntBin (termVal (inst.numInputs, t))).length ≤
        2 * (encIntSumAccThrInstance inst).length + 8 := by
    have hL : (encIntSumAccThrInstance inst).length =
        2 * inst.numInputs + 1 + (encList encIntSumAccThrTerm inst.terms).length := by
      simp only [encIntSumAccThrInstance_apply, encIntSumAccThrInstanceFields, length_encProd,
        encUnary_apply, List.length_replicate]
    have hwt : (encIntBin t.weight).length ≤ (encIntSumAccThrInstance inst).length := by
      have h1 := length_le_encList_of_mem encIntSumAccThrTerm ht
      have h2 : (encIntBin t.weight).length ≤ (encIntSumAccThrTerm t).length := by
        rw [encIntSumAccThrTerm_apply, encIntSumAccThrTermFields, length_encProd]
        dsimp only; omega
      omega
    have hcap_le : (match t.spec.toOptCircuit inst.numInputs with
        | some c => capCount c | none => 0) ≤ 2 ^ inst.numInputs := by
      cases h : t.spec.toOptCircuit inst.numInputs with
      | none => exact Nat.zero_le _
      | some c =>
        have hcn : c.1 = inst.numInputs := by
          dsimp only [AccThrRawSpec.toOptCircuit] at h
          cases hof : Circuit.ofCode (σ := Unbounded.extSignature)
              (inst.numInputs + t.spec.thr.length) 1 t.spec.topCode with
          | none => simp [hof] at h
          | some top => simp only [hof, Option.map_some, Option.some.injEq] at h; rw [← h]
        exact hcn ▸ Nat.min_le_right _ _
    dsimp only [termVal]
    rw [length_encIntBin, Int.natAbs_mul, Int.natAbs_natCast]
    have hsz_mul : (t.weight.natAbs * (match t.spec.toOptCircuit inst.numInputs with
        | some c => capCount c | none => 0)).size ≤
        t.weight.natAbs.size + (match t.spec.toOptCircuit inst.numInputs with
          | some c => capCount c | none => 0).size := by
      rcases Nat.eq_zero_or_pos (t.weight.natAbs * (match t.spec.toOptCircuit inst.numInputs with
          | some c => capCount c | none => 0)) with h0 | hpos
      · rw [h0, Nat.size_zero]; exact Nat.zero_le _
      · rw [Nat.size_le, pow_add]
        exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)
    have hcap_sz : (match t.spec.toOptCircuit inst.numInputs with
        | some c => capCount c | none => 0).size ≤ inst.numInputs + 1 :=
      Nat.size_le.2 (hcap_le.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
    rw [length_encIntBin] at hwt
    omega
  -- Time bound `T inst`
  let D_p : ℕ := max (max d_n d_l) (max (2 * d_sum + 4) (D_tm + 4)) + 4
  let T (inst : IntSumAccThrInstance) : ℕ :=
    ((encIntSumAccThrInstance inst).length + 1) ^ D_p +
      (inst.terms.length + 1) * listMax (fun t => T_term (inst.numInputs, t)) inst.terms
  have hbdFull (inst : IntSumAccThrInstance) :
      let L := (encIntSumAccThrInstance inst).length
      let vals := inst.terms.map fun t => termVal (inst.numInputs, t)
      L + (L + 1) ^ d_n + (L + 1) ^ d_l +
        (inst.terms.length + 1) * ((encUnary inst.numInputs).length +
          (encList encIntSumAccThrTerm inst.terms).length + (encList encIntBin vals).length +
          listMax (fun t => T_term (inst.numInputs, t)) inst.terms) +
        ((encList encIntBin vals).length + 1) ^ d_sum ≤
      (20 ^ d_sum + 40) * (T inst + 1) := by
    intro L vals
    have hL1 : 1 ≤ L + 1 := Nat.succ_pos _
    have hL_eq : L = 2 * inst.numInputs + 1 + (encList encIntSumAccThrTerm inst.terms).length := by
      dsimp only [L]
      simp only [encIntSumAccThrInstance_apply, encIntSumAccThrInstanceFields, length_encProd,
        encUnary_apply, List.length_replicate]
    have hlen_t : inst.terms.length ≤ L := by
      have := length_le_length_encList encIntSumAccThrTerm inst.terms; omega
    have hvals_len : (encList encIntBin vals).length ≤ 16 * (L + 1) ^ 2 := by
      have h1 := length_encList_le encIntBin vals (b := 2 * L + 8) fun v hv => by
        rw [List.mem_map] at hv; obtain ⟨t, ht, rfl⟩ := hv; exact hval_len inst t ht
      rw [List.length_map] at h1
      calc _ ≤ (L + 1) * (2 * (2 * L + 8) + 1) := h1.trans (Nat.mul_le_mul_right _ (by omega))
        _ ≤ (L + 1) * (16 * (L + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 16 * (L + 1) ^ 2 := by ring
    have hsum_pow : ((encList encIntBin vals).length + 1) ^ d_sum ≤
        20 ^ d_sum * (L + 1) ^ D_p := by
      have h1 : (encList encIntBin vals).length + 1 ≤ 20 * (L + 1) ^ 2 := by
        have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ hL1; omega
      calc _ ≤ (20 * (L + 1) ^ 2) ^ d_sum := Nat.pow_le_pow_left h1 d_sum
        _ = 20 ^ d_sum * (L + 1) ^ (2 * d_sum) := by rw [Nat.mul_pow, ← pow_mul]
        _ ≤ 20 ^ d_sum * (L + 1) ^ D_p :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by dsimp only [D_p]; omega))
    have hmid : (inst.terms.length + 1) * ((encUnary inst.numInputs).length +
        (encList encIntSumAccThrTerm inst.terms).length + (encList encIntBin vals).length) ≤
        18 * (L + 1) ^ D_p := by
      have hu : (encUnary inst.numInputs).length ≤ L := by
        rw [encUnary_apply, List.length_replicate]; omega
      have h1 : (encUnary inst.numInputs).length +
          (encList encIntSumAccThrTerm inst.terms).length + (encList encIntBin vals).length ≤
          18 * (L + 1) ^ 2 := by
        have : L ≤ (L + 1) ^ 2 := (Nat.le_succ L).trans (Nat.le_self_pow (by decide) _)
        omega
      calc _ ≤ (L + 1) * (18 * (L + 1) ^ 2) := Nat.mul_le_mul (by omega) h1
        _ = 18 * (L + 1) ^ 3 := by ring
        _ ≤ 18 * (L + 1) ^ D_p :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by dsimp only [D_p]; omega))
    have hdn : (L + 1) ^ d_n ≤ (L + 1) ^ D_p :=
      Nat.pow_le_pow_right hL1 (by dsimp only [D_p]; omega)
    have hdl : (L + 1) ^ d_l ≤ (L + 1) ^ D_p :=
      Nat.pow_le_pow_right hL1 (by dsimp only [D_p]; omega)
    have hL_Dp : L ≤ (L + 1) ^ D_p :=
      (Nat.le_succ L).trans (Nat.le_self_pow (by dsimp only [D_p]; omega) _)
    have hmul_dist : (inst.terms.length + 1) * ((encUnary inst.numInputs).length +
        (encList encIntSumAccThrTerm inst.terms).length + (encList encIntBin vals).length +
        listMax (fun t => T_term (inst.numInputs, t)) inst.terms) =
        (inst.terms.length + 1) * ((encUnary inst.numInputs).length +
          (encList encIntSumAccThrTerm inst.terms).length + (encList encIntBin vals).length) +
        (inst.terms.length + 1) * listMax (fun t => T_term (inst.numInputs, t)) inst.terms := by
      ring
    have hK_dist : (20 ^ d_sum + 40) * (T inst + 1) =
        20 ^ d_sum * (L + 1) ^ D_p + 40 * (L + 1) ^ D_p +
          (20 ^ d_sum + 40) * ((inst.terms.length + 1) *
            listMax (fun t => T_term (inst.numInputs, t)) inst.terms) + (20 ^ d_sum + 40) := by
      dsimp only [T]; ring
    have hK_lm : (inst.terms.length + 1) *
        listMax (fun t => T_term (inst.numInputs, t)) inst.terms ≤
        (20 ^ d_sum + 40) * ((inst.terms.length + 1) *
          listMax (fun t => T_term (inst.numInputs, t)) inst.terms) :=
      Nat.le_mul_of_pos_left _ (Nat.add_pos_right _ (by decide : 0 < 40))
    linarith only [hL_Dp, hdn, hdl, hmid, hsum_pow, hmul_dist, hK_dist, hK_lm,
      Nat.zero_le ((L + 1) ^ D_p), Nat.zero_le (20 ^ d_sum + 40)]
  have hbdFullS (inst : IntSumAccThrInstance) :
      let L := (encIntSumAccThrInstance inst).length
      let vals := inst.terms.map fun t => termVal (inst.numInputs, t)
      L + (L + 1) ^ d_n + (L + 1) ^ d_l + (encUnary inst.numInputs).length +
        (encList encIntSumAccThrTerm inst.terms).length + (encList encIntBin vals).length +
        listMax (fun t => T_term (inst.numInputs, t)) inst.terms +
        ((encList encIntBin vals).length + 1) ^ d_sum ≤
      (20 ^ d_sum + 40) * (T inst + 1) := by
    intro L vals
    have h1 : L + (L + 1) ^ d_n + (L + 1) ^ d_l +
        (inst.terms.length + 1) * ((encUnary inst.numInputs).length +
          (encList encIntSumAccThrTerm inst.terms).length + (encList encIntBin vals).length +
          listMax (fun t => T_term (inst.numInputs, t)) inst.terms) +
        ((encList encIntBin vals).length + 1) ^ d_sum ≤
        (20 ^ d_sum + 40) * (T inst + 1) := hbdFull inst
    have h2 : (encUnary inst.numInputs).length +
        (encList encIntSumAccThrTerm inst.terms).length + (encList encIntBin vals).length +
        listMax (fun t => T_term (inst.numInputs, t)) inst.terms ≤
        (inst.terms.length + 1) * ((encUnary inst.numInputs).length +
          (encList encIntSumAccThrTerm inst.terms).length + (encList encIntBin vals).length +
          listMax (fun t => T_term (inst.numInputs, t)) inst.terms) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  have hcomp : ComputableInO evalSum encIntSumAccThrInstance encIntBin T T :=
    (hfullO.of_enc_eq fun _ => rfl).mono (20 ^ d_sum + 40) hbdFull hbdFullS
  -- Helper: encoding length of each valid term's circuit is `≤ 8 * (|enc inst| + 1)`
  have hterm_enc_le (inst : IntSumAccThrInstance) {t : IntSumAccThrTerm} (ht : t ∈ inst.terms)
      {c : Σ k, ACC0Thr.AccThrCircuit k 1} (hc : t.spec.toOptCircuit inst.numInputs = some c) :
      c.1 = inst.numInputs ∧
      (ACC0Thr.AccThrCircuit.encAccThr 1 c).length ≤
        8 * ((encIntSumAccThrInstance inst).length + 1) := by
    dsimp only [AccThrRawSpec.toOptCircuit] at hc
    cases hof : Circuit.ofCode (σ := Unbounded.extSignature)
        (inst.numInputs + t.spec.thr.length) 1 t.spec.topCode with
    | none => simp [hof] at hc
    | some top =>
      simp only [hof, Option.map_some, Option.some.injEq] at hc
      subst hc
      refine ⟨rfl, ?_⟩
      have hL : (encIntSumAccThrInstance inst).length =
          2 * inst.numInputs + 1 + (encList encIntSumAccThrTerm inst.terms).length := by
        simp only [encIntSumAccThrInstance_apply, encIntSumAccThrInstanceFields, length_encProd,
          encUnary_apply, List.length_replicate]
      have ht_le : (encAccThrRawSpec t.spec).length ≤ (encIntSumAccThrInstance inst).length := by
        have h1 := length_le_encList_of_mem encIntSumAccThrTerm ht
        have h2 : (encAccThrRawSpec t.spec).length ≤ (encIntSumAccThrTerm t).length := by
          rw [encIntSumAccThrTerm_apply, encIntSumAccThrTermFields, length_encProd]
          dsimp only; omega
        omega
      have hthr_le : t.spec.thr.length ≤ (encList encIntLTFCode t.spec.thr).length :=
        length_le_length_encList encIntLTFCode t.spec.thr
      rw [encAccThrRawSpec_apply, encAccThrRawSpecFields, length_encProd] at ht_le
      dsimp only at ht_le
      rw [ACC0Thr.AccThrCircuit.encAccThr_apply, Unbounded.encExtCircuit, length_encProd,
        length_encProd,
        Circuit.encCircuit_apply, length_encProd, encUnary_apply, encUnary_apply,
        List.length_replicate, List.length_replicate, Circuit.code_of_ofCode_eq_some hof]
      dsimp only; omega
  obtain ⟨M_fin, hM_fin⟩ := intSum_mul_env hε hεδ hδ1 hc₀ (4 ^ D_tm + 1) (max D_p (D_tm + 2)) M_s
  refine ⟨ε, δ, c₀ / 2, hε, hεδ, hδ1, by positivity, evalSum, T, hcomp,
    fun inst hd hlen => ?_, M_fin, fun inst hd hlen => ?_⟩
  · rw [IntSumAccThrInstance.totalSum_eq_sum_satContribution]
    dsimp only [evalSum]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    have hmatch :
        ∀ o : Option (Circuit Unbounded.extSignature (inst.numInputs + t.spec.thr.length) 1),
        o = Circuit.ofCode (σ := Unbounded.extSignature) (inst.numInputs + t.spec.thr.length) 1
          t.spec.topCode →
        t.weight * ((match o.map fun top =>
            (⟨inst.numInputs, ⟨t.spec.thr, top⟩⟩ : Σ k, ACC0Thr.AccThrCircuit k 1) with
          | some c => capCount c | none => 0 : ℕ) : ℤ) =
        t.weight * (((Finset.univ.filter fun x : BitString inst.numInputs =>
          (match o with
           | some top => (⟨t.spec.thr, top⟩ : ACC0Thr.AccThrCircuit inst.numInputs 1).eval m x 0
           | none => false) = true).card : ℕ) : ℤ) := by
      intro o ho
      cases o with
      | none => simp
      | some top =>
        have hof := ho.symm
        have hc : t.spec.toOptCircuit inst.numInputs =
            some ⟨inst.numInputs, ⟨t.spec.thr, top⟩⟩ := by
          dsimp only [AccThrRawSpec.toOptCircuit]; rw [hof]; rfl
        obtain ⟨_, hclen⟩ := hterm_enc_le inst ht hc
        have hclenR :
            ((ACC0Thr.AccThrCircuit.encAccThr 1 ⟨inst.numInputs, ⟨t.spec.thr, top⟩⟩).length : ℝ) ≤
            (8 : ℝ) * ((2 : ℝ) ^ ((inst.numInputs : ℝ) ^ ε) + 1) ^ 1 := by
          have h1 :
              ((ACC0Thr.AccThrCircuit.encAccThr 1 ⟨inst.numInputs, ⟨t.spec.thr, top⟩⟩).length : ℝ) ≤
              (8 : ℝ) * ((encIntSumAccThrInstance inst).length + 1 : ℝ) := by exact_mod_cast hclen
          rw [pow_one]; linarith
        have hcnt_eq := hcorr_s ⟨inst.numInputs, ⟨t.spec.thr, top⟩⟩ (hd t ht top hof) hclenR
        simp only [Option.map_some, capCount, hcnt_eq]
        rw [Nat.min_eq_left (ACC0Thr.AccThrCircuit.satCount_le_two_pow m ⟨t.spec.thr, top⟩)]
        rfl
    have hsat_eval : t.spec.satCount m inst.numInputs =
        (Finset.univ.filter fun x : BitString inst.numInputs =>
          (match Circuit.ofCode (σ := Unbounded.extSignature)
              (inst.numInputs + t.spec.thr.length) 1 t.spec.topCode with
            | some top => (⟨t.spec.thr, top⟩ : ACC0Thr.AccThrCircuit inst.numInputs 1).eval m x 0
            | none => false) = true).card := by
      unfold AccThrRawSpec.satCount
      congr 1; ext x; rw [Finset.mem_filter, Finset.mem_filter]
      dsimp only [AccThrRawSpec.eval]
      cases Circuit.ofCode (σ := Unbounded.extSignature)
          (inst.numInputs + t.spec.thr.length) 1 t.spec.topCode <;> exact Iff.rfl
    dsimp only [termVal, IntSumAccThrTerm.satContribution, AccThrRawSpec.toOptCircuit]
    rw [hsat_eval]
    exact hmatch _ rfl
  · set L := (encIntSumAccThrInstance inst).length
    have hL_eq : L = 2 * inst.numInputs + 1 + (encList encIntSumAccThrTerm inst.terms).length := by
      dsimp only [L]
      simp only [encIntSumAccThrInstance_apply, encIntSumAccThrInstanceFields, length_encProd,
        encUnary_apply, List.length_replicate]
    have ht_max : ∀ t ∈ inst.terms,
        (T_term (inst.numInputs, t) : ℝ) ≤
          ((4 : ℝ) ^ D_tm) * ((L : ℝ) + 1) ^ D_tm +
            ((M_s : ℝ) * (2 : ℝ) ^ ((inst.numInputs : ℝ) - c₀ * (inst.numInputs : ℝ) ^ δ) +
              (M_s : ℝ)) := by
      intro t ht
      have hqt_le : (encTermIn (inst.numInputs, t)).length ≤ L := by
        have h1 := length_le_encList_of_mem encIntSumAccThrTerm ht
        dsimp only [encTermIn]; rw [length_encProd, encUnary_apply, List.length_replicate]
        dsimp only; omega
      have hterm_lenR (top : Circuit Unbounded.extSignature (inst.numInputs + t.spec.thr.length) 1)
          (hof : Circuit.ofCode (σ := Unbounded.extSignature)
              (inst.numInputs + t.spec.thr.length) 1 t.spec.topCode = some top) :
          t.spec.toOptCircuit inst.numInputs = some ⟨inst.numInputs, ⟨t.spec.thr, top⟩⟩ ∧
          ((ACC0Thr.AccThrCircuit.encAccThr 1 ⟨inst.numInputs, ⟨t.spec.thr, top⟩⟩).length : ℝ) ≤
            (8 : ℝ) * ((2 : ℝ) ^ ((inst.numInputs : ℝ) ^ ε) + 1) ^ 1 := by
        have hc : t.spec.toOptCircuit inst.numInputs =
            some ⟨inst.numInputs, ⟨t.spec.thr, top⟩⟩ := by
          dsimp only [AccThrRawSpec.toOptCircuit]; rw [hof]; rfl
        obtain ⟨_, hclen⟩ := hterm_enc_le inst ht hc
        have h1 :
            ((ACC0Thr.AccThrCircuit.encAccThr 1 ⟨inst.numInputs, ⟨t.spec.thr, top⟩⟩).length : ℝ) ≤
            (8 : ℝ) * ((L : ℝ) + 1) := by exact_mod_cast hclen
        exact ⟨hc, by rw [pow_one]; linarith⟩
      have hrl_le : rawLen (inst.numInputs, t) ≤ inst.numInputs + 1 := by
        dsimp only [rawLen]
        rw [length_encNat_eq_size, Nat.size_le]
        cases hof : Circuit.ofCode (σ := Unbounded.extSignature)
            (inst.numInputs + t.spec.thr.length) 1 t.spec.topCode with
        | none => simp [AccThrRawSpec.toOptCircuit, hof]
        | some top =>
          obtain ⟨hc, hclenR⟩ := hterm_lenR top hof
          rw [hc]; dsimp only
          rw [hcorr_s ⟨inst.numInputs, ⟨t.spec.thr, top⟩⟩ (hd t ht top hof) hclenR]
          exact (ACC0Thr.AccThrCircuit.satCount_le_two_pow m _).trans_lt
            (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      have hbase_le : (encTermIn (inst.numInputs, t)).length + rawLen (inst.numInputs, t) + 1 ≤
          4 * (L + 1) := by omega
      have hpow_le :
          (((encTermIn (inst.numInputs, t)).length + rawLen (inst.numInputs, t) + 1 : ℕ) : ℝ) ^
          D_tm ≤ (4 : ℝ) ^ D_tm * ((L : ℝ) + 1) ^ D_tm := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hbase_le) D_tm
      have hrawT_le : (rawT (inst.numInputs, t) : ℝ) ≤
          (M_s : ℝ) * (2 : ℝ) ^ ((inst.numInputs : ℝ) - c₀ * (inst.numInputs : ℝ) ^ δ) +
            (M_s : ℝ) := by
        dsimp only [rawT]
        cases hof : Circuit.ofCode (σ := Unbounded.extSignature)
            (inst.numInputs + t.spec.thr.length) 1 t.spec.topCode with
        | none =>
          simp only [AccThrRawSpec.toOptCircuit, hof, Option.map_none, Nat.cast_zero]
          positivity
        | some top =>
          obtain ⟨hc, hclenR⟩ := hterm_lenR top hof
          rw [hc]; exact htime_s ⟨inst.numInputs, ⟨t.spec.thr, top⟩⟩ (hd t ht top hof) hclenR
      dsimp only [T_term]; push_cast at hpow_le hrawT_le ⊢; linarith
    have hlm_le : (listMax (fun t => T_term (inst.numInputs, t)) inst.terms : ℝ) ≤
        ((4 : ℝ) ^ D_tm) * ((L : ℝ) + 1) ^ D_tm +
          ((M_s : ℝ) * (2 : ℝ) ^ ((inst.numInputs : ℝ) - c₀ * (inst.numInputs : ℝ) ^ δ) +
            (M_s : ℝ)) := by
      have haux : ∀ (l : List IntSumAccThrTerm), (∀ t ∈ l, (T_term (inst.numInputs, t) : ℝ) ≤
          ((4 : ℝ) ^ D_tm) * ((L : ℝ) + 1) ^ D_tm +
            ((M_s : ℝ) * (2 : ℝ) ^ ((inst.numInputs : ℝ) - c₀ * (inst.numInputs : ℝ) ^ δ) +
              (M_s : ℝ))) →
          (listMax (fun t => T_term (inst.numInputs, t)) l : ℝ) ≤
            ((4 : ℝ) ^ D_tm) * ((L : ℝ) + 1) ^ D_tm +
              ((M_s : ℝ) * (2 : ℝ) ^ ((inst.numInputs : ℝ) - c₀ * (inst.numInputs : ℝ) ^ δ) +
                (M_s : ℝ)) := by
        intro l hl
        induction l with
        | nil => simp only [listMax, List.map_nil, List.foldr_nil, Nat.cast_zero]; positivity
        | cons a tl ih =>
          change ((max (T_term (inst.numInputs, a))
            (listMax (fun t => T_term (inst.numInputs, t)) tl) : ℕ) : ℝ) ≤ _
          rw [Nat.cast_max]
          exact max_le (hl a (List.mem_cons_self ..))
            (ih fun t ht => hl t (List.mem_cons_of_mem _ ht))
      exact haux inst.terms ht_max
    have hlen_t : (inst.terms.length : ℝ) + 1 ≤ (L : ℝ) + 1 := by
      have := length_le_length_encList encIntSumAccThrTerm inst.terms
      exact_mod_cast (by omega : inst.terms.length + 1 ≤ L + 1)
    have hT_raw : (T inst : ℝ) ≤
        ((4 ^ D_tm + 1 : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (max D_p (D_tm + 2)) + ((L : ℝ) + 1) *
          ((M_s : ℝ) * (2 : ℝ) ^ ((inst.numInputs : ℝ) - c₀ * (inst.numInputs : ℝ) ^ δ) +
            (M_s : ℝ)) := by
      dsimp only [T]
      have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
      have hp1 : ((L : ℝ) + 1) ^ D_p ≤ ((L : ℝ) + 1) ^ (max D_p (D_tm + 2)) :=
        pow_le_pow_right₀ hL1 (le_max_left _ _)
      have hterm_mul : ((inst.terms.length : ℝ) + 1) *
          (listMax (fun t => T_term (inst.numInputs, t)) inst.terms : ℝ) ≤
          ((L : ℝ) + 1) * (((4 : ℝ) ^ D_tm) * ((L : ℝ) + 1) ^ D_tm) +
          ((L : ℝ) + 1) * ((M_s : ℝ) *
            (2 : ℝ) ^ ((inst.numInputs : ℝ) - c₀ * (inst.numInputs : ℝ) ^ δ) + (M_s : ℝ)) := by
        have h1 := mul_le_mul hlen_t hlm_le (Nat.cast_nonneg _) (by positivity)
        linarith
      have hterm_p : ((L : ℝ) + 1) * (((4 : ℝ) ^ D_tm) * ((L : ℝ) + 1) ^ D_tm) ≤
          (4 : ℝ) ^ D_tm * ((L : ℝ) + 1) ^ (max D_p (D_tm + 2)) := by
        have h2 : ((L : ℝ) + 1) * ((L : ℝ) + 1) ^ D_tm = ((L : ℝ) + 1) ^ (D_tm + 1) := by
          rw [pow_succ']
        have h3 : ((L : ℝ) + 1) ^ (D_tm + 1) ≤ ((L : ℝ) + 1) ^ (max D_p (D_tm + 2)) :=
          pow_le_pow_right₀ hL1 (le_trans (Nat.le_succ _) (le_max_right _ _))
        have : ((L : ℝ) + 1) * ((4 : ℝ) ^ D_tm * ((L : ℝ) + 1) ^ D_tm) =
            (4 : ℝ) ^ D_tm * (((L : ℝ) + 1) * ((L : ℝ) + 1) ^ D_tm) := by ring
        rw [this, h2]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
      push_cast; linarith
    exact hM_fin inst.numInputs L (T inst) hlen hT_raw

end AndAndIntLinearSharpSAT

end Cslib.Circuits.Boolean
