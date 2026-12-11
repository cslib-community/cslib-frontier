/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared subexponential domination bounds and amplified `MA` circuit compilation

Shared infrastructure used by PCP-free algorithm-to-lower-bound bridges
(`AlgorithmsToLowerBounds.WilliamsNCAndPPoly`):

1. **Subexponential domination by `2 ^ n`** (`eventually_poly_two_pow_nthRoot_le_two_pow`).
2. **Amplified uniform `MA` circuit compilation** (`exists_amplified_MA_circuit_expLazyDiagonal`):
   under `NEXP ⊆ P/poly`, compiles `expLazyDiagonal 1` into a polytime-uniform De Morgan circuit
   family with `(7 / 8, 1 / 8)` acceptance gap ([ImpagliazzoKabanetsWigderson2002, Theorem 5.2]).
3. **Pair-estimator MA-CAPP verifier glue and finite-exception `NTIME` wrapper** (`maPairCheck`,
   `computableInPolyTime_maPairCheck`, `computableInPolyTime_maPairSplit`,
   `setOf_exists_maPairCheck_eq`, `setOf_exists_mem_NTIME_of_eventually`).

## Main definitions

* `Cslib.Complexity.AlgorithmsToLowerBounds.maPairCheck`: pair-estimator threshold test
  `r.1 ≤ 1 / 6 ∧ 2 / 3 ≤ r.2` for `(verifyCircuit, outputCircuit)` CAPP reductions.

## Main results

* `Cslib.Complexity.AlgorithmsToLowerBounds.eventually_poly_two_pow_nthRoot_le_two_pow`:
  stretched-exponential (`2 ^ (poly n)^{1/(d+2)}`) domination by `2 ^ n`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.exists_amplified_MA_circuit_expLazyDiagonal`:
  amplified `(7 / 8, 1 / 8)` polytime-uniform De Morgan `MA` circuit compiler for
  `expLazyDiagonal 1` under `NEXP ⊆ P/poly`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.computableInPolyTime_maPairCheck`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.computableInPolyTime_maPairSplit`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.setOf_exists_maPairCheck_eq`:
  shared MA-CAPP pair-estimator verifier glue.
* `Cslib.Complexity.AlgorithmsToLowerBounds.setOf_exists_mem_NTIME_of_eventually`:
  finite-exception wrapper around `setOf_exists_mem_NTIME`.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In Search of an Easy Witness: Exponential Time vs.
  Probabilistic Polynomial Time*][ImpagliazzoKabanetsWigderson2002]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Filter


/-! ### 1. Subexponential domination by `2 ^ n` -/

/-- Stretched-exponential domination by `2 ^ n`: for fixed `C_p, d_p, K, d_o`,
`K * (2 ^ Nat.nthRoot (d_p + 2) (C_p * (n + 1) ^ d_p) + 1) ^ d_o ≤ 2 ^ n` for all
sufficiently large `n`. -/
theorem eventually_poly_two_pow_nthRoot_le_two_pow (C_p d_p K d_o : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      K * (2 ^ Nat.nthRoot (d_p + 2) (C_p * (n + 1) ^ d_p) + 1) ^ d_o ≤ 2 ^ n := by
  let D : ℕ := max d_o 1
  refine eventually_atTop.mpr
    ⟨max (2 * (K.size + d_o) + 2) ((2 * D) ^ (d_p + 2) * C_p * 2 ^ d_p + 1), fun n hn => ?_⟩
  have hB : 2 * (K.size + d_o) + 2 ≤ n := (le_max_left _ _).trans hn
  have hC : (2 * D) ^ (d_p + 2) * C_p * 2 ^ d_p + 1 ≤ n := (le_max_right _ _).trans hn
  set a := Nat.nthRoot (d_p + 2) (C_p * (n + 1) ^ d_p)
  have hpow_le : (2 * D * a) ^ (d_p + 2) ≤ n ^ (d_p + 2) := by
    have ha : a ^ (d_p + 2) ≤ C_p * (n + 1) ^ d_p :=
      Nat.pow_nthRoot_le (n := d_p + 2) (a := C_p * (n + 1) ^ d_p) (Or.inl (by omega))
    have h2n : (n + 1) ^ d_p ≤ 2 ^ d_p * n ^ d_p := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d_p
    calc (2 * D * a) ^ (d_p + 2) = (2 * D) ^ (d_p + 2) * a ^ (d_p + 2) := mul_pow _ _ _
      _ ≤ (2 * D) ^ (d_p + 2) * (C_p * (2 ^ d_p * n ^ d_p)) :=
          Nat.mul_le_mul_left _ (ha.trans (Nat.mul_le_mul_left C_p h2n))
      _ = ((2 * D) ^ (d_p + 2) * C_p * 2 ^ d_p) * n ^ d_p := by ring
      _ ≤ n * n ^ d_p := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n ^ 2 * n ^ d_p := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_self n)
      _ = n ^ (d_p + 2) := by rw [← pow_add, Nat.add_comm]
  have h2Da : 2 * D * a ≤ n := (Nat.pow_le_pow_iff_left (by omega : d_p + 2 ≠ 0)).mp hpow_le
  have h1 : K * (2 ^ a + 1) ^ d_o ≤ 2 ^ (K.size + d_o * (a + 1)) := by
    rw [pow_add]
    refine Nat.mul_le_mul (Nat.lt_size_self K).le ?_
    calc (2 ^ a + 1) ^ d_o ≤ (2 ^ (a + 1)) ^ d_o :=
          Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := a); omega) d_o
      _ = 2 ^ (d_o * (a + 1)) := by rw [← pow_mul, mul_comm]
  refine h1.trans (Nat.pow_le_pow_right two_pos ?_)
  have hdD : 2 * (d_o * a) ≤ n := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right a (Nat.mul_le_mul_left 2 (le_max_left d_o 1))).trans h2Da
  rw [Nat.mul_add, Nat.mul_one]; omega

/-! ### 2. Amplified `MA` uniform De Morgan circuit compiler -/

private theorem satCount_pad_take {n P₀ pad : ℕ} (hn : n = P₀ + pad)
    (C : Circuit Boolean.signature n 1) (f : BitString P₀ → Bool)
    (hf : ∀ r : BitString n,
      C.eval Boolean.interpretation r 0 = f (fun i => r ⟨i.val, by omega⟩)) :
    C.satCount Boolean.interpretation =
      (Finset.univ.filter fun r₀ : BitString P₀ => f r₀ = true).card * 2 ^ pad := by
  classical
  let e : BitString n ≃ BitString P₀ × BitString pad :=
    (Equiv.piCongrLeft' (fun _ => Bool) (finCongr hn)).trans (Fin.appendEquiv P₀ pad).symm
  unfold Circuit.satCount
  have hbij : (Finset.univ.filter fun r : BitString n =>
      C.eval Boolean.interpretation r 0 = true).card =
      ((Finset.univ.filter fun r₀ : BitString P₀ => f r₀ = true) ×ˢ
        (Finset.univ : Finset (BitString pad))).card := by
    refine Finset.card_equiv e fun r => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true, hf]
    have hfst : (e r).1 = fun i : Fin P₀ => r ⟨i.val, by omega⟩ := by
      funext i; rfl
    rw [hfst]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Amplified `MA` uniform De Morgan circuit compiler for `expLazyDiagonal 1`** under
`NEXP ⊆ P/poly` ([ImpagliazzoKabanetsWigderson2002, Theorem 5.2]): compiles the error-`1 / 8`
`MA` verifier into a polytime-uniform De Morgan circuit family `C_ma u` with acceptance probability
`≥ 7 / 8` on `x ∈ expLazyDiagonal 1` and `≤ 1 / 8` on `x ∉ expLazyDiagonal 1`. -/
theorem exists_amplified_MA_circuit_expLazyDiagonal
    (hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits) :
    ∃ (q_ma p_ma : Polynomial ℕ)
      (C_ma : ∀ u : List Bool,
        Circuit Boolean.signature (p_ma.eval (undelimit u).length + (undelimit u).length + 1) 1)
      (C_v : ℕ),
      ComputableInPolyTime (fun u => (C_ma u).code) encBits Boolean.encCode ∧
      (∀ u, (C_ma u).size ≤ C_v * (u.length + 1) ^ C_v + C_v) ∧
      ∀ x : List Bool,
        let Q := q_ma.eval x.length
        let P := p_ma.eval x.length + x.length + 1
        (x ∈ expLazyDiagonal 1 → ∃ y : List Bool, y.length = Q ∧
          (7 : ℚ) / 8 ≤
            ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P) ∧
        (x ∉ expLazyDiagonal 1 → ∀ y : List Bool, y.length = Q →
          ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P ≤
            (1 : ℚ) / 8) := by
  have hH_MA : expLazyDiagonal 1 ∈ MA encBits := by
    rw [← NEXP_eq_MA_of_NEXP_subset_PPoly fun L hL => mem_PPolyOn_encBits_iff.mp (hNEXP_PPoly hL)]
    exact NE_subset_NEXP (mem_NE_iff.mpr ⟨24, expLazyDiagonal_mem_NTIME 1⟩)
  obtain ⟨q_ma, hMA_all⟩ := mem_MA_iff_exists_forall_errorExponent.mp hH_MA
  obtain ⟨p_ma, V, hV, hMA⟩ := hMA_all (Polynomial.C 3)
  let q_pad (u : List Bool) : ℕ := p_ma.eval (undelimit u).length + (undelimit u).length + 1
  let f_ma (s : List Bool × List Bool) : List Bool :=
    let x := undelimit s.1
    [V (x, (dropDelimited s.1).take (q_ma.eval x.length) ++ s.2.take (p_ma.eval x.length))]
  have hq_pad_pt : ComputableInPolyTime q_pad encBits encUnary := by
    open ComputableInPolyTime in
    have hxlen := length_bits.comp Internal.DecoderWords.undelimit_degree.computableInPolyTime
    exact unary_add' (unary_add' ((unary_eval p_ma).comp hxlen) hxlen) (const 1)
  have hf_ma_pt : ComputableInPolyTime f_ma (encProd encBits encBits) encBits := by
    open ComputableInPolyTime in
    let encIn := encProd encBits encBits
    have hu : ComputableInPolyTime (fun s : List Bool × List Bool => s.1) encIn encBits :=
      fst encBits encBits
    have hx := Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp hu
    have hdrop := Internal.DecoderWords.dropDelimited_degree.computableInPolyTime.comp hu
    have hxlen := length_bits.comp hx
    have hy := bitsTakeWithInput hdrop ((unary_eval q_ma).comp hxlen)
    have hr' := bitsTakeWithInput (snd encBits encBits) ((unary_eval p_ma).comp hxlen)
    exact (hV.comp (hx.prod (bitsAppend hy hr'))).of_enc_eq fun _ => rfl
  obtain ⟨C_ma, hC_code, hC_eval⟩ :=
    CircuitValue.exists_uniformCircuitFamily hq_pad_pt (ComputableInPolyTime.const 1) hf_ma_pt
  have hCsize_pt : ComputableInPolyTime (fun u => (C_ma u).size) encBits encUnary :=
    ((ComputableInPolyTime.length Boolean.encGate).comp hC_code.fst').of_enc_eq fun u =>
      congrArg encUnary (Circuit.length_code_fst (C_ma u)).symm
  obtain ⟨cu, du, hCsize⟩ := hCsize_pt.polyBounded_length.exists_le
  let C_v : ℕ := max cu du
  have hC_sz (u : List Bool) : (C_ma u).size ≤ C_v * (u.length + 1) ^ C_v + C_v := by
    have h1 : (C_ma u).size ≤ cu * (u.length + 1) ^ du := by
      simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hCsize u
    exact (h1.trans (Nat.mul_le_mul (le_max_left cu du)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right cu du)))).trans (Nat.le_add_right _ _)
  refine ⟨q_ma, p_ma, C_ma, C_v, hC_code, hC_sz, fun x => ?_⟩
  set Q := q_ma.eval x.length
  set P₀ := p_ma.eval x.length
  set pad := x.length + 1
  have hsat_of_y (y : List Bool) (hy : y.length = Q) :
      (C_ma (delimit x ++ y)).satCount Boolean.interpretation =
        (Finset.univ.filter fun r₀ : BitString P₀ => V (x, y ++ List.ofFn r₀) = true).card *
          2 ^ pad := by
    have hu_eq : undelimit (delimit x ++ y) = x := undelimit_delimit_append x y
    have hd_eq : dropDelimited (delimit x ++ y) = y := dropDelimited_delimit_append x y
    have hqp_eq : q_pad (delimit x ++ y) = P₀ + pad := by
      simp only [q_pad, hu_eq, P₀, pad, Nat.add_assoc]
    refine satCount_pad_take hqp_eq (C_ma (delimit x ++ y)) (fun r₀ => V (x, y ++ List.ofFn r₀))
      fun r => ?_
    rw [hC_eval (delimit x ++ y)]
    simp only [f_ma, Fin.val_zero, List.getD_cons_zero]
    rw [hu_eq, hd_eq, List.take_of_length_le hy.le]
    congr 3
    refine List.ext_getElem
      (by simp only [List.length_take, List.length_ofFn, hqp_eq]; omega) fun i _ hi₂ => ?_
    simp only [List.length_ofFn] at hi₂
    simp only [List.getElem_take, List.getElem_ofFn]
  have h2pow_pos : (0 : ℚ) < (2 : ℚ) ^ (P₀ + pad) := by positivity
  have h2P_split : (2 : ℚ) ^ (P₀ + pad) = (2 : ℚ) ^ P₀ * (2 : ℚ) ^ pad := pow_add 2 P₀ pad
  have h0 : 2 ^ 3 = 8 := by decide
  constructor
  · intro hxH
    obtain ⟨y₀, hy₀⟩ := (hMA x).1 hxH
    refine ⟨List.ofFn y₀, List.length_ofFn, ?_⟩
    have herr : 8 * (Finset.univ.filter fun r₀ : BitString P₀ =>
        V (x, List.ofFn y₀ ++ List.ofFn r₀) = false).card ≤ 2 ^ P₀ := by
      simp only [ErrorExponentAt, Polynomial.eval_C, Bool.not_true, encBits_apply, h0] at hy₀
      convert hy₀ using 2
      exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
    have hsplit : (Finset.univ.filter fun r₀ : BitString P₀ =>
          V (x, List.ofFn y₀ ++ List.ofFn r₀) = true).card +
        (Finset.univ.filter fun r₀ : BitString P₀ =>
          V (x, List.ofFn y₀ ++ List.ofFn r₀) = false).card = 2 ^ P₀ := by
      simpa only [Bool.not_eq_true, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (BitString P₀)))
          (p := fun r₀ => V (x, List.ofFn y₀ ++ List.ofFn r₀) = true)
    have hgoodQ : (7 : ℚ) * (2 : ℚ) ^ P₀ ≤
        8 * ((Finset.univ.filter fun r₀ : BitString P₀ =>
          V (x, List.ofFn y₀ ++ List.ofFn r₀) = true).card : ℚ) := by
      exact_mod_cast (by omega : 7 * 2 ^ P₀ ≤ 8 * (Finset.univ.filter fun r₀ : BitString P₀ =>
        V (x, List.ofFn y₀ ++ List.ofFn r₀) = true).card)
    rw [show p_ma.eval x.length + x.length + 1 = P₀ + pad by dsimp only [P₀, pad]; omega,
      le_div_iff₀ h2pow_pos, hsat_of_y (List.ofFn y₀) List.length_ofFn,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2P_split]
    have hmul := mul_le_mul_of_nonneg_right hgoodQ (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ pad)
    rw [mul_assoc (7 : ℚ), mul_assoc (8 : ℚ)] at hmul
    linarith
  · intro hxnot y hy
    let y₀ : Fin Q → Bool := fun i => y[i.val]'(by rw [hy]; exact i.isLt)
    have hy₀_eq : List.ofFn y₀ = y :=
      List.ext_getElem (by simp only [List.length_ofFn, hy]) fun i _ _ => by
        simp only [List.getElem_ofFn, y₀]
    have herr : 8 * (Finset.univ.filter fun r₀ : BitString P₀ =>
        V (x, y ++ List.ofFn r₀) = true).card ≤ 2 ^ P₀ := by
      have h := (hMA x).2 hxnot y₀
      simp only [ErrorExponentAt, Polynomial.eval_C, Bool.not_false, encBits_apply, hy₀_eq,
        h0] at h
      convert h using 2
      exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
    rw [show p_ma.eval x.length + x.length + 1 = P₀ + pad by dsimp only [P₀, pad]; omega,
      div_le_iff₀ h2pow_pos, hsat_of_y y hy,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2P_split]
    have herrQ : 8 * ((Finset.univ.filter fun r₀ : BitString P₀ =>
        V (x, y ++ List.ofFn r₀) = true).card : ℚ) ≤ (2 : ℚ) ^ P₀ := by exact_mod_cast herr
    have hmul := mul_le_mul_of_nonneg_right herrQ (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ pad)
    rw [mul_assoc] at hmul
    linarith

/-! ### 3. Pair-estimator MA-CAPP verifier glue and finite-exception `NTIME` wrapper -/

/-- Pair-estimator acceptance test for `(verifyCircuit, outputCircuit)` under a `±(1 / 6)`-error
`CAPP` estimator: accepts iff the verification-failure estimate is `≤ 1 / 6` and the output
acceptance estimate is `≥ 2 / 3`. -/
@[expose] def maPairCheck (r : ℚ × ℚ) : Bool :=
  decide (r.1 ≤ (1 : ℚ) / 6) && decide ((2 : ℚ) / 3 ≤ r.2)

/-- `maPairCheck` is computable in polynomial time. -/
theorem computableInPolyTime_maPairCheck :
    ComputableInPolyTime maPairCheck (encProd encRat encRat) encBool :=
  ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.rat_le' (ComputableInPolyTime.fst encRat encRat)
      (ComputableInPolyTime.const ((1 : ℚ) / 6)))
    (ComputableInPolyTime.rat_le' (ComputableInPolyTime.const ((2 : ℚ) / 3))
      (ComputableInPolyTime.snd encRat encRat))

/-- Shared polynomial-time input-splitting bundle for `(verifyCircuit, outputCircuit)` MA-CAPP
reductions: splits `(x, w)` into `u = frame x ++ w.take (q_ma.eval x.length)`, input arity
`p_ma.eval (unframe u).length + (unframe u).length + 1`, and certificate tail
`(p, w.drop (q_ma.eval x.length))`. -/
theorem computableInPolyTime_maPairSplit (q_ma p_ma : Polynomial ℕ) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => delimit p.1 ++ p.2.take (q_ma.eval p.1.length))
      (encProd encBits encBits) encBits ∧
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let u := delimit p.1 ++ p.2.take (q_ma.eval p.1.length)
        p_ma.eval (undelimit u).length + (undelimit u).length + 1)
      (encProd encBits encBits) encUnary ∧
    ComputableInPolyTime
      (fun p : List Bool × List Bool => (p, p.2.drop (q_ma.eval p.1.length)))
      (encProd encBits encBits) (encProd (encProd encBits encBits) encBits) := by
  open ComputableInPolyTime in
  let encP := encProd encBits encBits
  have hxlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length) encP encUnary :=
    length_bits.comp (fst encBits encBits)
  have hqma_p : ComputableInPolyTime (fun p : List Bool × List Bool => q_ma.eval p.1.length)
      encP encUnary := (unary_eval q_ma).comp hxlen
  have hu_p : ComputableInPolyTime
      (fun p : List Bool × List Bool => delimit p.1 ++ p.2.take (q_ma.eval p.1.length))
      encP encBits :=
    ((fst encBits encBits).prod (bitsTakeWithInput (snd encBits encBits) hqma_p)).of_enc_eq
      fun _ => rfl
  have hl :=
    length_bits.comp (Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp hu_p)
  exact ⟨hu_p, unary_add' (unary_add' ((unary_eval p_ma).comp hl) hl) (const 1),
    id'.prod (bitsDropWithInput (snd encBits encBits) hqma_p)⟩

/-- Language-identity glue for pair-estimator `(verifyCircuit, outputCircuit)` MA-CAPP reductions:
given an amplified `(7 / 8, 1 / 8)` uniform `MA` circuit family `C_ma` for `H`, `±(1 / 6)`-accurate
rational estimators `(eBad, eOut)` of `(satBad, satOut)`, a union bound
`satOut ≤ satCount C_ma + satBad`, and a valid wire-evaluator certificate `uE` of length
`≤ 2 * L_E |x| + 1` for every `(x, y)`, the nondeterministic `maPairCheck` verifier decides `H`
exactly. -/
theorem setOf_exists_maPairCheck_eq {H : Set (List Bool)}
    (q_ma p_ma : Polynomial ℕ)
    (C_ma : ∀ u : List Bool,
      Circuit Boolean.signature (p_ma.eval (undelimit u).length + (undelimit u).length + 1) 1)
    (hC_gap : ∀ x : List Bool,
      let Q := q_ma.eval x.length
      let P := p_ma.eval x.length + x.length + 1
      (x ∈ H → ∃ y : List Bool, y.length = Q ∧
        (7 : ℚ) / 8 ≤
          ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P) ∧
      (x ∉ H → ∀ y : List Bool, y.length = Q →
        ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P ≤
          (1 : ℚ) / 8))
    (L_E : ℕ → ℕ)
    (satBad satOut : List Bool × List Bool → ℕ)
    (eBad eOut : List Bool × List Bool → ℚ)
    (hunion : ∀ x w : List Bool,
      w.length = q_ma.eval x.length + (2 * L_E x.length + 1) →
      satOut (x, w) ≤
        (C_ma (delimit x ++ w.take (q_ma.eval x.length))).satCount Boolean.interpretation +
          satBad (x, w))
    (herrBad : ∀ x w : List Bool,
      w.length = q_ma.eval x.length + (2 * L_E x.length + 1) →
      |(eBad (x, w) : ℝ) -
          (satBad (x, w) : ℝ) / (2 : ℝ) ^ (p_ma.eval x.length + x.length + 1)| ≤ 1 / 6)
    (herrOut : ∀ x w : List Bool,
      w.length = q_ma.eval x.length + (2 * L_E x.length + 1) →
      |(eOut (x, w) : ℝ) -
          (satOut (x, w) : ℝ) / (2 : ℝ) ^ (p_ma.eval x.length + x.length + 1)| ≤ 1 / 6)
    (hwit : ∀ x y : List Bool, y.length = q_ma.eval x.length →
      ∃ uE : List Bool, uE.length ≤ 2 * L_E x.length + 1 ∧
        let w := y ++ uE ++ List.replicate (2 * L_E x.length + 1 - uE.length) false
        satBad (x, w) = 0 ∧
        satOut (x, w) = (C_ma (delimit x ++ y)).satCount Boolean.interpretation) :
    {x : List Bool | ∃ w : List Bool,
        w.length = q_ma.eval x.length + (2 * L_E x.length + 1) ∧
        maPairCheck (eBad (x, w), eOut (x, w)) = true} = H := by
  ext x
  change (∃ w : List Bool, w.length = q_ma.eval x.length + (2 * L_E x.length + 1) ∧
    maPairCheck (eBad (x, w), eOut (x, w)) = true) ↔ x ∈ H
  simp only [maPairCheck, Bool.and_eq_true, decide_eq_true_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (p_ma.eval x.length + x.length + 1) := by positivity
  constructor
  · rintro ⟨w, hw, hbad_le, hout_ge⟩
    by_contra hxnot
    set y := w.take (q_ma.eval x.length)
    have hy_len : y.length = q_ma.eval x.length := by simp only [y, List.length_take, hw]; omega
    have hgap : ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℝ) /
          (2 : ℝ) ^ (p_ma.eval x.length + x.length + 1) ≤ 1 / 8 := by
      have h := (Rat.cast_le (K := ℝ)).mpr ((hC_gap x).2 hxnot y hy_len)
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one]
        using h
    have hunionR : (satOut (x, w) : ℝ) / (2 : ℝ) ^ (p_ma.eval x.length + x.length + 1) ≤
        ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℝ) /
          (2 : ℝ) ^ (p_ma.eval x.length + x.length + 1) +
        (satBad (x, w) : ℝ) / (2 : ℝ) ^ (p_ma.eval x.length + x.length + 1) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hunion x w hw) h2pos.le
    have hbadR : (eBad (x, w) : ℝ) ≤ 1 / 6 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hbad_le
    have houtR : (2 : ℝ) / 3 ≤ (eOut (x, w) : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hout_ge
    have h1 := (abs_le.mp (herrBad x w hw)).1
    have h2 := (abs_le.mp (herrOut x w hw)).2
    linarith
  · intro hxH
    obtain ⟨y, hy_len, hgapQ⟩ := (hC_gap x).1 hxH
    have hgap : (7 : ℝ) / 8 ≤ ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℝ) /
          (2 : ℝ) ^ (p_ma.eval x.length + x.length + 1) := by
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hgapQ
    obtain ⟨uE, huE_len, hbad0, hout_eq⟩ := hwit x y hy_len
    let w := y ++ uE ++ List.replicate (2 * L_E x.length + 1 - uE.length) false
    have hw_len : w.length = q_ma.eval x.length + (2 * L_E x.length + 1) := by
      simp only [w, List.length_append, List.length_replicate, hy_len]; omega
    have herrB := herrBad x w hw_len
    have herrO := herrOut x w hw_len
    rw [hbad0, Nat.cast_zero, zero_div, sub_zero] at herrB
    rw [hout_eq] at herrO
    refine ⟨w, hw_len, ?_, ?_⟩
    · exact (Rat.cast_le (K := ℝ)).mp (by
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (abs_le.mp herrB).2)
    · have h1 := (abs_le.mp herrO).1
      exact (Rat.cast_le (K := ℝ)).mp (by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using (by linarith : (2 : ℝ) / 3 ≤ eOut (x, w)))

/-- Finite-exception wrapper around `setOf_exists_mem_NTIME` on bitstrings: when the witness
length `ℓ_len x.length` depends only on `x.length` and the verifier time bound holds for all
`x` with `M₀ ≤ x.length`, the finitely many shorter `(x, w)` pairs are absorbed into the
additive constant. -/
theorem setOf_exists_mem_NTIME_of_eventually {V : List Bool × List Bool → Bool}
    {ℓ_len t : ℕ → ℕ} {Tℓ Sℓ : List Bool → ℕ} {T S : List Bool × List Bool → ℕ}
    {M₀ C₀ : ℕ}
    (hℓ : ComputableInO (fun x : List Bool => ℓ_len x.length) encBits encUnary Tℓ Sℓ)
    (hV : ComputableInO V (encProd encBits encBits) encBool T S)
    (ht : ∀ x w : List Bool, M₀ ≤ x.length → w.length = ℓ_len x.length →
      x.length + Tℓ x + T (x, w) ≤ C₀ * t x.length + C₀) :
    {x : List Bool | ∃ w : List Bool, w.length = ℓ_len x.length ∧ V (x, w) = true} ∈
      NTIME encBits t := by
  let S_fin : Finset (List Bool × List Bool) :=
    (Finset.range M₀).biUnion fun n =>
      (BitString.enumList n).toFinset ×ˢ (BitString.enumList (ℓ_len n)).toFinset
  let B_fin : ℕ := S_fin.sup fun p => p.1.length + Tℓ p.1 + T p
  refine setOf_exists_mem_NTIME hℓ hV (C := C₀ + B_fin) fun x w hw => ?_
  rw [encBits_apply]
  by_cases hbig : M₀ ≤ x.length
  · have h1 := ht x w hbig hw
    have h2 : C₀ * t x.length ≤ (C₀ + B_fin) * t x.length :=
      Nat.mul_le_mul_right _ (Nat.le_add_right C₀ B_fin)
    omega
  · have hmem : (x, w) ∈ S_fin := Finset.mem_biUnion.mpr
      ⟨x.length, Finset.mem_range.mpr (Nat.lt_of_not_ge hbig),
        Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (BitString.mem_enumList.mpr rfl),
          List.mem_toFinset.mpr (BitString.mem_enumList.mpr hw)⟩⟩
    have hB : x.length + Tℓ x + T (x, w) ≤ B_fin :=
      Finset.le_sup (f := fun p => p.1.length + Tℓ p.1 + T p) hmem
    omega

end Cslib.Complexity.AlgorithmsToLowerBounds
