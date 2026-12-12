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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Amplified Uniform `MA` Verifier Circuits under `NEXP ⊆ P/poly`

Given `NEXP encBits ⊆ PPolyOn encBits` and any language `H ∈ NEXP encBits`, the IKW collapse
`NEXP = MA` (`NEXP_eq_MA_of_NEXP_subset_PPoly`), `MA` error amplification to `2 ^ (-3) = 1 / 8`
(`mem_MA_iff_exists_forall_errorExponent`), and polynomial-time uniform circuit compilation
(`CircuitValue.exists_uniformCircuitFamily`) produce a polynomial-time-uniform De Morgan circuit
family `C_ma` whose acceptance probability on `delimit x ++ y` is at least `7 / 8` for some witness
`y` when `x ∈ H` and at most `1 / 8` for every witness `y` when `x ∉ H`.

## Main results

* `Cslib.Complexity.AlgorithmsToLowerBounds.exists_amplified_MA_circuit_of_mem_NEXP`:
  compiles an error-`1 / 8` `MA` verifier for any `H ∈ NEXP encBits` under `NEXP ⊆ P/poly` into a
  polynomial-time-uniform De Morgan circuit family.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Theorem 5.2][Williams2014]
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean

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
    have hfst : (e r).1 = fun i : Fin P₀ => r ⟨i.val, by omega⟩ := funext fun _ => rfl
    rw [hfst]
  rw [hbij, Finset.card_product, Finset.card_univ, BitString.card]

/-- **Amplified `(7 / 8, 1 / 8)` uniform De Morgan `MA` circuit compiler** for any
`H ∈ NEXP encBits` under `NEXP encBits ⊆ PPolyOn encBits`
([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Theorem 5.2). -/
theorem exists_amplified_MA_circuit_of_mem_NEXP
    (hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits)
    {H : Set (List Bool)} (hH : H ∈ NEXP encBits) :
    ∃ (q_ma p_ma : Polynomial ℕ)
      (C_ma : ∀ u : List Bool,
        Circuit Boolean.signature (p_ma.eval (undelimit u).length + (undelimit u).length + 1) 1)
      (C_v : ℕ),
      ComputableInPolyTime (fun u => (C_ma u).code) encBits Boolean.encCode ∧
      (∀ u, (C_ma u).size ≤ C_v * (u.length + 1) ^ C_v + C_v) ∧
      ∀ x : List Bool,
        let Q := q_ma.eval x.length
        let P := p_ma.eval x.length + x.length + 1
        (x ∈ H → ∃ y : List Bool, y.length = Q ∧
          (7 : ℚ) / 8 ≤
            ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P) ∧
        (x ∉ H → ∀ y : List Bool, y.length = Q →
          ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P ≤
            (1 : ℚ) / 8) := by
  have hH_MA : H ∈ MA encBits := by
    rw [← NEXP_eq_MA_of_NEXP_subset_PPoly (fun L hL => mem_PPolyOn_encBits_iff.mp (hNEXP_PPoly hL))
      encBits]
    exact hH
  obtain ⟨q_ma, hMA_all⟩ := mem_MA_iff_exists_forall_errorExponent.mp hH_MA
  obtain ⟨p_ma, V, hV, hMA⟩ := hMA_all (Polynomial.C 3)
  let q_pad (u : List Bool) : ℕ := p_ma.eval (undelimit u).length + (undelimit u).length + 1
  let f_ma (s : List Bool × List Bool) : List Bool :=
    [V (undelimit s.1,
      (dropDelimited s.1).take (q_ma.eval (undelimit s.1).length) ++
        s.2.take (p_ma.eval (undelimit s.1).length))]
  have hf_ma_pt : ComputableInPolyTime f_ma (encProd encBits encBits) encBits :=
    (show ComputableInPolyTime (fun s : List Bool × List Bool =>
      V (undelimit s.1, (dropDelimited s.1).take (q_ma.eval (undelimit s.1).length) ++
        s.2.take (p_ma.eval (undelimit s.1).length)))
      (encProd encBits encBits) encBool by polytime).of_enc_eq fun _ => rfl
  obtain ⟨C_ma, hC_code, hC_eval⟩ := CircuitValue.exists_uniformCircuitFamily
    (n := q_pad) (m := fun _ => 1) (by polytime [q_pad]) (ComputableInPolyTime.const 1) hf_ma_pt
  obtain ⟨cu, du, hCsize⟩ := (((show ComputableInPolyTime (fun l : List (Boolean.Op × List ℕ) =>
    l.length) (encList Boolean.encGate) encUnary by polytime).comp hC_code.fst').of_enc_eq
      fun u => congrArg encUnary (Circuit.length_code_fst (C_ma u)).symm)
    |>.polyBounded_length.exists_le
  refine ⟨q_ma, p_ma, C_ma, max cu du, hC_code, fun u => ?_, fun x => ?_⟩
  · have h1 : (C_ma u).size ≤ cu * (u.length + 1) ^ du := by
      simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hCsize u
    exact (h1.trans (Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))).trans (Nat.le_add_right _ _)
  · let Q := q_ma.eval x.length
    let P₀ := p_ma.eval x.length
    let pad := x.length + 1
    have hsat_of_y (y : List Bool) (hy : y.length = Q) :
        (C_ma (delimit x ++ y)).satCount Boolean.interpretation =
          (Finset.univ.filter fun r₀ : BitString P₀ => V (x, y ++ List.ofFn r₀) = true).card *
            2 ^ pad := by
      have hqp_eq : q_pad (delimit x ++ y) = P₀ + pad := by
        simp only [q_pad, undelimit_delimit_append, P₀, pad, Nat.add_assoc]
      refine satCount_pad_take hqp_eq (C_ma (delimit x ++ y)) _ fun r => ?_
      rw [hC_eval (delimit x ++ y)]
      simp only [f_ma, Fin.val_zero, List.getD_cons_zero, undelimit_delimit_append,
        dropDelimited_delimit_append]
      rw [List.take_of_length_le hy.le]
      congr 3
      refine List.ext_getElem
        (by simp only [List.length_take, List.length_ofFn, P₀]; omega)
        fun i _ _ => by simp only [List.getElem_take, List.getElem_ofFn]
    have hP_eq : p_ma.eval x.length + x.length + 1 = P₀ + pad := by dsimp only [P₀, pad]; omega
    constructor
    · intro hxH
      obtain ⟨y₀, hy₀⟩ := (hMA x).1 hxH
      have hy₀_len : (List.ofFn y₀).length = Q := List.length_ofFn
      refine ⟨List.ofFn y₀, hy₀_len, ?_⟩
      have herr : 8 * (Finset.univ.filter fun r₀ : BitString P₀ =>
          V (x, List.ofFn y₀ ++ List.ofFn r₀) = false).card ≤ 2 ^ P₀ := by
        simp only [ErrorExponentAt, Polynomial.eval_C, encBits_apply, Bool.not_true] at hy₀
        convert hy₀ using 2
        exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
      have hsplit : (Finset.univ.filter fun r₀ : BitString P₀ =>
            V (x, List.ofFn y₀ ++ List.ofFn r₀) = true).card +
          (Finset.univ.filter fun r₀ : BitString P₀ =>
            V (x, List.ofFn y₀ ++ List.ofFn r₀) = false).card = 2 ^ P₀ := by
        simpa only [Bool.not_eq_true, Finset.card_univ, BitString.card] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString P₀)))
            (p := fun r₀ => V (x, List.ofFn y₀ ++ List.ofFn r₀) = true)
      have hgoodQ : (7 : ℚ) * (2 : ℚ) ^ P₀ ≤
          8 * ((Finset.univ.filter fun r₀ : BitString P₀ =>
            V (x, List.ofFn y₀ ++ List.ofFn r₀) = true).card : ℚ) := by
        exact_mod_cast (by omega : 7 * 2 ^ P₀ ≤ 8 * _)
      rw [hP_eq, le_div_iff₀ (by positivity), hsat_of_y _ hy₀_len, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, pow_add (2 : ℚ) P₀ pad]
      have := mul_le_mul_of_nonneg_right hgoodQ (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ pad)
      linarith
    · intro hxnot y hy
      let y₀ : Fin Q → Bool := fun i => y[i.val]'(by rw [hy]; exact i.isLt)
      have hy₀_eq : List.ofFn y₀ = y :=
        List.ext_getElem (by simp [hy, Q]) fun i _ _ => by simp [y₀]
      have herr : 8 * (Finset.univ.filter fun r₀ : BitString P₀ =>
          V (x, y ++ List.ofFn r₀) = true).card ≤ 2 ^ P₀ := by
        have h := (hMA x).2 hxnot y₀
        simp only [ErrorExponentAt, Polynomial.eval_C, encBits_apply, hy₀_eq, Bool.not_false] at h
        convert h using 2
        exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
      rw [hP_eq, div_le_iff₀ (by positivity), hsat_of_y y hy, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, pow_add (2 : ℚ) P₀ pad]
      have herrQ : 8 * ((Finset.univ.filter fun r₀ : BitString P₀ =>
          V (x, y ++ List.ofFn r₀) = true).card : ℚ) ≤ (2 : ℚ) ^ P₀ := by exact_mod_cast herr
      have := mul_le_mul_of_nonneg_right herrQ (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ pad)
      linarith

end Cslib.Complexity.AlgorithmsToLowerBounds
