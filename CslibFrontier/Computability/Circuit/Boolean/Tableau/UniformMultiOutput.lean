/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform multi-output De Morgan circuit compilation from polynomial-time bit functions

Given polynomial-time input-width and output-width functions `q, out : List Bool → ℕ` and a
polynomial-time Boolean bit oracle `f ((x, j), idx) : Bool`, this module compiles `f` into a
polynomial-time constructible family of polynomial-size multi-output De Morgan circuits
`D : ∀ x, Circuit Boolean.signature (q x) (out x)` evaluating `(D x).eval interpretation idx j =
f ((x, j.val), List.ofFn idx)` (`exists_uniformMultiOutputCircuit`).

The construction wraps Ladner's uniform tableau compiler
(`CircuitValue.computableInPolyTime_tableauCode` and `CircuitValue.eval_tableau_of_computesFun`)
by hardwiring the framed prefix `frame (encProd encBits encUnary (x, j))` via a 2-gate
constant-prepending circuit and bundling the `out x` single-output circuits with `Circuit.pi`.

## Main results

* `Cslib.Circuits.Boolean.Tableau.exists_uniformMultiOutputCircuit`: uniform polynomial-time
  construction of polynomial-size multi-output De Morgan circuits for any polynomial-time bit
  oracle.
-/

public section

namespace Cslib.Circuits.Boolean.Tableau

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-- Single constant-gate De Morgan circuit on `q` inputs. -/
private def constGateCirc (b : Bool) (q : ℕ) : Circuit Boolean.signature q 1 :=
  Circuit.oneGate (σ := Boolean.signature) (.const b) Fin.elim0

/-- Two-gate De Morgan circuit on `q` inputs prepending the constant bit string `pref` before the
`q` live input wires. -/
private def prependConstCircuit (pref : List Bool) (q : ℕ) :
    Circuit Boolean.signature q (pref.length + q) :=
  (Circuit.wiring Boolean.signature fun i : Fin (pref.length + q) =>
    if h : i.val < pref.length then
      if pref[i.val] then (⟨1, by omega⟩ : Fin (2 + q)) else ⟨0, by omega⟩
    else
      ⟨2 + (i.val - pref.length), by omega⟩).comp
    (((constGateCirc false q).append (constGateCirc true q)).append
      (Circuit.wiring Boolean.signature id))

private theorem size_prependConstCircuit (pref : List Bool) (q : ℕ) :
    (prependConstCircuit pref q).size = 2 := by
  simp only [prependConstCircuit, constGateCirc, Circuit.size_comp, Circuit.size_wiring,
    Circuit.size_append, Circuit.size_oneGate]

private theorem eval_prependConstCircuit (pref : List Bool) (q : ℕ) (idx : BitString q)
    (i : Fin (pref.length + q)) :
    (prependConstCircuit pref q).eval Boolean.interpretation idx i =
      (pref ++ List.ofFn idx)[i.val]'(by
        simp only [List.length_append, List.length_ofFn]
        exact i.isLt) := by
  simp only [prependConstCircuit, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply]
  split_ifs with hi hbit
  · rw [List.getElem_append_left hi, hbit]
    simp only [Circuit.eval_append, constGateCirc]
    rfl
  · rw [List.getElem_append_left hi, Bool.eq_false_iff.2 hbit]
    simp only [Circuit.eval_append, constGateCirc]
    rfl
  · have hge : pref.length ≤ i.val := Nat.le_of_not_lt hi
    rw [List.getElem_append_right hge, List.getElem_ofFn]
    have hidx : (⟨2 + (i.val - pref.length), by omega⟩ : Fin (2 + q)) =
        Fin.natAdd 2 ⟨i.val - pref.length, by omega⟩ :=
      Fin.ext rfl
    rw [hidx, Circuit.eval_append, Fin.append_right, Circuit.eval_wiring]
    rfl

private theorem computableInPolyTime_code_prependConstCircuit {α : Type} {enc : α ↪ List Bool}
    {pref : α → List Bool} {q : α → ℕ}
    (hpref : ComputableInPolyTime pref enc encBits)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun a => (prependConstCircuit (pref a) (q a)).code) enc
      Boolean.encCode := by
  have hq_nat : ComputableInPolyTime q enc encNat := ComputableInPolyTime.unary_to_binary.comp hq
  have htot : ComputableInPolyTime (fun a => (pref a).length + q a) enc encUnary := by polytime
  have hconst (b : Bool) : Circuit.ComputableCircuitCode (fun a => constGateCirc b (q a)) enc
      Boolean.encOp :=
    Circuit.computableCircuitCode_of_computableInPolyTime
      (Circuit.computableInPolyTime_code_oneGate (σ := Boolean.signature)
        (Boolean.Op.const b) hq_nat fun j => j.elim0)
  have hbase : Circuit.ComputableCircuitCode
      (fun a => ((constGateCirc false (q a)).append (constGateCirc true (q a))).append
        (Circuit.wiring Boolean.signature id)) enc Boolean.encOp :=
    Circuit.computableCircuitCode_append hq_nat
      (Circuit.computableCircuitCode_append hq_nat (hconst false) (hconst true))
      (Circuit.computableCircuitCode_of_computableInPolyTime
        (Circuit.computableInPolyTime_code_id hq))
  let encW := Circuit.encWithFinUnary enc (fun a => (pref a).length + q a)
  have hfst : ComputableInPolyTime (fun p : Σ a : α, Fin ((pref a).length + q a) => p.1)
      encW enc :=
    Circuit.computableInPolyTime_withFinUnary_fst (ComputableInPolyTime.of_eq fun _ => rfl)
  have hsnd_u : ComputableInPolyTime (fun p : Σ a : α, Fin ((pref a).length + q a) => p.2.val)
      encW encUnary :=
    Circuit.computableInPolyTime_withFinUnary_val (ComputableInPolyTime.of_eq fun _ => rfl)
  have hsel_u : ComputableInPolyTime
      (fun p : Σ a : α, Fin ((pref a).length + q a) =>
        if decide (p.2.val < (pref p.1).length) then
          if (pref p.1).getD p.2.val false then (1 : ℕ) else 0
        else 2 + (p.2.val - (pref p.1).length)) encW encUnary := by
    polytime
  have hsel : ComputableInPolyTime
      (fun p : Σ a : α, Fin ((pref a).length + q a) =>
        (if h : p.2.val < (pref p.1).length then
          if (pref p.1)[p.2.val] then (⟨1, by omega⟩ : Fin (2 + q p.1)) else ⟨0, by omega⟩
        else ⟨2 + (p.2.val - (pref p.1).length), by omega⟩).val) encW encNat := by
    refine (ComputableInPolyTime.unary_to_binary.comp hsel_u).of_enc_eq fun p => congrArg encNat ?_
    by_cases h1 : p.2.val < (pref p.1).length
    · simp only [Function.comp_apply, h1, dite_true, decide_true, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
      split_ifs <;> rfl
    · simp only [Function.comp_apply, h1, dite_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact (Circuit.computableCircuitCode_comp hq_nat
    (Circuit.computableCircuitCode_wiring htot hsel) hbase).computableInPolyTime

private theorem eval_cast_len {U : ∀ N, Circuit Boolean.signature N 1}
    {N₁ N₂ : ℕ} (w : List Bool) (h₁ : w.length = N₁) (h₂ : w.length = N₂) :
    (U N₁).eval Boolean.interpretation (fun i : Fin N₁ => w[i.val]'(h₁ ▸ i.isLt)) 0 =
    (U N₂).eval Boolean.interpretation (fun i : Fin N₂ => w[i.val]'(h₂ ▸ i.isLt)) 0 := by
  cases h₁
  cases h₂
  rfl

/-- **Uniform multi-output De Morgan circuit compilation from a polynomial-time bit oracle.**
Given polynomial-time width functions `q, out : List Bool → ℕ` and a polynomial-time bit function
`f ((x, j), idx) : Bool`, produces a polynomial-time constructible, polynomial-size family of
De Morgan circuits `D x : Circuit Boolean.signature (q x) (out x)` evaluating `f` on every input
`idx : BitString (q x)` and output wire `j : Fin (out x)`. -/
theorem exists_uniformMultiOutputCircuit
    (q out : List Bool → ℕ)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hout : ComputableInPolyTime out encBits encUnary)
    (f : (List Bool × ℕ) × List Bool → Bool)
    (hf : ComputableInPolyTime f (encProd (encProd encBits encUnary) encBits) encBool) :
    ∃ (D : ∀ x, Circuit Boolean.signature (q x) (out x)) (C : ℕ),
      ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
      (∀ x, (D x).size ≤ C * (x.length + 1) ^ C + C) ∧
      (∀ x (idx : BitString (q x)) (j : Fin (out x)),
        (D x).eval Boolean.interpretation idx j = f ((x, j.val), List.ofFn idx)) := by
  let encIn : ((List Bool × ℕ) × List Bool) ↪ List Bool :=
    encProd (encProd encBits encUnary) encBits
  obtain ⟨tf, _, htf_pb, -, kf, Statef, hfinf, tmf, htmf⟩ := hf
  have : Fintype Statef := Fintype.ofFinite Statef
  classical
  obtain ⟨Cf, df, hCf⟩ := polynomiallyBounded_iff_le.mp htf_pb
  let U : (N : ℕ) → Circuit Boolean.signature N 1 :=
    fun N => Tableau.circuit tmf N (CircuitValue.timeBound Cf df N)
  obtain ⟨CU, dU, hCU⟩ := polynomiallyBounded_iff_le.mp
    (CircuitValue.polynomiallyBounded_numGates_timeBound (k := kf) (State := Statef) Cf df)
  have hU_size (N : ℕ) : (U N).size ≤ CU * (N + 1) ^ dU := by
    have h1 : (U N).code.1.length = (U N).size := Program.length_code (U N).program
    rw [← h1, congrArg Prod.fst (Tableau.code_circuit tmf N (CircuitValue.timeBound Cf df N)),
      Tableau.gates, List.length_map, List.length_range]
    exact hCU N
  let pref (x : List Bool) (j : ℕ) : List Bool := delimit (encProd encBits encUnary (x, j))
  let bitCirc (x : List Bool) (j : Fin (out x)) : Circuit Boolean.signature (q x) 1 :=
    (U ((pref x j.val).length + q x)).comp (prependConstCircuit (pref x j.val) (q x))
  let D (x : List Bool) : Circuit Boolean.signature (q x) (out x) := Circuit.pi (bitCirc x)
  have hbit_code : ComputableInPolyTime
      (fun p : Σ x : List Bool, Fin (out x) => (bitCirc p.1 p.2).code)
      (Circuit.encWithFinUnary encBits out) Boolean.encCode := by
    have hfst : ComputableInPolyTime (fun p : Σ x : List Bool, Fin (out x) => p.1)
        (Circuit.encWithFinUnary encBits out) encBits :=
      Circuit.computableInPolyTime_withFinUnary_fst (ComputableInPolyTime.of_eq fun _ => rfl)
    have hsnd : ComputableInPolyTime (fun p : Σ x : List Bool, Fin (out x) => p.2.val)
        (Circuit.encWithFinUnary encBits out) encUnary :=
      Circuit.computableInPolyTime_withFinUnary_val (ComputableInPolyTime.of_eq fun _ => rfl)
    exact Circuit.computableInPolyTime_code_comp
      (ComputableInPolyTime.unary_to_binary.comp (hq.comp hfst))
      ((CircuitValue.computableInPolyTime_tableauCode tmf Cf df).comp (by polytime))
      (computableInPolyTime_code_prependConstCircuit
        ((ComputableInPolyTime.bitsFrame (encProd encBits encUnary)).comp (by polytime))
        (by polytime))
  obtain ⟨Cq, dq, hCq⟩ := hq.polyBounded_length.exists_le
  obtain ⟨Co, do_, hCo⟩ := hout.polyBounded_length.exists_le
  have hq_le (x : List Bool) : q x ≤ Cq * (x.length + 1) ^ dq := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hCq x
  have hout_le (x : List Bool) : out x ≤ Co * (x.length + 1) ^ do_ := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hCo x
  let B : ℕ := 4 + 2 * Co + Cq + 7
  let d_in : ℕ := max 1 (max do_ dq)
  let C_tot : ℕ := max (do_ + d_in * dU) (Co * (CU * B ^ dU + 2))
  refine ⟨D, C_tot,
    Circuit.computableInPolyTime_code_pi (ComputableInPolyTime.unary_to_binary.comp hq)
      hout hbit_code, fun x => ?_, fun x idx j => ?_⟩
  · have hpow (e : ℕ) (he : e ≤ d_in) : (x.length + 1) ^ e ≤ (x.length + 1) ^ d_in :=
      Nat.pow_le_pow_right (Nat.succ_pos _) he
    have hN_le (j : Fin (out x)) :
        (pref x j.val).length + q x + 1 ≤ B * (x.length + 1) ^ d_in := by
      have hplen : (pref x j.val).length = 2 * (2 * x.length + 1 + j.val) + 1 := by simp [pref]
      have h1 : x.length + 1 ≤ (x.length + 1) ^ d_in := by
        simpa only [pow_one] using hpow 1 (le_max_left _ _)
      have h2 : j.val ≤ Co * (x.length + 1) ^ d_in :=
        j.isLt.le.trans ((hout_le x).trans
          (Nat.mul_le_mul_left Co (hpow do_ (le_trans (le_max_left _ _) (le_max_right _ _)))))
      have h3 : q x ≤ Cq * (x.length + 1) ^ d_in :=
        (hq_le x).trans
          (Nat.mul_le_mul_left Cq (hpow dq (le_trans (le_max_right _ _) (le_max_right _ _))))
      have h4 : 1 ≤ (x.length + 1) ^ d_in := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp only [B]
      nlinarith
    have hterm (j : Fin (out x)) :
        (bitCirc x j).size ≤ (CU * B ^ dU + 2) * (x.length + 1) ^ (d_in * dU) := by
      have hU_bd : (U ((pref x j.val).length + q x)).size ≤
          CU * B ^ dU * (x.length + 1) ^ (d_in * dU) :=
        (hU_size _).trans ((Nat.mul_le_mul_left CU (Nat.pow_le_pow_left (hN_le j) dU)).trans_eq
          (by rw [Nat.mul_pow, ← pow_mul, mul_assoc]))
      have hcomp : (bitCirc x j).size = 2 + (U ((pref x j.val).length + q x)).size := by
        simp only [bitCirc, Circuit.size_comp, size_prependConstCircuit]
      have h1pow : 1 ≤ (x.length + 1) ^ (d_in * dU) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    calc (D x).size = ∑ j : Fin (out x), (bitCirc x j).size := Circuit.size_pi (bitCirc x)
      _ ≤ ∑ _j : Fin (out x), (CU * B ^ dU + 2) * (x.length + 1) ^ (d_in * dU) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = out x * ((CU * B ^ dU + 2) * (x.length + 1) ^ (d_in * dU)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ (Co * (x.length + 1) ^ do_) * ((CU * B ^ dU + 2) * (x.length + 1) ^ (d_in * dU)) :=
          Nat.mul_le_mul_right _ (hout_le x)
      _ = (Co * (CU * B ^ dU + 2)) * (x.length + 1) ^ (do_ + d_in * dU) := by
          rw [pow_add]
          ring
      _ ≤ C_tot * (x.length + 1) ^ C_tot + C_tot :=
          (Nat.mul_le_mul (le_max_right _ _)
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))).trans (Nat.le_add_right _ _)
  · simp only [D, bitCirc, Circuit.eval_pi, Circuit.eval_comp]
    have hlen : (encIn ((x, j.val), List.ofFn idx)).length = (pref x j.val).length + q x := by
      simp [encIn, pref]
    have hfun : (prependConstCircuit (pref x j.val) (q x)).eval Boolean.interpretation idx =
        (fun i : Fin ((pref x j.val).length + q x) =>
          (encIn ((x, j.val), List.ofFn idx))[i.val]'(by omega)) :=
      funext fun i => eval_prependConstCircuit (pref x j.val) (q x) idx i
    rw [hfun]
    exact (eval_cast_len (U := U) (encIn ((x, j.val), List.ofFn idx)) hlen rfl).trans
      (CircuitValue.eval_tableau_of_computesFun tmf Cf df htmf hCf ((x, j.val), List.ofFn idx))

end Cslib.Circuits.Boolean.Tableau
