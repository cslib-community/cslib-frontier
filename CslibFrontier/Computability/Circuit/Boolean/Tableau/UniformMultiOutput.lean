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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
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
        simp only [List.length_append, List.length_ofFn]; exact i.isLt) := by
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
        Fin.natAdd 2 ⟨i.val - pref.length, by omega⟩ := by
      ext; rfl
    rw [hidx, Circuit.eval_append, Fin.append_right, Circuit.eval_wiring]
    rfl

private theorem computableInPolyTime_bits_length :
    ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
  ComputableInPolyTime.of_enc_eq (f := fun w : List Bool => w.length)
    Decoder.unary.computableInPolyTime (fun _ => rfl)

private theorem computableInPolyTime_code_prependConstCircuit {α : Type} {enc : α ↪ List Bool}
    {pref : α → List Bool} {q : α → ℕ}
    (hpref : ComputableInPolyTime pref enc encBits)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun a => (prependConstCircuit (pref a) (q a)).code) enc
      Boolean.encCode := by
  have hq_nat : ComputableInPolyTime q enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hq
  have hlen : ComputableInPolyTime (fun a => (pref a).length) enc encUnary :=
    computableInPolyTime_bits_length.comp hpref
  have htot : ComputableInPolyTime (fun a => (pref a).length + q a) enc encUnary :=
    ComputableInPolyTime.unary_add.comp (hlen.prod hq)
  have hcf : Circuit.ComputableCircuitCode (fun a => constGateCirc false (q a)) enc
      Boolean.encOp :=
    Circuit.computableCircuitCode_of_computableInPolyTime
      (Circuit.computableInPolyTime_code_oneGate (σ := Boolean.signature)
        (Boolean.Op.const false) hq_nat fun j => j.elim0)
  have hct : Circuit.ComputableCircuitCode (fun a => constGateCirc true (q a)) enc
      Boolean.encOp :=
    Circuit.computableCircuitCode_of_computableInPolyTime
      (Circuit.computableInPolyTime_code_oneGate (σ := Boolean.signature)
        (Boolean.Op.const true) hq_nat fun j => j.elim0)
  have hid : Circuit.ComputableCircuitCode
      (fun a => Circuit.wiring Boolean.signature (id : Fin (q a) → Fin (q a))) enc
      Boolean.encOp :=
    Circuit.computableCircuitCode_of_computableInPolyTime
      (Circuit.computableInPolyTime_code_id hq)
  have hbase : Circuit.ComputableCircuitCode
      (fun a => ((constGateCirc false (q a)).append (constGateCirc true (q a))).append
        (Circuit.wiring Boolean.signature id)) enc Boolean.encOp :=
    Circuit.computableCircuitCode_append hq_nat
      (Circuit.computableCircuitCode_append hq_nat hcf hct) hid
  let encW := Circuit.encWithFinUnary enc (fun a => (pref a).length + q a)
  have hsel : ComputableInPolyTime
      (fun p : Σ a : α, Fin ((pref a).length + q a) =>
        (if h : p.2.val < (pref p.1).length then
          if (pref p.1)[p.2.val] then (⟨1, by omega⟩ : Fin (2 + q p.1)) else ⟨0, by omega⟩
        else
          ⟨2 + (p.2.val - (pref p.1).length), by omega⟩).val)
      encW encNat := by
    have hval_eq : ∀ p : Σ a : α, Fin ((pref a).length + q a),
        (if h : p.2.val < (pref p.1).length then
          if (pref p.1)[p.2.val] then (⟨1, by omega⟩ : Fin (2 + q p.1)) else ⟨0, by omega⟩
        else
          ⟨2 + (p.2.val - (pref p.1).length), by omega⟩).val =
        if decide (p.2.val < (pref p.1).length) then
          if (pref p.1).getD p.2.val false then 1 else 0
        else
          2 + (p.2.val - (pref p.1).length) := by
      intro p
      by_cases h1 : p.2.val < (pref p.1).length
      · simp only [h1, dite_true, decide_true, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h1, Option.getD_some]
        split_ifs <;> rfl
      · simp only [h1, dite_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hfst : ComputableInPolyTime (fun p : Σ a : α, Fin ((pref a).length + q a) => p.1)
        encW enc :=
      Circuit.computableInPolyTime_withFinUnary_fst (ComputableInPolyTime.of_eq fun _ => rfl)
    have hsnd_u : ComputableInPolyTime (fun p : Σ a : α, Fin ((pref a).length + q a) => p.2.val)
        encW encUnary :=
      Circuit.computableInPolyTime_withFinUnary_val (ComputableInPolyTime.of_eq fun _ => rfl)
    have hpref_p : ComputableInPolyTime (fun p : Σ a : α, Fin ((pref a).length + q a) => pref p.1)
        encW encBits := hpref.comp hfst
    have hlen_u : ComputableInPolyTime
        (fun p : Σ a : α, Fin ((pref a).length + q a) => (pref p.1).length) encW encUnary :=
      hlen.comp hfst
    have hget : ComputableInPolyTime
        (fun p : Σ a : α, Fin ((pref a).length + q a) => (pref p.1).getD p.2.val false)
        encW encBool :=
      ComputableInPolyTime.bitsGetDWithInput hpref_p hsnd_u false
    have hlt : ComputableInPolyTime
        (fun p : Σ a : α, Fin ((pref a).length + q a) => decide (p.2.val < (pref p.1).length))
        encW encBool :=
      ComputableInPolyTime.unary_lt.comp (hsnd_u.prod hlen_u)
    have hbranch1 : ComputableInPolyTime
        (fun p : Σ a : α, Fin ((pref a).length + q a) =>
          if (pref p.1).getD p.2.val false then (1 : ℕ) else 0)
        encW encUnary :=
      ComputableInPolyTime.ite hget (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
    have hbranch2 : ComputableInPolyTime
        (fun p : Σ a : α, Fin ((pref a).length + q a) => 2 + (p.2.val - (pref p.1).length))
        encW encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.const 2).prod
          (ComputableInPolyTime.unary_sub.comp (hsnd_u.prod hlen_u)))
    have hsel_u : ComputableInPolyTime
        (fun p : Σ a : α, Fin ((pref a).length + q a) =>
          if decide (p.2.val < (pref p.1).length) then
            if (pref p.1).getD p.2.val false then 1 else 0
          else
            2 + (p.2.val - (pref p.1).length))
        encW encUnary :=
      ComputableInPolyTime.ite hlt hbranch1 hbranch2
    exact (ComputableInPolyTime.unary_to_binary.comp hsel_u).of_enc_eq fun p => by
      simp only [Function.comp_apply, hval_eq p]
  have hwir : Circuit.ComputableCircuitCode
      (fun a => Circuit.wiring Boolean.signature fun i : Fin ((pref a).length + q a) =>
        if h : i.val < (pref a).length then
          if (pref a)[i.val] then (⟨1, by omega⟩ : Fin (2 + q a)) else ⟨0, by omega⟩
        else
          ⟨2 + (i.val - (pref a).length), by omega⟩) enc Boolean.encOp :=
    Circuit.computableCircuitCode_wiring htot hsel
  exact (Circuit.computableCircuitCode_comp hq_nat hwir hbase).computableInPolyTime

private theorem eval_cast_len {U : ∀ N, Circuit Boolean.signature N 1}
    {N₁ N₂ : ℕ} (w : List Bool) (h₁ : w.length = N₁) (h₂ : w.length = N₂) :
    (U N₁).eval Boolean.interpretation (fun i : Fin N₁ => w[i.val]'(h₁ ▸ i.isLt)) 0 =
    (U N₂).eval Boolean.interpretation (fun i : Fin N₂ => w[i.val]'(h₂ ▸ i.isLt)) 0 := by
  cases h₁; cases h₂; rfl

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
  -- 1. Extract the explicit polynomial-time machine for `f` and build uniform tableau circuits.
  obtain ⟨tf, _, htf_pb, -, kf, Statef, hfinf, tmf, htmf⟩ := hf
  have : Fintype Statef := Fintype.ofFinite Statef
  classical
  obtain ⟨Cf, df, hCf⟩ := polynomiallyBounded_iff_le.mp htf_pb
  let U : (N : ℕ) → Circuit Boolean.signature N 1 :=
    fun N => Tableau.circuit tmf N (CircuitValue.timeBound Cf df N)
  have hU_poly : ComputableInPolyTime (fun N => (U N).code) encUnary Boolean.encCode :=
    CircuitValue.computableInPolyTime_tableauCode tmf Cf df
  have hU_eval : ∀ a, (U (encIn a).length).eval Boolean.interpretation
      (fun i => (encIn a)[i]) 0 = f a :=
    CircuitValue.eval_tableau_of_computesFun tmf Cf df htmf hCf
  obtain ⟨CU, dU, hCU⟩ := polynomiallyBounded_iff_le.mp
    (CircuitValue.polynomiallyBounded_numGates_timeBound (k := kf) (State := Statef) Cf df)
  have hU_size : ∀ N, (U N).size ≤ CU * (N + 1) ^ dU := fun N => by
    have hsize : (U N).size = Tableau.numGates kf Statef (CircuitValue.timeBound Cf df N) := by
      have h1 : (U N).code.1.length = (U N).size := Program.length_code (U N).program
      have h2 : (U N).code.1 = Tableau.gates tmf N (CircuitValue.timeBound Cf df N) :=
        congrArg Prod.fst (Tableau.code_circuit tmf N (CircuitValue.timeBound Cf df N))
      rw [← h1, h2, Tableau.gates, List.length_map, List.length_range]
    rw [hsize]
    exact hCU N
  -- 2. Framed prefix `pref x j` for input `((x, j), idx)`.
  let pref : List Bool → ℕ → List Bool := fun x j => delimit (encProd encBits encUnary (x, j))
  have hpref_len : ∀ x j, (pref x j).length = 2 * (2 * x.length + 1 + j) + 1 := by
    intro x j
    dsimp only [pref]
    simp only [length_delimit, length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
  let bitCirc : (x : List Bool) → Fin (out x) → Circuit Boolean.signature (q x) 1 := fun x j =>
    (U ((pref x j.val).length + q x)).comp (prependConstCircuit (pref x j.val) (q x))
  let D : ∀ x, Circuit Boolean.signature (q x) (out x) := fun x => Circuit.pi (bitCirc x)
  -- 3. Polynomial-time construction of `(D x).code`.
  have hq_nat : ComputableInPolyTime q encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp hq
  have hbit_code : ComputableInPolyTime
      (fun p : Σ x : List Bool, Fin (out x) => (bitCirc p.1 p.2).code)
      (Circuit.encWithFinUnary encBits out) Boolean.encCode := by
    let encCtx := Circuit.encWithFinUnary encBits out
    have hfst : ComputableInPolyTime (fun p : Σ x : List Bool, Fin (out x) => p.1)
        encCtx encBits :=
      Circuit.computableInPolyTime_withFinUnary_fst (ComputableInPolyTime.of_eq fun _ => rfl)
    have hsnd : ComputableInPolyTime (fun p : Σ x : List Bool, Fin (out x) => p.2.val)
        encCtx encUnary :=
      Circuit.computableInPolyTime_withFinUnary_val (ComputableInPolyTime.of_eq fun _ => rfl)
    have hq_ctx : ComputableInPolyTime (fun p : Σ x : List Bool, Fin (out x) => q p.1)
        encCtx encUnary := hq.comp hfst
    have hq_ctx_nat : ComputableInPolyTime (fun p : Σ x : List Bool, Fin (out x) => q p.1)
        encCtx encNat := ComputableInPolyTime.unary_to_binary.comp hq_ctx
    have hpref_ctx : ComputableInPolyTime
        (fun p : Σ x : List Bool, Fin (out x) => pref p.1 p.2.val) encCtx encBits := by
      have hpair : ComputableInPolyTime
          (fun p : Σ x : List Bool, Fin (out x) => (p.1, p.2.val))
          encCtx (encProd encBits encUnary) :=
        ComputableInPolyTime.prod hfst hsnd
      exact (ComputableInPolyTime.bitsFrame (encProd encBits encUnary)).comp hpair
    have hplen_ctx : ComputableInPolyTime
        (fun p : Σ x : List Bool, Fin (out x) => (pref p.1 p.2.val).length + q p.1)
        encCtx encUnary := by
      have hlen : ComputableInPolyTime
          (fun p : Σ x : List Bool, Fin (out x) => (pref p.1 p.2.val).length)
          encCtx encUnary :=
        computableInPolyTime_bits_length.comp hpref_ctx
      exact ComputableInPolyTime.unary_add.comp (hlen.prod hq_ctx)
    have hU_ctx : ComputableInPolyTime
        (fun p : Σ x : List Bool, Fin (out x) => (U ((pref p.1 p.2.val).length + q p.1)).code)
        encCtx Boolean.encCode :=
      hU_poly.comp hplen_ctx
    have hprep_ctx : ComputableInPolyTime
        (fun p : Σ x : List Bool, Fin (out x) =>
          (prependConstCircuit (pref p.1 p.2.val) (q p.1)).code)
        encCtx Boolean.encCode :=
      computableInPolyTime_code_prependConstCircuit hpref_ctx hq_ctx
    exact Circuit.computableInPolyTime_code_comp hq_ctx_nat hU_ctx hprep_ctx
  have hD_code : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode :=
    Circuit.computableInPolyTime_code_pi hq_nat hout hbit_code
  -- 4. Polynomial size bound on `(D x).size`.
  obtain ⟨tq, _, htq_pb, -, hq_ts⟩ := hq
  obtain ⟨Cq, dq, hCq⟩ := polynomiallyBounded_iff_le.mp htq_pb
  have hq_le : ∀ x, q x ≤ Cq * (x.length + 1) ^ dq := fun x => by
    have h1 : (encUnary (q x)).length ≤ tq (encBits x).length := hq_ts.length_le x
    simp only [encUnary_apply, List.length_replicate, encBits_apply] at h1
    exact h1.trans (hCq x.length)
  obtain ⟨to_, _, hto_pb, -, hout_ts⟩ := hout
  obtain ⟨Co, do_, hCo⟩ := polynomiallyBounded_iff_le.mp hto_pb
  have hout_le : ∀ x, out x ≤ Co * (x.length + 1) ^ do_ := fun x => by
    have h1 : (encUnary (out x)).length ≤ to_ (encBits x).length := hout_ts.length_le x
    simp only [encUnary_apply, List.length_replicate, encBits_apply] at h1
    exact h1.trans (hCo x.length)
  let B : ℕ := 4 + 2 * Co + Cq + 7
  let d_in : ℕ := max 1 (max do_ dq)
  have hN_le : ∀ x (j : Fin (out x)),
      (pref x j.val).length + q x + 1 ≤ B * (x.length + 1) ^ d_in := by
    intro x j
    rw [hpref_len]
    have h1 : x.length ≤ (x.length + 1) ^ d_in := by
      have : 1 ≤ d_in := le_max_left _ _
      calc x.length ≤ x.length + 1 := Nat.le_succ _
        _ = (x.length + 1) ^ 1 := (pow_one _).symm
        _ ≤ (x.length + 1) ^ d_in := Nat.pow_le_pow_right (Nat.succ_pos _) this
    have h2 : j.val ≤ Co * (x.length + 1) ^ d_in := by
      have hdo : do_ ≤ d_in := le_trans (le_max_left _ _) (le_max_right _ _)
      exact j.isLt.le.trans ((hout_le x).trans
        (Nat.mul_le_mul_left Co (Nat.pow_le_pow_right (Nat.succ_pos _) hdo)))
    have h3 : q x ≤ Cq * (x.length + 1) ^ d_in := by
      have hdq : dq ≤ d_in := le_trans (le_max_right _ _) (le_max_right _ _)
      exact (hq_le x).trans
        (Nat.mul_le_mul_left Cq (Nat.pow_le_pow_right (Nat.succ_pos _) hdq))
    have h4 : 1 ≤ (x.length + 1) ^ d_in := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [B]
    nlinarith
  let C_tot : ℕ := max (do_ + d_in * dU) (Co * (CU * B ^ dU + 2))
  have hD_size : ∀ x, (D x).size ≤ C_tot * (x.length + 1) ^ C_tot + C_tot := by
    intro x
    have hpi : (D x).size = ∑ j : Fin (out x), (bitCirc x j).size :=
      Circuit.size_pi (bitCirc x)
    rw [hpi]
    have hterm : ∀ j : Fin (out x),
        (bitCirc x j).size ≤ (CU * B ^ dU + 2) * (x.length + 1) ^ (d_in * dU) := by
      intro j
      have hcomp : (bitCirc x j).size =
          2 + (U ((pref x j.val).length + q x)).size := by
        dsimp only [bitCirc]
        rw [Circuit.size_comp, size_prependConstCircuit, add_comm]
      rw [hcomp]
      have hU_bd : (U ((pref x j.val).length + q x)).size ≤
          CU * B ^ dU * (x.length + 1) ^ (d_in * dU) := by
        calc (U ((pref x j.val).length + q x)).size
            ≤ CU * ((pref x j.val).length + q x + 1) ^ dU := hU_size _
          _ ≤ CU * (B * (x.length + 1) ^ d_in) ^ dU :=
              Nat.mul_le_mul_left CU (Nat.pow_le_pow_left (hN_le x j) dU)
          _ = CU * B ^ dU * (x.length + 1) ^ (d_in * dU) := by
              rw [Nat.mul_pow, ← pow_mul, mul_assoc]
      have h1pow : 1 ≤ (x.length + 1) ^ (d_in * dU) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    calc ∑ j : Fin (out x), (bitCirc x j).size
        ≤ ∑ _j : Fin (out x), (CU * B ^ dU + 2) * (x.length + 1) ^ (d_in * dU) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = out x * ((CU * B ^ dU + 2) * (x.length + 1) ^ (d_in * dU)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ (Co * (x.length + 1) ^ do_) * ((CU * B ^ dU + 2) * (x.length + 1) ^ (d_in * dU)) :=
          Nat.mul_le_mul_right _ (hout_le x)
      _ = (Co * (CU * B ^ dU + 2)) * (x.length + 1) ^ (do_ + d_in * dU) := by
          rw [pow_add]; ring
      _ ≤ C_tot * (x.length + 1) ^ C_tot :=
          Nat.mul_le_mul (le_max_right _ _)
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
      _ ≤ C_tot * (x.length + 1) ^ C_tot + C_tot := Nat.le_add_right _ _
  -- 5. Exact evaluation correctness.
  have hD_eval : ∀ x (idx : BitString (q x)) (j : Fin (out x)),
      (D x).eval Boolean.interpretation idx j = f ((x, j.val), List.ofFn idx) := by
    intro x idx j
    dsimp only [D]
    rw [Circuit.eval_pi]
    dsimp only [bitCirc]
    rw [Circuit.eval_comp]
    have henc_eq : encIn ((x, j.val), List.ofFn idx) = pref x j.val ++ List.ofFn idx := rfl
    have heval := hU_eval ((x, j.val), List.ofFn idx)
    have hlen : (encIn ((x, j.val), List.ofFn idx)).length = (pref x j.val).length + q x := by
      rw [henc_eq, List.length_append, List.length_ofFn]
    have hfun : (prependConstCircuit (pref x j.val) (q x)).eval Boolean.interpretation idx =
        (fun i : Fin ((pref x j.val).length + q x) =>
          (encIn ((x, j.val), List.ofFn idx))[i.val]'(by omega)) := by
      funext i
      rw [eval_prependConstCircuit]
      simp only [henc_eq]
    rw [hfun]
    have hcast :
        (U ((pref x j.val).length + q x)).eval Boolean.interpretation
          (fun i : Fin ((pref x j.val).length + q x) =>
            (encIn ((x, j.val), List.ofFn idx))[i.val]'(by omega)) 0 =
        (U (encIn ((x, j.val), List.ofFn idx)).length).eval Boolean.interpretation
          (fun i => (encIn ((x, j.val), List.ofFn idx))[i]) 0 :=
      eval_cast_len (U := U) (encIn ((x, j.val), List.ofFn idx)) hlen rfl
    exact hcast.trans heval
  exact ⟨D, C_tot, hD_code, hD_size, hD_eval⟩

end Cslib.Circuits.Boolean.Tableau
