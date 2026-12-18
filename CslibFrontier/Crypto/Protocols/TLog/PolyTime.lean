/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TLog.PolyTime.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-Time Certificates for Transparency-Log Collision Extractors

This module certifies uniform polynomial-time computability (`ComputableInPolyTime`) for the three
deterministic collision extractors of `CslibFrontier.Crypto.Protocols.TLog.MerkleLog` and
`CslibFrontier.Crypto.Protocols.TLog.MerkleLog.Tree`:

* `Cslib.Crypto.Protocols.TLog.computableInPolyTime_extractMthCollision`
* `Cslib.Crypto.Protocols.TLog.computableInPolyTime_extractInclusionCollision`
* `Cslib.Crypto.Protocols.TLog.computableInPolyTime_extractConsistencyRootCollision`
* `Cslib.Crypto.Protocols.TLog.computableInPolyTime_extractConsistencyCollision`

These certificates equip the probabilistic reductions in
`CslibFrontier.Crypto.Protocols.TLog.Security` with direct `IsPPTOn` efficiency witnesses whenever
`H` and `toBytes` are computable in polynomial time and `H`'s encoded digests are polynomially
bounded in the public parameter length.
-/

public section

namespace Cslib.Crypto.Protocols.TLog

open Cslib.Crypto Turing.MultiTapeTM

/-! ### Shared length and digest-origin helpers -/

private theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add ihp ihq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private theorem length_encList_take_le {α : Type} (enc : α ↪ List Bool) (l : List α) (k : ℕ) :
    (encList enc (l.take k)).length ≤ (encList enc l).length :=
  length_encList_sublist enc (List.take_sublist k l)

private theorem length_encList_drop_le {α : Type} (enc : α ↪ List Bool) (l : List α) (k : ℕ) :
    (encList enc (l.drop k)).length ≤ (encList enc l).length :=
  length_encList_sublist enc (List.drop_sublist k l)

private theorem length_encList_reverse_tail_reverse_le {α : Type} (enc : α ↪ List Bool)
    (l : List α) (x : α) (revRest : List α) (h : l.reverse = x :: revRest) :
    (encList enc revRest.reverse).length ≤ (encList enc l).length ∧
      (enc x).length ≤ (encList enc l).length := by
  have hsub : List.Sublist revRest.reverse l := by
    have h1 : List.Sublist revRest l.reverse := h ▸ List.sublist_cons_self x revRest
    simpa [List.reverse_reverse] using h1.reverse
  have hx : x ∈ l := List.mem_reverse.mp (h ▸ List.mem_cons_self ..)
  exact ⟨length_encList_sublist enc hsub, SizedListEncoding.length_elem_le l x hx⟩

private theorem mth_exists_hash {Param D : Type} (H : Param → List Bool → D)
    (toBytes : D → List UInt8) (d : Param) (L : List (List UInt8)) :
    ∃ w, mth (byteHash H d) toBytes L = H d w := by
  rcases L with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · rw [mth_of_two_le (byteHash H d) toBytes (by simp)]
    exact ⟨_, rfl⟩

private theorem mth_toBytes_length_le {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly q : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hq : ∀ y : D, (encBytes (toBytes y)).length ≤ q.eval (encD y).length)
    (d : Param) (L : List (List UInt8)) :
    (encBytes (toBytes (mth (byteHash H d) toBytes L))).length ≤
      q.eval (poly.eval (encParam d).length) := by
  obtain ⟨w, hw⟩ := mth_exists_hash H toBytes d L
  exact (hq _).trans (poly_eval_mono q (hw ▸ hpoly d w))

private theorem leafHashInput_length_le (x : List UInt8) :
    (encBytes (leafHashInput x)).length = (encBytes x).length + 8 := by
  simp only [leafHashInput, encBytes_cons, List.length_append, byteBitsBE,
    BitString.length_binaryWord (by decide : (0x00 : UInt8).toNat < 2 ^ 8)]
  omega

private theorem nodeHashInput_length_le {D : Type} {toBytes : D → List UInt8}
    {l r : D} {B : ℕ}
    (hl : (encBytes (toBytes l)).length ≤ B) (hr : (encBytes (toBytes r)).length ≤ B) :
    (encBytes (nodeHashInput toBytes l r)).length ≤ 2 * B + 8 := by
  simp only [nodeHashInput, encBytes_cons, encBytes_append, List.length_append, byteBitsBE,
    BitString.length_binaryWord (by decide : (0x01 : UInt8).toNat < 2 ^ 8)]
  omega

private def sumInv {S : Type} (U₁ U₂ : ℕ) (P : S → Prop) :
    Option (List UInt8 × List UInt8) ⊕ S → Prop
  | Sum.inl none => True
  | Sum.inl (some (u, v)) => (encBytes u).length ≤ U₁ ∧ (encBytes v).length ≤ U₂
  | Sum.inr s => P s

private theorem length_encSum_opt_le {S : Type} (encS : S ↪ List Bool) {P : S → Prop}
    {opt : Option (List UInt8 × List UInt8)} {U₁ U₂ : ℕ}
    (h : sumInv U₁ U₂ P (Sum.inl opt)) :
    (encSum encByteCollisionOption encS (Sum.inl opt)).length ≤ 2 * U₁ + U₂ + 4 := by
  cases opt with
  | none => simp [encSum_inl, encSilentOption_none]
  | some uv =>
    dsimp only [sumInv] at h
    simp only [encSum_inl, List.length_cons, encSilentOption_some, length_encProd]
    omega

private theorem nodeCollisionStep_iterate_eq {D S : Type} [DecidableEq D] {f : ℕ}
    (step : Option (List UInt8 × List UInt8) ⊕ S → Option (List UInt8 × List UInt8) ⊕ S)
    (hfix : ∀ opt, step^[f] (Sum.inl opt) = Sum.inl opt)
    (H : List UInt8 → D) (u v : List UInt8) (next : S)
    (recRes : Option (List UInt8 × List UInt8))
    (hrec : step^[f] (Sum.inr next) = Sum.inl recRes) :
    step^[f] (if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
      else Sum.inr next) =
      Sum.inl (if u ≠ v then if H u = H v then some (u, v) else none else recRes) := by
  by_cases huv : u ≠ v
  · rw [ite_eq_left huv, ite_eq_left huv]
    by_cases hHuv : H u = H v
    · rw [ite_eq_left hHuv, ite_eq_left hHuv, hfix]
    · rw [ite_eq_right hHuv, ite_eq_right hHuv, hfix]
  · rw [ite_eq_right huv, ite_eq_right huv, hrec]

private theorem nodeCollisionBranch_inv {D S : Type} [DecidableEq D]
    (H : List UInt8 → D) (u v : List UInt8) (next : S)
    (P : S → Prop) (U : ℕ)
    (hu : (encBytes u).length ≤ U) (hv : (encBytes v).length ≤ U) (hnext : P next) :
    sumInv U U P (if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
      else Sum.inr next) := by
  by_cases huv : u ≠ v
  · rw [ite_eq_left huv]
    by_cases hHuv : H u = H v
    · rw [ite_eq_left hHuv]
      exact ⟨hu, hv⟩
    · rw [ite_eq_right hHuv]
      trivial
  · rw [ite_eq_right huv]
    exact hnext

private theorem mthInput_length_le {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly q : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hq : ∀ y : D, (encBytes (toBytes y)).length ≤ q.eval (encD y).length)
    (d : Param) (L : List (List UInt8)) :
    (encBytes (mthInput (byteHash H d) toBytes L)).length ≤
      (encList encBytes L).length + 2 * q.eval (poly.eval (encParam d).length) + 8 := by
  match L with
  | [] => simp [mthInput]
  | [x] =>
    have hx := SizedListEncoding.length_elem_le (encA := encBytes) (encL := encList encBytes)
      [x] x (List.mem_cons_self ..)
    rw [mthInput, leafHashInput_length_le]
    omega
  | x :: y :: rest =>
    have h1 := mth_toBytes_length_le hpoly hq d
      ((x :: y :: rest).take (largestPowerOfTwoLt (x :: y :: rest).length))
    have h2 := mth_toBytes_length_le hpoly hq d
      ((x :: y :: rest).drop (largestPowerOfTwoLt (x :: y :: rest).length))
    exact (nodeHashInput_length_le h1 h2).trans (by omega)

/-! ### Certificate for `extractMthCollision` -/

private structure MthExtIn (Param : Type) where
  param : Param
  firstLeaves : List (List UInt8)
  secondLeaves : List (List UInt8)

private enc_structure encMthExtIn (Param : Type) (encParam : Param ↪ List Bool) :
    MthExtIn Param where
  param : encParam, firstLeaves : (encList encBytes), secondLeaves : (encList encBytes)

private structure MthExtPair where
  first : List (List UInt8)
  second : List (List UInt8)

private enc_structure encMthExtPair : MthExtPair where
  first : (encList encBytes), second : (encList encBytes)

private def mthExtStep {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    Option (List UInt8 × List UInt8) ⊕ MthExtPair →
      Option (List UInt8 × List UInt8) ⊕ MthExtPair
  | Sum.inl opt => Sum.inl opt
  | Sum.inr pair =>
    if mth H toBytes pair.first ≠ mth H toBytes pair.second then Sum.inl none
    else
      let u := mthInput H toBytes pair.first
      let v := mthInput H toBytes pair.second
      if u ≠ v then Sum.inl (some (u, v))
      else
        if 2 ≤ pair.first.length ∧ 2 ≤ pair.second.length then
          let k₁ := largestPowerOfTwoLt pair.first.length
          let k₂ := largestPowerOfTwoLt pair.second.length
          if pair.first.take k₁ ≠ pair.second.take k₂ then
            Sum.inr ⟨pair.first.take k₁, pair.second.take k₂⟩
          else Sum.inr ⟨pair.first.drop k₁, pair.second.drop k₂⟩
        else Sum.inl none

private theorem mthExtStep_iterate_eq {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ (fuel : ℕ) (pair : MthExtPair), pair.first.length + 1 ≤ fuel →
      (mthExtStep H toBytes)^[fuel] (Sum.inr pair) =
        Sum.inl (extractMthCollision H toBytes pair.first pair.second) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pair h
    omega
  | succ f ih =>
    intro pair hf
    rcases pair with ⟨L₁, L₂⟩
    rw [Function.iterate_succ_apply, mthExtStep, extractMthCollision_eq]
    have hfix : ∀ opt : Option (List UInt8 × List UInt8),
        (mthExtStep H toBytes)^[f] (Sum.inl opt) = Sum.inl opt :=
      fun opt => Function.iterate_fixed rfl f
    by_cases hne : mth H toBytes L₁ ≠ mth H toBytes L₂
    · rw [ite_eq_left hne, ite_eq_left hne, hfix]
    · rw [ite_eq_right hne, ite_eq_right hne]
      by_cases huv : mthInput H toBytes L₁ ≠ mthInput H toBytes L₂
      · rw [ite_eq_left huv, ite_eq_left huv, hfix]
      · rw [ite_eq_right huv, ite_eq_right huv]
        match L₁, L₂ with
        | x₁ :: y₁ :: rest₁, x₂ :: y₂ :: rest₂ =>
          have h2 : 2 ≤ (x₁ :: y₁ :: rest₁).length ∧ 2 ≤ (x₂ :: y₂ :: rest₂).length := by simp
          have hlt := largestPowerOfTwoLt_lt (by simp : 1 ≤ (x₁ :: y₁ :: rest₁).length)
          have hpos := largestPowerOfTwoLt_pos h2.1
          simp only [h2, and_self, ↓reduceIte]
          split_ifs
          · exact ih ⟨_, _⟩ (by
              rw [List.length_take]
              dsimp only at hf
              omega)
          · exact ih ⟨_, _⟩ (by
              rw [List.length_drop]
              dsimp only at hf
              omega)
        | [], _ | [_], _ | _ :: _ :: _, [] | _ :: _ :: _, [_] =>
          simp [hfix]

private theorem computableInPolyTime_mthInput {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime
      (fun p : Param × List (List UInt8) => mthInput (byteHash H p.1) toBytes p.2)
      (encProd encParam (encList encBytes)) encBytes := by
  have hleafIn : ComputableInPolyTime leafHashInput encBytes encBytes :=
    computableInPolyTime_leafHashInput .id'
  have hmthTake : ComputableInPolyTime
      (fun p : Param × List (List UInt8) =>
        mth (byteHash H p.1) toBytes (p.2.take (largestPowerOfTwoLt p.2.length)))
      (encProd encParam (encList encBytes)) encD :=
    computableInPolyTime_mth hH hDlen htoBytes (.fst _ _) (by realize_ppt)
  have hmthDrop : ComputableInPolyTime
      (fun p : Param × List (List UInt8) =>
        mth (byteHash H p.1) toBytes (p.2.drop (largestPowerOfTwoLt p.2.length)))
      (encProd encParam (encList encBytes)) encD :=
    computableInPolyTime_mth hH hDlen htoBytes (.fst _ _) (by realize_ppt)
  have hnode : ComputableInPolyTime
      (fun p : Param × List (List UInt8) =>
        nodeHashInput toBytes
          (mth (byteHash H p.1) toBytes (p.2.take (largestPowerOfTwoLt p.2.length)))
          (mth (byteHash H p.1) toBytes (p.2.drop (largestPowerOfTwoLt p.2.length))))
      (encProd encParam (encList encBytes)) encBytes :=
    computableInPolyTime_nodeHashInput htoBytes hmthTake hmthDrop
  have hcomp : ComputableInPolyTime
      (fun p : Param × List (List UInt8) =>
        if p.2.length = 0 then ([] : List UInt8)
        else if p.2.length = 1 then leafHashInput (p.2.headD [])
        else
          nodeHashInput toBytes
            (mth (byteHash H p.1) toBytes (p.2.take (largestPowerOfTwoLt p.2.length)))
            (mth (byteHash H p.1) toBytes (p.2.drop (largestPowerOfTwoLt p.2.length))))
      (encProd encParam (encList encBytes)) encBytes := by
    realize_ppt
  exact hcomp.of_enc_eq fun ⟨_, L⟩ => by
    rcases L with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> rfl

private theorem computableInPolyTime_mthExtStep {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime
      (fun p : Param × (Option (List UInt8 × List UInt8) ⊕ MthExtPair) =>
        mthExtStep (byteHash H p.1) toBytes p.2)
      (encProd encParam (encSum (encSilentOption (encProd encBytes encBytes)) encMthExtPair))
      (encSum (encSilentOption (encProd encBytes encBytes)) encMthExtPair) := by
  have hmth1 : ComputableInPolyTime
      (fun q : Param × MthExtPair => mth (byteHash H q.1) toBytes q.2.first)
      (encProd encParam encMthExtPair) encD :=
    computableInPolyTime_mth hH hDlen htoBytes (.fst _ _) (by realize_ppt)
  have hmth2 : ComputableInPolyTime
      (fun q : Param × MthExtPair => mth (byteHash H q.1) toBytes q.2.second)
      (encProd encParam encMthExtPair) encD :=
    computableInPolyTime_mth hH hDlen htoBytes (.fst _ _) (by realize_ppt)
  have hmthIn := computableInPolyTime_mthInput (encParam := encParam) (encD := encD)
    hH hDlen htoBytes
  have hsum : ComputableInPolyTime
      (fun p : Param × (Option (List UInt8 × List UInt8) ⊕ MthExtPair) =>
        p.2.elim Sum.inl fun pair =>
          if mth (byteHash H p.1) toBytes pair.first ≠ mth (byteHash H p.1) toBytes pair.second then
            Sum.inl none
          else
            let u := mthInput (byteHash H p.1) toBytes pair.first
            let v := mthInput (byteHash H p.1) toBytes pair.second
            if u ≠ v then Sum.inl (some (u, v))
            else if 2 ≤ pair.first.length ∧ 2 ≤ pair.second.length then
              let k₁ := largestPowerOfTwoLt pair.first.length
              let k₂ := largestPowerOfTwoLt pair.second.length
              if pair.first.take k₁ ≠ pair.second.take k₂ then
                Sum.inr ⟨pair.first.take k₁, pair.second.take k₂⟩
              else Sum.inr ⟨pair.first.drop k₁, pair.second.drop k₂⟩
            else Sum.inl none)
      (encProd encParam (encSum (encSilentOption (encProd encBytes encBytes)) encMthExtPair))
      (encSum (encSilentOption (encProd encBytes encBytes)) encMthExtPair) := by
    realize_ppt
  exact hsum.of_enc_eq fun ⟨_, st⟩ => by cases st <;> rfl

private theorem mthExt_polyBounded {Param : Type} (encParam : Param ↪ List Bool)
    (poly q : Polynomial ℕ) :
    PolyBounded (fun x : MthExtIn Param => (encMthExtIn Param encParam x).length)
      (fun x => 3 * ((encList encBytes x.firstLeaves).length +
        (encList encBytes x.secondLeaves).length +
        2 * q.eval (poly.eval (encParam x.param).length) + 8) + 4) := by
  have hqp : PolyBounded (fun x : MthExtIn Param => (encMthExtIn Param encParam x).length)
      (fun x => q.eval (poly.eval (encParam x.param).length)) :=
    PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval q)
      (PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (PolyBounded.of_forall_le 1 1 fun x => by
          have := encMthExtIn_param_length_le Param encParam x
          simp only [Nat.pow_one, Nat.one_mul]
          omega))
  have hL : PolyBounded (fun x : MthExtIn Param => (encMthExtIn Param encParam x).length)
      (fun x => (encList encBytes x.firstLeaves).length +
        (encList encBytes x.secondLeaves).length) :=
    PolyBounded.of_forall_le 2 1 fun x => by
      have h1 := encMthExtIn_firstLeaves_length_le Param encParam x
      have h2 := encMthExtIn_secondLeaves_length_le Param encParam x
      simp only [Nat.pow_one]
      omega
  exact ((PolyBounded.const 3).mul
    ((hL.add ((PolyBounded.const 2).mul hqp)).add (PolyBounded.const 8))).add (PolyBounded.const 4)

private theorem computableInPolyTime_extractMthCollision_struct {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime
      (fun x : MthExtIn Param =>
        extractMthCollision (byteHash H x.param) toBytes x.firstLeaves x.secondLeaves)
      (encMthExtIn Param encParam) encByteCollisionOption := by
  obtain ⟨poly, hpoly⟩ := hDlen
  obtain ⟨q, hq⟩ := htoBytes.exists_polynomial_eval_length_le Polynomial.X
  simp only [Polynomial.eval_X] at hq
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encMthExtIn Param encParam) (encPar := encParam)
    (encState := encSum encByteCollisionOption encMthExtPair)
    (par := fun x => x.param) (count := fun x => x.firstLeaves.length + 1)
    (init := fun x => Sum.inr ⟨x.firstLeaves, x.secondLeaves⟩)
    (step := fun d => mthExtStep (byteHash H d) toBytes)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_mthExtStep hH ⟨poly, hpoly⟩ htoBytes)
    (fun x _ st => sumInv
      ((encList encBytes x.firstLeaves).length +
        2 * q.eval (poly.eval (encParam x.param).length) + 8)
      ((encList encBytes x.secondLeaves).length +
        2 * q.eval (poly.eval (encParam x.param).length) + 8)
      (fun p => (encList encBytes p.first).length ≤ (encList encBytes x.firstLeaves).length ∧
        (encList encBytes p.second).length ≤ (encList encBytes x.secondLeaves).length) st)
    (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun x _ st _ hinv => by
      cases st with
      | inl _ => exact hinv
      | inr p =>
        dsimp only [sumInv] at hinv
        simp only [mthExtStep]
        split_ifs
        · trivial
        · exact ⟨(mthInput_length_le hpoly hq x.param p.first).trans (by omega),
            (mthInput_length_le hpoly hq x.param p.second).trans (by omega)⟩
        · exact ⟨(length_encList_take_le encBytes _ _).trans hinv.1,
            (length_encList_take_le encBytes _ _).trans hinv.2⟩
        · exact ⟨(length_encList_drop_le encBytes _ _).trans hinv.1,
            (length_encList_drop_le encBytes _ _).trans hinv.2⟩
        · trivial)
    (mthExt_polyBounded encParam poly q)
    (fun x _ st _ hinv => by
      cases st with
      | inl opt => exact (length_encSum_opt_le encMthExtPair hinv).trans (by omega)
      | inr p =>
        dsimp only [sumInv] at hinv
        simp only [encSum_inr, List.length_cons, encMthExtPair_apply, length_encProd]
        omega)).1
  have hout : ComputableInPolyTime
      (fun x : MthExtIn Param =>
        ((mthExtStep (byteHash H x.param) toBytes)^[x.firstLeaves.length + 1]
          (Sum.inr ⟨x.firstLeaves, x.secondLeaves⟩)).elim id (fun _ => none))
      (encMthExtIn Param encParam) encByteCollisionOption := by
    have := hiter
    realize_ppt
  exact hout.of_enc_eq fun x => by
    rw [mthExtStep_iterate_eq (byteHash H x.param) toBytes (x.firstLeaves.length + 1)
      ⟨x.firstLeaves, x.secondLeaves⟩ le_rfl]
    rfl

/-- `extractMthCollision` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`.
-/
@[program_certificate]
theorem computableInPolyTime_extractMthCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    {d : γ → Param} {L₁ L₂ : γ → List (List UInt8)}
    (hd : ComputableInPolyTime d encIn encParam)
    (hL₁ : ComputableInPolyTime L₁ encIn (encList encBytes))
    (hL₂ : ComputableInPolyTime L₂ encIn (encList encBytes)) :
    ComputableInPolyTime
      (fun x => extractMthCollision (byteHash H (d x)) toBytes (L₁ x) (L₂ x))
      encIn encByteCollisionOption :=
  (computableInPolyTime_extractMthCollision_struct hH hDlen htoBytes).comp
    (encMthExtIn_mk_polyTime Param encParam hd hL₁ hL₂)

/-! ### Certificate for `extractInclusionCollision` -/

private structure IncExtParam (Param : Type) where
  param : Param
  leaf' : List UInt8

private enc_structure encIncExtParam (Param : Type) (encParam : Param ↪ List Bool) :
    IncExtParam Param where
  param : encParam, leaf' : encBytes

private structure IncExtState (D : Type) where
  leaves : List (List UInt8)
  index : ℕ
  proof : List D

private enc_structure encIncExtState (D : Type) (encD : D ↪ List Bool) :
    IncExtState D where
  leaves : (encList encBytes), index : encUnary, proof : (encList encD)

private def incExtBranch {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaf' : List UInt8) (st : IncExtState D) :
    Option (List UInt8 × List UInt8) ⊕ IncExtState D :=
  let k := largestPowerOfTwoLt st.leaves.length
  let rev := st.proof.reverse
  if rev.length = 0 then Sum.inl none
  else
    let sib := rev.headD (H [])
    let ps := rev.tail.reverse
    let v := nodeHashInput toBytes (mth H toBytes (st.leaves.take k))
      (mth H toBytes (st.leaves.drop k))
    if st.index < k then
      (foldInclusion H toBytes st.index (k - 1) (leafHash H leaf') ps).elim (Sum.inl none) fun l' =>
        let u := nodeHashInput toBytes l' sib
        if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
        else Sum.inr ⟨st.leaves.take k, st.index, ps⟩
    else
      (foldInclusion H toBytes (st.index - k) (st.leaves.length - k - 1)
        (leafHash H leaf') ps).elim (Sum.inl none) fun r' =>
        let u := nodeHashInput toBytes sib r'
        if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
        else Sum.inr ⟨st.leaves.drop k, st.index - k, ps⟩

private def incExtStep {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaf' : List UInt8) :
    Option (List UInt8 × List UInt8) ⊕ IncExtState D →
      Option (List UInt8 × List UInt8) ⊕ IncExtState D
  | Sum.inl opt => Sum.inl opt
  | Sum.inr st =>
    if st.leaves.length ≤ st.index then Sum.inl none
    else if st.leaves.length = 0 then Sum.inl none
    else if st.leaves.length = 1 then
      let x := st.leaves.headD []
      if leaf' ≠ x ∧ leafHash H leaf' = leafHash H x then
        Sum.inl (some (leafHashInput leaf', leafHashInput x))
      else Sum.inl none
    else incExtBranch H toBytes leaf' st

private theorem incExtBranch_cons {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaf' : List UInt8) (st : IncExtState D)
    {sib : D} {revRest : List D} (hrev : st.proof.reverse = sib :: revRest) :
    incExtBranch H toBytes leaf' st =
      let k := largestPowerOfTwoLt st.leaves.length
      let ps := revRest.reverse
      let v := nodeHashInput toBytes (mth H toBytes (st.leaves.take k))
        (mth H toBytes (st.leaves.drop k))
      if st.index < k then
        match foldInclusion H toBytes st.index (k - 1) (leafHash H leaf') ps with
        | none => Sum.inl none
        | some l' =>
          let u := nodeHashInput toBytes l' sib
          if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
          else Sum.inr ⟨st.leaves.take k, st.index, ps⟩
      else
        match foldInclusion H toBytes (st.index - k) (st.leaves.length - k - 1)
            (leafHash H leaf') ps with
        | none => Sum.inl none
        | some r' =>
          let u := nodeHashInput toBytes sib r'
          if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
          else Sum.inr ⟨st.leaves.drop k, st.index - k, ps⟩ := by
  unfold incExtBranch
  rw [hrev]
  rw [ite_eq_right (by simp : (sib :: revRest).length ≠ 0)]
  have htail : (sib :: revRest).tail = revRest := rfl
  rw [htail]
  by_cases hik : st.index < largestPowerOfTwoLt st.leaves.length
  · rw [ite_eq_left hik, ite_eq_left hik]
    cases foldInclusion H toBytes st.index _ _ revRest.reverse <;> rfl
  · rw [ite_eq_right hik, ite_eq_right hik]
    cases foldInclusion H toBytes (st.index - _) _ _ revRest.reverse <;> rfl

private theorem incExtStep_iterate_eq {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaf' : List UInt8) :
    ∀ (fuel : ℕ) (st : IncExtState D), st.leaves.length + 1 ≤ fuel →
      (incExtStep H toBytes leaf')^[fuel] (Sum.inr st) =
        Sum.inl (extractInclusionCollision H toBytes st.leaves st.index leaf' st.proof) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st h
    omega
  | succ f ih =>
    intro st hf
    rw [Function.iterate_succ_apply, incExtStep, extractInclusionCollision_eq]
    have hfix : ∀ opt : Option (List UInt8 × List UInt8),
        (incExtStep H toBytes leaf')^[f] (Sum.inl opt) = Sum.inl opt :=
      fun opt => Function.iterate_fixed rfl f
    by_cases hle : st.leaves.length ≤ st.index
    · rw [ite_eq_left hle, ite_eq_left hle, hfix]
    · rw [ite_eq_right hle, ite_eq_right hle]
      rcases st with ⟨leaves, index, proof⟩
      match leaves with
      | [] => simp [hfix]
      | [x] =>
        dsimp only
        change (incExtStep H toBytes leaf')^[f]
            (if leaf' ≠ x ∧ leafHash H leaf' = leafHash H x then
              Sum.inl (some (leafHashInput leaf', leafHashInput x))
            else Sum.inl none) = _
        by_cases hc : leaf' ≠ x ∧ leafHash H leaf' = leafHash H x
        · rw [ite_eq_left hc, ite_eq_left hc, hfix]
        · rw [ite_eq_right hc, ite_eq_right hc, hfix]
      | x :: y :: rest =>
        have hlen0 : (x :: y :: rest).length ≠ 0 := by simp
        have hlen1 : (x :: y :: rest).length ≠ 1 := by simp
        rw [ite_eq_right hlen0, ite_eq_right hlen1]
        have hlt := largestPowerOfTwoLt_lt (by simp : 1 ≤ (x :: y :: rest).length)
        have hpos := largestPowerOfTwoLt_pos (by simp : 2 ≤ (x :: y :: rest).length)
        cases hrev : proof.reverse with
        | nil => simp [incExtBranch, hrev, hfix]
        | cons sib revRest =>
          rw [incExtBranch_cons H toBytes leaf' ⟨x :: y :: rest, index, proof⟩ hrev]
          dsimp only
          set v := nodeHashInput toBytes
            (mth H toBytes ((x :: y :: rest).take (largestPowerOfTwoLt (x :: y :: rest).length)))
            (mth H toBytes ((x :: y :: rest).drop (largestPowerOfTwoLt (x :: y :: rest).length)))
          by_cases hik : index < largestPowerOfTwoLt (x :: y :: rest).length
          · rw [ite_eq_left hik, ite_eq_left hik]
            cases foldInclusion H toBytes index _ _ _ with
            | none => exact hfix none
            | some l' =>
              exact nodeCollisionStep_iterate_eq (incExtStep H toBytes leaf') hfix H _ v _ _
                (ih ⟨(x :: y :: rest).take _, index, revRest.reverse⟩ (by
                  rw [List.length_take]
                  simp only [List.length_cons] at hlt hf ⊢
                  omega))
          · rw [ite_eq_right hik, ite_eq_right hik]
            cases foldInclusion H toBytes _ _ _ _ with
            | none => exact hfix none
            | some r' =>
              exact nodeCollisionStep_iterate_eq (incExtStep H toBytes leaf') hfix H _ v _ _
                (ih ⟨(x :: y :: rest).drop _, index - _, revRest.reverse⟩ (by
                  rw [List.length_drop]
                  simp only [List.length_cons] at hpos hf ⊢
                  omega))

private theorem foldInclusion_mem_or_hash {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (proof : List D) (fn sn : ℕ) (r : D) {res : D}
    (h : foldInclusion H toBytes fn sn r proof = some res) :
    res = r ∨ ∃ w, res = H w := by
  induction proof generalizing fn sn r with
  | nil =>
    simp only [foldInclusion] at h
    split_ifs at h
    cases h
    exact Or.inl rfl
  | cons p rest ih =>
    simp only [foldInclusion] at h
    split_ifs at h
    · rcases ih _ _ _ h with rfl | hw
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inr hw
    · rcases ih _ _ _ h with rfl | hw
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inr hw

private theorem computableInPolyTime_incExtBranch {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime
      (fun q : IncExtParam Param × IncExtState D =>
        incExtBranch (byteHash H q.1.param) toBytes q.1.leaf' q.2)
      (encProd (encIncExtParam Param encParam) (encIncExtState D encD))
      (encSum (encSilentOption (encProd encBytes encBytes)) (encIncExtState D encD)) := by
  have hnil : ComputableInPolyTime
      (fun q : IncExtParam Param × IncExtState D => byteHash H q.1.param [])
      (encProd (encIncExtParam Param encParam) (encIncExtState D encD)) encD :=
    computableInPolyTime_byteHash hH (by realize_ppt) (.const [])
  have hleafH : ComputableInPolyTime
      (fun q : IncExtParam Param × IncExtState D => leafHash (byteHash H q.1.param) q.1.leaf')
      (encProd (encIncExtParam Param encParam) (encIncExtState D encD)) encD :=
    computableInPolyTime_byteHash hH (by realize_ppt)
      (computableInPolyTime_leafHashInput (by realize_ppt))
  have hv : ComputableInPolyTime
      (fun q : IncExtParam Param × IncExtState D =>
        let k := largestPowerOfTwoLt q.2.leaves.length
        nodeHashInput toBytes
          (mth (byteHash H q.1.param) toBytes (q.2.leaves.take k))
          (mth (byteHash H q.1.param) toBytes (q.2.leaves.drop k)))
      (encProd (encIncExtParam Param encParam) (encIncExtState D encD)) encBytes :=
    computableInPolyTime_nodeHashInput htoBytes
      (computableInPolyTime_mth hH hDlen htoBytes (by realize_ppt) (by realize_ppt))
      (computableInPolyTime_mth hH hDlen htoBytes (by realize_ppt) (by realize_ppt))
  have hfoldL : ComputableInPolyTime
      (fun q : IncExtParam Param × IncExtState D =>
        foldInclusion (byteHash H q.1.param) toBytes q.2.index
          (largestPowerOfTwoLt q.2.leaves.length - 1)
          (leafHash (byteHash H q.1.param) q.1.leaf') q.2.proof.reverse.tail.reverse)
      (encProd (encIncExtParam Param encParam) (encIncExtState D encD)) (encSilentOption encD) :=
    computableInPolyTime_foldInclusion hH hDlen htoBytes (by realize_ppt) (by realize_ppt)
      (by realize_ppt) hleafH (by realize_ppt)
  have hfoldR : ComputableInPolyTime
      (fun q : IncExtParam Param × IncExtState D =>
        foldInclusion (byteHash H q.1.param) toBytes
          (q.2.index - largestPowerOfTwoLt q.2.leaves.length)
          (q.2.leaves.length - largestPowerOfTwoLt q.2.leaves.length - 1)
          (leafHash (byteHash H q.1.param) q.1.leaf') q.2.proof.reverse.tail.reverse)
      (encProd (encIncExtParam Param encParam) (encIncExtState D encD)) (encSilentOption encD) :=
    computableInPolyTime_foldInclusion hH hDlen htoBytes (by realize_ppt) (by realize_ppt)
      (by realize_ppt) hleafH (by realize_ppt)
  have hnodeIn : ComputableInPolyTime
      (fun p : D × D => nodeHashInput toBytes p.1 p.2) (encProd encD encD) encBytes :=
    computableInPolyTime_nodeHashInput htoBytes (.fst _ _) (.snd _ _)
  have hbyteH : ComputableInPolyTime
      (fun p : Param × List UInt8 => byteHash H p.1 p.2) (encProd encParam encBytes) encD :=
    computableInPolyTime_byteHash hH (.fst _ _) (.snd _ _)
  realize_ppt [incExtBranch]

private theorem computableInPolyTime_incExtStep {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime
      (fun p : IncExtParam Param × (Option (List UInt8 × List UInt8) ⊕ IncExtState D) =>
        incExtStep (byteHash H p.1.param) toBytes p.1.leaf' p.2)
      (encProd (encIncExtParam Param encParam)
        (encSum (encSilentOption (encProd encBytes encBytes)) (encIncExtState D encD)))
      (encSum (encSilentOption (encProd encBytes encBytes)) (encIncExtState D encD)) := by
  have hbranch := computableInPolyTime_incExtBranch (encParam := encParam) (encD := encD)
    hH hDlen htoBytes
  have hleafIn : ComputableInPolyTime leafHashInput encBytes encBytes :=
    computableInPolyTime_leafHashInput .id'
  have hleafH : ComputableInPolyTime
      (fun p : Param × List UInt8 => leafHash (byteHash H p.1) p.2)
      (encProd encParam encBytes) encD :=
    computableInPolyTime_byteHash hH (.fst _ _) (computableInPolyTime_leafHashInput (.snd _ _))
  have hsum : ComputableInPolyTime
      (fun p : IncExtParam Param × (Option (List UInt8 × List UInt8) ⊕ IncExtState D) =>
        p.2.elim Sum.inl fun st =>
          if st.leaves.length ≤ st.index then Sum.inl none
          else if st.leaves.length = 0 then Sum.inl none
          else if st.leaves.length = 1 then
            let x := st.leaves.headD []
            if p.1.leaf' ≠ x ∧ leafHash (byteHash H p.1.param) p.1.leaf' =
                leafHash (byteHash H p.1.param) x then
              Sum.inl (some (leafHashInput p.1.leaf', leafHashInput x))
            else Sum.inl none
          else incExtBranch (byteHash H p.1.param) toBytes p.1.leaf' st)
      (encProd (encIncExtParam Param encParam)
        (encSum (encSilentOption (encProd encBytes encBytes)) (encIncExtState D encD)))
      (encSum (encSilentOption (encProd encBytes encBytes)) (encIncExtState D encD)) := by
    realize_ppt
  exact hsum.of_enc_eq fun ⟨_, st⟩ => by cases st <;> rfl

private structure IncExtIn (Param D : Type) where
  param : Param
  leaves : List (List UInt8)
  index : ℕ
  forgedLeaf : List UInt8
  proof : List D

private enc_structure encIncExtIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : IncExtIn Param D where
  param : encParam, leaves : (encList encBytes), index : encUnary,
  forgedLeaf : encBytes, proof : (encList encD)

private theorem incExt_polyBounded {Param D : Type}
    (encParam : Param ↪ List Bool) (encD : D ↪ List Bool) (poly q : Polynomial ℕ) :
    let M := fun x : IncExtIn Param D =>
      poly.eval (encParam x.param).length + (encList encD x.proof).length
    let U := fun x : IncExtIn Param D =>
      (encBytes x.forgedLeaf).length + (encList encBytes x.leaves).length + 2 * q.eval (M x) + 8
    PolyBounded (fun x : IncExtIn Param D => (encIncExtIn Param encParam D encD x).length)
      (fun x => 3 * U x + 2 * (encList encBytes x.leaves).length + 2 * x.index +
        (encList encD x.proof).length + 6) := by
  intro M U
  have hM : PolyBounded (fun x : IncExtIn Param D => (encIncExtIn Param encParam D encD x).length)
      M := by
    have hp : PolyBounded (fun x : IncExtIn Param D =>
        (encIncExtIn Param encParam D encD x).length)
        (fun x => poly.eval (encParam x.param).length) :=
      PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (PolyBounded.of_forall_le 1 1 fun x => by
          have := encIncExtIn_param_length_le Param encParam D encD x
          simp only [Nat.pow_one, Nat.one_mul]
          omega)
    have hpr : PolyBounded (fun x : IncExtIn Param D =>
        (encIncExtIn Param encParam D encD x).length)
        (fun x => (encList encD x.proof).length) :=
      PolyBounded.of_forall_le 1 1 fun x => by
        have := encIncExtIn_proof_length_le Param encParam D encD x
        simp only [Nat.pow_one, Nat.one_mul]
        omega
    exact hp.add hpr
  have hqM :=
    PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval q) hM
  have hlin : PolyBounded (fun x : IncExtIn Param D =>
      (encIncExtIn Param encParam D encD x).length)
      (fun x => (encBytes x.forgedLeaf).length + (encList encBytes x.leaves).length + x.index +
        (encList encD x.proof).length) :=
    PolyBounded.of_forall_le 4 1 fun x => by
      have h1 := encIncExtIn_forgedLeaf_length_le Param encParam D encD x
      have h2 := encIncExtIn_leaves_length_le Param encParam D encD x
      have h3 := encIncExtIn_index_length_le Param encParam D encD x
      have h4 := encIncExtIn_proof_length_le Param encParam D encD x
      simp only [encUnary_apply, List.length_replicate] at h3
      simp only [Nat.pow_one]
      omega
  exact (((PolyBounded.const 5).mul hlin).add ((PolyBounded.const 6).mul hqM)).add
    (PolyBounded.const 30) |>.mono fun _ => by
      dsimp only [U]
      omega

private theorem incExtBranch_inv {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly q : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hq : ∀ y : D, (encBytes (toBytes y)).length ≤ q.eval (encD y).length)
    (x : IncExtIn Param D) (s : IncExtState D)
    (hinv : (encList encBytes s.leaves).length ≤ (encList encBytes x.leaves).length ∧
      s.index ≤ x.index ∧ (encList encD s.proof).length ≤ (encList encD x.proof).length) :
    let M := poly.eval (encParam x.param).length + (encList encD x.proof).length
    let U := (encBytes x.forgedLeaf).length + (encList encBytes x.leaves).length + 2 * q.eval M + 8
    sumInv U U
      (fun s' => (encList encBytes s'.leaves).length ≤ (encList encBytes x.leaves).length ∧
        s'.index ≤ x.index ∧ (encList encD s'.proof).length ≤ (encList encD x.proof).length)
      (incExtBranch (byteHash H x.param) toBytes x.forgedLeaf s) := by
  intro M U
  cases hrev : s.proof.reverse with
  | nil => simp [incExtBranch, hrev, sumInv]
  | cons sib revRest =>
    rw [incExtBranch_cons (byteHash H x.param) toBytes x.forgedLeaf s hrev]
    dsimp only
    obtain ⟨hps_le, hsib_le⟩ :=
      length_encList_reverse_tail_reverse_le encD s.proof sib revRest hrev
    have hqM_mth : ∀ l : List (List UInt8),
        (encBytes (toBytes (mth (byteHash H x.param) toBytes l))).length ≤ q.eval M := fun l =>
      (mth_toBytes_length_le hpoly hq x.param l).trans (poly_eval_mono q (Nat.le_add_right _ _))
    set v := nodeHashInput toBytes
      (mth (byteHash H x.param) toBytes (s.leaves.take (largestPowerOfTwoLt s.leaves.length)))
      (mth (byteHash H x.param) toBytes (s.leaves.drop (largestPowerOfTwoLt s.leaves.length)))
    have hv_le : (encBytes v).length ≤ U :=
      (nodeHashInput_length_le (hqM_mth _) (hqM_mth _)).trans (by
        dsimp only [U]
        omega)
    have hsib_b : (encBytes (toBytes sib)).length ≤ q.eval M :=
      (hq sib).trans (poly_eval_mono q ((hsib_le.trans hinv.2.2).trans (Nat.le_add_left _ _)))
    have hfold_b : ∀ {fn sn : ℕ} {res : D},
        foldInclusion (byteHash H x.param) toBytes fn sn
          (leafHash (byteHash H x.param) x.forgedLeaf) revRest.reverse = some res →
        (encBytes (toBytes res)).length ≤ q.eval M := by
      intro fn sn res hfl
      rcases foldInclusion_mem_or_hash (byteHash H x.param) toBytes _ _ _ _ hfl with rfl | ⟨_, rfl⟩
      · exact (hq _).trans (poly_eval_mono q ((hpoly x.param _).trans (Nat.le_add_right _ _)))
      · exact (hq _).trans (poly_eval_mono q ((hpoly x.param _).trans (Nat.le_add_right _ _)))
    by_cases hik : s.index < largestPowerOfTwoLt s.leaves.length
    · rw [ite_eq_left hik]
      cases hfl : foldInclusion (byteHash H x.param) toBytes s.index _ _ revRest.reverse with
      | none => trivial
      | some l' =>
        dsimp only
        refine nodeCollisionBranch_inv (byteHash H x.param) _ v _ _ U
          ((nodeHashInput_length_le (hfold_b hfl) hsib_b).trans (by
            dsimp only [U]
            omega))
          hv_le ?_
        exact ⟨(length_encList_take_le encBytes _ _).trans hinv.1, hinv.2.1,
          hps_le.trans hinv.2.2⟩
    · rw [ite_eq_right hik]
      cases hfr : foldInclusion (byteHash H x.param) toBytes (s.index - _) _ _ revRest.reverse with
      | none => trivial
      | some r' =>
        dsimp only
        refine nodeCollisionBranch_inv (byteHash H x.param) _ v _ _ U
          ((nodeHashInput_length_le hsib_b (hfold_b hfr)).trans (by
            dsimp only [U]
            omega))
          hv_le ?_
        exact ⟨(length_encList_drop_le encBytes _ _).trans hinv.1,
          (Nat.sub_le _ _).trans hinv.2.1, hps_le.trans hinv.2.2⟩

private theorem incExtStep_inv {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly q : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hq : ∀ y : D, (encBytes (toBytes y)).length ≤ q.eval (encD y).length)
    (x : IncExtIn Param D) (st : Option (List UInt8 × List UInt8) ⊕ IncExtState D) :
    let M := poly.eval (encParam x.param).length + (encList encD x.proof).length
    let U := (encBytes x.forgedLeaf).length + (encList encBytes x.leaves).length + 2 * q.eval M + 8
    let P := fun s : IncExtState D =>
      (encList encBytes s.leaves).length ≤ (encList encBytes x.leaves).length ∧
        s.index ≤ x.index ∧ (encList encD s.proof).length ≤ (encList encD x.proof).length
    sumInv U U P st →
      sumInv U U P (incExtStep (byteHash H x.param) toBytes x.forgedLeaf st) := by
  intro M U P hinv
  cases st with
  | inl _ => exact hinv
  | inr s =>
    dsimp only [sumInv, P] at hinv
    simp only [incExtStep]
    by_cases h1 : s.leaves.length ≤ s.index
    · rw [ite_eq_left h1]
      trivial
    · rw [ite_eq_right h1]
      by_cases h0 : s.leaves.length = 0
      · rw [ite_eq_left h0]
        trivial
      · rw [ite_eq_right h0]
        by_cases hlen1 : s.leaves.length = 1
        · rw [ite_eq_left hlen1]
          split_ifs
          · have hxmem : s.leaves.headD [] ∈ s.leaves := by
              cases hl : s.leaves with
              | nil => simp [hl] at hlen1
              | cons _ _ => exact List.mem_cons_self ..
            have hxle := (SizedListEncoding.length_elem_le (encA := encBytes)
              (encL := encList encBytes) s.leaves _ hxmem).trans hinv.1
            simp only [sumInv, U, leafHashInput_length_le]
            omega
          · trivial
        · rw [ite_eq_right hlen1]
          exact incExtBranch_inv hpoly hq x s hinv

private theorem computableInPolyTime_extractInclusionCollision_struct
    {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime
      (fun x : IncExtIn Param D =>
        extractInclusionCollision (byteHash H x.param) toBytes
          x.leaves x.index x.forgedLeaf x.proof)
      (encIncExtIn Param encParam D encD) encByteCollisionOption := by
  obtain ⟨poly, hpoly⟩ := hDlen
  obtain ⟨q, hq⟩ := htoBytes.exists_polynomial_eval_length_le Polynomial.X
  simp only [Polynomial.eval_X] at hq
  let M := fun x : IncExtIn Param D =>
    poly.eval (encParam x.param).length + (encList encD x.proof).length
  let U := fun x : IncExtIn Param D =>
    (encBytes x.forgedLeaf).length + (encList encBytes x.leaves).length + 2 * q.eval (M x) + 8
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encIncExtIn Param encParam D encD) (encPar := encIncExtParam Param encParam)
    (encState := encSum encByteCollisionOption (encIncExtState D encD))
    (par := fun x => ⟨x.param, x.forgedLeaf⟩) (count := fun x => x.leaves.length + 1)
    (init := fun x => Sum.inr ⟨x.leaves, x.index, x.proof⟩)
    (step := fun par => incExtStep (byteHash H par.param) toBytes par.leaf')
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_incExtStep hH ⟨poly, hpoly⟩ htoBytes)
    (fun x _ st => sumInv (U x) (U x)
      (fun s => (encList encBytes s.leaves).length ≤ (encList encBytes x.leaves).length ∧
        s.index ≤ x.index ∧ (encList encD s.proof).length ≤ (encList encD x.proof).length) st)
    (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (fun x _ st _ hinv => incExtStep_inv hpoly hq x st hinv)
    (incExt_polyBounded encParam encD poly q)
    (fun x _ st _ hinv => by
      cases st with
      | inl opt =>
        exact (length_encSum_opt_le (encIncExtState D encD) hinv).trans (by
          dsimp only [U, M]
          omega)
      | inr s =>
        dsimp only [sumInv] at hinv
        simp only [encSum_inr, List.length_cons, encIncExtState_apply, length_encProd,
          encUnary_apply, List.length_replicate]
        omega)).1
  have hout : ComputableInPolyTime
      (fun x : IncExtIn Param D =>
        ((incExtStep (byteHash H x.param) toBytes x.forgedLeaf)^[x.leaves.length + 1]
          (Sum.inr ⟨x.leaves, x.index, x.proof⟩)).elim id (fun _ => none))
      (encIncExtIn Param encParam D encD) encByteCollisionOption := by
    have := hiter
    realize_ppt
  exact hout.of_enc_eq fun x => by
    rw [incExtStep_iterate_eq (byteHash H x.param) toBytes x.forgedLeaf (x.leaves.length + 1)
      ⟨x.leaves, x.index, x.proof⟩ le_rfl]
    rfl

/-- `extractInclusionCollision` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`.
-/
@[program_certificate]
theorem computableInPolyTime_extractInclusionCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    {d : γ → Param} {leaves : γ → List (List UInt8)} {index : γ → ℕ}
    {forgedLeaf : γ → List UInt8} {proof : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hleaves : ComputableInPolyTime leaves encIn (encList encBytes))
    (hindex : ComputableInPolyTime index encIn encUnary)
    (hforged : ComputableInPolyTime forgedLeaf encIn encBytes)
    (hproof : ComputableInPolyTime proof encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => extractInclusionCollision (byteHash H (d x)) toBytes
        (leaves x) (index x) (forgedLeaf x) (proof x))
      encIn encByteCollisionOption :=
  (computableInPolyTime_extractInclusionCollision_struct hH hDlen htoBytes).comp
    (encIncExtIn_mk_polyTime Param encParam D encD hd hleaves hindex hforged hproof)

/-! ### Certificates for `extractConsistencyRootCollision` and `extractConsistencyCollision` -/

private structure ConsExtParam (Param D : Type) where
  param : Param
  firstRoot : D

private enc_structure encConsExtParam (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : ConsExtParam Param D where
  param : encParam, firstRoot : encD

private structure ConsExtState (D : Type) where
  first : ℕ
  leaves : List (List UInt8)
  complete : Bool
  proof : List D

private enc_structure encConsExtState (D : Type) (encD : D ↪ List Bool) :
    ConsExtState D where
  first : encUnary, leaves : (encList encBytes), complete : encBool, proof : (encList encD)

private def consExtBranch {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (firstRoot : D) (st : ConsExtState D) :
    Option (List UInt8 × List UInt8) ⊕ ConsExtState D :=
  let k := largestPowerOfTwoLt st.leaves.length
  let rev := st.proof.reverse
  if rev.length = 0 then Sum.inl none
  else
    let sib := rev.headD (H [])
    let ps := rev.tail.reverse
    let v := nodeHashInput toBytes (mth H toBytes (st.leaves.take k))
      (mth H toBytes (st.leaves.drop k))
    if st.first ≤ k then
      (evalConsistency H toBytes st.first k st.complete firstRoot ps).elim (Sum.inl none) fun res =>
        let u := nodeHashInput toBytes res.2 sib
        if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
        else Sum.inr ⟨st.first, st.leaves.take k, st.complete, ps⟩
    else
      (evalConsistency H toBytes (st.first - k) (st.leaves.length - k) false firstRoot ps).elim
        (Sum.inl none) fun res =>
        let u := nodeHashInput toBytes sib res.2
        if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
        else Sum.inr ⟨st.first - k, st.leaves.drop k, false, ps⟩

private def consExtStep {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (firstRoot : D) :
    Option (List UInt8 × List UInt8) ⊕ ConsExtState D →
      Option (List UInt8 × List UInt8) ⊕ ConsExtState D
  | Sum.inl opt => Sum.inl opt
  | Sum.inr st =>
    if st.first = 0 ∨ st.leaves.length ≤ st.first then Sum.inl none
    else consExtBranch H toBytes firstRoot st

private theorem consExtBranch_cons {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (firstRoot : D) (st : ConsExtState D)
    {sib : D} {revRest : List D} (hrev : st.proof.reverse = sib :: revRest) :
    consExtBranch H toBytes firstRoot st =
      let k := largestPowerOfTwoLt st.leaves.length
      let ps := revRest.reverse
      let v := nodeHashInput toBytes (mth H toBytes (st.leaves.take k))
        (mth H toBytes (st.leaves.drop k))
      if st.first ≤ k then
        match evalConsistency H toBytes st.first k st.complete firstRoot ps with
        | none => Sum.inl none
        | some res =>
          let u := nodeHashInput toBytes res.2 sib
          if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
          else Sum.inr ⟨st.first, st.leaves.take k, st.complete, ps⟩
      else
        match evalConsistency H toBytes (st.first - k) (st.leaves.length - k) false firstRoot
            ps with
        | none => Sum.inl none
        | some res =>
          let u := nodeHashInput toBytes sib res.2
          if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
          else Sum.inr ⟨st.first - k, st.leaves.drop k, false, ps⟩ := by
  unfold consExtBranch
  rw [hrev]
  rw [ite_eq_right (by simp : (sib :: revRest).length ≠ 0)]
  have htail : (sib :: revRest).tail = revRest := rfl
  rw [htail]
  by_cases hmk : st.first ≤ largestPowerOfTwoLt st.leaves.length
  · rw [ite_eq_left hmk, ite_eq_left hmk]
    cases evalConsistency H toBytes st.first _ st.complete firstRoot revRest.reverse <;> rfl
  · rw [ite_eq_right hmk, ite_eq_right hmk]
    cases evalConsistency H toBytes (st.first - _) _ false firstRoot revRest.reverse <;> rfl

private theorem consExtStep_iterate_eq {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (firstRoot : D) :
    ∀ (fuel : ℕ) (st : ConsExtState D), st.leaves.length + 1 ≤ fuel →
      (consExtStep H toBytes firstRoot)^[fuel] (Sum.inr st) =
        Sum.inl (extractConsistencySubproofCollision H toBytes st.first st.leaves st.complete
          firstRoot st.proof) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st h
    omega
  | succ f ih =>
    intro st hf
    rw [Function.iterate_succ_apply, consExtStep, extractConsistencySubproofCollision_eq]
    have hfix : ∀ opt : Option (List UInt8 × List UInt8),
        (consExtStep H toBytes firstRoot)^[f] (Sum.inl opt) = Sum.inl opt :=
      fun opt => Function.iterate_fixed rfl f
    by_cases hbad : st.first = 0 ∨ st.leaves.length ≤ st.first
    · rw [ite_eq_left hbad, ite_eq_left hbad, hfix]
    · rw [ite_eq_right hbad, ite_eq_right hbad]
      have hlen : 2 ≤ st.leaves.length := by omega
      have hlt := largestPowerOfTwoLt_lt (by omega : 1 ≤ st.leaves.length)
      have hpos := largestPowerOfTwoLt_pos hlen
      cases hrev : st.proof.reverse with
      | nil => simp [consExtBranch, hrev, hfix]
      | cons sib revRest =>
        rw [consExtBranch_cons H toBytes firstRoot st hrev]
        dsimp only
        set v := nodeHashInput toBytes
          (mth H toBytes (st.leaves.take (largestPowerOfTwoLt st.leaves.length)))
          (mth H toBytes (st.leaves.drop (largestPowerOfTwoLt st.leaves.length)))
        by_cases hmk : st.first ≤ largestPowerOfTwoLt st.leaves.length
        · rw [ite_eq_left hmk, ite_eq_left hmk]
          cases evalConsistency H toBytes st.first _ st.complete firstRoot revRest.reverse with
          | none => exact hfix none
          | some p =>
            exact nodeCollisionStep_iterate_eq (consExtStep H toBytes firstRoot) hfix H _ v _ _
              (ih ⟨st.first, st.leaves.take _, st.complete, revRest.reverse⟩ (by
                rw [List.length_take]
                omega))
        · rw [ite_eq_right hmk, ite_eq_right hmk]
          cases evalConsistency H toBytes (st.first - _) _ false firstRoot revRest.reverse with
          | none => exact hfix none
          | some p =>
            exact nodeCollisionStep_iterate_eq (consExtStep H toBytes firstRoot) hfix H _ v _ _
              (ih ⟨st.first - _, st.leaves.drop _, false, revRest.reverse⟩ (by
                rw [List.length_drop]
                omega))

private theorem foldConsistency_snd_mem_or_hash {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (proof : List D) (fn sn : ℕ) (fr sr : D) {a b : D}
    (h : foldConsistency H toBytes fn sn fr sr proof = some (a, b)) :
    b = sr ∨ ∃ w, b = H w := by
  induction proof generalizing fn sn fr sr with
  | nil =>
    simp only [foldConsistency] at h
    split_ifs at h
    cases h
    exact Or.inl rfl
  | cons c rest ih =>
    simp only [foldConsistency] at h
    split_ifs at h
    · rcases ih _ _ _ _ h with rfl | hw
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inr hw
    · rcases ih _ _ _ _ h with rfl | hw
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inr hw

private theorem evalConsistency_snd_mem_or_hash {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (first second : ℕ) (complete : Bool) (firstRoot : D)
    (proof : List D) {a b : D}
    (h : evalConsistency H toBytes first second complete firstRoot proof = some (a, b)) :
    b = firstRoot ∨ b ∈ proof ∨ ∃ w, b = H w := by
  unfold evalConsistency at h
  by_cases h1 : first = 0 ∨ second < first
  · simp [h1] at h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : first = second
    · simp only [h2, ↓reduceIte] at h
      cases complete <;> rcases proof with _ | ⟨c, _ | ⟨_, _⟩⟩
      · cases h
      · cases h
        exact Or.inr (Or.inl (List.mem_cons_self ..))
      · cases h
      · cases h
        exact Or.inl rfl
      · cases h
      · cases h
    · simp only [h2, ↓reduceIte] at h
      cases hpf : (if (complete && isPowerOfTwo first) = true then firstRoot :: proof
        else proof) with
      | nil =>
        rw [hpf] at h
        cases h
      | cons c rest =>
        rw [hpf] at h
        rcases foldConsistency_snd_mem_or_hash H toBytes rest _ _ c c h with rfl | hw
        · by_cases hcb : (complete && isPowerOfTwo first) = true
          · rw [ite_eq_left hcb] at hpf
            cases hpf
            exact Or.inl rfl
          · rw [ite_eq_right hcb] at hpf
            exact Or.inr (Or.inl (hpf ▸ List.mem_cons_self ..))
        · exact Or.inr (Or.inr hw)

private theorem computableInPolyTime_consExtBranch {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime
      (fun q : ConsExtParam Param D × ConsExtState D =>
        consExtBranch (byteHash H q.1.param) toBytes q.1.firstRoot q.2)
      (encProd (encConsExtParam Param encParam D encD) (encConsExtState D encD))
      (encSum (encSilentOption (encProd encBytes encBytes)) (encConsExtState D encD)) := by
  have hnil : ComputableInPolyTime
      (fun q : ConsExtParam Param D × ConsExtState D => byteHash H q.1.param [])
      (encProd (encConsExtParam Param encParam D encD) (encConsExtState D encD)) encD :=
    computableInPolyTime_byteHash hH (by realize_ppt) (.const [])
  have hv : ComputableInPolyTime
      (fun q : ConsExtParam Param D × ConsExtState D =>
        let k := largestPowerOfTwoLt q.2.leaves.length
        nodeHashInput toBytes
          (mth (byteHash H q.1.param) toBytes (q.2.leaves.take k))
          (mth (byteHash H q.1.param) toBytes (q.2.leaves.drop k)))
      (encProd (encConsExtParam Param encParam D encD) (encConsExtState D encD)) encBytes :=
    computableInPolyTime_nodeHashInput htoBytes
      (computableInPolyTime_mth hH hDlen htoBytes (by realize_ppt) (by realize_ppt))
      (computableInPolyTime_mth hH hDlen htoBytes (by realize_ppt) (by realize_ppt))
  have hevL : ComputableInPolyTime
      (fun q : ConsExtParam Param D × ConsExtState D =>
        evalConsistency (byteHash H q.1.param) toBytes q.2.first
          (largestPowerOfTwoLt q.2.leaves.length) q.2.complete q.1.firstRoot
          q.2.proof.reverse.tail.reverse)
      (encProd (encConsExtParam Param encParam D encD) (encConsExtState D encD))
      (encSilentOption (encProd encD encD)) :=
    computableInPolyTime_evalConsistency hH hDlen htoBytes (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hevR : ComputableInPolyTime
      (fun q : ConsExtParam Param D × ConsExtState D =>
        evalConsistency (byteHash H q.1.param) toBytes
          (q.2.first - largestPowerOfTwoLt q.2.leaves.length)
          (q.2.leaves.length - largestPowerOfTwoLt q.2.leaves.length) false q.1.firstRoot
          q.2.proof.reverse.tail.reverse)
      (encProd (encConsExtParam Param encParam D encD) (encConsExtState D encD))
      (encSilentOption (encProd encD encD)) :=
    computableInPolyTime_evalConsistency hH hDlen htoBytes (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hnodeIn : ComputableInPolyTime
      (fun p : D × D => nodeHashInput toBytes p.1 p.2) (encProd encD encD) encBytes :=
    computableInPolyTime_nodeHashInput htoBytes (.fst _ _) (.snd _ _)
  have hbyteH : ComputableInPolyTime
      (fun p : Param × List UInt8 => byteHash H p.1 p.2) (encProd encParam encBytes) encD :=
    computableInPolyTime_byteHash hH (.fst _ _) (.snd _ _)
  realize_ppt [consExtBranch]

private theorem computableInPolyTime_consExtStep {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime
      (fun p : ConsExtParam Param D × (Option (List UInt8 × List UInt8) ⊕ ConsExtState D) =>
        consExtStep (byteHash H p.1.param) toBytes p.1.firstRoot p.2)
      (encProd (encConsExtParam Param encParam D encD)
        (encSum (encSilentOption (encProd encBytes encBytes)) (encConsExtState D encD)))
      (encSum (encSilentOption (encProd encBytes encBytes)) (encConsExtState D encD)) := by
  have hbranch := computableInPolyTime_consExtBranch (encParam := encParam) (encD := encD)
    hH hDlen htoBytes
  have hsum : ComputableInPolyTime
      (fun p : ConsExtParam Param D × (Option (List UInt8 × List UInt8) ⊕ ConsExtState D) =>
        p.2.elim Sum.inl fun st =>
          if st.first = 0 ∨ st.leaves.length ≤ st.first then Sum.inl none
          else consExtBranch (byteHash H p.1.param) toBytes p.1.firstRoot st)
      (encProd (encConsExtParam Param encParam D encD)
        (encSum (encSilentOption (encProd encBytes encBytes)) (encConsExtState D encD)))
      (encSum (encSilentOption (encProd encBytes encBytes)) (encConsExtState D encD)) := by
    realize_ppt
  exact hsum.of_enc_eq fun ⟨_, st⟩ => by cases st <;> rfl

private structure ConsRootExtIn (Param D : Type) where
  param : Param
  secondLeaves : List (List UInt8)
  first : ℕ
  firstRoot : D
  proof : List D

private enc_structure encConsRootExtIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : ConsRootExtIn Param D where
  param : encParam, secondLeaves : (encList encBytes), first : encUnary,
  firstRoot : encD, proof : (encList encD)

private theorem consRootExt_polyBounded {Param D : Type}
    (encParam : Param ↪ List Bool) (encD : D ↪ List Bool) (poly q : Polynomial ℕ) :
    let M := fun x : ConsRootExtIn Param D =>
      poly.eval (encParam x.param).length + (encD x.firstRoot).length +
        (encList encD x.proof).length
    let U := fun x : ConsRootExtIn Param D => 2 * q.eval (M x) + 8
    PolyBounded (fun x : ConsRootExtIn Param D => (encConsRootExtIn Param encParam D encD x).length)
      (fun x => 3 * U x + 2 * x.first + 2 * (encList encBytes x.secondLeaves).length +
        (encList encD x.proof).length + 10) := by
  intro M U
  have hM : PolyBounded (fun x : ConsRootExtIn Param D =>
      (encConsRootExtIn Param encParam D encD x).length) M := by
    have hp : PolyBounded (fun x : ConsRootExtIn Param D =>
        (encConsRootExtIn Param encParam D encD x).length)
        (fun x => poly.eval (encParam x.param).length) :=
      PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (PolyBounded.of_forall_le 1 1 fun x => by
          have := encConsRootExtIn_param_length_le Param encParam D encD x
          simp only [Nat.pow_one, Nat.one_mul]
          omega)
    have hrt : PolyBounded (fun x : ConsRootExtIn Param D =>
        (encConsRootExtIn Param encParam D encD x).length) (fun x => (encD x.firstRoot).length) :=
      PolyBounded.of_forall_le 1 1 fun x => by
        have := encConsRootExtIn_firstRoot_length_le Param encParam D encD x
        simp only [Nat.pow_one, Nat.one_mul]
        omega
    have hpr : PolyBounded (fun x : ConsRootExtIn Param D =>
        (encConsRootExtIn Param encParam D encD x).length)
        (fun x => (encList encD x.proof).length) :=
      PolyBounded.of_forall_le 1 1 fun x => by
        have := encConsRootExtIn_proof_length_le Param encParam D encD x
        simp only [Nat.pow_one, Nat.one_mul]
        omega
    exact (hp.add hrt).add hpr
  have hqM :=
    PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval q) hM
  have hlin : PolyBounded (fun x : ConsRootExtIn Param D =>
      (encConsRootExtIn Param encParam D encD x).length)
      (fun x => x.first + (encList encBytes x.secondLeaves).length +
        (encList encD x.proof).length) :=
    PolyBounded.of_forall_le 3 1 fun x => by
      have h1 := encConsRootExtIn_first_length_le Param encParam D encD x
      have h2 := encConsRootExtIn_secondLeaves_length_le Param encParam D encD x
      have h3 := encConsRootExtIn_proof_length_le Param encParam D encD x
      simp only [encUnary_apply, List.length_replicate] at h1
      simp only [Nat.pow_one]
      omega
  exact (((PolyBounded.const 4).mul hlin).add ((PolyBounded.const 6).mul hqM)).add
    (PolyBounded.const 34) |>.mono fun _ => by
      dsimp only [U]
      omega

private theorem consExtBranch_inv {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly q : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hq : ∀ y : D, (encBytes (toBytes y)).length ≤ q.eval (encD y).length)
    (x : ConsRootExtIn Param D) (s : ConsExtState D)
    (hinv : s.first ≤ x.first ∧
      (encList encBytes s.leaves).length ≤ (encList encBytes x.secondLeaves).length ∧
      (encList encD s.proof).length ≤ (encList encD x.proof).length) :
    let M := poly.eval (encParam x.param).length + (encD x.firstRoot).length +
      (encList encD x.proof).length
    let U := 2 * q.eval M + 8
    sumInv U U
      (fun s' => s'.first ≤ x.first ∧
        (encList encBytes s'.leaves).length ≤ (encList encBytes x.secondLeaves).length ∧
        (encList encD s'.proof).length ≤ (encList encD x.proof).length)
      (consExtBranch (byteHash H x.param) toBytes x.firstRoot s) := by
  intro M U
  cases hrev : s.proof.reverse with
  | nil => simp [consExtBranch, hrev, sumInv]
  | cons sib revRest =>
    rw [consExtBranch_cons (byteHash H x.param) toBytes x.firstRoot s hrev]
    dsimp only
    obtain ⟨hps_le, hsib_le⟩ :=
      length_encList_reverse_tail_reverse_le encD s.proof sib revRest hrev
    have hqM_mth : ∀ l : List (List UInt8),
        (encBytes (toBytes (mth (byteHash H x.param) toBytes l))).length ≤ q.eval M := fun l =>
      (mth_toBytes_length_le hpoly hq x.param l).trans (poly_eval_mono q (by
        dsimp only [M]
        omega))
    set v := nodeHashInput toBytes
      (mth (byteHash H x.param) toBytes (s.leaves.take (largestPowerOfTwoLt s.leaves.length)))
      (mth (byteHash H x.param) toBytes (s.leaves.drop (largestPowerOfTwoLt s.leaves.length)))
    have hv_le : (encBytes v).length ≤ U :=
      nodeHashInput_length_le (hqM_mth _) (hqM_mth _)
    have hsib_b : (encBytes (toBytes sib)).length ≤ q.eval M :=
      (hq sib).trans (poly_eval_mono q ((hsib_le.trans hinv.2.2).trans (by
        dsimp only [M]
        omega)))
    have hs'_b : ∀ {a b : D} {m n' : ℕ} {c : Bool},
        evalConsistency (byteHash H x.param) toBytes m n' c x.firstRoot revRest.reverse =
          some (a, b) → (encBytes (toBytes b)).length ≤ q.eval M := by
      intro a b m n' c hev
      rcases evalConsistency_snd_mem_or_hash (byteHash H x.param) toBytes _ _ _ _ _ hev with
        rfl | hmem | ⟨_, rfl⟩
      · exact (hq _).trans (poly_eval_mono q (by
          dsimp only [M]
          omega))
      · have hb_le := (SizedListEncoding.length_elem_le (encA := encD) (encL := encList encD)
          revRest.reverse b hmem).trans (hps_le.trans hinv.2.2)
        exact (hq _).trans (poly_eval_mono q (by
          dsimp only [M]
          omega))
      · exact (hq _).trans (poly_eval_mono q ((hpoly x.param _).trans (by
          dsimp only [M]
          omega)))
    by_cases hmk : s.first ≤ largestPowerOfTwoLt s.leaves.length
    · rw [ite_eq_left hmk]
      cases hev : evalConsistency (byteHash H x.param) toBytes s.first _ s.complete
          x.firstRoot revRest.reverse with
      | none => trivial
      | some res =>
        dsimp only
        refine nodeCollisionBranch_inv (byteHash H x.param) _ v _ _ U
          (nodeHashInput_length_le (hs'_b hev) hsib_b) hv_le ?_
        exact ⟨hinv.1, (length_encList_take_le encBytes _ _).trans hinv.2.1,
          hps_le.trans hinv.2.2⟩
    · rw [ite_eq_right hmk]
      cases hev : evalConsistency (byteHash H x.param) toBytes (s.first - _) _ false
          x.firstRoot revRest.reverse with
      | none => trivial
      | some res =>
        dsimp only
        refine nodeCollisionBranch_inv (byteHash H x.param) _ v _ _ U
          (nodeHashInput_length_le hsib_b (hs'_b hev)) hv_le ?_
        exact ⟨(Nat.sub_le _ _).trans hinv.1,
          (length_encList_drop_le encBytes _ _).trans hinv.2.1, hps_le.trans hinv.2.2⟩

private theorem computableInPolyTime_extractConsistencyRootCollision_struct
    {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime
      (fun x : ConsRootExtIn Param D =>
        extractConsistencyRootCollision (byteHash H x.param) toBytes
          x.secondLeaves x.first x.firstRoot x.proof)
      (encConsRootExtIn Param encParam D encD) encByteCollisionOption := by
  obtain ⟨poly, hpoly⟩ := hDlen
  obtain ⟨q, hq⟩ := htoBytes.exists_polynomial_eval_length_le Polynomial.X
  simp only [Polynomial.eval_X] at hq
  let M := fun x : ConsRootExtIn Param D =>
    poly.eval (encParam x.param).length + (encD x.firstRoot).length + (encList encD x.proof).length
  let U := fun x : ConsRootExtIn Param D => 2 * q.eval (M x) + 8
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encConsRootExtIn Param encParam D encD)
    (encPar := encConsExtParam Param encParam D encD)
    (encState := encSum encByteCollisionOption (encConsExtState D encD))
    (par := fun x => ⟨x.param, x.firstRoot⟩) (count := fun x => x.secondLeaves.length + 1)
    (init := fun x => Sum.inr ⟨x.first, x.secondLeaves, true, x.proof⟩)
    (step := fun par => consExtStep (byteHash H par.param) toBytes par.firstRoot)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_consExtStep hH ⟨poly, hpoly⟩ htoBytes)
    (fun x _ st => sumInv (U x) (U x)
      (fun s => s.first ≤ x.first ∧
        (encList encBytes s.leaves).length ≤ (encList encBytes x.secondLeaves).length ∧
        (encList encD s.proof).length ≤ (encList encD x.proof).length) st)
    (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (fun x _ st _ hinv => by
      cases st with
      | inl _ => exact hinv
      | inr s =>
        dsimp only [sumInv] at hinv
        simp only [consExtStep]
        split_ifs
        · trivial
        · exact consExtBranch_inv hpoly hq x s hinv)
    (consRootExt_polyBounded encParam encD poly q)
    (fun x _ st _ hinv => by
      cases st with
      | inl opt =>
        exact (length_encSum_opt_le (encConsExtState D encD) hinv).trans (by
          dsimp only [U, M]
          omega)
      | inr s =>
        dsimp only [sumInv] at hinv
        have hbl : (encBool s.complete).length ≤ 1 := by
          cases s.complete <;> simp [encBool_apply]
        simp only [encSum_inr, List.length_cons, encConsExtState_apply, length_encProd,
          encUnary_apply, List.length_replicate]
        omega)).1
  have hout : ComputableInPolyTime
      (fun x : ConsRootExtIn Param D =>
        ((consExtStep (byteHash H x.param) toBytes x.firstRoot)^[x.secondLeaves.length + 1]
          (Sum.inr ⟨x.first, x.secondLeaves, true, x.proof⟩)).elim id (fun _ => none))
      (encConsRootExtIn Param encParam D encD) encByteCollisionOption := by
    have := hiter
    realize_ppt
  exact hout.of_enc_eq fun x => by
    rw [extractConsistencyRootCollision_eq,
      consExtStep_iterate_eq (byteHash H x.param) toBytes x.firstRoot (x.secondLeaves.length + 1)
        ⟨x.first, x.secondLeaves, true, x.proof⟩ le_rfl]
    rfl

/-- `extractConsistencyRootCollision` is computable in polynomial time whenever `H` and `toBytes`
are computable in polynomial time and `H`'s encoded digests are polynomially bounded in
`encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_extractConsistencyRootCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    {d : γ → Param} {secondLeaves : γ → List (List UInt8)} {first : γ → ℕ}
    {firstRoot : γ → D} {proof : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hsecond : ComputableInPolyTime secondLeaves encIn (encList encBytes))
    (hfirst : ComputableInPolyTime first encIn encUnary)
    (hfirstRoot : ComputableInPolyTime firstRoot encIn encD)
    (hproof : ComputableInPolyTime proof encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => extractConsistencyRootCollision (byteHash H (d x)) toBytes
        (secondLeaves x) (first x) (firstRoot x) (proof x))
      encIn encByteCollisionOption :=
  (computableInPolyTime_extractConsistencyRootCollision_struct hH hDlen htoBytes).comp
    (encConsRootExtIn_mk_polyTime Param encParam D encD hd hsecond hfirst hfirstRoot hproof)

/-- `extractConsistencyCollision` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`.
-/
@[program_certificate]
theorem computableInPolyTime_extractConsistencyCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    {d : γ → Param} {L₁ L₂ : γ → List (List UInt8)} {proof : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hL₁ : ComputableInPolyTime L₁ encIn (encList encBytes))
    (hL₂ : ComputableInPolyTime L₂ encIn (encList encBytes))
    (hproof : ComputableInPolyTime proof encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => extractConsistencyCollision (byteHash H (d x)) toBytes (L₁ x) (L₂ x) (proof x))
      encIn encByteCollisionOption := by
  have hprefix : ComputableInPolyTime (fun x => (L₂ x).take (L₁ x).length)
      encIn (encList encBytes) := by realize_ppt
  have hmth₁ := computableInPolyTime_mth hH hDlen htoBytes hd hL₁
  have hmth₂ := computableInPolyTime_mth hH hDlen htoBytes hd hprefix
  have hcond : ComputableInPolyTime
      (fun x => decide (mth (byteHash H (d x)) toBytes (L₁ x) =
        mth (byteHash H (d x)) toBytes ((L₂ x).take (L₁ x).length)))
      encIn encBool := by realize_ppt
  have hmthExt := computableInPolyTime_extractMthCollision hH hDlen htoBytes hd hL₁ hprefix
  have hlen₁ : ComputableInPolyTime (fun x => (L₁ x).length) encIn encUnary := by realize_ppt
  have hrootExt := computableInPolyTime_extractConsistencyRootCollision hH hDlen htoBytes
    hd hL₂ hlen₁ hmth₁ hproof
  exact (hcond.ite hmthExt hrootExt).of_enc_eq fun x => by
    simp only [extractConsistencyCollision_eq, decide_eq_true_eq]

end Cslib.Crypto.Protocols.TLog
