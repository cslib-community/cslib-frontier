/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Protocols.TLog.MerkleLog
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Core Polynomial-Time Certificates for RFC 6962 Transparency Logs

This module provides the byte-string-to-bit-string bridge and core uniform polynomial-time
certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for RFC 6962 transparency-log primitives
(`CslibFrontier.Crypto.Protocols.TLog.MerkleLog`):

* `Cslib.Crypto.Protocols.TLog.encBytes`: canonical 8-bit big-endian byte-string bit encoding
  (`Cslib.Crypto.bytesToBitsBE`, `8` bits per byte, matching FIPS 180-4 / RFC 6962).
* `Cslib.Crypto.Protocols.TLog.byteHash`: byte-string hash induced by a parameterized bit-string
  hash family `H : Param → List Bool → D` via `encBytes`.
* Composable `ComputableInPolyTime` certificates for `largestPowerOfTwoLt`, `isPowerOfTwo`,
  `leafHashInput`, `nodeHashInput`, `byteHash`, `mth`, `foldInclusion`, and `evalConsistency`.

## Main definitions

* `Cslib.Crypto.Protocols.TLog.encBytes`: canonical 8-bit big-endian byte-string embedding.
* `Cslib.Crypto.Protocols.TLog.encByteCollisionOption`: optional byte-string collision-pair
  encoding (`encSilentOption (encProd encBytes encBytes)`).
* `Cslib.Crypto.Protocols.TLog.byteHash`: byte-string hash induced by a bit-string hash family.

## Main results

* `Cslib.Crypto.Protocols.TLog.computableInPolyTime_largestPowerOfTwoLt`,
  `Cslib.Crypto.Protocols.TLog.computableInPolyTime_isPowerOfTwo`: unary split-size certificates.
* `Cslib.Crypto.Protocols.TLog.computableInPolyTime_mth`: iterative adjacent-pair polynomial-time
  certificate for unpadded RFC 6962 `mth`.
* `Cslib.Crypto.Protocols.TLog.computableInPolyTime_foldInclusion`,
  `Cslib.Crypto.Protocols.TLog.computableInPolyTime_evalConsistency`: uniform polynomial-time
  certificates for RFC 6962 inclusion and consistency proof folds.
-/

public section

namespace Cslib.Crypto.Protocols.TLog

open Cslib.Crypto Turing.MultiTapeTM

/-! ### Canonical 8-bit big-endian byte-string encoding -/

private theorem bytesToBitsBE_append (xs ys : List Byte) :
    bytesToBitsBE (xs ++ ys) = bytesToBitsBE xs ++ bytesToBitsBE ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [bytesToBitsBE, ih]

private theorem bytesToBitsBE_injective : Function.Injective bytesToBitsBE := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hlen := congrArg List.length h
      simp [length_bytesToBitsBE] at hlen
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hlen := congrArg List.length h
      simp [length_bytesToBitsBE] at hlen
    | cons y ys =>
      simp only [bytesToBitsBE] at h
      have hxlen : (byteBitsBE x).length = (byteBitsBE y).length := by
        simp [byteBitsBE, BitString.length_binaryWord x.isLt, BitString.length_binaryWord y.isLt]
      obtain ⟨hxy, hrest⟩ := List.append_inj h hxlen
      have hbyte : x = y := by
        have := congrArg byteOfBitsBE hxy
        simpa using this
      exact congrArg₂ List.cons hbyte (ih hrest)

/-- Canonical 8-bit big-endian bit-string embedding of byte strings (`List UInt8`), reusing
`Cslib.Crypto.bytesToBitsBE` (`8` bits per byte, matching FIPS 180-4 / RFC 6962). -/
@[expose] def encBytes : List UInt8 ↪ List Bool where
  toFun xs := bytesToBitsBE (xs.map fun b => ⟨b.toNat, b.toNat_lt⟩)
  inj' xs ys h := by
    have hmap := bytesToBitsBE_injective h
    have hfin : Function.Injective (fun b : UInt8 => (⟨b.toNat, b.toNat_lt⟩ : Byte)) := by
      intro a b hab
      exact UInt8.toNat_inj.mp (congrArg Fin.val hab)
    exact List.map_injective_iff.mpr hfin hmap

/-- The empty byte string encodes to the empty bit string. -/
@[simp, scoped grind =]
theorem encBytes_nil : encBytes [] = [] := rfl

/-- Prepending a byte prepends its 8 big-endian bits. -/
@[simp, scoped grind =]
theorem encBytes_cons (b : UInt8) (xs : List UInt8) :
    encBytes (b :: xs) = byteBitsBE ⟨b.toNat, b.toNat_lt⟩ ++ encBytes xs := rfl

/-- Byte-string concatenation commutes with `encBytes`. -/
@[simp, scoped grind =]
theorem encBytes_append (xs ys : List UInt8) :
    encBytes (xs ++ ys) = encBytes xs ++ encBytes ys := by
  change bytesToBitsBE ((xs ++ ys).map _) = bytesToBitsBE (xs.map _) ++ bytesToBitsBE (ys.map _)
  rw [List.map_append, bytesToBitsBE_append]

/-- Every byte string encodes to `8 * xs.length` bits. -/
@[simp, scoped grind =]
theorem length_encBytes (xs : List UInt8) : (encBytes xs).length = 8 * xs.length := by
  simp [encBytes]

/-- Encoding of an optional extracted byte-string hash-collision pair: `none` as `[]` and
`some (u, v)` as `true :: encProd encBytes encBytes (u, v)`. -/
abbrev encByteCollisionOption : Option (List UInt8 × List UInt8) ↪ List Bool :=
  encSilentOption (encProd encBytes encBytes)

/-- Byte-string hash induced by a parameterized bit-string hash family `H` via `encBytes`. -/
@[expose] def byteHash {Param D : Type*} (H : Param → List Bool → D) (d : Param)
    (xs : List UInt8) : D :=
  H d (encBytes xs)

/-- `encBytes` is the tape identity from `encBytes` to `encBits`, hence computable in polynomial
time. -/
theorem computableInPolyTime_encBytes {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List UInt8} (hf : ComputableInPolyTime f encIn encBytes) :
    ComputableInPolyTime (fun x => encBytes (f x)) encIn encBits :=
  hf.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_append_bytes {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → List UInt8}
    (hf : ComputableInPolyTime f encIn encBytes)
    (hg : ComputableInPolyTime g encIn encBytes) :
    ComputableInPolyTime (fun x => f x ++ g x) encIn encBytes := by
  have hf' := computableInPolyTime_encBytes hf
  have hg' := computableInPolyTime_encBytes hg
  have happ : ComputableInPolyTime (fun x => encBytes (f x) ++ encBytes (g x)) encIn encBits := by
    realize_ppt
  exact happ.of_enc_eq fun x => encBytes_append (f x) (g x)

/-- Domain-separated RFC 6962 leaf preimage formatting (`0x00 || leaf`) is computable in polynomial
time. -/
@[program_certificate]
theorem computableInPolyTime_leafHashInput {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List UInt8} (hf : ComputableInPolyTime f encIn encBytes) :
    ComputableInPolyTime (fun x => leafHashInput (f x)) encIn encBytes := by
  have h0 : ComputableInPolyTime (fun _ : γ => ([0x00] : List UInt8)) encIn encBytes :=
    ComputableInPolyTime.const _
  exact (computableInPolyTime_append_bytes h0 hf).of_enc_eq fun _ => rfl

/-- Domain-separated RFC 6962 internal-node preimage formatting (`0x01 || toBytes l || toBytes r`)
is computable in polynomial time whenever `toBytes` is. -/
@[program_certificate]
theorem computableInPolyTime_nodeHashInput {γ D : Type} {encIn : γ ↪ List Bool}
    {encD : D ↪ List Bool} {toBytes : D → List UInt8}
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    {l r : γ → D}
    (hl : ComputableInPolyTime l encIn encD)
    (hr : ComputableInPolyTime r encIn encD) :
    ComputableInPolyTime (fun x => nodeHashInput toBytes (l x) (r x)) encIn encBytes := by
  have h1 : ComputableInPolyTime (fun _ : γ => ([0x01] : List UInt8)) encIn encBytes :=
    ComputableInPolyTime.const _
  exact (computableInPolyTime_append_bytes h1
    (computableInPolyTime_append_bytes (htoBytes.comp hl) (htoBytes.comp hr))).of_enc_eq
      fun _ => rfl

/-- Evaluating `byteHash H` is computable in polynomial time whenever `H` is. -/
@[program_certificate]
theorem computableInPolyTime_byteHash {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    {d : γ → Param} {xs : γ → List UInt8}
    (hd : ComputableInPolyTime d encIn encParam)
    (hxs : ComputableInPolyTime xs encIn encBytes) :
    ComputableInPolyTime (fun x => byteHash H (d x) (xs x)) encIn encD :=
  hH.comp (hd.prod (computableInPolyTime_encBytes hxs))

private theorem computableInPolyTime_leafHash {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    {d : γ → Param} {xs : γ → List UInt8}
    (hd : ComputableInPolyTime d encIn encParam)
    (hxs : ComputableInPolyTime xs encIn encBytes) :
    ComputableInPolyTime (fun x => leafHash (byteHash H (d x)) (xs x)) encIn encD :=
  computableInPolyTime_byteHash hH hd (computableInPolyTime_leafHashInput hxs)

private theorem computableInPolyTime_nodeHash {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    {d : γ → Param} {l r : γ → D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hl : ComputableInPolyTime l encIn encD)
    (hr : ComputableInPolyTime r encIn encD) :
    ComputableInPolyTime (fun x => nodeHash (byteHash H (d x)) toBytes (l x) (r x)) encIn encD :=
  computableInPolyTime_byteHash hH hd (computableInPolyTime_nodeHashInput htoBytes hl hr)

/-! ### Unary split-size and bit-stepping certificates -/

private def doubleStep (n k : ℕ) : ℕ :=
  if 2 * k < n then 2 * k else k

private theorem doubleStep_iterate_eq (n : ℕ) (h2 : 2 ≤ n) :
    (doubleStep n)^[n] 1 = largestPowerOfTwoLt n := by
  have hinv : ∀ i, ∃ j, (doubleStep n)^[i] 1 = 2 ^ j ∧ 2 ^ j < n ∧
      (i ≤ j ∨ n ≤ 2 * 2 ^ j) := by
    intro i
    induction i with
    | zero => exact ⟨0, rfl, by omega, Or.inl le_rfl⟩
    | succ i ih =>
      obtain ⟨j, heq, hlt, hcase⟩ := ih
      rw [Function.iterate_succ_apply', heq, doubleStep]
      by_cases hlt2 : 2 * 2 ^ j < n
      · rw [ite_eq_left hlt2]
        refine ⟨j + 1, by rw [Nat.pow_succ'], by rwa [Nat.pow_succ'], ?_⟩
        rcases hcase with hij | hge
        · exact Or.inl (by omega)
        · omega
      · rw [ite_eq_right hlt2]
        exact ⟨j, rfl, hlt, Or.inr (by omega)⟩
  obtain ⟨j, heq, hlt, hcase⟩ := hinv n
  rw [heq]
  have hle : n ≤ 2 * 2 ^ j := by
    rcases hcase with hnj | hge
    · have hpow : n < 2 ^ j := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right Nat.two_pos hnj)
      omega
    · exact hge
  exact (largestPowerOfTwoLt_eq_of_pow hlt hle).symm

/-- `largestPowerOfTwoLt` is computable in polynomial time on unary natural numbers. -/
@[local fun_prop, program_certificate]
theorem computableInPolyTime_largestPowerOfTwoLt :
    ComputableInPolyTime largestPowerOfTwoLt encUnary encUnary := by
  have hiter : ComputableInPolyTime (fun n : ℕ => (doubleStep n)^[n] 1) encUnary encUnary := by
    refine (ComputableInPolyTime.iterateWith_spec
      (encIn := encUnary) (encPar := encUnary) (encState := encUnary)
      (par := fun n => n) (count := fun n => n) (init := fun _ => 1) (step := doubleStep)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt [doubleStep])
      (fun n _ k => k ≤ max n 1) (fun _ => le_max_right _ _)
      (fun n _ k _ hk => by
        unfold doubleStep
        split_ifs <;> omega)
      (size := fun n => n + 1) (by growth_poly)
      (fun n _ k _ hk => by
        simp only [encUnary_apply, List.length_replicate]
        omega)).1
  have hcomb : ComputableInPolyTime
      (fun n : ℕ => if n ≤ 1 then 0 else (doubleStep n)^[n] 1) encUnary encUnary := by
    realize_ppt
  refine hcomb.of_enc_eq fun n => ?_
  by_cases h1 : n ≤ 1
  · simp only [h1, ↓reduceIte, largestPowerOfTwoLt]
  · simp only [h1, ↓reduceIte, doubleStep_iterate_eq n (by omega)]

/-- `isPowerOfTwo` is computable in polynomial time on unary natural numbers. -/
@[local fun_prop, program_certificate]
theorem computableInPolyTime_isPowerOfTwo :
    ComputableInPolyTime isPowerOfTwo encUnary encBool := by
  have heq : ∀ n : ℕ, isPowerOfTwo n = (n != 0 && (n == 1 || 2 * largestPowerOfTwoLt n == n)) := by
    intro n
    rw [Bool.eq_iff_iff, isPowerOfTwo_eq_true_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨(Nat.two_pow_pos j).ne', ?_⟩
      cases j with
      | zero => exact Or.inl rfl
      | succ j =>
        right
        rw [largestPowerOfTwoLt_two_pow_succ, Nat.pow_succ']
    · rintro ⟨hne0, h1 | h2⟩
      · exact ⟨0, h1⟩
      · have hn2 : 2 ≤ n := by
          by_contra hlt
          have hn1 : n = 1 := by omega
          simp [hn1] at h2
        refine ⟨Nat.log 2 (n - 1) + 1, ?_⟩
        rw [Nat.pow_succ', ← largestPowerOfTwoLt_eq_two_pow_log hn2, h2]
  have hcomp : ComputableInPolyTime
      (fun n : ℕ => n != 0 && (n == 1 || 2 * largestPowerOfTwoLt n == n)) encUnary encBool := by
    realize_ppt
  exact hcomp.of_enc_eq fun n => by rw [heq]

private theorem computableInPolyTime_halveIterate (P : ℕ → Bool)
    (hP : ComputableInPolyTime P encUnary encBool) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (fun x : ℕ × ℕ => if P x.1 then (x.1 / 2, x.2 / 2) else x)^[p.1] (p.1, p.2))
      (encProd encUnary encUnary) (encProd encUnary encUnary) := by
  refine (ComputableInPolyTime.iterate_spec
    (encIn := encProd encUnary encUnary) (encState := encProd encUnary encUnary)
    (count := fun p => p.1) (init := fun p => p)
    (step := fun x => if P x.1 then (x.1 / 2, x.2 / 2) else x)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun p _ x => x.1 ≤ p.1 ∧ x.2 ≤ p.2) (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun p _ x _ hx => by
      split_ifs
      · exact ⟨(Nat.div_le_self _ _).trans hx.1, (Nat.div_le_self _ _).trans hx.2⟩
      · exact hx)
    (size := fun p => 2 * p.1 + 1 + p.2) (by growth_poly)
    (fun p _ x _ hx => by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      omega)).1

private theorem halve_fst_snd_le (P : ℕ → Bool) (k fn sn : ℕ) :
    ((fun x : ℕ × ℕ => if P x.1 then (x.1 / 2, x.2 / 2) else x)^[k] (fn, sn)).1 ≤ fn ∧
      ((fun x : ℕ × ℕ => if P x.1 then (x.1 / 2, x.2 / 2) else x)^[k] (fn, sn)).2 ≤ sn := by
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    split_ifs
    · exact ⟨(Nat.div_le_self _ _).trans ih.1, (Nat.div_le_self _ _).trans ih.2⟩
    · exact ih

/-! ### Iterative adjacent-pair certificate for unpadded RFC 6962 `mth` -/

private def pairUp {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (hs : List D) : List D :=
  (List.range ((hs.length + 1) / 2)).map fun i =>
    if 2 * i + 1 < hs.length then
      nodeHash H toBytes (hs.getD (2 * i) (H [])) (hs.getD (2 * i + 1) (H []))
    else
      hs.getD (2 * i) (H [])

private theorem length_pairUp {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (hs : List D) : (pairUp H toBytes hs).length = (hs.length + 1) / 2 := by
  simp [pairUp]

private theorem pairUp_append_of_even {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {l₁ l₂ : List D} (heven : l₁.length % 2 = 0) :
    pairUp H toBytes (l₁ ++ l₂) = pairUp H toBytes l₁ ++ pairUp H toBytes l₂ := by
  apply List.ext_getElem
  · simp only [List.length_append, length_pairUp]
    omega
  · intro i h1 h2
    simp only [pairUp, List.length_append, List.length_map, List.length_range] at h1 h2 ⊢
    by_cases hi : i < (l₁.length + 1) / 2
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_map, List.getElem_range,
        List.getElem_map, List.getElem_range]
      have h2i : 2 * i + 1 < l₁.length := by omega
      have h2i' : 2 * i + 1 < l₁.length + l₂.length := by omega
      simp only [h2i, h2i', ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : 2 * i < l₁.length),
        List.getElem?_append_left h2i]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range,
        List.getElem_map, List.getElem_range]
      simp only [List.length_map, List.length_range]
      have hge1 : l₁.length ≤ 2 * i := by omega
      have hge2 : l₁.length ≤ 2 * i + 1 := by omega
      have hsub1 : 2 * i - l₁.length = 2 * (i - (l₁.length + 1) / 2) := by omega
      have hsub2 : 2 * i + 1 - l₁.length = 2 * (i - (l₁.length + 1) / 2) + 1 := by omega
      have hiff : 2 * i + 1 < l₁.length + l₂.length ↔
          2 * (i - (l₁.length + 1) / 2) + 1 < l₂.length := by omega
      simp only [hiff, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hge1, List.getElem?_append_right hge2, hsub1, hsub2]

private theorem largestPowerOfTwoLt_pairUp {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) {hs : List D} (h3 : 3 ≤ hs.length) :
    largestPowerOfTwoLt (pairUp H toBytes hs).length = largestPowerOfTwoLt hs.length / 2 := by
  have hk_eq := largestPowerOfTwoLt_eq_two_pow_log (by omega : 2 ≤ hs.length)
  have hlog : 1 ≤ Nat.log 2 (hs.length - 1) := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 (hs.length - 1) = j + 1 :=
    ⟨Nat.log 2 (hs.length - 1) - 1, by omega⟩
  have hk_lt := largestPowerOfTwoLt_lt (by omega : 1 ≤ hs.length)
  have h2k := le_two_mul_largestPowerOfTwoLt (by omega : 2 ≤ hs.length)
  have hkj : largestPowerOfTwoLt hs.length / 2 = 2 ^ j := by
    rw [hk_eq, hj, Nat.pow_succ]
    omega
  rw [hkj]
  refine largestPowerOfTwoLt_eq_of_pow ?_ ?_
  · rw [length_pairUp]
    rw [hk_eq, hj, Nat.pow_succ] at hk_lt
    omega
  · rw [length_pairUp]
    rw [hk_eq, hj, Nat.pow_succ] at h2k
    omega

private theorem mthFromHashes_pairUp {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (hs : List D) : mthFromHashes H toBytes (pairUp H toBytes hs) = mthFromHashes H toBytes hs := by
  induction hn : hs.length using Nat.strong_induction_on generalizing hs with
  | ind n ih =>
    by_cases hle2 : hs.length ≤ 2
    · rcases hs with _ | ⟨d₁, _ | ⟨d₂, _ | _⟩⟩
      · simp [pairUp]
      · simp [pairUp]
      · conv_rhs => rw [mthFromHashes_of_two_le H toBytes (by simp)]
        have hp : pairUp H toBytes [d₁, d₂] = [nodeHash H toBytes d₁ d₂] := by simp [pairUp]
        have hk : largestPowerOfTwoLt ([d₁, d₂] : List D).length = 1 := by
          simp [largestPowerOfTwoLt]
        rw [hp, hk]
        rfl
      · simp at hle2
    · have h3 : 3 ≤ hs.length := by omega
      have hk_eq := largestPowerOfTwoLt_eq_two_pow_log (by omega : 2 ≤ hs.length)
      have hlog : 1 ≤ Nat.log 2 (hs.length - 1) := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
      have hk_even : largestPowerOfTwoLt hs.length % 2 = 0 := by
        obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 (hs.length - 1) = j + 1 :=
          ⟨Nat.log 2 (hs.length - 1) - 1, by omega⟩
        rw [hk_eq, hj, Nat.pow_succ]
        omega
      have hk_lt := largestPowerOfTwoLt_lt (by omega : 1 ≤ hs.length)
      have htake_len : (hs.take (largestPowerOfTwoLt hs.length)).length =
          largestPowerOfTwoLt hs.length :=
        (List.length_take ..).trans (Nat.min_eq_left hk_lt.le)
      have hsplit : pairUp H toBytes hs =
          pairUp H toBytes (hs.take (largestPowerOfTwoLt hs.length)) ++
            pairUp H toBytes (hs.drop (largestPowerOfTwoLt hs.length)) := by
        conv_lhs => rw [← List.take_append_drop (largestPowerOfTwoLt hs.length) hs]
        exact pairUp_append_of_even H toBytes (by simpa only [htake_len] using hk_even)
      conv_lhs => rw [mthFromHashes_of_two_le H toBytes (by rw [length_pairUp]; omega)]
      conv_rhs => rw [mthFromHashes_of_two_le H toBytes (by omega)]
      rw [largestPowerOfTwoLt_pairUp H toBytes h3, hsplit,
        List.take_append_of_le_length (by rw [length_pairUp, htake_len]; omega),
        List.take_of_length_le (by rw [length_pairUp, htake_len]; omega),
        List.drop_append_of_le_length (by rw [length_pairUp, htake_len]; omega),
        List.drop_of_length_le (by rw [length_pairUp, htake_len]; omega), List.nil_append]
      congr 1
      · exact ih (largestPowerOfTwoLt hs.length) (hn ▸ hk_lt)
          (hs.take (largestPowerOfTwoLt hs.length)) htake_len
      · have hpos := largestPowerOfTwoLt_pos (by omega : 2 ≤ hs.length)
        exact ih (hs.length - largestPowerOfTwoLt hs.length) (by omega)
          (hs.drop (largestPowerOfTwoLt hs.length)) (List.length_drop ..)

private theorem pairUp_iterate_headD {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (hs : List D) :
    ((pairUp H toBytes)^[hs.length] hs).headD (H []) = mthFromHashes H toBytes hs := by
  have hinv : ∀ i,
      mthFromHashes H toBytes ((pairUp H toBytes)^[i] hs) = mthFromHashes H toBytes hs ∧
      (((pairUp H toBytes)^[i] hs).length + i ≤ hs.length ∨
        ((pairUp H toBytes)^[i] hs).length ≤ 1) := by
    intro i
    induction i with
    | zero => exact ⟨rfl, Or.inl (by simp)⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(mthFromHashes_pairUp H toBytes _).trans ih.1, ?_⟩
      rw [length_pairUp]
      rcases ih.2 with hle | h1
      · by_cases hge2 : 2 ≤ ((pairUp H toBytes)^[i] hs).length
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  obtain ⟨hmth, hlen⟩ := hinv hs.length
  have hle1 : ((pairUp H toBytes)^[hs.length] hs).length ≤ 1 := by omega
  match hcur : (pairUp H toBytes)^[hs.length] hs with
  | [] =>
    rw [hcur] at hmth
    simpa [mthFromHashes] using hmth
  | [r] =>
    rw [hcur] at hmth
    simpa [mthFromHashes] using hmth
  | _ :: _ :: _ =>
    rw [hcur] at hle1
    simp at hle1

private theorem mem_pairUp_exists {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {hs : List D} {y : D} (hy : y ∈ pairUp H toBytes hs) :
    y ∈ hs ∨ ∃ u, y = H u := by
  simp only [pairUp, List.mem_map, List.mem_range] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  split_ifs with hlt
  · exact Or.inr ⟨_, rfl⟩
  · have h2i : 2 * i < hs.length := by omega
    rw [List.getD_eq_getElem _ _ h2i]
    exact Or.inl (List.getElem_mem h2i)

private structure PairUpIn (Param D : Type) where
  param : Param
  hs : List D

private enc_structure encPairUpIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : PairUpIn Param D where
  param : encParam, hs : (encList encD)

private theorem computableInPolyTime_pairUp {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime (fun p : PairUpIn Param D => pairUp (byteHash H p.param) toBytes p.hs)
      (encPairUpIn Param encParam D encD) (encList encD) := by
  have hlen : ComputableInPolyTime (fun p : PairUpIn Param D => (p.hs.length + 1) / 2)
      (encPairUpIn Param encParam D encD) encUnary := by realize_ppt
  have hd : ComputableInPolyTime (fun q : PairUpIn Param D × ℕ => q.1.param)
      (encProd (encPairUpIn Param encParam D encD) encUnary) encParam := by realize_ppt
  have hnil : ComputableInPolyTime (fun q : PairUpIn Param D × ℕ => byteHash H q.1.param [])
      (encProd (encPairUpIn Param encParam D encD) encUnary) encD :=
    computableInPolyTime_byteHash hH hd (.const [])
  have hleft : ComputableInPolyTime
      (fun q : PairUpIn Param D × ℕ => q.1.hs.getD (2 * q.2) (byteHash H q.1.param []))
      (encProd (encPairUpIn Param encParam D encD) encUnary) encD :=
    ComputableInPolyTime.listGetD_dyn (by realize_ppt) (by realize_ppt) hnil
  have hright : ComputableInPolyTime
      (fun q : PairUpIn Param D × ℕ => q.1.hs.getD (2 * q.2 + 1) (byteHash H q.1.param []))
      (encProd (encPairUpIn Param encParam D encD) encUnary) encD :=
    ComputableInPolyTime.listGetD_dyn (by realize_ppt) (by realize_ppt) hnil
  have hnode := computableInPolyTime_nodeHash hH htoBytes hd hleft hright
  have hcond : ComputableInPolyTime
      (fun q : PairUpIn Param D × ℕ => decide (2 * q.2 + 1 < q.1.hs.length))
      (encProd (encPairUpIn Param encParam D encD) encUnary) encBool := by realize_ppt
  have hbody : ComputableInPolyTime
      (fun q : PairUpIn Param D × ℕ =>
        if 2 * q.2 + 1 < q.1.hs.length then
          nodeHash (byteHash H q.1.param) toBytes (q.1.hs.getD (2 * q.2) (byteHash H q.1.param []))
            (q.1.hs.getD (2 * q.2 + 1) (byteHash H q.1.param []))
        else q.1.hs.getD (2 * q.2) (byteHash H q.1.param []))
      (encProd (encPairUpIn Param encParam D encD) encUnary) encD :=
    (hcond.ite hnode hleft).of_enc_eq fun q => by simp only [decide_eq_true_eq]
  exact ComputableInPolyTime.listTabulate hlen hbody

private theorem computableInPolyTime_mth_pair {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime (fun p : Param × List (List UInt8) => mth (byteHash H p.1) toBytes p.2)
      (encProd encParam (encList encBytes)) encD := by
  obtain ⟨poly, hpoly⟩ := hDlen
  have hleaf : ComputableInPolyTime
      (fun p : Param × List UInt8 => leafHash (byteHash H p.1) p.2)
      (encProd encParam encBytes) encD :=
    computableInPolyTime_leafHash hH (.fst _ _) (.snd _ _)
  have hpairUp : ComputableInPolyTime
      (fun p : Param × List D => pairUp (byteHash H p.1) toBytes p.2)
      (encProd encParam (encList encD)) (encList encD) :=
    (computableInPolyTime_pairUp hH htoBytes).comp
      (encPairUpIn_mk_polyTime Param encParam D encD (.fst _ _) (.snd _ _))
  have hnil : ComputableInPolyTime (fun p : Param × List (List UInt8) => byteHash H p.1 [])
      (encProd encParam (encList encBytes)) encD :=
    computableInPolyTime_byteHash hH (.fst _ _) (.const [])
  have hBpoly : PolyBounded (fun p : Param × List (List UInt8) =>
      (encProd encParam (encList encBytes) p).length)
      (fun p => p.2.length * (2 * poly.eval (encParam p.1).length + 1)) := by
    have h1 : PolyBounded (fun p : Param × List (List UInt8) =>
        (encProd encParam (encList encBytes) p).length) (fun p => p.2.length) :=
      PolyBounded.of_forall_le 1 1 fun p => by
        have := SizedListEncoding.length_le (encA := encBytes) (encL := encList encBytes) p.2
        simp only [length_encProd, Nat.pow_one, Nat.one_mul]
        omega
    have h2 : PolyBounded (fun p : Param × List (List UInt8) =>
        (encProd encParam (encList encBytes) p).length)
        (fun p => poly.eval (encParam p.1).length) :=
      PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (PolyBounded.of_forall_le 1 1 fun p => by
          simp only [length_encProd, Nat.pow_one, Nat.one_mul]
          omega)
    exact h1.mul ((PolyBounded.const 2 |>.mul h2).add (PolyBounded.const 1))
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encProd encParam (encList encBytes)) (encPar := encParam) (encState := encList encD)
    (par := fun p => p.1) (count := fun p => p.2.length)
    (init := fun p => p.2.map (leafHash (byteHash H p.1)))
    (step := fun d hs => pairUp (byteHash H d) toBytes hs)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hpairUp
    (fun p _ hs => hs.length ≤ p.2.length ∧
      ∀ y ∈ hs, (encD y).length ≤ poly.eval (encParam p.1).length)
    (fun p => ⟨by simp, fun y hy => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact hpoly p.1 _⟩)
    (fun p _ hs _ hinv => ⟨by
      rw [length_pairUp]
      omega, fun y hy => by
      rcases mem_pairUp_exists (byteHash H p.1) toBytes hy with hmem | ⟨_, rfl⟩
      · exact hinv.2 y hmem
      · exact hpoly p.1 _⟩)
    hBpoly
    (fun p _ hs _ hinv => length_encList_le_mul encD hinv.1 hinv.2)).1
  exact (ComputableInPolyTime.listHeadDWithInput hiter hnil).of_enc_eq fun p => by
    have := pairUp_iterate_headD (byteHash H p.1) toBytes (p.2.map (leafHash (byteHash H p.1)))
    simp only [List.length_map] at this
    exact congrArg encD this.symm

/-- Unpadded RFC 6962 `mth` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`.
-/
@[program_certificate]
theorem computableInPolyTime_mth {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    {d : γ → Param} {leaves : γ → List (List UInt8)}
    (hd : ComputableInPolyTime d encIn encParam)
    (hleaves : ComputableInPolyTime leaves encIn (encList encBytes)) :
    ComputableInPolyTime (fun x => mth (byteHash H (d x)) toBytes (leaves x)) encIn encD :=
  (computableInPolyTime_mth_pair hH hDlen htoBytes).comp (hd.prod hleaves)

/-! ### Certificates for `foldInclusion` and `evalConsistency` -/

private structure IncFoldState (D : Type) where
  fn : ℕ
  sn : ℕ
  acc : D

private enc_structure encIncFoldState (D : Type) (encD : D ↪ List Bool) :
    IncFoldState D where
  fn : encUnary, sn : encUnary, acc : encD

private def incFoldStep {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (st : Option (IncFoldState D)) (p : D) : Option (IncFoldState D) :=
  match st with
  | none => none
  | some s =>
    if s.sn = 0 then none
    else if s.fn % 2 = 1 ∨ s.fn = s.sn then
      let q := (fun x : ℕ × ℕ =>
        if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[s.fn] (s.fn, s.sn)
      some ⟨q.1 / 2, q.2 / 2, nodeHash H toBytes p s.acc⟩
    else
      some ⟨s.fn / 2, s.sn / 2, nodeHash H toBytes s.acc p⟩

private theorem foldInclusion_eq_foldl {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (proof : List D) (fn sn : ℕ) (r : D) :
    foldInclusion H toBytes fn sn r proof =
      (proof.foldl (incFoldStep H toBytes) (some ⟨fn, sn, r⟩)).bind
        fun s => if s.sn = 0 then some s.acc else none := by
  induction proof generalizing fn sn r with
  | nil => rfl
  | cons p rest ih =>
    simp only [foldInclusion, List.foldl_cons, incFoldStep]
    split_ifs with h0 hcond
    · have hnone : ∀ l : List D, l.foldl (incFoldStep H toBytes) none = none := by
        intro l
        induction l with
        | nil => rfl
        | cons _ _ ih' => exact ih'
      rw [hnone]
      rfl
    · exact ih _ _ _
    · exact ih _ _ _

private structure IncFoldStepIn (Param D : Type) where
  param : Param
  st : Option (IncFoldState D)
  elem : D

private enc_structure encIncFoldStepIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : IncFoldStepIn Param D where
  param : encParam, st : (encSilentOption (encIncFoldState D encD)), elem : encD

private theorem computableInPolyTime_incFoldStep {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime
      (fun q : (Param × Option (IncFoldState D)) × D =>
        incFoldStep (byteHash H q.1.1) toBytes q.1.2 q.2)
      (encProd (encProd encParam (encSilentOption (encIncFoldState D encD))) encD)
      (encSilentOption (encIncFoldState D encD)) := by
  have hshift : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (fun x : ℕ × ℕ =>
          if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[p.1] (p.1, p.2))
      (encProd encUnary encUnary) (encProd encUnary encUnary) :=
    (computableInPolyTime_halveIterate (fun n => n != 0 && n % 2 == 0) (by realize_ppt)).of_enc_eq
      fun p => by simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  have hnodeL : ComputableInPolyTime
      (fun q : IncFoldStepIn Param D × IncFoldState D =>
        nodeHash (byteHash H q.1.param) toBytes q.1.elem q.2.acc)
      (encProd (encIncFoldStepIn Param encParam D encD) (encIncFoldState D encD)) encD :=
    computableInPolyTime_nodeHash hH htoBytes (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hnodeR : ComputableInPolyTime
      (fun q : IncFoldStepIn Param D × IncFoldState D =>
        nodeHash (byteHash H q.1.param) toBytes q.2.acc q.1.elem)
      (encProd (encIncFoldStepIn Param encParam D encD) (encIncFoldState D encD)) encD :=
    computableInPolyTime_nodeHash hH htoBytes (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hbody : ComputableInPolyTime
      (fun x : IncFoldStepIn Param D =>
        x.st.elim none fun s =>
          if s.sn = 0 then none
          else if s.fn % 2 = 1 ∨ s.fn = s.sn then
            let q := (fun y : ℕ × ℕ =>
              if y.1 ≠ 0 ∧ y.1 % 2 = 0 then (y.1 / 2, y.2 / 2) else y)^[s.fn] (s.fn, s.sn)
            some ⟨q.1 / 2, q.2 / 2, nodeHash (byteHash H x.param) toBytes x.elem s.acc⟩
          else
            some ⟨s.fn / 2, s.sn / 2, nodeHash (byteHash H x.param) toBytes s.acc x.elem⟩)
      (encIncFoldStepIn Param encParam D encD) (encSilentOption (encIncFoldState D encD)) := by
    realize_ppt
  have hreassoc : ComputableInPolyTime
      (fun q : (Param × Option (IncFoldState D)) × D =>
        match q with | ((d, st), e) => (⟨d, st, e⟩ : IncFoldStepIn Param D))
      (encProd (encProd encParam (encSilentOption (encIncFoldState D encD))) encD)
      (encIncFoldStepIn Param encParam D encD) :=
    encIncFoldStepIn_mk_polyTime Param encParam D encD
      ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
      ((ComputableInPolyTime.snd _ _).comp (.fst _ _)) (.snd _ _)
  exact (hbody.comp hreassoc).of_enc_eq fun ⟨⟨_, st⟩, _⟩ => by cases st <;> rfl

private structure IncFoldIn (Param D : Type) where
  param : Param
  fn : ℕ
  sn : ℕ
  root : D
  proof : List D

private enc_structure encIncFoldIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : IncFoldIn Param D where
  param : encParam, fn : encUnary, sn : encUnary, root : encD, proof : (encList encD)

private theorem incFold_polyBounded {Param D : Type}
    (encParam : Param ↪ List Bool) (encD : D ↪ List Bool) (poly : Polynomial ℕ) :
    PolyBounded (fun x : IncFoldIn Param D => (encIncFoldIn Param encParam D encD x).length)
      (fun x => 2 * x.fn + 2 * x.sn + (encD x.root).length +
        poly.eval (encParam x.param).length + 3) := by
  have hp : PolyBounded (fun x : IncFoldIn Param D =>
      (encIncFoldIn Param encParam D encD x).length)
      (fun x => poly.eval (encParam x.param).length) :=
    PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval poly)
      (PolyBounded.of_forall_le 1 1 fun x => by
        have := encIncFoldIn_param_length_le Param encParam D encD x
        simp only [Nat.pow_one, Nat.one_mul]
        omega)
  have hfn : PolyBounded (fun x : IncFoldIn Param D =>
      (encIncFoldIn Param encParam D encD x).length) (fun x => x.fn) :=
    PolyBounded.of_forall_le 1 1 fun x => by
      have := encIncFoldIn_fn_length_le Param encParam D encD x
      simp only [encUnary_apply, List.length_replicate] at this
      simp only [Nat.pow_one, Nat.one_mul]
      omega
  have hsn : PolyBounded (fun x : IncFoldIn Param D =>
      (encIncFoldIn Param encParam D encD x).length) (fun x => x.sn) :=
    PolyBounded.of_forall_le 1 1 fun x => by
      have := encIncFoldIn_sn_length_le Param encParam D encD x
      simp only [encUnary_apply, List.length_replicate] at this
      simp only [Nat.pow_one, Nat.one_mul]
      omega
  have hrt : PolyBounded (fun x : IncFoldIn Param D =>
      (encIncFoldIn Param encParam D encD x).length) (fun x => (encD x.root).length) :=
    PolyBounded.of_forall_le 1 1 fun x => by
      have := encIncFoldIn_root_length_le Param encParam D encD x
      simp only [Nat.pow_one, Nat.one_mul]
      omega
  exact (((PolyBounded.const 2 |>.mul hfn).add ((PolyBounded.const 2).mul hsn)).add hrt).add
    (hp.add (PolyBounded.const 3)) |>.mono fun _ => by omega

private theorem computableInPolyTime_foldInclusion_struct {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime
      (fun x : IncFoldIn Param D =>
        foldInclusion (byteHash H x.param) toBytes x.fn x.sn x.root x.proof)
      (encIncFoldIn Param encParam D encD) (encSilentOption encD) := by
  obtain ⟨poly, hpoly⟩ := hDlen
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encIn := encIncFoldIn Param encParam D encD) (encA := encD) (encL := encList encD)
    (encP := encParam) (encB := encSilentOption (encIncFoldState D encD))
    (par := fun x => x.param) (list := fun x => x.proof)
    (init := fun x => some ⟨x.fn, x.sn, x.root⟩)
    (step := fun d st p => incFoldStep (byteHash H d) toBytes st p)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_incFoldStep hH htoBytes)
    (fun x st => ∀ s, st = some s → s.fn ≤ x.fn ∧ s.sn ≤ x.sn ∧
      (encD s.acc).length ≤ (encD x.root).length + poly.eval (encParam x.param).length)
    (fun _ _ hs => by
      cases hs
      exact ⟨le_rfl, le_rfl, Nat.le_add_right _ _⟩)
    (fun x st _ _ hinv s hs => by
      cases st with
      | none => simp [incFoldStep] at hs
      | some s₀ =>
        obtain ⟨h1, h2, _⟩ := hinv s₀ rfl
        simp only [incFoldStep] at hs
        split_ifs at hs with h0 hcond
        · cases hs
          dsimp only
          have hq := halve_fst_snd_le (fun n => n != 0 && n % 2 == 0) s₀.fn s₀.fn s₀.sn
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq
          exact ⟨(Nat.div_le_self _ _).trans (hq.1.trans h1),
            (Nat.div_le_self _ _).trans (hq.2.trans h2),
            (hpoly x.param _).trans (Nat.le_add_left _ _)⟩
        · cases hs
          dsimp only
          exact ⟨(Nat.div_le_self _ _).trans h1, (Nat.div_le_self _ _).trans h2,
            (hpoly x.param _).trans (Nat.le_add_left _ _)⟩)
    (incFold_polyBounded encParam encD poly)
    (fun x st hinv => length_encOption_le (encIncFoldState D encD) fun s hs => by
      obtain ⟨h1, h2, h3⟩ := hinv s hs
      simp only [encIncFoldState_apply, length_encProd, encUnary_apply, List.length_replicate]
      omega)
  have hout : ComputableInPolyTime
      (fun x : IncFoldIn Param D =>
        (x.proof.foldl (incFoldStep (byteHash H x.param) toBytes)
          (some ⟨x.fn, x.sn, x.root⟩)).elim none
            fun s => if s.sn = 0 then some s.acc else none)
      (encIncFoldIn Param encParam D encD) (encSilentOption encD) := by
    have := hfold
    realize_ppt
  exact hout.of_enc_eq fun x => by
    rw [foldInclusion_eq_foldl]
    cases x.proof.foldl (incFoldStep (byteHash H x.param) toBytes) (some ⟨x.fn, x.sn, x.root⟩) <;>
      rfl

/-- RFC 6962 inclusion-proof folding (`foldInclusion`) is computable in polynomial time. -/
@[program_certificate]
theorem computableInPolyTime_foldInclusion {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    {d : γ → Param} {fn sn : γ → ℕ} {root : γ → D} {proof : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hfn : ComputableInPolyTime fn encIn encUnary)
    (hsn : ComputableInPolyTime sn encIn encUnary)
    (hroot : ComputableInPolyTime root encIn encD)
    (hproof : ComputableInPolyTime proof encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => foldInclusion (byteHash H (d x)) toBytes (fn x) (sn x) (root x) (proof x))
      encIn (encSilentOption encD) :=
  (computableInPolyTime_foldInclusion_struct hH hDlen htoBytes).comp
    (encIncFoldIn_mk_polyTime Param encParam D encD hd hfn hsn hroot hproof)

private structure ConsFoldState (D : Type) where
  fn : ℕ
  sn : ℕ
  fr : D
  sr : D

private enc_structure encConsFoldState (D : Type) (encD : D ↪ List Bool) :
    ConsFoldState D where
  fn : encUnary, sn : encUnary, fr : encD, sr : encD

private def consFoldStep {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (st : Option (ConsFoldState D)) (c : D) : Option (ConsFoldState D) :=
  match st with
  | none => none
  | some s =>
    if s.sn = 0 then none
    else if s.fn % 2 = 1 ∨ s.fn = s.sn then
      let q := (fun x : ℕ × ℕ =>
        if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[s.fn] (s.fn, s.sn)
      some ⟨q.1 / 2, q.2 / 2, nodeHash H toBytes c s.fr, nodeHash H toBytes c s.sr⟩
    else
      some ⟨s.fn / 2, s.sn / 2, s.fr, nodeHash H toBytes s.sr c⟩

private theorem foldConsistency_eq_foldl {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (proof : List D) (fn sn : ℕ) (fr sr : D) :
    foldConsistency H toBytes fn sn fr sr proof =
      (proof.foldl (consFoldStep H toBytes) (some ⟨fn, sn, fr, sr⟩)).bind
        fun s => if s.sn = 0 then some (s.fr, s.sr) else none := by
  induction proof generalizing fn sn fr sr with
  | nil => rfl
  | cons c rest ih =>
    simp only [foldConsistency, List.foldl_cons, consFoldStep]
    split_ifs with h0 hcond
    · have hnone : ∀ l : List D, l.foldl (consFoldStep H toBytes) none = none := by
        intro l
        induction l with
        | nil => rfl
        | cons _ _ ih' => exact ih'
      rw [hnone]
      rfl
    · exact ih _ _ _ _
    · exact ih _ _ _ _

private structure ConsFoldStepIn (Param D : Type) where
  param : Param
  st : Option (ConsFoldState D)
  elem : D

private enc_structure encConsFoldStepIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : ConsFoldStepIn Param D where
  param : encParam, st : (encSilentOption (encConsFoldState D encD)), elem : encD

private theorem computableInPolyTime_consFoldStep {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime
      (fun q : (Param × Option (ConsFoldState D)) × D =>
        consFoldStep (byteHash H q.1.1) toBytes q.1.2 q.2)
      (encProd (encProd encParam (encSilentOption (encConsFoldState D encD))) encD)
      (encSilentOption (encConsFoldState D encD)) := by
  have hshift : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (fun x : ℕ × ℕ =>
          if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[p.1] (p.1, p.2))
      (encProd encUnary encUnary) (encProd encUnary encUnary) :=
    (computableInPolyTime_halveIterate (fun n => n != 0 && n % 2 == 0) (by realize_ppt)).of_enc_eq
      fun p => by simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  have hnodeL1 : ComputableInPolyTime
      (fun q : ConsFoldStepIn Param D × ConsFoldState D =>
        nodeHash (byteHash H q.1.param) toBytes q.1.elem q.2.fr)
      (encProd (encConsFoldStepIn Param encParam D encD) (encConsFoldState D encD)) encD :=
    computableInPolyTime_nodeHash hH htoBytes (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hnodeL2 : ComputableInPolyTime
      (fun q : ConsFoldStepIn Param D × ConsFoldState D =>
        nodeHash (byteHash H q.1.param) toBytes q.1.elem q.2.sr)
      (encProd (encConsFoldStepIn Param encParam D encD) (encConsFoldState D encD)) encD :=
    computableInPolyTime_nodeHash hH htoBytes (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hnodeR : ComputableInPolyTime
      (fun q : ConsFoldStepIn Param D × ConsFoldState D =>
        nodeHash (byteHash H q.1.param) toBytes q.2.sr q.1.elem)
      (encProd (encConsFoldStepIn Param encParam D encD) (encConsFoldState D encD)) encD :=
    computableInPolyTime_nodeHash hH htoBytes (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hbody : ComputableInPolyTime
      (fun x : ConsFoldStepIn Param D =>
        x.st.elim none fun s =>
          if s.sn = 0 then none
          else if s.fn % 2 = 1 ∨ s.fn = s.sn then
            let q := (fun y : ℕ × ℕ =>
              if y.1 ≠ 0 ∧ y.1 % 2 = 0 then (y.1 / 2, y.2 / 2) else y)^[s.fn] (s.fn, s.sn)
            some ⟨q.1 / 2, q.2 / 2, nodeHash (byteHash H x.param) toBytes x.elem s.fr,
              nodeHash (byteHash H x.param) toBytes x.elem s.sr⟩
          else
            some ⟨s.fn / 2, s.sn / 2, s.fr, nodeHash (byteHash H x.param) toBytes s.sr x.elem⟩)
      (encConsFoldStepIn Param encParam D encD) (encSilentOption (encConsFoldState D encD)) := by
    realize_ppt
  have hreassoc : ComputableInPolyTime
      (fun q : (Param × Option (ConsFoldState D)) × D =>
        match q with | ((d, st), e) => (⟨d, st, e⟩ : ConsFoldStepIn Param D))
      (encProd (encProd encParam (encSilentOption (encConsFoldState D encD))) encD)
      (encConsFoldStepIn Param encParam D encD) :=
    encConsFoldStepIn_mk_polyTime Param encParam D encD
      ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
      ((ComputableInPolyTime.snd _ _).comp (.fst _ _)) (.snd _ _)
  exact (hbody.comp hreassoc).of_enc_eq fun ⟨⟨_, st⟩, _⟩ => by cases st <;> rfl

private structure ConsFoldIn (Param D : Type) where
  param : Param
  fn : ℕ
  sn : ℕ
  fr : D
  sr : D
  proof : List D

private enc_structure encConsFoldIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : ConsFoldIn Param D where
  param : encParam, fn : encUnary, sn : encUnary, fr : encD, sr : encD, proof : (encList encD)

private theorem consFold_polyBounded {Param D : Type}
    (encParam : Param ↪ List Bool) (encD : D ↪ List Bool) (poly : Polynomial ℕ) :
    PolyBounded (fun x : ConsFoldIn Param D => (encConsFoldIn Param encParam D encD x).length)
      (fun x => 2 * x.fn + 2 * x.sn +
        3 * ((encD x.fr).length + (encD x.sr).length +
          poly.eval (encParam x.param).length) + 4) := by
  have hp : PolyBounded (fun x : ConsFoldIn Param D =>
      (encConsFoldIn Param encParam D encD x).length)
      (fun x => poly.eval (encParam x.param).length) :=
    PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval poly)
      (PolyBounded.of_forall_le 1 1 fun x => by
        have := encConsFoldIn_param_length_le Param encParam D encD x
        simp only [Nat.pow_one, Nat.one_mul]
        omega)
  have hlin : PolyBounded (fun x : ConsFoldIn Param D =>
      (encConsFoldIn Param encParam D encD x).length)
      (fun x => x.fn + x.sn + (encD x.fr).length + (encD x.sr).length) :=
    PolyBounded.of_forall_le 4 1 fun x => by
      have h1 := encConsFoldIn_fn_length_le Param encParam D encD x
      have h2 := encConsFoldIn_sn_length_le Param encParam D encD x
      have h3 := encConsFoldIn_fr_length_le Param encParam D encD x
      have h4 := encConsFoldIn_sr_length_le Param encParam D encD x
      simp only [encUnary_apply, List.length_replicate] at h1 h2
      simp only [Nat.pow_one]
      omega
  exact (((PolyBounded.const 3).mul (hlin.add hp)).add (PolyBounded.const 4)).mono fun _ => by omega

private theorem computableInPolyTime_foldConsistency {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime
      (fun x : ConsFoldIn Param D =>
        foldConsistency (byteHash H x.param) toBytes x.fn x.sn x.fr x.sr x.proof)
      (encConsFoldIn Param encParam D encD) (encSilentOption (encProd encD encD)) := by
  obtain ⟨poly, hpoly⟩ := hDlen
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encIn := encConsFoldIn Param encParam D encD) (encA := encD) (encL := encList encD)
    (encP := encParam) (encB := encSilentOption (encConsFoldState D encD))
    (par := fun x => x.param) (list := fun x => x.proof)
    (init := fun x => some ⟨x.fn, x.sn, x.fr, x.sr⟩)
    (step := fun d st c => consFoldStep (byteHash H d) toBytes st c)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_consFoldStep hH htoBytes)
    (fun x st => ∀ s, st = some s → s.fn ≤ x.fn ∧ s.sn ≤ x.sn ∧
      (encD s.fr).length ≤
        (encD x.fr).length + (encD x.sr).length + poly.eval (encParam x.param).length ∧
      (encD s.sr).length ≤
        (encD x.fr).length + (encD x.sr).length + poly.eval (encParam x.param).length)
    (fun _ _ hs => by
      cases hs
      dsimp only
      exact ⟨le_rfl, le_rfl, by omega, by omega⟩)
    (fun x st _ _ hinv s hs => by
      cases st with
      | none => simp [consFoldStep] at hs
      | some s₀ =>
        obtain ⟨h1, h2, h3, _⟩ := hinv s₀ rfl
        simp only [consFoldStep] at hs
        split_ifs at hs with h0 hcond
        · cases hs
          dsimp only
          have hq := halve_fst_snd_le (fun n => n != 0 && n % 2 == 0) s₀.fn s₀.fn s₀.sn
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq
          have hb := hpoly x.param
          exact ⟨(Nat.div_le_self _ _).trans (hq.1.trans h1),
            (Nat.div_le_self _ _).trans (hq.2.trans h2),
            (hb _).trans (by omega), (hb _).trans (by omega)⟩
        · cases hs
          dsimp only
          have hb := hpoly x.param
          exact ⟨(Nat.div_le_self _ _).trans h1, (Nat.div_le_self _ _).trans h2,
            h3, (hb _).trans (by omega)⟩)
    (consFold_polyBounded encParam encD poly)
    (fun x st hinv => length_encOption_le (encConsFoldState D encD) fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hinv s hs
      simp only [encConsFoldState_apply, length_encProd, encUnary_apply, List.length_replicate]
      omega)
  have hout : ComputableInPolyTime
      (fun x : ConsFoldIn Param D =>
        (x.proof.foldl (consFoldStep (byteHash H x.param) toBytes)
          (some ⟨x.fn, x.sn, x.fr, x.sr⟩)).elim none
            fun s => if s.sn = 0 then some (s.fr, s.sr) else none)
      (encConsFoldIn Param encParam D encD) (encSilentOption (encProd encD encD)) := by
    have := hfold
    realize_ppt
  exact hout.of_enc_eq fun x => by
    rw [foldConsistency_eq_foldl]
    cases x.proof.foldl (consFoldStep (byteHash H x.param) toBytes)
      (some ⟨x.fn, x.sn, x.fr, x.sr⟩) <;> rfl

private structure EvalConsIn (Param D : Type) where
  param : Param
  first : ℕ
  second : ℕ
  complete : Bool
  firstRoot : D
  proof : List D

private enc_structure encEvalConsIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : EvalConsIn Param D where
  param : encParam, first : encUnary, second : encUnary, complete : encBool,
  firstRoot : encD, proof : (encList encD)

private def evalConsBranch {Param D : Type} (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (x : EvalConsIn Param D) : Option (D × D) :=
  let proof' := if x.complete && isPowerOfTwo x.first then x.firstRoot :: x.proof else x.proof
  if proof'.length = 0 then none
  else
    let c := proof'.headD x.firstRoot
    let p := (fun y : ℕ × ℕ => if y.1 % 2 = 1 then (y.1 / 2, y.2 / 2) else y)^[x.first - 1]
      (x.first - 1, x.second - 1)
    foldConsistency (byteHash H x.param) toBytes p.1 p.2 c c proof'.tail

private theorem computableInPolyTime_evalConsBranch {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime (evalConsBranch H toBytes)
      (encEvalConsIn Param encParam D encD) (encSilentOption (encProd encD encD)) := by
  have hfold := computableInPolyTime_foldConsistency (encParam := encParam) (encD := encD)
    hH hDlen htoBytes
  have hshift : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (fun x : ℕ × ℕ => if x.1 % 2 = 1 then (x.1 / 2, x.2 / 2) else x)^[p.1] (p.1, p.2))
      (encProd encUnary encUnary) (encProd encUnary encUnary) :=
    (computableInPolyTime_halveIterate (fun n => n % 2 == 1) (by realize_ppt)).of_enc_eq fun p => by
      simp only [beq_iff_eq]
  have hfoldIn : ComputableInPolyTime
      (fun x : EvalConsIn Param D =>
        let proof' :=
          if x.complete && isPowerOfTwo x.first then x.firstRoot :: x.proof else x.proof
        let c := proof'.headD x.firstRoot
        let p := (fun y : ℕ × ℕ => if y.1 % 2 = 1 then (y.1 / 2, y.2 / 2) else y)^[x.first - 1]
          (x.first - 1, x.second - 1)
        foldConsistency (byteHash H x.param) toBytes p.1 p.2 c c proof'.tail)
      (encEvalConsIn Param encParam D encD) (encSilentOption (encProd encD encD)) :=
    hfold.comp (by
      realize_ppt : ComputableInPolyTime
        (fun x : EvalConsIn Param D =>
          let proof' :=
            if x.complete && isPowerOfTwo x.first then x.firstRoot :: x.proof else x.proof
          let c := proof'.headD x.firstRoot
          let p := (fun y : ℕ × ℕ => if y.1 % 2 = 1 then (y.1 / 2, y.2 / 2) else y)^[x.first - 1]
            (x.first - 1, x.second - 1)
          (⟨x.param, p.1, p.2, c, c, proof'.tail⟩ : ConsFoldIn Param D))
        (encEvalConsIn Param encParam D encD) (encConsFoldIn Param encParam D encD))
  have hcond : ComputableInPolyTime
      (fun x : EvalConsIn Param D =>
        decide ((if x.complete && isPowerOfTwo x.first then x.firstRoot :: x.proof
          else x.proof).length = 0))
      (encEvalConsIn Param encParam D encD) encBool := by realize_ppt
  exact (hcond.ite (.const none) hfoldIn).of_enc_eq fun x => by
    simp only [evalConsBranch, decide_eq_true_eq]

private theorem computableInPolyTime_evalConsistency_struct {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes) :
    ComputableInPolyTime
      (fun x : EvalConsIn Param D =>
        evalConsistency (byteHash H x.param) toBytes x.first x.second x.complete x.firstRoot
          x.proof)
      (encEvalConsIn Param encParam D encD) (encSilentOption (encProd encD encD)) := by
  have hbranch := computableInPolyTime_evalConsBranch (encParam := encParam) (encD := encD)
    hH hDlen htoBytes
  have hcomp : ComputableInPolyTime
      (fun x : EvalConsIn Param D =>
        if x.first = 0 ∨ x.second < x.first then none
        else if x.first = x.second then
          if x.complete then
            if x.proof.length = 0 then some (x.firstRoot, x.firstRoot) else none
          else
            if x.proof.length = 1 then
              let c := x.proof.headD x.firstRoot
              some (c, c)
            else none
        else evalConsBranch H toBytes x)
      (encEvalConsIn Param encParam D encD) (encSilentOption (encProd encD encD)) := by
    realize_ppt
  refine hcomp.of_enc_eq fun x => congrArg (encSilentOption (encProd encD encD)) ?_
  unfold evalConsistency evalConsBranch
  by_cases h1 : x.first = 0 ∨ x.second < x.first
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : x.first = x.second
    · simp only [h2, ↓reduceIte]
      cases x.complete <;> rcases x.proof with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> simp
    · simp only [h2, ↓reduceIte]
      cases hpf : (if (x.complete && isPowerOfTwo x.first) = true
        then x.firstRoot :: x.proof else x.proof) <;> simp

/-- RFC 6962 consistency-subproof evaluation (`evalConsistency`) is computable in polynomial time.
-/
@[program_certificate]
theorem computableInPolyTime_evalConsistency {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    {d : γ → Param} {first second : γ → ℕ} {complete : γ → Bool}
    {firstRoot : γ → D} {proof : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hfirst : ComputableInPolyTime first encIn encUnary)
    (hsecond : ComputableInPolyTime second encIn encUnary)
    (hcomplete : ComputableInPolyTime complete encIn encBool)
    (hfirstRoot : ComputableInPolyTime firstRoot encIn encD)
    (hproof : ComputableInPolyTime proof encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => evalConsistency (byteHash H (d x)) toBytes (first x) (second x) (complete x)
        (firstRoot x) (proof x))
      encIn (encSilentOption (encProd encD encD)) :=
  (computableInPolyTime_evalConsistency_struct hH hDlen htoBytes).comp
    (encEvalConsIn_mk_polyTime Param encParam D encD hd hfirst hsecond hcomplete hfirstRoot hproof)

end Cslib.Crypto.Protocols.TLog
