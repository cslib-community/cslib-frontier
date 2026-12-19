/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.TLog.PolyTime.Core
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BinaryBitwise
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Byte Framing and Bottom-Up Collision Extraction for Internet Transparency

This module supplies shared, polynomial-time-certified primitives reused across the RFC 9162 CT v2,
RFC 9942 SCITT Merkle Mountain Range, and IETF Key Transparency protocol formalizations under
`CslibFrontier.Crypto.Protocols.Transparency`:

1. **Canonical self-delimiting natural-number byte encoding (`encNatBytes`):** unsigned base-128
   (LEB128) byte framing with continuation bit `0x80` on non-final bytes, giving prefix-free
   injectivity across all `ℕ`, single-byte encoding for values `< 128`, and a uniform
   polynomial-time certificate on unary inputs (`computableInPolyTime_encNatBytes`).
2. **Collision-pair unwrapping (`unwrapByteCollision`):** converts optional extracted byte-string
   collision pairs into bit-string pairs for `Cslib.Crypto.collisionGameFor`, with polynomial-time
   and validity-transfer lemmas.
3. **Two-proof RFC 9162 inclusion collision extraction (`extractTwoInclusionCollision`):**
   deterministically extracts an explicit hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) directly
   from any two verified `TLog.verifyInclusion` proofs opening the same `(index, size, root)` to
   distinct leaves `leaf₁ ≠ leaf₂`, without requiring access to the full log leaf list, together
   with a uniform polynomial-time certificate (`computableInPolyTime_extractTwoInclusionCollision`).

## Main definitions

* `Cslib.Crypto.Protocols.Transparency.encNatBytes`: self-delimiting base-128 byte encoding of `ℕ`.
* `Cslib.Crypto.Protocols.Transparency.unwrapByteCollision`: bit-string serializer for optional
  extracted byte-string hash collisions.
* `Cslib.Crypto.Protocols.Transparency.extractTwoInclusionCollision`: explicit deterministic
  collision extractor from two accepted RFC 9162 inclusion proofs for distinct leaves at the same
  position and root.

## Main results

* `Cslib.Crypto.Protocols.Transparency.encNatBytes_prefix_inj`,
  `Cslib.Crypto.Protocols.Transparency.encNatBytes_injective`,
  `Cslib.Crypto.Protocols.Transparency.length_encNatBytes_le`,
  `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_encNatBytes`: prefix-freeness,
  injectivity, linear length bound, and polynomial-time computability of `encNatBytes`.
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_unwrapByteCollision`,
  `Cslib.Crypto.Protocols.Transparency.isCollisionFor_unwrapByteCollision`: polynomial-time and
  `isCollisionFor` transfer lemmas for `unwrapByteCollision`.
* `Cslib.Crypto.Protocols.Transparency.extractTwoInclusionCollision_spec`,
  `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractTwoInclusionCollision`:
  soundness and uniform polynomial-time computability of `extractTwoInclusionCollision`.
-/

public section

namespace Cslib.Crypto.Protocols.Transparency

open Cslib.Crypto Cslib.Crypto.Protocols.TLog Turing.MultiTapeTM

/-! ### Canonical self-delimiting base-128 (`LEB128`) byte encoding for `ℕ` -/

private def encNatBytesAux : ℕ → ℕ → List UInt8
  | 0, _ => []
  | fuel + 1, k =>
    if k < 128 then [UInt8.ofNat k]
    else UInt8.ofNat (k % 128 + 128) :: encNatBytesAux fuel (k / 128)

private theorem encNatBytesAux_eq_of_le :
    ∀ (f₁ f₂ k : ℕ), k < f₁ → k < f₂ → encNatBytesAux f₁ k = encNatBytesAux f₂ k
  | 0, _, _, h₁, _ => by omega
  | _, 0, _, _, h₂ => by omega
  | f₁ + 1, f₂ + 1, k, h₁, h₂ => by
    unfold encNatBytesAux
    split_ifs with hlt
    · rfl
    · congr 1
      exact encNatBytesAux_eq_of_le f₁ f₂ (k / 128) (by omega) (by omega)

/-- Canonical self-delimiting unsigned base-128 (LEB128) byte encoding of `k : ℕ`: every
continuation byte sets bit 7 (`≥ 128`), and the final byte clears bit 7 (`< 128`). For `k < 128`,
this emits the single byte `[UInt8.ofNat k]`. -/
@[expose] def encNatBytes (k : ℕ) : List UInt8 :=
  Nat.rec (motive := fun _ => ℕ → List UInt8)
    (fun _ => [])
    (fun _ ih m =>
      if m < 128 then [UInt8.ofNat m]
      else UInt8.ofNat (m % 128 + 128) :: ih (m / 128))
    (k + 1) k

private theorem encNatBytes_eq_aux (k : ℕ) : encNatBytes k = encNatBytesAux (k + 1) k := by
  suffices h : ∀ f m,
      Nat.rec (motive := fun _ => ℕ → List UInt8)
        (fun _ => [])
        (fun _ ih m =>
          if m < 128 then [UInt8.ofNat m]
          else UInt8.ofNat (m % 128 + 128) :: ih (m / 128))
        f m = encNatBytesAux f m from h (k + 1) k
  intro f
  induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro m
    change (if m < 128 then _ else _) = _
    rw [encNatBytesAux]
    split_ifs
    · rfl
    · simp only [ih]

/-- For `k < 128`, `encNatBytes k` is the single byte `[UInt8.ofNat k]`. -/
@[simp, scoped grind =]
theorem encNatBytes_of_lt {k : ℕ} (h : k < 128) : encNatBytes k = [UInt8.ofNat k] := by
  rw [encNatBytes_eq_aux, encNatBytesAux, ite_eq_left h]

/-- `encNatBytes 0 = [0x00]`. -/
@[simp, scoped grind =]
theorem encNatBytes_zero : encNatBytes 0 = [0x00] := rfl

/-- Recursive unfolding of `encNatBytes k` for `128 ≤ k`. -/
theorem encNatBytes_of_ge {k : ℕ} (h : 128 ≤ k) :
    encNatBytes k = UInt8.ofNat (k % 128 + 128) :: encNatBytes (k / 128) := by
  have hnot : ¬ k < 128 := by omega
  rw [encNatBytes_eq_aux, encNatBytes_eq_aux, encNatBytesAux, ite_eq_right hnot]
  congr 1
  exact encNatBytesAux_eq_of_le k (k / 128 + 1) (k / 128) (by omega) (by omega)

/-- `encNatBytes k` is never empty. -/
theorem encNatBytes_ne_nil (k : ℕ) : encNatBytes k ≠ [] := by
  by_cases h : k < 128
  · simp [encNatBytes_of_lt h]
  · rw [encNatBytes_of_ge (by omega)]
    exact List.cons_ne_nil _ _

/-- Linear byte-length bound `(encNatBytes k).length ≤ k + 1`. -/
theorem length_encNatBytes_le (k : ℕ) : (encNatBytes k).length ≤ k + 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k < 128
    · rw [encNatBytes_of_lt h]
      simp
    · rw [encNatBytes_of_ge (by omega), List.length_cons]
      have hrec := ih (k / 128) (by omega)
      omega

scoped grind_pattern length_encNatBytes_le => encNatBytes k

/-- Prefix-freeness of `encNatBytes`: if `encNatBytes a ++ r₁ = encNatBytes b ++ r₂`, then
`a = b` and `r₁ = r₂`. -/
theorem encNatBytes_prefix_inj {a b : ℕ} {r₁ r₂ : List UInt8}
    (h : encNatBytes a ++ r₁ = encNatBytes b ++ r₂) : a = b ∧ r₁ = r₂ := by
  have hbyte : ∀ m < 256, (UInt8.ofNat m).toNat = m := fun m hm => by
    change m % 256 = m
    exact Nat.mod_eq_of_lt hm
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a < 128 <;> by_cases hb : b < 128
    · rw [encNatBytes_of_lt ha, encNatBytes_of_lt hb] at h
      simp only [List.singleton_append, List.cons.injEq] at h
      have hval := congrArg UInt8.toNat h.1
      rw [hbyte a (by omega), hbyte b (by omega)] at hval
      exact ⟨hval, h.2⟩
    · rw [encNatBytes_of_lt ha, encNatBytes_of_ge (k := b) (by omega)] at h
      simp only [List.cons_append, List.cons.injEq] at h
      have hval := congrArg UInt8.toNat h.1
      rw [hbyte a (by omega), hbyte (b % 128 + 128) (by omega)] at hval
      omega
    · rw [encNatBytes_of_ge (k := a) (by omega), encNatBytes_of_lt hb] at h
      simp only [List.cons_append, List.cons.injEq] at h
      have hval := congrArg UInt8.toNat h.1
      rw [hbyte (a % 128 + 128) (by omega), hbyte b (by omega)] at hval
      omega
    · rw [encNatBytes_of_ge (k := a) (by omega), encNatBytes_of_ge (k := b) (by omega)] at h
      simp only [List.cons_append, List.cons.injEq] at h
      have hval := congrArg UInt8.toNat h.1
      rw [hbyte (a % 128 + 128) (by omega), hbyte (b % 128 + 128) (by omega)] at hval
      obtain ⟨hdiv, hr⟩ := ih (a / 128) (by omega) h.2
      exact ⟨by omega, hr⟩

/-- `encNatBytes` is injective on `ℕ`. -/
theorem encNatBytes_injective : Function.Injective encNatBytes := fun _ _ h =>
  (encNatBytes_prefix_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

private structure NatBytesState where
  rem : ℕ
  done : Bool
  out : List UInt8

private enc_structure encNatBytesState : NatBytesState where
  rem : encUnary, done : encBool, out : encUInt8List

private def natBytesStep (s : NatBytesState) : NatBytesState :=
  if s.done then s
  else if s.rem < 128 then ⟨0, true, s.out ++ [UInt8.ofNat s.rem]⟩
  else ⟨s.rem / 128, false, s.out ++ [UInt8.ofNat (s.rem % 128 + 128)]⟩

private theorem natBytesStep_iterate_done (f : ℕ) (s : NatBytesState) (h : s.done = true) :
    natBytesStep^[f] s = s :=
  Function.iterate_fixed (by simp [natBytesStep, h]) f

private theorem natBytesStep_iterate_eq :
    ∀ (f k : ℕ) (acc : List UInt8), k < f →
      (natBytesStep^[f] ⟨k, false, acc⟩).out = acc ++ encNatBytesAux f k
  | 0, _, _, h => by omega
  | f + 1, k, acc, h => by
    rw [Function.iterate_succ_apply, natBytesStep, encNatBytesAux]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : k < 128
    · rw [ite_eq_left hlt, ite_eq_left hlt, natBytesStep_iterate_done f _ rfl]
    · rw [ite_eq_right hlt, ite_eq_right hlt,
        natBytesStep_iterate_eq f (k / 128) (acc ++ [UInt8.ofNat (k % 128 + 128)]) (by omega),
        List.append_assoc, List.singleton_append]

private theorem computableInPolyTime_natBytesStep :
    ComputableInPolyTime natBytesStep encNatBytesState encNatBytesState := by
  have hunaryToNat : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInDegree.unaryToNat.computableInPolyTime
  have hofNat1 : ComputableInPolyTime (fun s : NatBytesState => UInt8.ofNat s.rem)
      encNatBytesState encUInt8 :=
    ComputableInPolyTime.uint8_ofNat' (hunaryToNat.comp (by realize_ppt))
  have hofNat2 : ComputableInPolyTime (fun s : NatBytesState => UInt8.ofNat (s.rem % 128 + 128))
      encNatBytesState encUInt8 :=
    ComputableInPolyTime.uint8_ofNat' (hunaryToNat.comp (by realize_ppt))
  have hsingle1 : ComputableInPolyTime (fun s : NatBytesState => [UInt8.ofNat s.rem])
      encNatBytesState encUInt8List :=
    ComputableInPolyTime.uint8List_cons' hofNat1 (.const [])
  have hsingle2 : ComputableInPolyTime
      (fun s : NatBytesState => [UInt8.ofNat (s.rem % 128 + 128)])
      encNatBytesState encUInt8List :=
    ComputableInPolyTime.uint8List_cons' hofNat2 (.const [])
  have happ1 : ComputableInPolyTime (fun s : NatBytesState => s.out ++ [UInt8.ofNat s.rem])
      encNatBytesState encUInt8List :=
    ComputableInPolyTime.uint8List_append' (by realize_ppt) hsingle1
  have happ2 : ComputableInPolyTime
      (fun s : NatBytesState => s.out ++ [UInt8.ofNat (s.rem % 128 + 128)])
      encNatBytesState encUInt8List :=
    ComputableInPolyTime.uint8List_append' (by realize_ppt) hsingle2
  realize_ppt [natBytesStep]

/-- `encNatBytes` is computable in polynomial time on unary natural numbers. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_encNatBytes :
    ComputableInPolyTime encNatBytes encUnary encUInt8List := by
  have hiter := (ComputableInPolyTime.iterate_spec
    (encIn := encUnary) (encState := encNatBytesState)
    (count := fun n => n + 1) (init := fun n => ⟨n, false, []⟩) (step := natBytesStep)
    (by realize_ppt) (by realize_ppt) computableInPolyTime_natBytesStep
    (fun n i s => s.rem ≤ n ∧ s.out.length ≤ i)
    (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun n i s _ hinv => by
      unfold natBytesStep
      split_ifs
      · exact ⟨hinv.1, by omega⟩
      · exact ⟨Nat.zero_le _, by simp; omega⟩
      · exact ⟨(Nat.div_le_self _ _).trans hinv.1, by simp; omega⟩)
    (size := fun n => 2 * n + 8 * (n + 1) + 20) (by growth_poly)
    (fun n i s hi hinv => by
      simp only [encNatBytesState_apply, length_encProd, encUnary_apply, encBool_apply,
        List.length_replicate, List.length_singleton, length_encUInt8List]
      omega)).1
  have hout : ComputableInPolyTime (fun n : ℕ => (natBytesStep^[n + 1] ⟨n, false, []⟩).out)
      encUnary encUInt8List :=
    (encNatBytesState_out_polyTime .id').comp hiter
  exact hout.of_enc_eq fun n => by
    rw [natBytesStep_iterate_eq (n + 1) n [] (Nat.lt_succ_self n), List.nil_append,
      ← encNatBytes_eq_aux]

/-! ### Shared collision-pair unwrapping -/

/-- Serialize an optional extracted byte-string hash collision `(u, v)` into a bit-string pair for
`Cslib.Crypto.collisionGameFor` (`none ↦ ([], [])`). -/
@[expose] def unwrapByteCollision (opt : Option (List UInt8 × List UInt8)) :
    List Bool × List Bool :=
  Prod.map encUInt8List encUInt8List (opt.getD ([], []))

/-- `unwrapByteCollision` is computable in polynomial time from `encByteCollisionOption` to
`encProd encBits encBits`. -/
@[program_certificate]
theorem computableInPolyTime_unwrapByteCollision :
    ComputableInPolyTime unwrapByteCollision encByteCollisionOption (encProd encBits encBits) := by
  have _ : ComputableInPolyTime (fun xs : List UInt8 => encUInt8List xs) encUInt8List encBits :=
    ComputableInPolyTime.encoding_comp .id'
  have hopt : ComputableInPolyTime
      (fun opt : Option (List UInt8 × List UInt8) =>
        opt.elim ([], []) fun uv => (encUInt8List uv.1, encUInt8List uv.2))
      encByteCollisionOption (encProd encBits encBits) := by
    realize_ppt
  exact hopt.of_enc_eq fun opt => by
    cases opt <;> simp [unwrapByteCollision, encUInt8List_nil]

/-- Any extracted valid byte collision `(u, v)` (`u ≠ v ∧ byteHash H d u = byteHash H d v`) passes
`isCollisionFor H valid n d` after serialization via `unwrapByteCollision`. -/
theorem isCollisionFor_unwrapByteCollision {Param D : Type} [DecidableEq D]
    {H : Param → List Bool → D} {valid : ℕ → Param → List Bool → Bool}
    {n : ℕ} {d : Param} {opt : Option (List UInt8 × List UInt8)}
    (hvalid : ∀ xs : List UInt8, valid n d (encUInt8List xs) = true)
    (hex : ∃ u v, opt = some (u, v) ∧ u ≠ v ∧ byteHash H d u = byteHash H d v) :
    isCollisionFor (Digest := fun _ => D) H valid n d
      (unwrapByteCollision opt).1 (unwrapByteCollision opt).2 = true := by
  obtain ⟨u, v, rfl, hne, heq⟩ := hex
  rw [isCollisionFor_eq_true_iff]
  exact ⟨hvalid u, hvalid v, encUInt8List.injective.ne hne, heq⟩

/-! ### Direct two-proof RFC 9162 inclusion collision extraction -/

private structure TwoIncState (D : Type) where
  fn : ℕ
  sn : ℕ
  d₁ : D
  d₂ : D
  found : Option (List UInt8 × List UInt8)

private enc_structure encTwoIncState (D : Type) (encD : D ↪ List Bool) : TwoIncState D where
  fn : encUnary, sn : encUnary, d₁ : encD, d₂ : encD, found : encByteCollisionOption

private def twoIncStep {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (st : TwoIncState D) (ps : D × D) : TwoIncState D :=
  match st.found with
  | some col => { st with found := some col }
  | none =>
    if st.sn = 0 then st
    else if st.fn % 2 = 1 ∨ st.fn = st.sn then
      let q := (fun x : ℕ × ℕ =>
        if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[st.fn] (st.fn, st.sn)
      let u₁ := nodeHashInput toBytes ps.1 st.d₁
      let u₂ := nodeHashInput toBytes ps.2 st.d₂
      let n₁ := H u₁
      let n₂ := H u₂
      let col := if u₁ ≠ u₂ ∧ n₁ = n₂ then some (u₁, u₂) else none
      ⟨q.1 / 2, q.2 / 2, n₁, n₂, col⟩
    else
      let u₁ := nodeHashInput toBytes st.d₁ ps.1
      let u₂ := nodeHashInput toBytes st.d₂ ps.2
      let n₁ := H u₁
      let n₂ := H u₂
      let col := if u₁ ≠ u₂ ∧ n₁ = n₂ then some (u₁, u₂) else none
      ⟨st.fn / 2, st.sn / 2, n₁, n₂, col⟩

/-- Deterministically extract an explicit hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) directly
from two RFC 9162 inclusion proofs `proof₁`, `proof₂` opening the same `(index, size, root)` to
distinct leaves `leaf₁ ≠ leaf₂`, without requiring the underlying leaf list. -/
def extractTwoInclusionCollision {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (index size : ℕ) (leaf₁ leaf₂ : List UInt8)
    (proof₁ proof₂ : List D) : Option (List UInt8 × List UInt8) :=
  let u₁ := leafHashInput leaf₁
  let u₂ := leafHashInput leaf₂
  let d₁ := H u₁
  let d₂ := H u₂
  let initFound := if u₁ ≠ u₂ ∧ d₁ = d₂ then some (u₁, u₂) else none
  let init : TwoIncState D := ⟨index, size - 1, d₁, d₂, initFound⟩
  ((proof₁.zip proof₂).foldl (twoIncStep H toBytes) init).found

private theorem foldl_twoIncStep_found_some {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (pairs : List (D × D)) (st : TwoIncState D)
    {col : List UInt8 × List UInt8} (h : st.found = some col) :
    (pairs.foldl (twoIncStep H toBytes) st).found = some col := by
  induction pairs generalizing st with
  | nil => exact h
  | cons p rest ih =>
    simp only [List.foldl_cons, twoIncStep, h]
    exact ih _ rfl

private theorem foldl_twoIncStep_spec {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes) :
    ∀ (p₁ p₂ : List D) (fn sn : ℕ) (d₁ d₂ r : D),
      (∃ w₁, d₁ = H w₁) → (∃ w₂, d₂ = H w₂) → d₁ ≠ d₂ →
      foldInclusion H toBytes fn sn d₁ p₁ = some r →
      foldInclusion H toBytes fn sn d₂ p₂ = some r →
      ∃ u v, ((p₁.zip p₂).foldl (twoIncStep H toBytes) ⟨fn, sn, d₁, d₂, none⟩).found =
          some (u, v) ∧ u ≠ v ∧ H u = H v
  | [], [], fn, sn, d₁, d₂, r, _, _, hne, h1, h2 => by
    simp only [foldInclusion] at h1 h2
    split_ifs at h1 h2
    cases h1; cases h2
    exact absurd rfl hne
  | [], _ :: _, fn, sn, _, _, _, _, _, _, h1, h2 => by
    simp only [foldInclusion] at h1 h2
    split_ifs at h1 h2
  | _ :: _, [], fn, sn, _, _, _, _, _, _, h1, h2 => by
    simp only [foldInclusion] at h1 h2
    split_ifs at h1 h2
  | s₁ :: t₁, s₂ :: t₂, fn, sn, d₁, d₂, r, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, hne, h1, h2 => by
    simp only [foldInclusion] at h1 h2
    by_cases hsn : sn = 0
    · simp [hsn] at h1
    · simp only [List.zip_cons_cons, List.foldl_cons, twoIncStep, hsn, ↓reduceIte]
      set u₁ := if fn % 2 = 1 ∨ fn = sn then nodeHashInput toBytes s₁ d₁
                else nodeHashInput toBytes d₁ s₁
      set u₂ := if fn % 2 = 1 ∨ fn = sn then nodeHashInput toBytes s₂ d₂
                else nodeHashInput toBytes d₂ s₂
      have hu_ne : u₁ ≠ u₂ := by
        by_cases hcond : fn % 2 = 1 ∨ fn = sn
        · simp only [u₁, u₂, hcond, ↓reduceIte]
          exact fun heq => hne (hpair.nodeHashInput_inj
            (Or.inr ⟨⟨w₁, congrArg (List.length ∘ toBytes) hw₁⟩,
              ⟨w₂, congrArg (List.length ∘ toBytes) hw₂⟩⟩) heq).2
        · simp only [u₁, u₂, hcond, ↓reduceIte]
          exact fun heq => hne (hpair.nodeHashInput_inj
            (Or.inl ⟨⟨w₁, congrArg (List.length ∘ toBytes) hw₁⟩,
              ⟨w₂, congrArg (List.length ∘ toBytes) hw₂⟩⟩) heq).1
      set q := (fun x : ℕ × ℕ =>
        if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[fn] (fn, sn)
      set fn' := if fn % 2 = 1 ∨ fn = sn then q.1 / 2 else fn / 2
      set sn' := if fn % 2 = 1 ∨ fn = sn then q.2 / 2 else sn / 2
      have h1' : foldInclusion H toBytes fn' sn' (H u₁) t₁ = some r := by
        by_cases hcond : fn % 2 = 1 ∨ fn = sn <;>
          simpa only [u₁, fn', sn', q, hsn, hcond, ↓reduceIte, nodeHash] using h1
      have h2' : foldInclusion H toBytes fn' sn' (H u₂) t₂ = some r := by
        by_cases hcond : fn % 2 = 1 ∨ fn = sn <;>
          simpa only [u₂, fn', sn', q, hsn, hcond, ↓reduceIte, nodeHash] using h2
      have hstep_eq :
          ((t₁.zip t₂).foldl (twoIncStep H toBytes)
            (if fn % 2 = 1 ∨ fn = sn then
              let n₁ := H (nodeHashInput toBytes s₁ d₁)
              let n₂ := H (nodeHashInput toBytes s₂ d₂)
              ⟨q.1 / 2, q.2 / 2, n₁, n₂,
                if nodeHashInput toBytes s₁ d₁ ≠ nodeHashInput toBytes s₂ d₂ ∧ n₁ = n₂ then
                  some (nodeHashInput toBytes s₁ d₁, nodeHashInput toBytes s₂ d₂) else none⟩
            else
              let n₁ := H (nodeHashInput toBytes d₁ s₁)
              let n₂ := H (nodeHashInput toBytes d₂ s₂)
              ⟨fn / 2, sn / 2, n₁, n₂,
                if nodeHashInput toBytes d₁ s₁ ≠ nodeHashInput toBytes d₂ s₂ ∧ n₁ = n₂ then
                  some (nodeHashInput toBytes d₁ s₁, nodeHashInput toBytes d₂ s₂)
                else none⟩)).found =
          ((t₁.zip t₂).foldl (twoIncStep H toBytes)
            ⟨fn', sn', H u₁, H u₂,
              if u₁ ≠ u₂ ∧ H u₁ = H u₂ then some (u₁, u₂) else none⟩).found := by
        by_cases hcond : fn % 2 = 1 ∨ fn = sn <;> simp only [u₁, u₂, fn', sn', hcond, ↓reduceIte]
      rw [hstep_eq]
      by_cases hH : H u₁ = H u₂
      · refine ⟨u₁, u₂, ?_, hu_ne, hH⟩
        exact foldl_twoIncStep_found_some H toBytes (t₁.zip t₂) _ (by simp [hu_ne, hH])
      · have hnone : (if u₁ ≠ u₂ ∧ H u₁ = H u₂ then some (u₁, u₂) else none) = none := by
          simp [hH]
        rw [hnone]
        exact foldl_twoIncStep_spec hpair t₁ t₂ fn' sn' (H u₁) (H u₂) r ⟨_, rfl⟩ ⟨_, rfl⟩ hH h1' h2'

/-- **Soundness of two-proof RFC 9162 inclusion collision extraction**: whenever two inclusion
proofs open the same `(index, size, root)` to distinct leaves `leaf₁ ≠ leaf₂`,
`extractTwoInclusionCollision` explicitly constructs an `H`-collision `(u, v)`. -/
theorem extractTwoInclusionCollision_spec {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {index size : ℕ} {leaf₁ leaf₂ : List UInt8} {proof₁ proof₂ : List D} {root : D}
    (hne : leaf₁ ≠ leaf₂)
    (h1 : verifyInclusion H toBytes index size leaf₁ proof₁ root = true)
    (h2 : verifyInclusion H toBytes index size leaf₂ proof₂ root = true) :
    ∃ u v, extractTwoInclusionCollision H toBytes index size leaf₁ leaf₂ proof₁ proof₂ =
        some (u, v) ∧ u ≠ v ∧ H u = H v := by
  unfold verifyInclusion at h1 h2
  by_cases hle : size ≤ index
  · simp [hle] at h1
  · simp only [hle, ↓reduceIte, beq_iff_eq] at h1 h2
    have hu_ne : leafHashInput leaf₁ ≠ leafHashInput leaf₂ := leafHashInput_injective.ne hne
    unfold extractTwoInclusionCollision
    dsimp only
    by_cases hH : leafHash H leaf₁ = leafHash H leaf₂
    · refine ⟨leafHashInput leaf₁, leafHashInput leaf₂, ?_, hu_ne, hH⟩
      have hHeq : H (leafHashInput leaf₁) = H (leafHashInput leaf₂) := hH
      exact foldl_twoIncStep_found_some H toBytes (proof₁.zip proof₂) _ (by simp [hu_ne, hHeq])
    · have hnone : (if leafHashInput leaf₁ ≠ leafHashInput leaf₂ ∧
          H (leafHashInput leaf₁) = H (leafHashInput leaf₂) then
          some (leafHashInput leaf₁, leafHashInput leaf₂) else none) = none := by
        simp only [leafHash] at hH
        simp [hH]
      rw [hnone]
      exact foldl_twoIncStep_spec hpair proof₁ proof₂ index (size - 1) _ _ root
        ⟨_, rfl⟩ ⟨_, rfl⟩ hH h1 h2

private theorem computableInPolyTime_shiftTrailingZeros :
    ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (fun x : ℕ × ℕ =>
          if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[p.1] (p.1, p.2))
      (encProd encUnary encUnary) (encProd encUnary encUnary) := by
  refine (ComputableInPolyTime.iterate_spec
    (encIn := encProd encUnary encUnary) (encState := encProd encUnary encUnary)
    (count := fun p => p.1) (init := fun p => p)
    (step := fun x => if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)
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

private theorem shiftTrailingZeros_le (k fn sn : ℕ) :
    ((fun x : ℕ × ℕ =>
      if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[k] (fn, sn)).1 ≤ fn ∧
    ((fun x : ℕ × ℕ =>
      if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[k] (fn, sn)).2 ≤ sn := by
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    split_ifs
    · exact ⟨(Nat.div_le_self _ _).trans ih.1, (Nat.div_le_self _ _).trans ih.2⟩
    · exact ih

private structure TwoIncIn (Param D : Type) where
  param : Param
  index : ℕ
  size : ℕ
  leaf₁ : List UInt8
  leaf₂ : List UInt8
  proof₁ : List D
  proof₂ : List D

private enc_structure encTwoIncIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : TwoIncIn Param D where
  param : encParam, index : encUnary, size : encUnary,
  leaf₁ : encUInt8List, leaf₂ : encUInt8List, proof₁ : (encList encD), proof₂ : (encList encD)

private theorem computableInPolyTime_twoIncStep {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : (Param × TwoIncState D) × (D × D) =>
        twoIncStep (byteHash H q.1.1) toBytes q.1.2 q.2)
      (encProd (encProd encParam (encTwoIncState D encD)) (encProd encD encD))
      (encTwoIncState D encD) := by
  let encS := encProd (encProd encParam (encTwoIncState D encD)) (encProd encD encD)
  have hpairN : ∀ {a b : ((Param × TwoIncState D) × (D × D)) → D},
      ComputableInPolyTime a encS encD → ComputableInPolyTime b encS encD →
      ComputableInPolyTime (fun q => nodeHashInput toBytes (a q) (b q)) encS encUInt8List ∧
      ComputableInPolyTime (fun q => byteHash H q.1.1 (nodeHashInput toBytes (a q) (b q)))
        encS encD := fun ha hb =>
    let hu := computableInPolyTime_nodeHashInput htoBytes ha hb
    ⟨hu, computableInPolyTime_byteHash hH (d := fun q => q.1.1) (by realize_ppt) hu⟩
  have ⟨_, _⟩ := hpairN (a := fun q => q.2.1) (b := fun q => q.1.2.d₁)
    (by realize_ppt) (by realize_ppt)
  have ⟨_, _⟩ := hpairN (a := fun q => q.2.2) (b := fun q => q.1.2.d₂)
    (by realize_ppt) (by realize_ppt)
  have ⟨_, _⟩ := hpairN (a := fun q => q.1.2.d₁) (b := fun q => q.2.1)
    (by realize_ppt) (by realize_ppt)
  have ⟨_, _⟩ := hpairN (a := fun q => q.1.2.d₂) (b := fun q => q.2.2)
    (by realize_ppt) (by realize_ppt)
  have _ := computableInPolyTime_shiftTrailingZeros
  realize_ppt [twoIncStep]

private theorem twoIncStep_inv {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly qBytes : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hqBytes : ∀ y : D, (encUInt8List (toBytes y)).length ≤ qBytes.eval (encD y).length)
    (x : TwoIncIn Param D) (st : TwoIncState D) (ps : D × D) (hmem : ps ∈ x.proof₁.zip x.proof₂)
    (hinv : st.fn ≤ x.index ∧ st.sn ≤ x.size ∧
      (encD st.d₁).length ≤ max (poly.eval (encParam x.param).length)
        ((encList encD x.proof₁).length + (encList encD x.proof₂).length) ∧
      (encD st.d₂).length ≤ max (poly.eval (encParam x.param).length)
        ((encList encD x.proof₁).length + (encList encD x.proof₂).length) ∧
      match st.found with
      | none => True
      | some (u, v) =>
        (encUInt8List u).length ≤ 2 * qBytes.eval (max (poly.eval (encParam x.param).length)
          ((encList encD x.proof₁).length + (encList encD x.proof₂).length)) +
          (encUInt8List x.leaf₁).length + (encUInt8List x.leaf₂).length + 16 ∧
        (encUInt8List v).length ≤ 2 * qBytes.eval (max (poly.eval (encParam x.param).length)
          ((encList encD x.proof₁).length + (encList encD x.proof₂).length)) +
          (encUInt8List x.leaf₁).length + (encUInt8List x.leaf₂).length + 16) :
    let st' := twoIncStep (byteHash H x.param) toBytes st ps
    st'.fn ≤ x.index ∧ st'.sn ≤ x.size ∧
      (encD st'.d₁).length ≤ max (poly.eval (encParam x.param).length)
        ((encList encD x.proof₁).length + (encList encD x.proof₂).length) ∧
      (encD st'.d₂).length ≤ max (poly.eval (encParam x.param).length)
        ((encList encD x.proof₁).length + (encList encD x.proof₂).length) ∧
      match st'.found with
      | none => True
      | some (u, v) =>
        (encUInt8List u).length ≤ 2 * qBytes.eval (max (poly.eval (encParam x.param).length)
          ((encList encD x.proof₁).length + (encList encD x.proof₂).length)) +
          (encUInt8List x.leaf₁).length + (encUInt8List x.leaf₂).length + 16 ∧
        (encUInt8List v).length ≤ 2 * qBytes.eval (max (poly.eval (encParam x.param).length)
          ((encList encD x.proof₁).length + (encList encD x.proof₂).length)) +
          (encUInt8List x.leaf₁).length + (encUInt8List x.leaf₂).length + 16 := by
  have hps1 : (encD ps.1).length ≤ max (poly.eval (encParam x.param).length)
      ((encList encD x.proof₁).length + (encList encD x.proof₂).length) :=
    (SizedListEncoding.length_elem_le (encL := encList encD) x.proof₁ ps.1
      (List.of_mem_zip hmem).1).trans (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
  have hps2 : (encD ps.2).length ≤ max (poly.eval (encParam x.param).length)
      ((encList encD x.proof₁).length + (encList encD x.proof₂).length) :=
    (SizedListEncoding.length_elem_le (encL := encList encD) x.proof₂ ps.2
      (List.of_mem_zip hmem).2).trans (le_trans (Nat.le_add_left _ _) (le_max_right _ _))
  dsimp only
  unfold twoIncStep
  cases hfd : st.found with
  | some col => simpa [hfd] using hinv
  | none =>
    dsimp only
    by_cases hsn : st.sn = 0
    · rw [ite_eq_left hsn]
      simpa [hfd] using hinv
    · rw [ite_eq_right hsn]
      by_cases hcond : st.fn % 2 = 1 ∨ st.fn = st.sn
      · rw [ite_eq_left hcond]
        dsimp only
        have hsh := shiftTrailingZeros_le st.fn st.fn st.sn
        refine ⟨(Nat.div_le_self _ _).trans (hsh.1.trans hinv.1),
          (Nat.div_le_self _ _).trans (hsh.2.trans hinv.2.1),
          (hpoly x.param _).trans (le_max_left _ _),
          (hpoly x.param _).trans (le_max_left _ _), ?_⟩
        split_ifs
        · have h1 := (hqBytes ps.1).trans (Polynomial.eval_mono qBytes hps1)
          have h2 := (hqBytes st.d₁).trans (Polynomial.eval_mono qBytes hinv.2.2.1)
          have h3 := (hqBytes ps.2).trans (Polynomial.eval_mono qBytes hps2)
          have h4 := (hqBytes st.d₂).trans (Polynomial.eval_mono qBytes hinv.2.2.2.1)
          simp only [nodeHashInput, encUInt8List_cons, encUInt8List_append,
            List.length_append, length_encUInt8]
          omega
        · trivial
      · rw [ite_eq_right hcond]
        dsimp only
        refine ⟨(Nat.div_le_self _ _).trans hinv.1,
          (Nat.div_le_self _ _).trans hinv.2.1,
          (hpoly x.param _).trans (le_max_left _ _),
          (hpoly x.param _).trans (le_max_left _ _), ?_⟩
        split_ifs
        · have h1 := (hqBytes st.d₁).trans (Polynomial.eval_mono qBytes hinv.2.2.1)
          have h2 := (hqBytes ps.1).trans (Polynomial.eval_mono qBytes hps1)
          have h3 := (hqBytes st.d₂).trans (Polynomial.eval_mono qBytes hinv.2.2.2.1)
          have h4 := (hqBytes ps.2).trans (Polynomial.eval_mono qBytes hps2)
          simp only [nodeHashInput, encUInt8List_cons, encUInt8List_append,
            List.length_append, length_encUInt8]
          omega
        · trivial

private theorem computableInPolyTime_extractTwoInclusionCollision_in
    {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : TwoIncIn Param D =>
        extractTwoInclusionCollision (byteHash H x.param) toBytes
          x.index x.size x.leaf₁ x.leaf₂ x.proof₁ x.proof₂)
      (encTwoIncIn Param encParam D encD) encByteCollisionOption := by
  obtain ⟨poly, hpoly⟩ := hDlen
  obtain ⟨qBytes, hqBytes⟩ := htoBytes.polyBounded_length.exists_polynomial
  let B := fun x : TwoIncIn Param D =>
    max (poly.eval (encParam x.param).length)
      ((encList encD x.proof₁).length + (encList encD x.proof₂).length)
  let U := fun x : TwoIncIn Param D =>
    2 * qBytes.eval (B x) + (encUInt8List x.leaf₁).length + (encUInt8List x.leaf₂).length + 16
  have hinit : ComputableInPolyTime
      (fun x : TwoIncIn Param D =>
        let u₁ := leafHashInput x.leaf₁
        let u₂ := leafHashInput x.leaf₂
        let d₁ := byteHash H x.param u₁
        let d₂ := byteHash H x.param u₂
        ({ fn := x.index, sn := x.size - 1, d₁, d₂,
           found := if u₁ ≠ u₂ ∧ d₁ = d₂ then some (u₁, u₂) else none } : TwoIncState D))
      (encTwoIncIn Param encParam D encD) (encTwoIncState D encD) := by
    have _ : ComputableInPolyTime (fun x : TwoIncIn Param D => leafHashInput x.leaf₁)
        (encTwoIncIn Param encParam D encD) encUInt8List :=
      computableInPolyTime_leafHashInput (by realize_ppt)
    have _ : ComputableInPolyTime (fun x : TwoIncIn Param D => leafHashInput x.leaf₂)
        (encTwoIncIn Param encParam D encD) encUInt8List :=
      computableInPolyTime_leafHashInput (by realize_ppt)
    have _ : ComputableInPolyTime
        (fun x : TwoIncIn Param D => byteHash H x.param (leafHashInput x.leaf₁))
        (encTwoIncIn Param encParam D encD) encD :=
      computableInPolyTime_byteHash hH (by realize_ppt) (by realize_ppt)
    have _ : ComputableInPolyTime
        (fun x : TwoIncIn Param D => byteHash H x.param (leafHashInput x.leaf₂))
        (encTwoIncIn Param encParam D encD) encD :=
      computableInPolyTime_byteHash hH (by realize_ppt) (by realize_ppt)
    realize_ppt
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encIn := encTwoIncIn Param encParam D encD) (encA := encProd encD encD)
    (encL := encList (encProd encD encD)) (encP := encParam) (encB := encTwoIncState D encD)
    (par := fun x => x.param) (list := fun x => x.proof₁.zip x.proof₂)
    (init := fun x =>
      let u₁ := leafHashInput x.leaf₁
      let u₂ := leafHashInput x.leaf₂
      let d₁ := byteHash H x.param u₁
      let d₂ := byteHash H x.param u₂
      ⟨x.index, x.size - 1, d₁, d₂, if u₁ ≠ u₂ ∧ d₁ = d₂ then some (u₁, u₂) else none⟩)
    (step := fun d st ps => twoIncStep (byteHash H d) toBytes st ps)
    (by realize_ppt) (by realize_ppt) hinit (computableInPolyTime_twoIncStep hH htoBytes)
    (fun x st => st.fn ≤ x.index ∧ st.sn ≤ x.size ∧
      (encD st.d₁).length ≤ B x ∧ (encD st.d₂).length ≤ B x ∧
      match st.found with
      | none => True
      | some (u, v) => (encUInt8List u).length ≤ U x ∧ (encUInt8List v).length ≤ U x)
    (fun x => by
      refine ⟨le_rfl, Nat.sub_le _ _, (hpoly x.param _).trans (le_max_left _ _),
        (hpoly x.param _).trans (le_max_left _ _), ?_⟩
      dsimp only
      split_ifs
      · simp only [U, leafHashInput, encUInt8List_cons, List.length_append, length_encUInt8]
        omega
      · trivial)
    (fun x st ps hmem hinv => twoIncStep_inv hpoly hqBytes x st ps hmem hinv)
    (size := fun x => 2 * x.index + 2 * x.size + 4 * B x + 3 * U x + 32)
    (by
      let encI := encTwoIncIn Param encParam D encD
      have hp1 : PolyBounded (fun x => (encI x).length)
          (fun x => (encList encD x.proof₁).length) :=
        (encTwoIncIn_proof₁_polyTime Param encParam D encD .id').polyBounded_length
      have hp2 : PolyBounded (fun x => (encI x).length)
          (fun x => (encList encD x.proof₂).length) :=
        (encTwoIncIn_proof₂_polyTime Param encParam D encD .id').polyBounded_length
      have hl1 : PolyBounded (fun x => (encI x).length)
          (fun x => (encUInt8List x.leaf₁).length) :=
        (encTwoIncIn_leaf₁_polyTime Param encParam D encD .id').polyBounded_length
      have hl2 : PolyBounded (fun x => (encI x).length)
          (fun x => (encUInt8List x.leaf₂).length) :=
        (encTwoIncIn_leaf₂_polyTime Param encParam D encD .id').polyBounded_length
      have hpolyB : PolyBounded (fun x => (encI x).length)
          (fun x => poly.eval (encParam x.param).length) :=
        PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval poly)
          (encTwoIncIn_param_polyTime Param encParam D encD .id').polyBounded_length
      have hB : PolyBounded (fun x => (encI x).length) B := by
        dsimp only [B]
        growth_poly [hpolyB, hp1, hp2]
      have hqB : PolyBounded (fun x => (encI x).length) (fun x => qBytes.eval (B x)) :=
        PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval qBytes)
          hB
      have hU : PolyBounded (fun x => (encI x).length) U := by
        dsimp only [U]
        growth_poly [hqB, hl1, hl2]
      growth_poly [hB, hU])
    (fun x st hinv => by
      obtain ⟨hfn, hsn, hd1, hd2, hfd⟩ := hinv
      have hfdLen : (encByteCollisionOption st.found).length ≤ 2 * U x + U x + 4 := by
        cases hopt : st.found with
        | none => simp [encByteCollisionOption, encSilentOption_none]
        | some uv =>
          rw [hopt] at hfd
          have ⟨h1, h2⟩ := hfd
          enc_len
      simp only [encTwoIncState_apply, length_encProd, encUnary_apply, List.length_replicate]
      omega)
  exact (encTwoIncState_found_polyTime D encD .id').comp hfold

/-- `extractTwoInclusionCollision` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_extractTwoInclusionCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {index size : γ → ℕ} {leaf₁ leaf₂ : γ → List UInt8}
    {proof₁ proof₂ : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hindex : ComputableInPolyTime index encIn encUnary)
    (hsize : ComputableInPolyTime size encIn encUnary)
    (hleaf₁ : ComputableInPolyTime leaf₁ encIn encUInt8List)
    (hleaf₂ : ComputableInPolyTime leaf₂ encIn encUInt8List)
    (hproof₁ : ComputableInPolyTime proof₁ encIn (encList encD))
    (hproof₂ : ComputableInPolyTime proof₂ encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => extractTwoInclusionCollision (byteHash H (d x)) toBytes
        (index x) (size x) (leaf₁ x) (leaf₂ x) (proof₁ x) (proof₂ x))
      encIn encByteCollisionOption :=
  (computableInPolyTime_extractTwoInclusionCollision_in hH hDlen htoBytes).comp
    (encTwoIncIn_mk_polyTime Param encParam D encD hd hindex hsize hleaf₁ hleaf₂ hproof₁ hproof₂)

end Cslib.Crypto.Protocols.Transparency
