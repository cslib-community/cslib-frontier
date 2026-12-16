/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIhatD32
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Fixed-width byte/bit bridges and `toFiniteDeriveDist` strict-PPT witness for `VOLE-IHAT`

This module provides shared fixed-width `FixedBytes` / `IhatComInput` word-serialization bridges
and certifies a uniform strict oracle-PPT word-level realization `toFiniteDeriveDistWord` of
`Cslib.Crypto.AnonymousToken.VoleIhatD32.toFiniteDeriveDist` (`VoleIhatD32.lean`, `#7068`,
`#5293`).

`toFiniteDeriveDistWord` encodes canonical `WordIhatDeriveArg` requests `(ctxRed, showIndex)` with
`ctxRed.length = ctxLen n` and `showIndex < ihatMaxShows` (`65535`) into `(ctxLen n + 16)`-bit
words `ctxRed ++ u16ToBitsLE showIndex` via `Cslib.Crypto.PRF.reduction`.

## Main definitions

* `fixedBytesToWord`, `u16ToBitsLE`, `ihatComInputToWord`, `wordToIhatComInput`: fixed-width
  byte/bit word serialization bridges matching `FixedBytes`, `natToFixedBytesLE 2`, and
  `IhatComInput`.
* `WordIhatDeriveArg`, `encWordIhatDeriveArg`, `wordIhatDeriveArgDecoder`,
  `validIhatDeriveArgWord`, `encodeFiniteDeriveArgWord`, `toTypedIhatDeriveDist`,
  `toFiniteDeriveDistWord`: word-level `Derive` precomposition reduction and typed adapter.

## Main results

* `isQueryBounded_toFiniteDeriveDistWord`, `isOraclePPT_toFiniteDeriveDistWord`: query-budget
  preservation and uniform strict oracle-PPT certificate for `toFiniteDeriveDistWord`.
* `advantage_prfGame_toFiniteDeriveDistWord_eq`: exact two-world PRF advantage equality at
  `n = 128` (`ctxLen 128 = 128`, `outLen 128 = 192`) against `toFiniteDeriveDist`.
* `negligible_ihatDeriveWordPrf_of_finitePrf`: asymptotic word-level PRF security over
  `WordIhatDeriveArg` from fixed-length `PseudorandomFunctionOver`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Attack Game 4.2 (p. 132) and Definitions 4.2 and 4.4.
* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleIhatD32

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open scoped ENNReal NNReal

/-! ### 1. Fixed-width byte/bit word bridges -/

/-- Serialize a `k`-byte array `b : FixedBytes k` to its exact `8 * k`-bit big-endian-within-byte
bit list `bytesToBitsBE b.toList`. -/
@[expose] def fixedBytesToWord {k : ℕ} (b : FixedBytes k) : List Bool :=
  bytesToBitsBE b.toList

/-- `fixedBytesToWord b` always has length `8 * k`. -/
@[simp] theorem length_fixedBytesToWord {k : ℕ} (b : FixedBytes k) :
    (fixedBytesToWord b).length = 8 * k := by
  simp [fixedBytesToWord]

private lemma bytesToBitsBE_injective {X Y : List Byte} (hlen : X.length = Y.length)
    (h : bytesToBitsBE X = bytesToBitsBE Y) : X = Y := by
  induction X generalizing Y with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons x X ih =>
    obtain ⟨y, Y, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [bytesToBitsBE] at h
    have h8 : (byteBitsBE x).length = (byteBitsBE y).length := by
      simp [byteBitsBE, BitString.length_binaryWord x.isLt, BitString.length_binaryWord y.isLt]
    obtain ⟨hxy, hXY⟩ := List.append_inj h h8
    have hx : x = y := by
      simpa only [byteOfBitsBE_byteBitsBE] using congrArg byteOfBitsBE hxy
    exact congrArg₂ List.cons hx (ih hlen hXY)

/-- Reading back `fixedBytesToWord b` with `bitsToFixedBytesBE k` recovers `b`. -/
@[simp] theorem bitsToFixedBytesBE_fixedBytesToWord {k : ℕ} (b : FixedBytes k) :
    bitsToFixedBytesBE k (fixedBytesToWord b) = b := by
  have hbits := bytesToBitsBE_bitsToFixedBytesBE k (fixedBytesToWord b) (length_fixedBytesToWord b)
  have hlist := bytesToBitsBE_injective (by simp) hbits
  funext i
  simpa only [FixedBytes.toList, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] using
    congrArg (fun l => l[i.val]?) hlist

/-- `fixedBytesToWord` is injective on `FixedBytes k`. -/
theorem fixedBytesToWord_injective {k : ℕ} : Function.Injective (@fixedBytesToWord k) :=
  Function.LeftInverse.injective (@bitsToFixedBytesBE_fixedBytesToWord k)

/-- Serializing `bitsToFixedBytesBE k w` recovers `w` whenever `w.length = 8 * k`. -/
theorem fixedBytesToWord_bitsToFixedBytesBE {k : ℕ} {w : List Bool} (hw : w.length = 8 * k) :
    fixedBytesToWord (bitsToFixedBytesBE k w) = w :=
  bytesToBitsBE_bitsToFixedBytesBE k w hw

/-- Normalizing a word to width `8 * k` with `BitString.listRow (8 * k) 0` round-trips through
`FixedBytes k`. -/
@[simp] theorem fixedBytesToWord_bitsToFixedBytesBE_listRow (k : ℕ) (w : List Bool) :
    fixedBytesToWord (bitsToFixedBytesBE k (BitString.listRow (8 * k) 0 w)) =
      BitString.listRow (8 * k) 0 w :=
  fixedBytesToWord_bitsToFixedBytesBE (BitString.length_listRow (8 * k) 0 w)

private def fixedBytesEquivBitString (k : ℕ) : BitString (8 * k) ≃ FixedBytes k where
  toFun b := bitsToFixedBytesBE k (List.ofFn b)
  invFun x := BitString.ofList (8 * k) (fixedBytesToWord x)
  left_inv b := by
    simp only [fixedBytesToWord_bitsToFixedBytesBE (by simp : (List.ofFn b).length = 8 * k),
      BitString.ofList_ofFn]
  right_inv x := by
    simp only [BitString.ofFn_ofList (length_fixedBytesToWord x),
      bitsToFixedBytesBE_fixedBytesToWord]

private lemma eval_sampleList_map_bitsToFixedBytesBE (k : ℕ) :
    (ProbComp.eval (BitString.sampleList (8 * k))).map (bitsToFixedBytesBE k) =
      PMF.uniformOfFintype (FixedBytes k) := by
  rw [BitString.eval_sampleList]
  change ((PMF.uniformOfFintype (BitString (8 * k))).map List.ofFn).map
    (bitsToFixedBytesBE k) = _
  rw [PMF.map_comp]
  exact Probability.PMF.uniformOfFintype_map_equiv (fixedBytesEquivBitString k)

private lemma eval_uniform_fixedBytes_map_fixedBytesToWord (k : ℕ) :
    (ProbComp.eval (ProbComp.uniform (FixedBytes k))).map fixedBytesToWord =
      BitString.uniformList (8 * k) := by
  rw [ProbComp.eval_uniform]
  rw [← eval_sampleList_map_bitsToFixedBytesBE k, BitString.eval_sampleList]
  change (((PMF.uniformOfFintype (BitString (8 * k))).map List.ofFn).map
    (bitsToFixedBytesBE k)).map fixedBytesToWord = _
  rw [PMF.map_comp, PMF.map_comp]
  have hcomp : (fixedBytesToWord ∘ bitsToFixedBytesBE k) ∘ List.ofFn =
      (List.ofFn : BitString (8 * k) → List Bool) := by
    funext b
    exact fixedBytesToWord_bitsToFixedBytesBE (by simp)
  rw [hcomp]
  rfl

/-- Encode the low `16` bits of `m : ℕ` as two little-endian bytes serialized big-endian within
each byte, matching `fixedBytesToWord (natToFixedBytesLE 2 m)`. -/
@[expose] def u16ToBitsLE (m : ℕ) : List Bool :=
  (BitString.lowBits 8 m).reverse ++ (BitString.lowBits 8 (m >>> 8)).reverse

/-- `u16ToBitsLE m` always has length `16`. -/
@[simp] theorem length_u16ToBitsLE (m : ℕ) : (u16ToBitsLE m).length = 16 := by
  simp [u16ToBitsLE]

/-- `u16ToBitsLE m` agrees identically with `fixedBytesToWord (natToFixedBytesLE 2 m)`. -/
theorem u16ToBitsLE_eq_fixedBytesToWord (m : ℕ) :
    u16ToBitsLE m = fixedBytesToWord (natToFixedBytesLE 2 m) := by
  have hbyte (x : ℕ) : (BitString.lowBits 8 x).reverse = BitString.binaryWord 8 (x % 2 ^ 8) := by
    rw [← BitString.lowBits_mod_two_pow 8 x,
      ← BitString.binaryWord_reverse_eq_lowBits (Nat.mod_lt x (by decide : 0 < 2 ^ 8)),
      List.reverse_reverse]
  have hlist : (natToFixedBytesLE 2 m).toList =
      [⟨m % 2 ^ 8, Nat.mod_lt _ (by decide)⟩, ⟨(m / 2 ^ 8) % 2 ^ 8, Nat.mod_lt _ (by decide)⟩] := by
    simp [FixedBytes.toList, List.ofFn_succ, natToFixedBytesLE]
  simp only [u16ToBitsLE, fixedBytesToWord, hlist, bytesToBitsBE, byteBitsBE, List.append_nil,
    Nat.shiftRight_eq_div_pow, hbyte]

/-- `u16ToBitsLE` is injective on `[0, 2^16)` (and hence on `< ihatMaxShows`). -/
theorem u16ToBitsLE_injOn {m₁ m₂ : ℕ} (h₁ : m₁ < 2 ^ 16) (h₂ : m₂ < 2 ^ 16)
    (heq : u16ToBitsLE m₁ = u16ToBitsLE m₂) : m₁ = m₂ := by
  rw [u16ToBitsLE_eq_fixedBytesToWord, u16ToBitsLE_eq_fixedBytesToWord] at heq
  exact natToFixedBytesLE_injOn 2 (Set.mem_Iio.mpr h₁) (Set.mem_Iio.mpr h₂)
    (fixedBytesToWord_injective heq)

/-- `u16ToBitsLE` is computable in plain polynomial time on binary naturals `encNat`. -/
@[fun_prop]
theorem computableInPolyTime_u16ToBitsLE : ComputableInPolyTime u16ToBitsLE encNat encBits := by
  unfold u16ToBitsLE
  fun_prop

/-- Serialize `IhatComInput` (`3 * 16 = 48` bytes) to a canonical `384`-bit word. -/
@[expose] def ihatComInputToWord (inp : IhatComInput) : List Bool :=
  fixedBytesToWord inp.nfKey ++ fixedBytesToWord inp.ctxIss ++ fixedBytesToWord inp.r

/-- Decode a word into `IhatComInput` by slicing three consecutive `128`-bit rows. -/
@[expose] def wordToIhatComInput (w : List Bool) : IhatComInput :=
  ⟨bitsToFixedBytesBE 16 (BitString.listRow 128 0 w),
   bitsToFixedBytesBE 16 (BitString.listRow 128 1 w),
   bitsToFixedBytesBE 16 (BitString.listRow 128 2 w)⟩

/-- `ihatComInputToWord inp` always has length `384`. -/
@[simp] theorem length_ihatComInputToWord (inp : IhatComInput) :
    (ihatComInputToWord inp).length = 384 := by
  simp [ihatComInputToWord]

/-- `wordToIhatComInput` is a left inverse of `ihatComInputToWord`. -/
@[simp] theorem wordToIhatComInput_ihatComInputToWord (inp : IhatComInput) :
    wordToIhatComInput (ihatComInputToWord inp) = inp := by
  rcases inp with ⟨nfKey, ctxIss, r⟩
  have hflat : ihatComInputToWord ⟨nfKey, ctxIss, r⟩ =
      ([nfKey, ctxIss, r].flatMap fixedBytesToWord) ++ [] := by
    simp [ihatComInputToWord]
  have hrow : ∀ j (hj : j < 3),
      BitString.listRow 128 j (ihatComInputToWord ⟨nfKey, ctxIss, r⟩) =
        fixedBytesToWord ([nfKey, ctxIss, r][j]) := by
    intro j hj
    rw [hflat]
    exact BitString.listRow_flatMap_append fixedBytesToWord [nfKey, ctxIss, r]
      (fun b _ => length_fixedBytesToWord b) [] j hj
  simp only [wordToIhatComInput, hrow 0 (by decide), hrow 1 (by decide), hrow 2 (by decide),
    List.getElem_cons_zero, List.getElem_cons_succ, bitsToFixedBytesBE_fixedBytesToWord]

/-- `ihatComInputToWord` is injective on `IhatComInput`. -/
theorem ihatComInputToWord_injective : Function.Injective ihatComInputToWord :=
  Function.LeftInverse.injective wordToIhatComInput_ihatComInputToWord

private lemma bytesToBitsBE_replicate_zero (k : ℕ) :
    bytesToBitsBE (List.replicate k (0 : Byte)) = List.replicate (8 * k) false := by
  have hbyte0 : byteBitsBE (0 : Byte) = List.replicate 8 false := by decide
  induction k with
  | zero => simp [bytesToBitsBE]
  | succ k ih =>
    rw [List.replicate_succ, bytesToBitsBE, hbyte0, ih, Nat.mul_succ, Nat.add_comm,
      List.replicate_add]

private lemma fixedBytesToWord_zero (k : ℕ) :
    fixedBytesToWord (0 : FixedBytes k) = List.replicate (8 * k) false := by
  have hlist : ((0 : FixedBytes k)).toList = List.replicate k (0 : Byte) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp [FixedBytes.toList]
  rw [fixedBytesToWord, hlist, bytesToBitsBE_replicate_zero]

/-- The zero `IhatComInput` serializes to `List.replicate 384 false`. -/
@[simp] theorem ihatComInputToWord_zero :
    ihatComInputToWord ⟨0, 0, 0⟩ = List.replicate 384 false := by
  simp only [ihatComInputToWord, fixedBytesToWord_zero, ← List.replicate_add]

/-! ### 2. Strict-PPT word realization of `toFiniteDeriveDist` -/

/-- Word-level `IhatDeriveArg` query `(ctxRed, showIndex)` carried on the single `Unit` PRF
oracle port. -/
structure WordIhatDeriveArg where
  /-- Redemption context bit string (`ctxLen n` bits on valid queries). -/
  ctxRed : List Bool
  /-- Multishow index `showIndex : ℕ` (encoded in binary). -/
  showIndex : ℕ
  deriving DecidableEq

/-- Framed encoding and total decoder for `WordIhatDeriveArg` (framed `ctxRed` bits, then binary
`showIndex`). -/
dec_structure encWordIhatDeriveArg wordIhatDeriveArgDecoder : WordIhatDeriveArg where
  ctxRed : Decoder.bits, showIndex : Decoder.nat

attribute [fun_prop] encWordIhatDeriveArg_ctxRed_polyTime encWordIhatDeriveArg_showIndex_polyTime
  encWordIhatDeriveArg_mk_polyTime

/-- Validity predicate for canonical `wLen`-bit-context `WordIhatDeriveArg` queries with
`showIndex < ihatMaxShows` (`65535`). -/
@[expose] def validIhatDeriveArgWord (wLen : ℕ) (w : List Bool) : Bool :=
  let q := wordIhatDeriveArgDecoder.decode w
  (encWordIhatDeriveArg q == w) && (q.ctxRed.length == wLen) && decide (q.showIndex < ihatMaxShows)

/-- Encode a `WordIhatDeriveArg` word into the fixed-width finite `Derive` domain word
`q.ctxRed ++ u16ToBitsLE q.showIndex`. -/
@[expose] def encodeFiniteDeriveArgWord (w : List Bool) : List Bool :=
  let q := wordIhatDeriveArgDecoder.decode w
  q.ctxRed ++ u16ToBitsLE q.showIndex

/-- Every valid `wLen`-bit-context `WordIhatDeriveArg` word encodes to length `wLen + 16`. -/
theorem length_encodeFiniteDeriveArgWord {wLen : ℕ} {w : List Bool}
    (hv : validIhatDeriveArgWord wLen w = true) :
    (encodeFiniteDeriveArgWord w).length = wLen + 16 := by
  simp only [validIhatDeriveArgWord, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  simp [encodeFiniteDeriveArgWord, hv.1.2]

/-- `encodeFiniteDeriveArgWord` is injective on valid `wLen`-bit-context `WordIhatDeriveArg`
words. -/
theorem encodeFiniteDeriveArgWord_injOn (wLen : ℕ) :
    Set.InjOn encodeFiniteDeriveArgWord {w | validIhatDeriveArgWord wLen w = true} := by
  intro w₁ h₁ w₂ h₂ heq
  simp only [Set.mem_ofPred_eq, validIhatDeriveArgWord, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h₁ h₂
  simp only [encodeFiniteDeriveArgWord] at heq
  obtain ⟨hctx, hidx⟩ := List.append_inj heq (h₁.1.2.trans h₂.1.2.symm)
  have hshow : (wordIhatDeriveArgDecoder.decode w₁).showIndex =
      (wordIhatDeriveArgDecoder.decode w₂).showIndex :=
    u16ToBitsLE_injOn (by dsimp only [ihatMaxShows] at h₁; omega)
      (by dsimp only [ihatMaxShows] at h₂; omega) hidx
  have hq : wordIhatDeriveArgDecoder.decode w₁ = wordIhatDeriveArgDecoder.decode w₂ := by
    cases hq₁ : wordIhatDeriveArgDecoder.decode w₁
    cases hq₂ : wordIhatDeriveArgDecoder.decode w₂
    rw [hq₁, hq₂] at hctx hshow
    exact congrArg₂ WordIhatDeriveArg.mk hctx hshow
  rw [← h₁.1.1, ← h₂.1.1, hq]

/-- Word-level strict-PPT realization of `toFiniteDeriveDist`, translating valid
`WordIhatDeriveArg` queries of context width `ctxLen n` and `showIndex < ihatMaxShows` to
`(ctxLen n + 16)`-bit words via `Cslib.Crypto.PRF.reduction`. -/
@[expose] def toFiniteDeriveDistWord (ctxLen : ℕ → ℕ) (D : OracleDistinguisher) :
    OracleDistinguisher :=
  PRF.reduction (fun n => validIhatDeriveArgWord (ctxLen n))
    (fun _ => encodeFiniteDeriveArgWord) D

/-- `toFiniteDeriveDistWord` preserves any external query bound `q`. -/
theorem isQueryBounded_toFiniteDeriveDistWord (ctxLen : ℕ → ℕ) (D : OracleDistinguisher)
    {n q : ℕ} {aux : List Bool} (hD : (D n aux).IsQueryBounded q) :
    (toFiniteDeriveDistWord ctxLen D n aux).IsQueryBounded q :=
  PRF.isQueryBounded_reduction _ _ D hD

/-- `toFiniteDeriveDistWord` is uniformly strict oracle-PPT whenever `ctxLen` is unary
polynomial-time computable and `D` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_toFiniteDeriveDistWord {ctxLen : ℕ → ℕ}
    (hctxLen : ComputableInPolyTime ctxLen encUnary encUnary)
    {D : OracleDistinguisher} (hD : IsOraclePPT encBool D) :
    IsOraclePPT encBool (toFiniteDeriveDistWord ctxLen D) := by
  refine PRF.isOraclePPT_reduction ?_ ?_ hD
  · unfold validIhatDeriveArgWord
    have _ : ComputableInPolyTime (fun x => encWordIhatDeriveArg x)
        encWordIhatDeriveArg encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    fun_prop
  · unfold encodeFiniteDeriveArgWord
    fun_prop

/-- Typed `IhatDeriveArg (FixedBytes 16)` view of a word-level PRF distinguisher `D` at parameter
`n`: forwards valid `128`-bit-context `WordIhatDeriveArg` queries to the typed oracle and answers
invalid queries with `[]`. -/
@[expose] def toTypedIhatDeriveDist (D : OracleDistinguisher) (n : ℕ) :
    ProbOracleComp (fun _ : IhatDeriveArg (FixedBytes 16) => FixedBytes 24) Bool :=
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      if validIhatDeriveArgWord 128 req.2 then
        let q := wordIhatDeriveArgDecoder.decode req.2
        fixedBytesToWord <$> ProbOracleComp.query ⟨bitsToFixedBytesBE 16 q.ctxRed, q.showIndex⟩
      else pure [])
    (D n [])

/-- Every query made by `toTypedIhatDeriveDist D n` respects the `u16` cap
`arg.showIndex < ihatMaxShows`. -/
theorem toTypedIhatDeriveDist_queriesSatisfy (D : OracleDistinguisher) (n : ℕ) :
    (toTypedIhatDeriveDist D n).QueriesSatisfy fun arg => arg.showIndex < ihatMaxShows := by
  refine ProbOracleComp.queriesSatisfy_simulate (fun req => ?_) (D n [])
  dsimp only
  split_ifs with hv
  · simp only [validIhatDeriveArgWord, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.QueriesSatisfy.query hv.2)
  · exact OracleComp.QueriesSatisfy.pure []

private def finiteDeriveArgToWord (arg : IhatDeriveFiniteArg) : List Bool :=
  fixedBytesToWord arg.ctxRed ++ fixedBytesToWord arg.showIndex

private lemma finiteDeriveArgToWord_injective : Function.Injective finiteDeriveArgToWord := by
  rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ heq
  simp only [finiteDeriveArgToWord] at heq
  obtain ⟨hc, hi⟩ := List.append_inj heq
    ((length_fixedBytesToWord c₁).trans (length_fixedBytesToWord c₂).symm)
  exact congrArg₂ IhatDeriveFiniteArg.mk (fixedBytesToWord_injective hc)
    (fixedBytesToWord_injective hi)

private lemma lookup_map_finiteDeriveArgToWord
    (s : List (IhatDeriveFiniteArg × FixedBytes 24)) (arg : IhatDeriveFiniteArg) :
    (s.map fun p => (finiteDeriveArgToWord p.1, fixedBytesToWord p.2)).lookup
        (finiteDeriveArgToWord arg) =
      (s.lookup arg).map fixedBytesToWord := by
  induction s with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, v⟩
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : arg = a
    · subst h; simp only [beq_self_eq_true, Option.map_some]
    · have hne : finiteDeriveArgToWord arg ≠ finiteDeriveArgToWord a :=
        fun heq => h (finiteDeriveArgToWord_injective heq)
      rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]
      exact ih

private lemma eval_prfRealGame_toFiniteDeriveDistWord_eq
    (π : Equiv.Perm (FixedBytes 100))
    (ctxLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (D : OracleDistinguisher) (hctx : ctxLen 128 = 128)
    (hfam : ∀ (k ctx : FixedBytes 16) (idx : FixedBytes 2),
      family (fixedBytesToWord k) (fixedBytesToWord ctx ++ fixedBytesToWord idx) =
        fixedBytesToWord (kp800IhatDeriveBytes π k ctx idx)) :
    ProbComp.eval (prfRealGame (fun m => ctxLen m + 16) family
        (toFiniteDeriveDistWord ctxLen D) 128) =
      ProbComp.eval (PRF.prfExperiment (ProbComp.uniform (FixedBytes 16))
        (fun k arg => kp800IhatDeriveBytes π k arg.ctxRed arg.showIndex)
        (toFiniteDeriveDist (toTypedIhatDeriveDist D 128)) false) := by
  simp only [prfRealGame, PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte,
    toFiniteDeriveDistWord, PRF.reduction_apply, toFiniteDeriveDist, toTypedIhatDeriveDist,
    ProbComp.eval_bind, ProbComp.eval_uniform, BitString.eval_sampleList]
  rw [← eval_uniform_fixedBytes_map_fixedBytesToWord 16, ProbComp.eval_uniform, PMF.bind_map]
  refine congrArg (PMF.uniformOfFintype (FixedBytes 16)).bind (funext fun k => ?_)
  simp only [Function.comp_apply, ProbOracleComp.run_simulate]
  congr 1
  refine congrArg (fun f => (D 128 []).run f) (funext fun req => ?_)
  by_cases hv : validIhatDeriveArgWord 128 req.2 = true
  · have hqctx : (wordIhatDeriveArgDecoder.decode req.2).ctxRed.length = 128 := by
      simp only [validIhatDeriveArgWord, Bool.and_eq_true, beq_iff_eq] at hv
      exact hv.1.2
    simp only [hctx, hv, ↓reduceIte, ProbOracleComp.run_query, ProbOracleComp.run_map,
      prfOracle, encodeFiniteDeriveArgWord, u16ToBitsLE_eq_fixedBytesToWord]
    have hctxEq : (wordIhatDeriveArgDecoder.decode req.2).ctxRed =
        fixedBytesToWord (bitsToFixedBytesBE 16 (wordIhatDeriveArgDecoder.decode req.2).ctxRed) :=
      (fixedBytesToWord_bitsToFixedBytesBE (k := 16) hqctx).symm
    rw [hctxEq, hfam]
    simp only [List.length_append, length_fixedBytesToWord, ↓reduceIte,
      bitsToFixedBytesBE_fixedBytesToWord, map_pure]
  · simp only [hctx, hv, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure]

private lemma eval_prfIdealGame_toFiniteDeriveDistWord_eq
    (π : Equiv.Perm (FixedBytes 100))
    (ctxLen outLen : ℕ → ℕ) (D : OracleDistinguisher)
    (hctx : ctxLen 128 = 128) (hout : outLen 128 = 192) :
    ProbComp.eval (prfIdealGame (fun m => ctxLen m + 16) outLen
        (toFiniteDeriveDistWord ctxLen D) 128) =
      ProbComp.eval (PRF.prfExperiment (ProbComp.uniform (FixedBytes 16))
        (fun k arg => kp800IhatDeriveBytes π k arg.ctxRed arg.showIndex)
        (toFiniteDeriveDist (toTypedIhatDeriveDist D 128)) true) := by
  rw [← eval_prfIdealGameOn_length_eq (inLen := fun m => ctxLen m + 16) (outLen := outLen)
    (toFiniteDeriveDistWord ctxLen D) 128]
  simp only [prfIdealGameOn, PRF.prfExperiment, ↓reduceIte, toFiniteDeriveDistWord,
    PRF.reduction_apply, toFiniteDeriveDist, toTypedIhatDeriveDist, ProbComp.eval_map,
    ProbOracleComp.eval_runState, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_simulate]
  let rep (s : List (IhatDeriveFiniteArg × FixedBytes 24)) : List (List Bool × List Bool) :=
    s.map fun p => (finiteDeriveArgToWord p.1, fixedBytesToWord p.2)
  have hsim := ProbOracleComp.runWith_map_state rep
    (oracle := fun (req : Unit × List Bool) s =>
      ProbOracleComp.runWith
        (fun (q : IhatDeriveArg (FixedBytes 16)) s' => ProbOracleComp.runWith
          (fun a t => (memoize (fun _ => ProbComp.uniform (FixedBytes 24)) a t).eval)
          (ProbOracleComp.query ⟨q.ctxRed, natToFixedBytesLE 2 q.showIndex⟩) s')
        (if validIhatDeriveArgWord 128 req.2 then
          let q := wordIhatDeriveArgDecoder.decode req.2
          fixedBytesToWord <$> ProbOracleComp.query ⟨bitsToFixedBytesBE 16 q.ctxRed, q.showIndex⟩
        else pure []) s)
    (oracle' := fun (req : Unit × List Bool) s =>
      ProbOracleComp.runWith
        (fun (q : Unit × List Bool) t => (cachedRandomFunctionOracle
          (fun w => w.length == ctxLen 128 + 16) (outLen 128) q.2 t).eval)
        (if validIhatDeriveArgWord (ctxLen 128) req.2 then
          ProbOracleComp.query ((), encodeFiniteDeriveArgWord req.2)
        else pure []) s)
    (fun req s => by
      by_cases hv : validIhatDeriveArgWord 128 req.2 = true
      · have hlen := length_encodeFiniteDeriveArgWord hv
        have hqctx : (wordIhatDeriveArgDecoder.decode req.2).ctxRed.length = 128 := by
          simp only [validIhatDeriveArgWord, Bool.and_eq_true, beq_iff_eq] at hv
          exact hv.1.2
        have hargEq : finiteDeriveArgToWord
            ⟨bitsToFixedBytesBE 16 (wordIhatDeriveArgDecoder.decode req.2).ctxRed,
              natToFixedBytesLE 2 (wordIhatDeriveArgDecoder.decode req.2).showIndex⟩ =
            encodeFiniteDeriveArgWord req.2 := by
          simp only [finiteDeriveArgToWord, encodeFiniteDeriveArgWord,
            fixedBytesToWord_bitsToFixedBytesBE (k := 16) hqctx, u16ToBitsLE_eq_fixedBytesToWord]
        simp only [hctx, hout, hv, ↓reduceIte, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, cachedRandomFunctionOracle, cachedSamplerOracle, hlen,
          beq_self_eq_true]
        simp only [memoize, ← hargEq, rep, lookup_map_finiteDeriveArgToWord]
        cases s.lookup ⟨bitsToFixedBytesBE 16 (wordIhatDeriveArgDecoder.decode req.2).ctxRed,
            natToFixedBytesLE 2 (wordIhatDeriveArgDecoder.decode req.2).showIndex⟩ with
        | some v => simp [pmf_norm]
        | none =>
          simp only [Option.map_none, pmf_norm, BitString.eval_sampleList]
          rw [show BitString.uniformList 192 =
              (ProbComp.eval (ProbComp.uniform (FixedBytes 24))).map fixedBytesToWord from
            (eval_uniform_fixedBytes_map_fixedBytesToWord 24).symm]
          simp only [pmf_norm, PMF.bind_map, Function.comp_def, List.map_cons, Prod.map_apply,
            id_eq]
      · simp only [hctx, hv, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.pure_map])
    (D 128 []) []
  have hfst := congrArg (PMF.map Prod.fst) hsim
  simp only [PMF.map_comp, Function.comp_def] at hfst
  exact hfst.symm

/-- Exact two-world PRF advantage equality between `toFiniteDeriveDist` (in typed `prfAdvantage`
on `kp800IhatDeriveBytes π`) and `toFiniteDeriveDistWord` (in the word-level fixed-length
`prfRealGame`/`prfIdealGame` at `n = 128`, `ctxLen 128 = 128`, `outLen 128 = 192`). -/
theorem advantage_prfGame_toFiniteDeriveDistWord_eq
    (π : Equiv.Perm (FixedBytes 100))
    (ctxLen outLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (D : OracleDistinguisher)
    (hctx : ctxLen 128 = 128) (hout : outLen 128 = 192)
    (hfam : ∀ (k ctx : FixedBytes 16) (idx : FixedBytes 2),
      family (fixedBytesToWord k) (fixedBytesToWord ctx ++ fixedBytesToWord idx) =
        fixedBytesToWord (kp800IhatDeriveBytes π k ctx idx)) :
    PRF.prfAdvantage (ProbComp.uniform (FixedBytes 16))
        (fun k arg => kp800IhatDeriveBytes π k arg.ctxRed arg.showIndex)
        (toFiniteDeriveDist (toTypedIhatDeriveDist D 128)) =
      Game.advantage
        (ProbComp.eval (prfRealGame (fun m => ctxLen m + 16) family
          (toFiniteDeriveDistWord ctxLen D) 128))
        (ProbComp.eval (prfIdealGame (fun m => ctxLen m + 16) outLen
          (toFiniteDeriveDistWord ctxLen D) 128)) := by
  simp only [PRF.prfAdvantage, Experiment.advantage,
    eval_prfRealGame_toFiniteDeriveDistWord_eq π ctxLen family D hctx hfam,
    eval_prfIdealGame_toFiniteDeriveDistWord_eq π ctxLen outLen D hctx hout]

/-- Asymptotic word-level PRF security over `WordIhatDeriveArg` (`validIhatDeriveArgWord`) from
fixed-length `PseudorandomFunctionOver (fun n => ctxLen n + 16) outLen family`, applying `hprf` to
`toFiniteDeriveDistWord`. -/
theorem negligible_ihatDeriveWordPrf_of_finitePrf
    {ctxLen outLen : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hctxLen : ComputableInPolyTime ctxLen encUnary encUnary)
    (hprf : PseudorandomFunctionOver (fun n => ctxLen n + 16) outLen family)
    (D : OracleDistinguisher) (hD : IsOraclePPT encBool D) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval (prfRealGameOn (fun m => validIhatDeriveArgWord (ctxLen m))
          (fun key w => family key (encodeFiniteDeriveArgWord w)) D n))
        (ProbComp.eval (prfIdealGameOn (fun m => validIhatDeriveArgWord (ctxLen m))
          outLen D n)) := by
  have hred := hprf.secure (toFiniteDeriveDistWord ctxLen D)
    (isOraclePPT_toFiniteDeriveDistWord hctxLen hD)
  have heq : ∀ n,
      Game.advantage
          (ProbComp.eval (prfRealGameOn (fun m => validIhatDeriveArgWord (ctxLen m))
            (fun key w => family key (encodeFiniteDeriveArgWord w)) D n))
          (ProbComp.eval (prfIdealGameOn (fun m => validIhatDeriveArgWord (ctxLen m))
            outLen D n)) =
        Game.advantage
          (ProbComp.eval (prfRealGame (fun m => ctxLen m + 16) family
            (toFiniteDeriveDistWord ctxLen D) n))
          (ProbComp.eval (prfIdealGame (fun m => ctxLen m + 16) outLen
            (toFiniteDeriveDistWord ctxLen D) n)) := by
    intro n
    have htarget : ∀ w, validIhatDeriveArgWord (ctxLen n) w = true →
        ((encodeFiniteDeriveArgWord w).length == ctxLen n + 16) = true :=
      fun w hv => beq_iff_eq.mpr (length_encodeFiniteDeriveArgWord hv)
    have hreal := PRF.real_reduction (fun m => validIhatDeriveArgWord (ctxLen m))
      (fun m w => w.length == ctxLen m + 16)
      (fun _ => encodeFiniteDeriveArgWord) family D n htarget
    have hideal := PRF.ideal_reduction (fun m => validIhatDeriveArgWord (ctxLen m))
      (fun m w => w.length == ctxLen m + 16)
      (fun _ => encodeFiniteDeriveArgWord) outLen D n
      (encodeFiniteDeriveArgWord_injOn (ctxLen n)) htarget
    rw [eval_prfRealGameOn_length_eq] at hreal
    rw [eval_prfIdealGameOn_length_eq] at hideal
    simp only [toFiniteDeriveDistWord, hreal, hideal]
  simpa only [heq] using hred

end Cslib.Crypto.AnonymousToken.VoleIhatD32
