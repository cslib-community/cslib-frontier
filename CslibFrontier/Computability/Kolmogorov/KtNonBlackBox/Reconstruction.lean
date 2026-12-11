/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.Codec
public import CslibFrontier.Computability.Kolmogorov.SymmetryOfInformation
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Doubling

/-!
# Non-black-box Nisan–Wigderson reconstruction under `condUniversalTM` and `universalTM`

This module constructs uniform polynomial-time Nisan–Wigderson reconstruction machines
against self-referential program descriptions `Π` under both `condUniversalTM` and `universalTM`,
yielding uniform non-black-box compressibility and algorithmic-information lower bounds without
black-box advice:

1. **Uniform polynomial-time NW scheme (`PolyTimeNWScheme`):**
   Packages a family of Nisan–Wigderson designs `D r : Design (ℓ r) (n r) (a r) (m r)` and list
   codes `C r : ListCode (BitString (msgLen r)) (Fin (n r) → Bool) Bool (L r)` with
   `ComputableInPolyTime` parameter, overlap, decoding, and generator-evaluation certificates, plus
   a polynomial scale bound `r ≤ scaleBound.eval (m r)` allowing `r` to be unpacked from the packed
   reconstruction witness itself.
2. **Concrete non-black-box reconstruction under `condUniversalTM` and `universalTM`:**
   For any `PolyTimeNWScheme`, a single fixed `MultiTapeTM` evaluates the packed reconstruction
   witness together with the distinguisher program `Π` and binary-encoded step budget `T`
   (`encProd encBits encNat (Π, T)`) in time polynomial in `(|rw|, |Π|, T)`:
   * Under `condUniversalTM (encProd encBits encNat (Π, T))`, the program overhead over
     `m r * 2 ^ a r + Nat.clog 2 (m r) + Nat.clog 2 (L r)` is only
     `2 * r.size + 1 + c₀`, where `c₀` is an **absolute constant** independent of `r, x, Π, T`.
   * Under `universalTM`, encoding `(Π, T)` with binary `T` (`encNat T`, bit-length `T.size`) gives
     program length at most
     `2 * (m r * 2 ^ a r + clog 2 (m r) + clog 2 (L r)) + 4 * r.size + 2 * Π.length + T.size + c₀`
     (`2 * |Π| + O(log T + log r)` overhead, avoiding any linear `+ T` term).
3. **Non-black-box distinguisher compression and `SymmetryOfInformation` bridge:**
   * `nonBlackBox_condTimeBoundedAt_le_of_distinguisher` (`MINcKT` / `condTimeBoundedAt`),
   * `nonBlackBox_timeBoundedAt_le_of_distinguisher` (`MINKT` / `timeBoundedAt`),
   * `nonBlackBox_levinKt_le_of_distinguisher` (`MKtP` / `levinKt`),
   * `nonBlackBox_condTimeBoundedAt_le_of_random` (dense test avoiding low-complexity outputs),
   * `exists_ecomplexity_condUniversal_le_condTimeBoundedAt`,
     `exists_complexity_distinguisher_ge_of_nw` (bridge to `SymmetryOfInformation`: any
     distinguisher `(Π, T)` for `x` must have plain complexity at least
     `C(x) - (m * 2 ^ a + O(log ...))`).
-/

public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open Cslib Cslib.BitString Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson
open Cslib.Kolmogorov.DescriptionMethod
open _root_.Turing _root_.Turing.MultiTapeTM Universal ComputableInPolyTime
open Encodable Denumerable Finset

/-! ### Uniform polynomial-time Nisan–Wigderson schemes -/

/-- A uniform polynomial-time Nisan–Wigderson design and list-coding scheme indexed by scale
`r : ℕ`. The polynomial `scaleBound` bounds `r` in terms of `m r` so that the delimited scale
`delimit r.bits` can be decoded to `encUnary` via `boundedBinaryValue` from any packed
reconstruction witness of length `≥ m r`. -/
structure PolyTimeNWScheme where
  /-- Message bit-length at scale `r`. -/
  msgLen : ℕ → ℕ
  /-- Seed length of the NW design at scale `r`. -/
  ℓ : ℕ → ℕ
  /-- Block size (codeword input arity) at scale `r`. -/
  n : ℕ → ℕ
  /-- Maximum pairwise block overlap at scale `r`. -/
  a : ℕ → ℕ
  /-- Number of blocks (output length of the NW generator) at scale `r`. -/
  m : ℕ → ℕ
  /-- List-decoding list size at scale `r`. -/
  L : ℕ → ℕ
  /-- `m r` is positive at every scale. -/
  hm_pos : ∀ r, 0 < m r
  /-- `L r` is positive at every scale. -/
  hL_pos : ∀ r, 0 < L r
  /-- Polynomial bound on `r` in terms of `m r`. -/
  scaleBound : Polynomial ℕ
  /-- Every scale `r` is bounded by `scaleBound.eval (m r)`. -/
  le_scaleBound : ∀ r, r ≤ scaleBound.eval (m r)
  /-- The NW design at scale `r`. -/
  D : ∀ r, Design (ℓ r) (n r) (a r) (m r)
  /-- The list code at scale `r`. -/
  C : ∀ r, ListCode (BitString (msgLen r)) (Fin (n r) → Bool) Bool (L r)
  /-- `m r` is computable in polynomial time in unary. -/
  polyTime_m : ComputableInPolyTime m encUnary encUnary
  /-- `L r` is computable in polynomial time in unary. -/
  polyTime_L : ComputableInPolyTime L encUnary encUnary
  /-- `ℓ r` is computable in polynomial time in unary. -/
  polyTime_ℓ : ComputableInPolyTime ℓ encUnary encUnary
  /-- `n r` is computable in polynomial time in unary. -/
  polyTime_n : ComputableInPolyTime n encUnary encUnary
  /-- `2 ^ n r` is computable in polynomial time in unary from `r`. -/
  polyTime_two_pow_n : ComputableInPolyTime (fun r => 2 ^ n r) encUnary encUnary
  /-- Overlap coordinate lists `allOverlapCoords (D r) pos` are computable in polynomial time. -/
  polyTime_overlaps :
    ComputableInPolyTime
      (fun rp : ℕ × ℕ =>
        if h : rp.2 < m rp.1 then allOverlapCoords (D rp.1) ⟨rp.2, h⟩ else [])
      (encProd encUnary encUnary) encOverlapCoords
  /-- List decoding `(C r).decode` from a `2 ^ n r`-bit truth table
  (ordered by `BitString.equivFin`) and index `k < L r` is computable in polynomial time. -/
  polyTime_decode :
    ComputableInPolyTime
      (fun rtk : ℕ × List Bool × ℕ =>
        let r := rtk.1
        let table := rtk.2.1
        let k := rtk.2.2
        let f : (Fin (n r) → Bool) → Bool := fun x =>
          table.getD (BitString.equivFin (n r) x).val false
        if hk : k < L r then List.ofFn ((C r).decode f ⟨k, hk⟩) else [])
      (encProd encUnary (encProd encBits encUnary)) encBits
  /-- Evaluating `generator (D r) ((C r).encode x) z` from `(r, xBits, zBits)` is computable in
  polynomial time. -/
  polyTime_generator :
    ComputableInPolyTime
      (fun rxz : ℕ × List Bool × List Bool =>
        let r := rxz.1
        let x : BitString (msgLen r) := BitString.ofList (msgLen r) rxz.2.1
        let z : Fin (ℓ r) → Bool := BitString.ofList (ℓ r) rxz.2.2
        List.ofFn (generator (D r) ((C r).encode x) z))
      (encProd encUnary (encProd encBits encBits)) encBits

namespace PolyTimeNWScheme

variable (S : PolyTimeNWScheme)

/-- Minimum packed witness length `m r ≤ (packReconstruction (S.D r) (S.L r) R k).length`. -/
private theorem le_length_packReconstruction (r : ℕ) (R : Reconstruction (S.D r))
    (k : Fin (S.L r)) :
    S.m r ≤ (packReconstruction (S.D r) (S.L r) R k).length := by
  rw [length_packReconstruction]
  have h1 : (R.pos : ℕ) ≤ ∑ j : Fin R.pos,
      2 ^ #( (S.D r).overlap R.pos (Fin.castLE R.pos.isLt.le j) ) := by
    calc (R.pos : ℕ) = ∑ _j : Fin R.pos, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => Nat.one_le_two_pow
  have hle : (R.pos : ℕ) ≤ S.m r := R.pos.isLt.le
  unfold reconstructionBits
  omega

/-- The scale `r` is bounded by `S.scaleBound.eval (rw.length)` whenever
`rw = delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k`. -/
private theorem le_scaleBound_length (r : ℕ) (R : Reconstruction (S.D r)) (k : Fin (S.L r)) :
    r ≤ S.scaleBound.eval
      (delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k).length := by
  have hm : S.m r ≤ (delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k).length :=
    (S.le_length_packReconstruction r R k).trans (by simp)
  exact (S.le_scaleBound r).trans (S.scaleBound.monotone_eval hm)

/-! ### Universal reconstruction function and its polynomial-time certificate -/

/-- The universal non-black-box reconstruction evaluator for `S`:
takes `(rw, cond)` where `rw = delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k` and
`cond = encProd encBits encUnary (Π, T)`, unpacks `r`, `w`, `Π`, `T`, builds the `2 ^ n r`-bit
truth table of `R.guess (evalProgramTest Π T)`, and decodes candidate `k`. -/
private def reconstructFn (rwCond : List Bool × List Bool) : List Bool :=
  let rw := rwCond.1
  let cond := rwCond.2
  let r := BitString.boundedBinaryValue (S.scaleBound.eval rw.length) (undelimit rw).reverse
  let w := dropDelimited rw
  let prog := undelimit cond
  let T := (dropDelimited cond).length
  let pos := unpackPos (S.m r) w
  let ov := if h : pos < S.m r then allOverlapCoords (S.D r) ⟨pos, h⟩ else []
  let guessTable : List Bool :=
    (BitString.enumList (S.n r)).map fun x =>
      evalPackedGuess (S.m r) ov (evalProgramTestList prog T) w x
  let k := unpackCandidateIndex (S.m r) (S.L r) ov w
  let f : (Fin (S.n r) → Bool) → Bool := fun x =>
    guessTable.getD (BitString.equivFin (S.n r) x).val false
  if hk : k < S.L r then List.ofFn ((S.C r).decode f ⟨k, hk⟩) else []

/-- Evaluating `reconstructFn` on `(rw, cond)` is computable in polynomial time. -/
private theorem computableInPolyTime_reconstructFn :
    ComputableInPolyTime S.reconstructFn (encProd encBits encBits) encBits := by
  have hrw := fst encBits encBits
  have hcond := snd encBits encBits
  have hcap : ComputableInPolyTime (fun p : List Bool × List Bool => S.scaleBound.eval p.1.length)
      (encProd encBits encBits) encUnary :=
    (unary_eval S.scaleBound).comp (length_bits.comp hrw)
  have hr : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        BitString.boundedBinaryValue (S.scaleBound.eval p.1.length) (undelimit p.1).reverse)
      (encProd encBits encBits) encUnary :=
    bitsBoundedBinaryValueWithInput hcap (bitsReverse.comp (undelimit.comp hrw))
  have hw : ComputableInPolyTime (fun p : List Bool × List Bool => dropDelimited p.1)
      (encProd encBits encBits) encBits :=
    dropDelimited.comp hrw
  have hprog : ComputableInPolyTime (fun p : List Bool × List Bool => undelimit p.2)
      (encProd encBits encBits) encBits :=
    undelimit.comp hcond
  have hT : ComputableInPolyTime (fun p : List Bool × List Bool => (dropDelimited p.2).length)
      (encProd encBits encBits) encUnary :=
    length_bits.comp (dropDelimited.comp hcond)
  have hm : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        S.m (BitString.boundedBinaryValue (S.scaleBound.eval p.1.length) (undelimit p.1).reverse))
      (encProd encBits encBits) encUnary :=
    S.polyTime_m.comp hr
  have hL : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        S.L (BitString.boundedBinaryValue (S.scaleBound.eval p.1.length) (undelimit p.1).reverse))
      (encProd encBits encBits) encUnary :=
    S.polyTime_L.comp hr
  have hn : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        S.n (BitString.boundedBinaryValue (S.scaleBound.eval p.1.length) (undelimit p.1).reverse))
      (encProd encBits encBits) encUnary :=
    S.polyTime_n.comp hr
  have hpow2n : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        2 ^ S.n (BitString.boundedBinaryValue (S.scaleBound.eval p.1.length)
          (undelimit p.1).reverse))
      (encProd encBits encBits) encUnary :=
    S.polyTime_two_pow_n.comp hr
  have hpos := computableInPolyTime_unpackPos hm hw
  have hov : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let r := BitString.boundedBinaryValue (S.scaleBound.eval p.1.length) (undelimit p.1).reverse
        let pos := unpackPos (S.m r) (dropDelimited p.1)
        if h : pos < S.m r then allOverlapCoords (S.D r) ⟨pos, h⟩ else [])
      (encProd encBits encBits) encOverlapCoords :=
    S.polyTime_overlaps.comp (hr.prod hpos)
  have henum : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        BitString.enumList
          (S.n (BitString.boundedBinaryValue (S.scaleBound.eval p.1.length)
            (undelimit p.1).reverse)))
      (encProd encBits encBits) (encList encBits) :=
    bitsEnumList_of_polyBounded hn (hpow2n.polyBounded_length.mono fun p => by
      simp only [encUnary_apply, List.length_replicate]
      omega)
  have hstep : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool =>
        let p := q.1
        let r := BitString.boundedBinaryValue (S.scaleBound.eval p.1.length) (undelimit p.1).reverse
        let w := dropDelimited p.1
        let prog := undelimit p.2
        let T := (dropDelimited p.2).length
        let pos := unpackPos (S.m r) w
        let ov := if h : pos < S.m r then allOverlapCoords (S.D r) ⟨pos, h⟩ else []
        evalPackedGuess (S.m r) ov (evalProgramTestList prog T) w q.2)
      (encProd (encProd encBits encBits) encBits) encBool := by
    have hq1 := fst (encProd encBits encBits) encBits
    have hq2 := snd (encProd encBits encBits) encBits
    refine computableInPolyTime_evalPackedGuess (hm.comp hq1) (hov.comp hq1) (hw.comp hq1) hq2 ?_
    have hp1 := fst (encProd (encProd encBits encBits) encBits) encBits
    have hp2 := snd (encProd (encProd encBits encBits) encBits) encBits
    exact computableInPolyTime_evalProgramTestList (hprog.comp (hq1.comp hp1))
      (hT.comp (hq1.comp hp1)) hp2
  have hguessTable : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let r := BitString.boundedBinaryValue (S.scaleBound.eval p.1.length) (undelimit p.1).reverse
        let w := dropDelimited p.1
        let prog := undelimit p.2
        let T := (dropDelimited p.2).length
        let pos := unpackPos (S.m r) w
        let ov := if h : pos < S.m r then allOverlapCoords (S.D r) ⟨pos, h⟩ else []
        (BitString.enumList (S.n r)).map fun x =>
          evalPackedGuess (S.m r) ov (evalProgramTestList prog T) w x)
      (encProd encBits encBits) encBits :=
    mapToBitsWithInput henum hstep
  have hk := computableInPolyTime_unpackCandidateIndex hm hL hov hw
  exact S.polyTime_decode.comp (hr.prod (hguessTable.prod hk))

/-- Exact semantic agreement of `S.reconstructFn` on a valid packed reconstruction witness and
distinguisher condition `(prog, T)`. -/
private theorem reconstructFn_eq (r : ℕ) (R : Reconstruction (S.D r)) (k : Fin (S.L r))
    (prog : List Bool) (T : ℕ) :
    S.reconstructFn
        (delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k,
          encProd encBits encUnary (prog, T)) =
      List.ofFn ((S.C r).decode (R.guess (evalProgramTest prog T)) k) := by
  set rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
  set cond := encProd encBits encUnary (prog, T)
  have hscale : r ≤ S.scaleBound.eval rw.length := S.le_scaleBound_length r R k
  have hr :
      BitString.boundedBinaryValue (S.scaleBound.eval rw.length) (undelimit rw).reverse = r := by
    simp only [rw, undelimit_delimit_append, BitString.boundedBinaryValue_eq,
      BitString.binaryValue_reverse_bits, Nat.min_eq_right hscale]
  have hw : dropDelimited rw = packReconstruction (S.D r) (S.L r) R k := by
    simp [rw]
  have hprog : undelimit cond = prog := by simp [cond]
  have hT : (dropDelimited cond).length = T := by simp [cond]
  have hpos : unpackPos (S.m r) (packReconstruction (S.D r) (S.L r) R k) = R.pos.val :=
    unpackPos_packReconstruction (S.D r) R k
  have hpos_lt : R.pos.val < S.m r := R.pos.isLt
  have hk_val : unpackCandidateIndex (S.m r) (S.L r) (allOverlapCoords (S.D r) R.pos)
      (packReconstruction (S.D r) (S.L r) R k) = k.val :=
    unpackCandidateIndex_packReconstruction (S.D r) R k
  have hk_lt : k.val < S.L r := k.isLt
  have hguess_eq : ∀ x : Fin (S.n r) → Bool,
      ((BitString.enumList (S.n r)).map fun y =>
          evalPackedGuess (S.m r) (allOverlapCoords (S.D r) R.pos) (evalProgramTestList prog T)
            (packReconstruction (S.D r) (S.L r) R k) y).getD
        (BitString.equivFin (S.n r) x).val false =
      R.guess (evalProgramTest prog T) x := by
    intro x
    have henum_eq : (BitString.enumList (S.n r))[
        (BitString.equivFin (S.n r) x).val]'(by simp) = List.ofFn x := by
      simp only [BitString.enumList_eq_ofFn, List.getElem_ofFn]
      simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp), henum_eq, Option.map_some, Option.getD_some]
    exact evalPackedGuess_packReconstruction R k (evalProgramTest prog T)
      (evalProgramTestList prog T) (fun _ => rfl) x
  have hfun : (fun x : Fin (S.n r) → Bool =>
      ((BitString.enumList (S.n r)).map fun y =>
          evalPackedGuess (S.m r) (allOverlapCoords (S.D r) R.pos) (evalProgramTestList prog T)
            (packReconstruction (S.D r) (S.L r) R k) y).getD
        (BitString.equivFin (S.n r) x).val false) = R.guess (evalProgramTest prog T) :=
    funext hguess_eq
  dsimp only [reconstructFn]
  rw [hr, hw, hprog, hT, hpos, dite_eq_left_of_eq_true (eq_true hpos_lt)]
  simp only [hk_val, hk_lt, ↓reduceDIte, hfun]

/-! ### Binary-`T` padded reconstruction machine and non-black-box compression bounds -/

/-- Upper bound on the length of a scale-delimited packed reconstruction witness. -/
private theorem length_delimit_bits_append_packReconstruction_le (r : ℕ)
    (R : Reconstruction (S.D r)) (k : Fin (S.L r)) :
    (delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k).length ≤
      2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) := by
  simp only [List.length_append, length_delimit, Nat.size_eq_bits_len, length_packReconstruction]
  have hbits := reconstructionBits_le (S.D r) R.pos
  omega

/-- Padded binary-`T` wrapper around `S.reconstructFn`: parses `prog = undelimit cond` and decodes
`T` from `dropDelimited cond` in binary (capped by the unary padding `N = q.2`), then invokes
`S.reconstructFn`. -/
private def reconstructFnBinPadded (q : (List Bool × List Bool) × ℕ) : List Bool :=
  let rw := q.1.1
  let cond := q.1.2
  let N := q.2
  let prog := undelimit cond
  let T := BitString.boundedBinaryValue N (dropDelimited cond).reverse
  S.reconstructFn (rw, encProd encBits encUnary (prog, T))

private theorem computableInPolyTime_reconstructFnBinPadded :
    ComputableInPolyTime S.reconstructFnBinPadded
      (encProd (encProd encBits encBits) encUnary) encBits := by
  have h1 := fst (encProd encBits encBits) encUnary
  have hN := snd (encProd encBits encBits) encUnary
  have hrw := (fst encBits encBits).comp h1
  have hcond := (snd encBits encBits).comp h1
  have hprog := undelimit.comp hcond
  have hT := bitsBoundedBinaryValueWithInput hN (bitsReverse.comp (dropDelimited.comp hcond))
  have hcondUnary :
      ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ =>
          encProd encBits encUnary
            (undelimit q.1.2, BitString.boundedBinaryValue q.2 (dropDelimited q.1.2).reverse))
        (encProd (encProd encBits encBits) encUnary) encBits :=
    (bitsAppend (delimit.comp hprog) ((bitsReplicate true).comp hT)).of_enc_eq fun q => by
      simp only [Function.comp_apply, encBits_apply, encProd_apply, encUnary_apply]
  exact S.computableInPolyTime_reconstructFn.comp (hrw.prod hcondUnary)

private theorem reconstructFnBinPadded_eq (r : ℕ) (R : Reconstruction (S.D r)) (k : Fin (S.L r))
    (prog : List Bool) (T : ℕ) :
    let rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
    let cond := encProd encBits encNat (prog, T)
    S.reconstructFnBinPadded ((rw, cond), 2 ^ (dropDelimited cond).length) =
      List.ofFn ((S.C r).decode (R.guess (evalProgramTest prog T)) k) := by
  dsimp only [reconstructFnBinPadded]
  have hprog : undelimit (encProd encBits encNat (prog, T)) = prog := by simp
  have hdrop : dropDelimited (encProd encBits encNat (prog, T)) = T.bits := by simp
  rw [hprog, hdrop, boundedBinaryValue_two_pow_bits_reverse le_rfl]
  exact S.reconstructFn_eq r R k prog T

/-- Single fixed `MultiTapeTM` executing `S.reconstructFnBinPadded` on binary-`T` pairs
`(rw, encProd encBits encNat (prog, T))` in time polynomial in `(|rw|, |prog|, T)`. -/
private theorem exists_binReconstructTM :
    ∃ (p_rec : Polynomial ℕ) (kTM : ℕ) (State : Type) (_ : Finite State)
      (tm : MultiTapeTM kTM Bool State),
      (∀ s, s + 1 ≤ p_rec.eval s) ∧
      Monotone p_rec.eval ∧
      ∀ {r : ℕ} (R : Reconstruction (S.D r)) (k : Fin (S.L r)) (prog : List Bool) (T t : ℕ),
        let rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
        let cond := encProd encBits encNat (prog, T)
        p_rec.eval (2 * (2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) +
          Nat.clog 2 (S.L r)) + 1 + (2 * prog.length + 1 + T)) ≤ t →
        List.ofFn ((S.C r).decode (R.guess (evalProgramTest prog T)) k) ∈
          ((ofMultiTapeTM tm).run (encProd encBits encBits (rw, cond))).runFor t := by
  have hν : ComputableInPolyTime (fun p : List Bool × List Bool => (dropDelimited p.2).length)
      (encProd encBits encBits) encUnary :=
    length_bits.comp (dropDelimited.comp (snd encBits encBits))
  obtain ⟨C, D, c₀, ⟨kTM, State, hfin, tm, htm⟩, _⟩ :=
    S.computableInPolyTime_reconstructFnBinPadded.exists_computableInO_pad hν
  let p_rec : Polynomial ℕ :=
    Polynomial.C (c₀ * (C * 2 ^ D + 1) + 1) * (Polynomial.X + 1) ^ (2 * D) + Polynomial.X + 1
  refine ⟨p_rec, kTM, State, hfin, tm, ?_, p_rec.monotone_eval, ?_⟩
  · intro s
    simp only [p_rec, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    omega
  · intro r R k prog T t
    dsimp only
    intro ht
    set rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
    set cond := encProd encBits encNat (prog, T)
    set s := 2 * (2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) +
      Nat.clog 2 (S.L r)) + 1 + (2 * prog.length + 1 + T)
    have hlen_rw : rw.length ≤
        2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) :=
      S.length_delimit_bits_append_packReconstruction_le r R k
    have hlen_cond : cond.length = 2 * prog.length + 1 + T.size := by
      simp [cond, encNat_apply, Nat.size_eq_bits_len]
    have hTsize : T.size ≤ T := Nat.size_le_self T
    have hlen_pair : (encProd encBits encBits (rw, cond)).length ≤ s := by
      simp only [length_encProd, encBits_apply, hlen_cond, s]
      omega
    have hdrop_len : (dropDelimited cond).length = T.size := by
      simp [cond, encNat_apply, Nat.size_eq_bits_len]
    have h2T : 2 ^ T.size ≤ 2 * (s + 1) := by
      have := Nat.two_pow_size_le T
      dsimp only [s]
      omega
    have hstep_le :
        c₀ * (C * 2 ^ (D * (dropDelimited cond).length) *
            ((encProd encBits encBits (rw, cond)).length + 1) ^ D + 1) ≤
          p_rec.eval s := by
      have hmul :
          C * 2 ^ (D * (dropDelimited cond).length) *
              ((encProd encBits encBits (rw, cond)).length + 1) ^ D ≤
            C * 2 ^ D * (s + 1) ^ (2 * D) := by
        rw [hdrop_len, mul_comm D T.size, pow_mul]
        calc C * (2 ^ T.size) ^ D * ((encProd encBits encBits (rw, cond)).length + 1) ^ D
            ≤ C * (2 * (s + 1)) ^ D * (s + 1) ^ D := by gcongr
          _ = C * 2 ^ D * (s + 1) ^ (2 * D) := by rw [Nat.mul_pow, two_mul, pow_add]; ring
      have h1_pow : 1 ≤ (s + 1) ^ (2 * D) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbody :
          c₀ * (C * 2 ^ (D * (dropDelimited cond).length) *
              ((encProd encBits encBits (rw, cond)).length + 1) ^ D + 1) ≤
            c₀ * (C * 2 ^ D + 1) * (s + 1) ^ (2 * D) := by
        calc _ ≤ c₀ * (C * 2 ^ D * (s + 1) ^ (2 * D) + (s + 1) ^ (2 * D)) := by gcongr
          _ = c₀ * (C * 2 ^ D + 1) * (s + 1) ^ (2 * D) := by ring
      have hp_eval :
          p_rec.eval s = (c₀ * (C * 2 ^ D + 1) + 1) * (s + 1) ^ (2 * D) + s + 1 := by
        simp [p_rec]
      rw [hp_eval, add_mul, one_mul]
      omega
    have hcomp := htm (rw, cond)
    have hmem_tm : S.reconstructFnBinPadded ((rw, cond), 2 ^ (dropDelimited cond).length) ∈
        ((ofMultiTapeTM tm).run (encProd encBits encBits (rw, cond))).runFor t :=
      mem_ofMultiTapeTM_runFor_iff.mpr ⟨hcomp.2.1.mono (hstep_le.trans ht), hcomp.1⟩
    rwa [S.reconstructFnBinPadded_eq r R k prog T] at hmem_tm

private theorem reconstructFn_mem_of_distinguisher (S : PolyTimeNWScheme)
    {p_rec : Polynomial ℕ} {kTM : ℕ} {State : Type} {tm : MultiTapeTM kTM Bool State}
    (hmem : ∀ {r : ℕ} (R : Reconstruction (S.D r)) (k : Fin (S.L r)) (prog : List Bool) (T t : ℕ),
      let rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
      let cond := encProd encBits encNat (prog, T)
      p_rec.eval (2 * (2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) +
        Nat.clog 2 (S.L r)) + 1 + (2 * prog.length + 1 + T)) ≤ t →
      List.ofFn ((S.C r).decode (R.guess (evalProgramTest prog T)) k) ∈
        ((ofMultiTapeTM tm).run (encProd encBits encBits (rw, cond))).runFor t)
    {r : ℕ} {prog : List Bool} {T t : ℕ} {ε : ℝ}
    {test : (Fin (S.m r) → Bool) → Bool} {x : BitString (S.msgLen r)}
    (hprog : ∀ y : Fin (S.m r) → Bool, [test y] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T)
    (hC : (S.C r).ListDecodes (1 / 2 - ε / S.m r))
    (hε : ε ≤ ((generator (S.D r) ((S.C r).encode x)).realExperiment
        (fun y => PMF.pure (test y)) true).toReal -
      (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal)
    (ht : p_rec.eval (2 * (2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) +
      Nat.clog 2 (S.L r)) + 1 + (2 * prog.length + 1 + T)) ≤ t) :
    ∃ (R : Reconstruction (S.D r)) (k : Fin (S.L r)),
      let rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
      let cond := encProd encBits encNat (prog, T)
      rw.length ≤ 2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) ∧
      cond.length = 2 * prog.length + 1 + T.size ∧
      List.ofFn x ∈ ((ofMultiTapeTM tm).run (encProd encBits encBits (rw, cond))).runFor t := by
  have heval_eq : evalProgramTest prog T = test := evalProgramTest_eq hprog
  obtain ⟨tr, htr⟩ := exists_half_add_div_le_trialAgreement
    (S.D r) ((S.C r).encode x) test (S.hm_pos r) hε
  let R := Reconstruction.ofTrial (S.D r) ((S.C r).encode x) tr
  obtain ⟨k, hk⟩ : ∃ k, (S.C r).decode (R.guess test) k = x := by
    refine hC.exists_decode_eq_of_half_add_le ?_
    rw [Reconstruction.guess_ofTrial]
    simpa only [trialAgreement, eq_comm] using htr
  let cond := encProd encBits encNat (prog, T)
  let rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
  have hlen_rw := S.length_delimit_bits_append_packReconstruction_le r R k
  have hlen_cond : cond.length = 2 * prog.length + 1 + T.size := by
    simp [cond, encNat_apply, Nat.size_eq_bits_len]
  have hmem_tm := hmem R k prog T t ht
  rw [heval_eq, hk] at hmem_tm
  exact ⟨R, k, hlen_rw, hlen_cond, hmem_tm⟩

/-- Direct `condTimeBoundedAt` upper bound on `List.ofFn x` (without `DescriptionMethod.map`
loss) from any distinguisher program `prog` running in `T` steps, conditioned on the binary
encoding `encProd encBits encNat (prog, T)`. -/
theorem nonBlackBox_condTimeBoundedAt_le_of_distinguisher :
    ∃ (p_rec : Polynomial ℕ) (c_rec : ℕ),
      (∀ s, s + 1 ≤ p_rec.eval s) ∧
      Monotone p_rec.eval ∧
      ∀ {r : ℕ} {prog : List Bool} {T t : ℕ} {ε : ℝ}
        {test : (Fin (S.m r) → Bool) → Bool} {x : BitString (S.msgLen r)},
        (∀ y : Fin (S.m r) → Bool, [test y] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T) →
        (S.C r).ListDecodes (1 / 2 - ε / S.m r) →
        ε ≤ ((generator (S.D r) ((S.C r).encode x)).realExperiment
            (fun y => PMF.pure (test y)) true).toReal -
          (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal →
        p_rec.eval (2 * (2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) +
          Nat.clog 2 (S.L r)) + 1 + (2 * prog.length + 1 + T)) ≤ t →
        condTimeBoundedAt t (List.ofFn x) (encProd encBits encNat (prog, T)) ≤
          (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
            2 * r.size + 1 + c_rec : ℕ) := by
  obtain ⟨p_rec, kTM, State, hfin, tm, hp_ge, hp_mono, hmem⟩ := S.exists_binReconstructTM
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let hdr := MultiTapeTM.delimit (eDesc (desc eS eBit tm))
  refine ⟨p_rec, hdr.length, hp_ge, hp_mono, ?_⟩
  intro r prog T t ε test x hprog hC hε ht
  obtain ⟨R, k, hlen_rw, _, hmem_tm⟩ :=
    S.reconstructFn_mem_of_distinguisher hmem hprog hC hε ht
  let cond := encProd encBits encNat (prog, T)
  let rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
  have hrun : ((condUniversalTM cond).run (hdr ++ rw)).runFor t =
      ((ofMultiTapeTM tm).run (encProd encBits encBits (rw, cond))).runFor t := by
    have hprog : condUniversalTMProgram (hdr ++ rw) cond =
        hdr ++ encProd encBits encBits (rw, cond) := by
      simp [condUniversalTMProgram, hdr]
    rw [condUniversalTM_runFor, condUniversalTMRunFor, hprog,
      universalTMRunFor_delimit_eDesc_append]
    rfl
  rw [← hrun] at hmem_tm
  refine condTimeBoundedAt_le_natCast_iff.mpr ⟨hdr ++ rw, ?_, hmem_tm⟩
  rw [List.length_append]
  dsimp only [rw] at *
  omega

/-- **Unconditioned non-black-box `universalTM` compression from a distinguisher program `prog`:**
Combines `S.reconstructFnBinPadded` directly with `universalTM`, encoding `(prog, T)` with binary
`T` (`encProd encBits encNat (prog, T)`) so the description length carries only `T.size = O(log T)`
instead of a linear `+ T` term, while running in polynomial time `t`. -/
theorem nonBlackBox_timeBoundedAt_le_of_distinguisher :
    ∃ (p_rec : Polynomial ℕ) (c_rec : ℕ),
      (∀ s, s + 1 ≤ p_rec.eval s) ∧
      Monotone p_rec.eval ∧
      ∀ {r : ℕ} {prog : List Bool} {T t : ℕ} {ε : ℝ}
        {test : (Fin (S.m r) → Bool) → Bool} {x : BitString (S.msgLen r)},
        (∀ y : Fin (S.m r) → Bool, [test y] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T) →
        (S.C r).ListDecodes (1 / 2 - ε / S.m r) →
        ε ≤ ((generator (S.D r) ((S.C r).encode x)).realExperiment
            (fun y => PMF.pure (test y)) true).toReal -
          (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal →
        p_rec.eval (2 * (2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) +
          Nat.clog 2 (S.L r)) + 1 + (2 * prog.length + 1 + T)) ≤ t →
        timeBoundedAt t (List.ofFn x) ≤
          (2 * (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r)) +
            4 * r.size + 2 * prog.length + T.size + c_rec : ℕ) := by
  obtain ⟨p_rec, kTM, State, hfin, tm, hp_ge, hp_mono, hmem⟩ := S.exists_binReconstructTM
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let hdr := MultiTapeTM.delimit (eDesc (desc eS eBit tm))
  refine ⟨p_rec, hdr.length + 4, hp_ge, hp_mono, ?_⟩
  intro r prog T t ε test x hprog hC hε ht
  obtain ⟨R, k, hlen_rw, hlen_cond, hmem_tm⟩ :=
    S.reconstructFn_mem_of_distinguisher hmem hprog hC hε ht
  let cond := encProd encBits encNat (prog, T)
  let rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
  have hrun : (universalTM.run (hdr ++ encProd encBits encBits (rw, cond))).runFor t =
      ((ofMultiTapeTM tm).run (encProd encBits encBits (rw, cond))).runFor t := by
    rw [universalTM_runFor, universalTMRunFor_delimit_eDesc_append]
    rfl
  rw [← hrun] at hmem_tm
  refine timeBoundedAt_le_natCast_iff.mpr ⟨hdr ++ encProd encBits encBits (rw, cond), ?_, hmem_tm⟩
  simp only [List.length_append, length_encProd, encBits_apply]
  dsimp only [rw, cond] at *
  omega

/-- **Unconditioned non-black-box `levinKt` compression from a distinguisher program `prog`:**
Combines `nonBlackBox_timeBoundedAt_le_of_distinguisher` with `levinKt_le_timeBoundedAt_add`,
yielding `O(log T)` (`T.size + Nat.clog 2 t`) dependence on the distinguisher runtime `T`. -/
theorem nonBlackBox_levinKt_le_of_distinguisher :
    ∃ (p_rec : Polynomial ℕ) (c_rec : ℕ),
      (∀ s, s + 1 ≤ p_rec.eval s) ∧
      Monotone p_rec.eval ∧
      ∀ {r : ℕ} {prog : List Bool} {T : ℕ} {ε : ℝ}
        {test : (Fin (S.m r) → Bool) → Bool} {x : BitString (S.msgLen r)},
        (∀ y : Fin (S.m r) → Bool, [test y] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T) →
        (S.C r).ListDecodes (1 / 2 - ε / S.m r) →
        ε ≤ ((generator (S.D r) ((S.C r).encode x)).realExperiment
            (fun y => PMF.pure (test y)) true).toReal -
          (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal →
        let t := p_rec.eval (2 * (2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) +
          Nat.clog 2 (S.L r)) + 1 + (2 * prog.length + 1 + T))
        levinKt (List.ofFn x) ≤
          (2 * (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r)) +
            4 * r.size + 2 * prog.length + T.size + Nat.clog 2 t + c_rec : ℕ) := by
  obtain ⟨p_rec, c_rec, hp_ge, hp_mono, hbound⟩ := S.nonBlackBox_timeBoundedAt_le_of_distinguisher
  refine ⟨p_rec, c_rec, hp_ge, hp_mono, fun {r prog T ε test x} hprog hC hε => ?_⟩
  dsimp only
  have h1 := hbound hprog hC hε le_rfl
  refine (levinKt_le_timeBoundedAt_add (p_rec.eval (2 * (2 * r.size + 1 + S.m r * 2 ^ S.a r +
    Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r)) + 1 + (2 * prog.length + 1 + T)))
    (List.ofFn x)).trans ?_
  refine (add_le_add_left h1 _).trans_eq ?_
  push_cast
  ring

/-- **Non-black-box conditional compression from a dense random-string test:**
If a program `prog` running
in `T` steps accepts at least a `δ` fraction of `m r`-bit strings—all having `K^{t'}_N ≥ s`—while
every output of `generator (S.D r) ((S.C r).encode x)` has `K^{t'}_N < s`, then `condTimeBoundedAt`
of `List.ofFn x` given binary `(prog, T)` is bounded by `m * 2^a + O(log m + log L + log r)`. -/
theorem nonBlackBox_condTimeBoundedAt_le_of_random :
    ∃ (p_rec : Polynomial ℕ) (c_rec : ℕ),
      (∀ s, s + 1 ≤ p_rec.eval s) ∧
      Monotone p_rec.eval ∧
      ∀ {r : ℕ} {prog : List Bool} {T t : ℕ} {δ : ℝ}
        {test : (Fin (S.m r) → Bool) → Bool}
        {N : DescriptionMethod (Fin (S.m r) → Bool)} {t' s : ℕ}
        {x : BitString (S.msgLen r)},
        (∀ y : Fin (S.m r) → Bool,
          [!test y] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T) →
        (S.C r).ListDecodes (1 / 2 - δ / S.m r) →
        δ ≤ Finset.dens {y : Fin (S.m r) → Bool | test y = true} →
        (∀ y, test y = true → (s : ℕ∞) ≤ N.etimeBoundedComplexity t' y) →
        (∀ z, N.etimeBoundedComplexity t' (generator (S.D r) ((S.C r).encode x) z) < s) →
        p_rec.eval (2 * (2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) +
          Nat.clog 2 (S.L r)) + 1 + (2 * prog.length + 1 + T)) ≤ t →
        condTimeBoundedAt t (List.ofFn x) (encProd encBits encNat (prog, T)) ≤
          (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
            2 * r.size + 1 + c_rec : ℕ) := by
  obtain ⟨p_rec, c_rec, hp_ge, hp_mono, hbound⟩ :=
    S.nonBlackBox_condTimeBoundedAt_le_of_distinguisher
  refine ⟨p_rec, c_rec, hp_ge, hp_mono,
    fun {r prog T t δ test N t' s x} hprog hC hδ hrand hlow ht => ?_⟩
  refine hbound (test := fun y => !test y) hprog hC ?_ ht
  refine hδ.trans_eq
    (Generator.toReal_realExperiment_sub_toReal_idealExperiment_not _ fun z => ?_).symm
  exact Bool.eq_false_iff.mpr fun h => (hlow z).not_ge (hrand _ h)

end PolyTimeNWScheme

/-! ### Bridge from `condUniversalTM` to `Partrec.condUniversal` and `SymmetryOfInformation` -/

/-- `condUniversalTMRunFor` is computable in Mathlib's `Computable` sense on `(p, y, t)`. -/
private theorem computable_condUniversalTMRunFor :
    Computable
      (fun pyt : List Bool × List Bool × ℕ =>
        let (p, y, t) := pyt
        condUniversalTMRunFor p y t) := by
  have h := computableInPolyTime_condUniversalTMRunFor.isComputable.computable_option_bits
    (computable_encProd Computable.id (computable_encProd Computable.id computable_encUnary))
  exact h.of_eq fun ⟨p, y, t⟩ => rfl

private theorem computable₂_condUniversalTMRunFor_decode :
    Computable₂ (fun (p : ℕ × List Bool) (t : ℕ) =>
      condUniversalTMRunFor p.2 ((decode (α := List Bool) p.1).getD []) t) := by
  have hdec : Computable (fun n : ℕ => (decode (α := List Bool) n).getD []) :=
    Computable.option_getD Computable.decode (Computable.const [])
  have harg : Computable (fun q : (ℕ × List Bool) × ℕ =>
      (q.1.2, (decode (α := List Bool) q.1.1).getD [], q.2)) :=
    Computable.pair (Computable.snd.comp Computable.fst)
      (Computable.pair (hdec.comp (Computable.fst.comp Computable.fst)) Computable.snd)
  exact (computable_condUniversalTMRunFor.comp harg).of_eq fun ⟨⟨_, _⟩, _⟩ => rfl

/-- **`condUniversal` is at most an additive constant worse than `condUniversalTM`:**
there exists `c` such that for all binary strings `x y` and every step budget `t`,
`(condUniversal (encode y)).ecomplexity (encode x) ≤ condTimeBoundedAt t x y + c`. -/
theorem exists_ecomplexity_condUniversal_le_condTimeBoundedAt :
    ∃ c : ℕ, ∀ (t : ℕ) (x y : List Bool),
      (condUniversal (encode y)).ecomplexity (encode x) ≤ condTimeBoundedAt t x y + c := by
  let f : ℕ → List Bool →. ℕ := fun yn q =>
    (Nat.rfindOpt fun t =>
      condUniversalTMRunFor q ((decode (α := List Bool) yn).getD []) t).map encode
  have hf : Partrec₂ f :=
    (Partrec.rfindOpt computable₂_condUniversalTMRunFor_decode).map
      (Computable.encode.comp Computable.snd).to₂
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversal_le_of_partrec₂ hf
  refine ⟨c, fun t x y => ?_⟩
  by_cases htop : condTimeBoundedAt t x y = ⊤
  · simp [htop]
  obtain ⟨p, hp, hlen⟩ := exists_length_eq_etimeBoundedComplexity htop
  have hp_mem : encode x ∈ f (encode y) p := by
    refine Part.mem_map _ ?_
    rw [Nat.rfindOpt_mono (fun ht h =>
      condUniversalTMRunFor_mono p
        ((decode (α := List Bool) (encode y)).getD []) ht h)]
    refine ⟨t, ?_⟩
    simpa [condUniversalTM_runFor, encodek] using hp
  calc (condUniversal (encode y)).ecomplexity (encode x)
      ≤ p.length + c := hc (encode y) p (encode x) hp_mem
    _ = condTimeBoundedAt t x y + c := by rw [hlen]; rfl

/-- **Symmetry of information lower bound for non-black-box NW distinguishers:**
Combining `nonBlackBox_condTimeBoundedAt_le_of_distinguisher`,
`exists_ecomplexity_condUniversal_le_condTimeBoundedAt`, and `SymmetryOfInformation`
(`exists_abs_algorithmicInformation_sub_algorithmicInformation_le`), any distinguisher `(prog, T)`
that achieves advantage `ε` against `generator (S.D r) ((S.C r).encode x)` must itself have plain
Kolmogorov complexity `C(encode (encProd encBits encNat (prog, T)))` at least
`C(encode x) - (S.m r * 2 ^ S.a r + O(log m + log L + log r + log C(x, (prog, T))))`. -/
theorem exists_complexity_distinguisher_ge_of_nw (S : PolyTimeNWScheme) :
    ∃ c_info : ℕ, ∀ {r : ℕ} {prog : List Bool} {T : ℕ} {ε : ℝ}
      {test : (Fin (S.m r) → Bool) → Bool} {x : BitString (S.msgLen r)},
      (∀ y : Fin (S.m r) → Bool, [test y] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T) →
      (S.C r).ListDecodes (1 / 2 - ε / S.m r) →
      ε ≤ ((generator (S.D r) ((S.C r).encode x)).realExperiment
          (fun y => PMF.pure (test y)) true).toReal -
        (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal →
      let cond := encProd encBits encNat (prog, T)
      let B := S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) + 2 * r.size + 1
      (universal.complexity (encode (List.ofFn x)) : ℤ) - B -
          12 * (universal.complexity (Nat.pair (encode cond) (encode (List.ofFn x)))).size -
          c_info ≤
        universal.complexity (encode cond) := by
  obtain ⟨p_rec, c_rec, _, _, hnw⟩ := S.nonBlackBox_condTimeBoundedAt_le_of_distinguisher
  obtain ⟨c_br, hbr⟩ := exists_ecomplexity_condUniversal_le_condTimeBoundedAt
  obtain ⟨c_sym, hsym⟩ := exists_abs_algorithmicInformation_sub_algorithmicInformation_le
  refine ⟨c_rec + c_br + c_sym, fun {r prog T ε test x} hprog hC hε => ?_⟩
  dsimp only
  set cond := encProd encBits encNat (prog, T)
  set t := p_rec.eval (2 * (2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) +
    Nat.clog 2 (S.L r)) + 1 + (2 * prog.length + 1 + T))
  have hcond_tm := hnw hprog hC hε (le_rfl : t ≤ t)
  have hcond_u := (hbr t (List.ofFn x) cond).trans (add_le_add hcond_tm le_rfl)
  rw [← natCast_complexity_condUniversal, ← Nat.cast_add, ENat.natCast_le_natCast] at hcond_u
  have hsym_xy := abs_le.mp (hsym (encode cond) (encode (List.ofFn x)))
  simp only [algorithmicInformation] at hsym_xy
  omega

end Cslib.Kolmogorov.KtNonBlackBox
