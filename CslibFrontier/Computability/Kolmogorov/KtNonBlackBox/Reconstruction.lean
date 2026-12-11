/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.Codec
public import CslibFrontier.Computability.Kolmogorov.SymmetryOfInformation
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Foundations.Data.BitString.List.Binary.Bits
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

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
   * Under `universalTM`, encoding `(cond, rw)` with binary `T` (`encNat T`, bit-length `T.size`)
     delimits the small condition instead of the reconstruction witness, giving program length at
     most `m r * 2 ^ a r + clog 2 (m r) + clog 2 (L r) + 2 * r.size + 4 * Π.length + 2 * T.size +`
     `c₀` (no doubling of `m r * 2 ^ a r`, and `O(|Π| + log T + log r)` overhead with no `+ T`).
3. **Non-black-box distinguisher compression and `SymmetryOfInformation` bridge:**
   * `nonBlackBox_condTimeBoundedAt_le_of_distinguisher` (`MINcKT` / `condTimeBoundedAt`),
   * `nonBlackBox_timeBoundedAt_le_of_distinguisher` (`MINKT` / `timeBoundedAt`),
   * `nonBlackBox_levinKt_le_of_distinguisher` (`MKtP` / `levinKt`),
   * `nonBlackBox_condTimeBoundedAt_le_of_random` (dense test avoiding low-complexity outputs),
   * `exists_ecomplexity_condUniversal_le_condTimeBoundedAt`,
     `exists_complexity_distinguisher_ge_of_nw` (bridge to `SymmetryOfInformation`: any
     distinguisher `(Π, T)` for `x` must have mutual algorithmic information
     `C(Π, T) - C(Π, T | x)` at least `C(x) - (m * 2 ^ a + O(log ...))`).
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
  let rOf : List Bool × List Bool → ℕ := fun p =>
    BitString.boundedBinaryValue (S.scaleBound.eval p.1.length) (undelimit p.1).reverse
  let ovOf : List Bool × List Bool → List (List ℕ) := fun p =>
    if h : unpackPos (S.m (rOf p)) (dropDelimited p.1) < S.m (rOf p)
    then allOverlapCoords (S.D (rOf p)) ⟨_, h⟩ else []
  have hr : ComputableInPolyTime rOf (encProd encBits encBits) encUnary := by polytime [rOf]
  have hm := S.polyTime_m.comp hr
  have hL := S.polyTime_L.comp hr
  have hn := S.polyTime_n.comp hr
  have hov : ComputableInPolyTime ovOf (encProd encBits encBits) encOverlapCoords :=
    S.polyTime_overlaps.comp (hr.prod (by polytime))
  have henum : ComputableInPolyTime (fun p => BitString.enumList (S.n (rOf p)))
      (encProd encBits encBits) (encList encBits) :=
    bitsEnumList_of_polyBounded hn ((S.polyTime_two_pow_n.comp hr).polyBounded_length.mono
      fun p => by simp)
  have hstep : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool =>
        evalPackedGuess (S.m (rOf q.1)) (ovOf q.1)
          (evalProgramTestList (undelimit q.1.2) (dropDelimited q.1.2).length)
          (dropDelimited q.1.1) q.2)
      (encProd (encProd encBits encBits) encBits) encBool :=
    computableInPolyTime_evalPackedGuess (by polytime)
      (hov.comp (fst (encProd encBits encBits) encBits)) (by polytime) (by polytime) (by polytime)
  have hk : ComputableInPolyTime
      (fun p => unpackCandidateIndex (S.m (rOf p)) (S.L (rOf p)) (ovOf p) (dropDelimited p.1))
      (encProd encBits encBits) encUnary := by polytime
  exact S.polyTime_decode.comp (hr.prod ((mapToBitsWithInput henum hstep).prod hk))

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
`S.reconstructFn`. When `swapped = false`, `q.1 = (rw, cond)` (matching `condUniversalTM`);
when `swapped = true`, `q.1 = (cond, rw)` (avoiding delimiting the larger witness `rw` under
`universalTM`). -/
private def reconstructFnBinPadded (swapped : Bool) (q : (List Bool × List Bool) × ℕ) :
    List Bool :=
  let rw := if swapped then q.1.2 else q.1.1
  let cond := if swapped then q.1.1 else q.1.2
  let prog := undelimit cond
  let T := BitString.boundedBinaryValue q.2 (dropDelimited cond).reverse
  S.reconstructFn (rw, encProd encBits encUnary (prog, T))

private theorem computableInPolyTime_reconstructFnBinPadded (swapped : Bool) :
    ComputableInPolyTime (S.reconstructFnBinPadded swapped)
      (encProd (encProd encBits encBits) encUnary) encBits := by
  have hrw : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ =>
      if swapped then q.1.2 else q.1.1) (encProd (encProd encBits encBits) encUnary) encBits := by
    cases swapped <;> polytime
  have hcond : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ =>
      if swapped then q.1.1 else q.1.2) (encProd (encProd encBits encBits) encUnary) encBits := by
    cases swapped <;> polytime
  have hcondUnary : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ =>
        let cond := if swapped then q.1.1 else q.1.2
        delimit (undelimit cond) ++
          List.replicate (BitString.boundedBinaryValue q.2 (dropDelimited cond).reverse) true)
      (encProd (encProd encBits encBits) encUnary) encBits := by polytime
  exact S.computableInPolyTime_reconstructFn.comp
    (hrw.prod (hcondUnary.of_enc_eq fun _ => by simp [encProd_apply, encUnary_apply]))

private theorem reconstructFnBinPadded_eq (swapped : Bool) (r : ℕ) (R : Reconstruction (S.D r))
    (k : Fin (S.L r)) (prog : List Bool) (T : ℕ) :
    let rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
    let cond := encProd encBits encNat (prog, T)
    let p := if swapped then (cond, rw) else (rw, cond)
    S.reconstructFnBinPadded swapped (p, 2 ^ (dropDelimited cond).length) =
      List.ofFn ((S.C r).decode (R.guess (evalProgramTest prog T)) k) := by
  cases swapped <;> dsimp only [reconstructFnBinPadded] <;>
    simp only [Bool.false_eq_true, ↓reduceIte, encProd_apply, undelimit_delimit_append,
      dropDelimited_delimit_append, encBits_apply, encNat_apply,
      BitString.boundedBinaryValue_two_pow_bits_reverse le_rfl] <;>
    exact S.reconstructFn_eq r R k prog T

/-- Single fixed `universalTM` machine description executing `S.reconstructFnBinPadded swapped` on
binary-`T` pairs in time polynomial in
`S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) + 2 * r.size + 2 * prog.length + T +`
`2`. -/
private theorem exists_binReconstructTM (swapped : Bool) :
    ∃ (p_rec : Polynomial ℕ) (progHdr : List Bool),
      (∀ s, s + 1 ≤ p_rec.eval s) ∧
      ∀ {r : ℕ} (R : Reconstruction (S.D r)) (k : Fin (S.L r)) (prog : List Bool) (T t : ℕ),
        let rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
        let cond := encProd encBits encNat (prog, T)
        let inp := encProd encBits encBits (if swapped then (cond, rw) else (rw, cond))
        p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 2 * prog.length + T + 2) ≤ t →
        List.ofFn ((S.C r).decode (R.guess (evalProgramTest prog T)) k) ∈
          universalTMRunFor (delimit progHdr ++ inp) t := by
  have hν : ComputableInPolyTime
      (fun p : List Bool × List Bool => (dropDelimited (if swapped then p.1 else p.2)).length)
      (encProd encBits encBits) encUnary := by
    cases swapped <;> polytime
  obtain ⟨C, D, c₀, ⟨kTM, State, hfin, tm, htm⟩, _⟩ :=
    (S.computableInPolyTime_reconstructFnBinPadded swapped).exists_computableInO_pad hν
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let progHdr := eDesc (desc eS eBit tm)
  let p_rec : Polynomial ℕ :=
    Polynomial.C (c₀ * (C * 4 ^ D + 1) + 1) * (Polynomial.X + 1) ^ (2 * D) + Polynomial.X + 1
  refine ⟨p_rec, progHdr, fun s => by simp [p_rec], fun {r} R k prog T t ht => ?_⟩
  set rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
  set cond := encProd encBits encNat (prog, T)
  set p := if swapped then (cond, rw) else (rw, cond)
  set s := S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
    2 * r.size + 2 * prog.length + T + 2
  have hlen_rw : rw.length ≤ _ := S.length_delimit_bits_append_packReconstruction_le r R k
  have hlen_cond : cond.length = 2 * prog.length + 1 + T.size := by
    simp [cond, encNat_apply, Nat.size_eq_bits_len]
  have hlen_pair : (encProd encBits encBits p).length + 1 ≤ 2 * (s + 1) := by
    have := Nat.size_le_self T
    cases swapped <;> dsimp only [p, s] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      enc_len [hlen_cond]
  have hdrop_len : (dropDelimited (if swapped then p.1 else p.2)).length = T.size := by
    cases swapped <;> simp [p, cond, encNat_apply, Nat.size_eq_bits_len]
  have h2T : 2 ^ T.size ≤ 2 * (s + 1) := (Nat.two_pow_size_le T).trans (by omega)
  have hstep_le :
      c₀ * (C * 2 ^ (D * (dropDelimited (if swapped then p.1 else p.2)).length) *
          ((encProd encBits encBits p).length + 1) ^ D + 1) ≤ p_rec.eval s := by
    have hmul : C * 2 ^ (D * (dropDelimited (if swapped then p.1 else p.2)).length) *
        ((encProd encBits encBits p).length + 1) ^ D ≤ C * 4 ^ D * (s + 1) ^ (2 * D) := by
      rw [hdrop_len, mul_comm D T.size, pow_mul]
      calc C * (2 ^ T.size) ^ D * ((encProd encBits encBits p).length + 1) ^ D
          ≤ C * (2 * (s + 1)) ^ D * (2 * (s + 1)) ^ D := by gcongr
        _ = C * (2 * 2) ^ D * (s + 1) ^ (2 * D) := by
            rw [Nat.mul_pow, Nat.mul_pow, two_mul, pow_add]
            ring
    have h1_pow : 1 ≤ (s + 1) ^ (2 * D) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hp_eval : p_rec.eval s = (c₀ * (C * 4 ^ D + 1) + 1) * (s + 1) ^ (2 * D) + s + 1 := by
      simp [p_rec]
    nlinarith
  have hdrop_eq : (dropDelimited (if swapped then p.1 else p.2)).length =
      (dropDelimited cond).length := by cases swapped <;> rfl
  rw [universalTMRunFor_delimit_eDesc_append, ← S.reconstructFnBinPadded_eq swapped r R k prog T,
    ← hdrop_eq]
  exact mem_ofMultiTapeTM_runFor_iff.mpr ⟨(htm p).2.1.mono (hstep_le.trans ht), (htm p).1⟩

private theorem reconstructFn_mem_of_distinguisher (S : PolyTimeNWScheme) (swapped : Bool)
    {p_rec : Polynomial ℕ} {progHdr : List Bool}
    (hmem : ∀ {r : ℕ} (R : Reconstruction (S.D r)) (k : Fin (S.L r)) (prog : List Bool) (T t : ℕ),
      let rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
      let cond := encProd encBits encNat (prog, T)
      let inp := encProd encBits encBits (if swapped then (cond, rw) else (rw, cond))
      p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
        2 * r.size + 2 * prog.length + T + 2) ≤ t →
      List.ofFn ((S.C r).decode (R.guess (evalProgramTest prog T)) k) ∈
        universalTMRunFor (delimit progHdr ++ inp) t)
    {r : ℕ} {prog : List Bool} {T t : ℕ} {ε : ℝ}
    {test : (Fin (S.m r) → Bool) → Bool} {x : BitString (S.msgLen r)}
    (hprog : ∀ y : Fin (S.m r) → Bool, [test y] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T)
    (hC : (S.C r).ListDecodes (1 / 2 - ε / S.m r))
    (hε : ε ≤ ((generator (S.D r) ((S.C r).encode x)).realExperiment
        (fun y => PMF.pure (test y)) true).toReal -
      (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal)
    (ht : p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
      2 * r.size + 2 * prog.length + T + 2) ≤ t) :
    ∃ (R : Reconstruction (S.D r)) (k : Fin (S.L r)),
      let rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
      let cond := encProd encBits encNat (prog, T)
      let inp := encProd encBits encBits (if swapped then (cond, rw) else (rw, cond))
      rw.length ≤ 2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) ∧
      cond.length = 2 * prog.length + 1 + T.size ∧
      List.ofFn x ∈ universalTMRunFor (delimit progHdr ++ inp) t := by
  have heval_eq : evalProgramTest prog T = test := evalProgramTest_eq hprog
  obtain ⟨tr, htr⟩ := exists_half_add_div_le_trialAgreement
    (S.D r) ((S.C r).encode x) test (S.hm_pos r) hε
  let R := Reconstruction.ofTrial (S.D r) ((S.C r).encode x) tr
  obtain ⟨k, hk⟩ : ∃ k, (S.C r).decode (R.guess test) k = x := by
    refine hC.exists_decode_eq_of_half_add_le ?_
    rw [Reconstruction.guess_ofTrial]
    simpa only [trialAgreement, eq_comm] using htr
  let cond := encProd encBits encNat (prog, T)
  have hlen_cond : cond.length = 2 * prog.length + 1 + T.size := by
    simp [cond, encNat_apply, Nat.size_eq_bits_len]
  have hmem_tm := hmem R k prog T t ht
  rw [heval_eq, hk] at hmem_tm
  exact ⟨R, k, S.length_delimit_bits_append_packReconstruction_le r R k, hlen_cond, hmem_tm⟩

/-- Direct `condTimeBoundedAt` upper bound on `List.ofFn x` (without `DescriptionMethod.map`
loss) from any distinguisher program `prog` running in `T` steps, conditioned on the binary
encoding `encProd encBits encNat (prog, T)`. -/
theorem nonBlackBox_condTimeBoundedAt_le_of_distinguisher :
    ∃ (p_rec : Polynomial ℕ) (c_rec : ℕ),
      (∀ s, s + 1 ≤ p_rec.eval s) ∧
      ∀ {r : ℕ} {prog : List Bool} {T t : ℕ} {ε : ℝ}
        {test : (Fin (S.m r) → Bool) → Bool} {x : BitString (S.msgLen r)},
        (∀ y : Fin (S.m r) → Bool, [test y] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T) →
        (S.C r).ListDecodes (1 / 2 - ε / S.m r) →
        ε ≤ ((generator (S.D r) ((S.C r).encode x)).realExperiment
            (fun y => PMF.pure (test y)) true).toReal -
          (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal →
        p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 2 * prog.length + T + 2) ≤ t →
        condTimeBoundedAt t (List.ofFn x) (encProd encBits encNat (prog, T)) ≤
          (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
            2 * r.size + 1 + c_rec : ℕ) := by
  obtain ⟨p_rec, progHdr, hp_ge, hmem⟩ := S.exists_binReconstructTM false
  refine ⟨p_rec, (delimit progHdr).length, hp_ge, fun {r prog T t ε test x} hprog hC hε ht => ?_⟩
  obtain ⟨R, k, hlen_rw, _, hmem_tm⟩ :=
    S.reconstructFn_mem_of_distinguisher false hmem hprog hC hε ht
  set cond := encProd encBits encNat (prog, T)
  set rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
  refine condTimeBoundedAt_le_natCast_iff.mpr ⟨delimit progHdr ++ rw, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · simpa [condUniversalTM_runFor, condUniversalTMRunFor, condUniversalTMProgram] using hmem_tm

/-- **Unconditioned non-black-box `universalTM` compression from a distinguisher program `prog`:**
Combines `S.reconstructFnBinPadded true` directly with `universalTM`, encoding `(cond, rw)` so the
delimited prefix is the small condition `encProd encBits encNat (prog, T)` rather than `rw`. This
avoids doubling `S.m r * 2 ^ S.a r` and charges only `4 * prog.length + 2 * T.size` instead of a
linear `+ T` term, while running in polynomial time `t`. -/
theorem nonBlackBox_timeBoundedAt_le_of_distinguisher :
    ∃ (p_rec : Polynomial ℕ) (c_rec : ℕ),
      (∀ s, s + 1 ≤ p_rec.eval s) ∧
      ∀ {r : ℕ} {prog : List Bool} {T t : ℕ} {ε : ℝ}
        {test : (Fin (S.m r) → Bool) → Bool} {x : BitString (S.msgLen r)},
        (∀ y : Fin (S.m r) → Bool, [test y] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T) →
        (S.C r).ListDecodes (1 / 2 - ε / S.m r) →
        ε ≤ ((generator (S.D r) ((S.C r).encode x)).realExperiment
            (fun y => PMF.pure (test y)) true).toReal -
          (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal →
        p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 2 * prog.length + T + 2) ≤ t →
        timeBoundedAt t (List.ofFn x) ≤
          (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
            2 * r.size + 4 * prog.length + 2 * T.size + c_rec : ℕ) := by
  obtain ⟨p_rec, progHdr, hp_ge, hmem⟩ := S.exists_binReconstructTM true
  refine ⟨p_rec, (delimit progHdr).length + 4, hp_ge,
    fun {r prog T t ε test x} hprog hC hε ht => ?_⟩
  obtain ⟨R, k, hlen_rw, hlen_cond, hmem_tm⟩ :=
    S.reconstructFn_mem_of_distinguisher true hmem hprog hC hε ht
  set cond := encProd encBits encNat (prog, T)
  set rw := delimit r.bits ++ packReconstruction (S.D r) (S.L r) R k
  refine timeBoundedAt_le_natCast_iff.mpr
    ⟨delimit progHdr ++ encProd encBits encBits (cond, rw), ?_,
      by simpa [universalTM_runFor] using hmem_tm⟩
  enc_len [hlen_cond]

/-- **Unconditioned non-black-box `levinKt` compression from a distinguisher program `prog`:**
Combines `nonBlackBox_timeBoundedAt_le_of_distinguisher` with `levinKt_le_timeBoundedAt_add`,
yielding `O(log T)` (`2 * T.size + Nat.clog 2 t`) dependence on the distinguisher runtime `T`. -/
theorem nonBlackBox_levinKt_le_of_distinguisher :
    ∃ (p_rec : Polynomial ℕ) (c_rec : ℕ),
      (∀ s, s + 1 ≤ p_rec.eval s) ∧
      ∀ {r : ℕ} {prog : List Bool} {T : ℕ} {ε : ℝ}
        {test : (Fin (S.m r) → Bool) → Bool} {x : BitString (S.msgLen r)},
        (∀ y : Fin (S.m r) → Bool, [test y] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T) →
        (S.C r).ListDecodes (1 / 2 - ε / S.m r) →
        ε ≤ ((generator (S.D r) ((S.C r).encode x)).realExperiment
            (fun y => PMF.pure (test y)) true).toReal -
          (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal →
        let t := p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 2 * prog.length + T + 2)
        levinKt (List.ofFn x) ≤
          (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
            2 * r.size + 4 * prog.length + 2 * T.size + Nat.clog 2 t + c_rec : ℕ) := by
  obtain ⟨p_rec, c_rec, hp_ge, hbound⟩ := S.nonBlackBox_timeBoundedAt_le_of_distinguisher
  refine ⟨p_rec, c_rec, hp_ge, fun {r prog T ε test x} hprog hC hε => ?_⟩
  dsimp only
  have h1 := hbound hprog hC hε le_rfl
  refine (levinKt_le_timeBoundedAt_add (p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) +
    Nat.clog 2 (S.L r) + 2 * r.size + 2 * prog.length + T + 2)) (List.ofFn x)).trans ?_
  refine (add_le_add_left h1 _).trans_eq ?_
  push_cast
  ring

/-- **Non-black-box conditional compression from a dense random-string test:**
If `test` holds on at least a `δ` fraction of `m r`-bit strings—all having `K^{t'}_N ≥ s`—while
every output of `generator (S.D r) ((S.C r).encode x)` has `K^{t'}_N < s`, and a program `prog`
running in `T` steps computes `!test` (outputting `false` on the dense set `{y | test y = true}`
and `true` on every generator output), then `condTimeBoundedAt` of `List.ofFn x` given binary
`(prog, T)` is bounded by `m * 2^a + O(log m + log L + log r)`. -/
theorem nonBlackBox_condTimeBoundedAt_le_of_random :
    ∃ (p_rec : Polynomial ℕ) (c_rec : ℕ),
      (∀ s, s + 1 ≤ p_rec.eval s) ∧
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
        p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 2 * prog.length + T + 2) ≤ t →
        condTimeBoundedAt t (List.ofFn x) (encProd encBits encNat (prog, T)) ≤
          (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
            2 * r.size + 1 + c_rec : ℕ) := by
  obtain ⟨p_rec, c_rec, hp_ge, hbound⟩ := S.nonBlackBox_condTimeBoundedAt_le_of_distinguisher
  refine ⟨p_rec, c_rec, hp_ge,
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
that achieves advantage `ε` against `generator (S.D r) ((S.C r).encode x)` has mutual algorithmic
information `C(cond) - C(cond | x)` (where `cond = encProd encBits encNat (prog, T)`) at least
`C(encode x) - (S.m r * 2 ^ S.a r + O(log m + log L + log r + log C(cond, x)))`. -/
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
        (universal.complexity (encode cond) : ℤ) -
          (condUniversal (encode (List.ofFn x))).complexity (encode cond) := by
  obtain ⟨p_rec, c_rec, _, hnw⟩ := S.nonBlackBox_condTimeBoundedAt_le_of_distinguisher
  obtain ⟨c_br, hbr⟩ := exists_ecomplexity_condUniversal_le_condTimeBoundedAt
  obtain ⟨c_sym, hsym⟩ := exists_abs_algorithmicInformation_sub_algorithmicInformation_le
  refine ⟨c_rec + c_br + c_sym, fun {r prog T ε test x} hprog hC hε => ?_⟩
  dsimp only
  set cond := encProd encBits encNat (prog, T)
  set t := p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
    2 * r.size + 2 * prog.length + T + 2)
  have hcond_tm := hnw hprog hC hε (le_rfl : t ≤ t)
  have hcond_u := (hbr t (List.ofFn x) cond).trans (add_le_add hcond_tm le_rfl)
  rw [← natCast_complexity_condUniversal, ← Nat.cast_add, ENat.natCast_le_natCast] at hcond_u
  have hsym_xy := abs_le.mp (hsym (encode cond) (encode (List.ofFn x)))
  simp only [algorithmicInformation] at hsym_xy
  omega

end Cslib.Kolmogorov.KtNonBlackBox
