/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.IdealSign
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.OracleSimulation
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Computability.Probabilistic.QueryBounds
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Native Two-Pass Forking Extractor and PPT Realization for Word-Level LSAG

This module defines the deterministic replay handler, post-processing verification/walk/selection
pipeline, pre-sampled simulation banks, and strict-PPT discrete-logarithm extractor
(`lsagGenericDLAdversary`) shared by the EUF-CMA unforgeability and computational `t`-linkability
reductions for word-level LSAG signatures, together with the standalone PPT ideal signing sampler
(`lsagSampleIdealSign`) and common public-input length bounds.

## Main definitions

* `Cslib.Crypto.WordLSAGForkEntry`, `WordLSAGSignBank`, `WordLSAGForkState`,
  `WordLSAGForkBanks`, `WordLSAGForkContext`, `WordLSAGForkPassInput`, `WordLSAGForkOut`:
  structured state and I/O records for the native two-pass forking extractor.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagGenericDLAdversary`: unified two-pass forking
  discrete-logarithm extractor targeting both EUF-CMA (`isLink = false`) and `t`-linkability
  (`isLink = true`).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagSampleIdealSign`,
  `LSAGSampleIdealSignParams`, `LSAGSampleIdealSignIn`: strict-PPT ideal signing sampler and its
  framed encodings.

## Main results

* `isPPTOn_lsagGenericDLAdversary`: uniform strict-PPT certificate for `lsagGenericDLAdversary`.
* `isPPTOn_lsagSampleIdealSign`, `closeTo_lsagSampleIdealSign_ideal`,
  `length_lsagSampleIdealSign_table_le`, `length_lsagSampleIdealSign_sig_le`: strict-PPT
  realization, ideal closeness, and table/signature length bounds for `lsagSampleIdealSign`.
* `length_decoderWordLSAGSignReq_ring_le`, `exists_length_encWordLSAGPublicInput_both_le`:
  polynomial length bounds for decoded signing requests and public inputs.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Fork-pass data structures and framed encodings -/

/-- One recorded entry in the native forking random-oracle table. `tag = 0` marks entries
programmed by simulated `Sign` calls; `tag = pos + 1` marks `Hash` queries at index `pos`. -/
@[ext]
structure WordLSAGForkEntry where
  /-- Queried input word (`lsagHashPointWord`). -/
  point : List Bool
  /-- Cached `m`-bit digest word. -/
  ans : List Bool
  /-- One-based external `Hash` index (`0` if programmed by `Sign`). -/
  tag : ℕ
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGForkEntry`. -/
private enc_structure encWordLSAGForkEntry : WordLSAGForkEntry where
  point : encBits, ans : encBits, tag : encUnary

/-- Presampled coins `(sWords, cWords)` consumed by one simulated `Sign` call. -/
@[ext]
structure WordLSAGSignBank where
  /-- `maxRing` canonical response scalar words. -/
  sWords : List (List Bool)
  /-- `maxRing` `m`-bit challenge words. -/
  cWords : List (List Bool)
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGSignBank`. -/
private enc_structure encWordLSAGSignBank : WordLSAGSignBank where
  sWords : (encList encBits), cWords : (encList encBits)

/-- Native stateful replay state used inside `lsagForkStep`. -/
@[ext]
structure WordLSAGForkState where
  /-- Random-oracle table mapping query words to digests and tags. -/
  table : List WordLSAGForkEntry
  /-- Signed `(ring, msg)` pairs recorded during adversary execution. -/
  signedPairs : List (List (List Bool) × List Bool)
  /-- Honest public keys queried via `Sign`. -/
  signedHonestKeys : List (List Bool)
  /-- Number of simulated `Sign` queries consumed so far. -/
  simIdx : ℕ
  /-- Number of fresh external `Hash` answers consumed so far. -/
  hashCount : ℕ
  /-- Total oracle calls handled so far. -/
  used : ℕ
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGForkState`. -/
private enc_structure encWordLSAGForkState : WordLSAGForkState where
  table : (encList encWordLSAGForkEntry),
  signedPairs : (encList (encProd (encList encBits) encBits)),
  signedHonestKeys : (encList encBits),
  simIdx : encUnary, hashCount : encUnary, used : encUnary

/-- Pre-sampled banks supplying ideal `Sign` transcripts and external `Hash` answers. -/
@[ext]
structure WordLSAGForkBanks where
  /-- Pre-sampled `Sign` simulation banks (one per adversary call). -/
  simBanks : List WordLSAGSignBank
  /-- Pre-sampled `m`-bit external `Hash` answer words. -/
  answers : List (List Bool)
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGForkBanks`. -/
private enc_structure encWordLSAGForkBanks : WordLSAGForkBanks where
  simBanks : (encList encWordLSAGSignBank), answers : (encList encBits)

/-- Public and guessed parameters passed to one native forking pass. -/
@[ext]
structure WordLSAGForkContext (F : DecodablePrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d`. -/
  desc : F.Desc
  /-- Challenge bit width `m`. -/
  chalBits : ℕ
  /-- Encoded linkability tag base `h`. -/
  tagBase : List Bool
  /-- Honest public key list `pkList`. -/
  pkList : List (List Bool)
  /-- Scalar word for `β` where `h = β • g`. -/
  beta : ℕ
  /-- Ring length bound on decoded verification targets. -/
  maxVerify : ℕ
  /-- Guessed ring step `k*`. -/
  kStarGuess : ℕ
  /-- Guessed query index `pos((k* + 1) % L)`. -/
  qNextGuess : ℕ

/-- Framed word encoding of `WordLSAGForkContext F`. -/
private enc_structure encWordLSAGForkContext (F : DecodablePrimeOrderGroupFamily) :
    WordLSAGForkContext F where
  secParam : encUnary, desc : F.encDesc, chalBits : encUnary,
  tagBase : encBits, pkList : (encList encBits), beta : encNat,
  maxVerify : encUnary, kStarGuess : encUnary, qNextGuess : encUnary

/-- Complete input tuple for `lsagForkRun` and `lsagGenericForkPass`. -/
@[ext]
structure WordLSAGForkPassInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Replay context and guessed indices. -/
  ctx : WordLSAGForkContext F
  /-- Guarded saved-coin tape prefix of the adversary machine. -/
  coins : List Bool
  /-- Pre-sampled simulation and answer banks. -/
  banks : WordLSAGForkBanks

/-- Framed word encoding of `WordLSAGForkPassInput F`. -/
private enc_structure encWordLSAGForkPassInput (F : DecodablePrimeOrderGroupFamily) :
    WordLSAGForkPassInput F where
  ctx : (encWordLSAGForkContext F), coins : encBits, banks : encWordLSAGForkBanks

/-- Output emitted by a native forking pass for discrete-log extraction. -/
@[ext]
structure WordLSAGForkOut where
  /-- Encoded fork position (`0` = reject, `j + 1` = fork at index `j`). -/
  forkCode : ℕ
  /-- Target public key extracted at `(k* + 1) % L`. -/
  pkTarget : List Bool
  /-- Signature key image word `I`. -/
  keyImage : List Bool
  /-- Response scalar word `s_{(k* + 1) % L}`. -/
  sTarget : List Bool
  /-- Challenge bit word `c_{(k* + 1) % L}`. -/
  cNext : List Bool
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGForkOut`. -/
private enc_structure encWordLSAGForkOut : WordLSAGForkOut where
  forkCode : encUnary, pkTarget : encBits, keyImage : encBits, sTarget : encBits, cNext : encBits

/-- Accumulator carried across deterministic ring-verification steps. -/
@[ext]
structure LSAGVerifyAcc where
  /-- Current challenge word `c_t`. -/
  curC : List Bool
  /-- Current tagged random-oracle table. -/
  tbl : List WordLSAGForkEntry
  /-- Number of external `Hash` answers consumed so far. -/
  count : ℕ
  deriving DecidableEq

/-- Framed word encoding of `LSAGVerifyAcc`. -/
private enc_structure encLSAGVerifyAcc : LSAGVerifyAcc where
  curC : encBits, tbl : (encList encWordLSAGForkEntry), count : encUnary

/-- Result of deterministic verification of one or more LSAG signatures against an answer bank. -/
@[ext]
structure LSAGVerifyRes where
  /-- Whether all signatures verified. -/
  ok : Bool
  /-- Updated tagged random-oracle table. -/
  table : List WordLSAGForkEntry
  /-- Updated external `Hash` answer counter. -/
  count : ℕ
  deriving DecidableEq

/-- Framed word encoding of `LSAGVerifyRes`. -/
private enc_structure encLSAGVerifyRes : LSAGVerifyRes where
  ok : encBool, table : (encList encWordLSAGForkEntry), count : encUnary

/-- Target-signature selection emitted from the raw adversary output word and fork state. -/
@[ext]
structure LSAGTargetSelection where
  /-- Whether decoding and structural preconditions succeeded. -/
  preOk : Bool
  /-- Full list of signatures to verify against the answer bank. -/
  verifySigs : List WordLSAGForge
  /-- Selected target forgery for discrete-log extraction. -/
  target : WordLSAGForge
  deriving DecidableEq

/-- Framed word encoding of `LSAGTargetSelection`. -/
private enc_structure encLSAGTargetSelection : LSAGTargetSelection where
  preOk : encBool, verifySigs : (encList encWordLSAGForge), target : encWordLSAGForge

/-- Accumulator recording query tags and challenges during the deterministic verification walk. -/
@[ext]
structure LSAGWalkAcc where
  /-- Current challenge word `c_t`. -/
  curC : List Bool
  /-- Reversed list of table tags visited at steps `0, …, t - 1`. -/
  tagsRev : List ℕ
  /-- Reversed list of challenge words `c_0, …, c_{t - 1}`. -/
  csRev : List (List Bool)
  deriving DecidableEq

/-- Framed word encoding of `LSAGWalkAcc`. -/
private enc_structure encLSAGWalkAcc : LSAGWalkAcc where
  curC : encBits, tagsRev : (encList encUnary), csRev : (encList encBits)

/-- Combined selection, verification, and walk outputs consumed by `lsagGenericForkFinish`. -/
@[ext]
structure LSAGFinWalkOut where
  /-- Target selection output. -/
  sel : LSAGTargetSelection
  /-- Deterministic verification output. -/
  ver : LSAGVerifyRes
  /-- Ordered query tags along the target ring walk. -/
  tags : List ℕ
  /-- Ordered challenge words along the target ring walk. -/
  cs : List (List Bool)
  deriving DecidableEq

/-- Framed word encoding of `LSAGFinWalkOut`. -/
private enc_structure encLSAGFinWalkOut : LSAGFinWalkOut where
  sel : encLSAGTargetSelection, ver : encLSAGVerifyRes,
  tags : (encList encUnary), cs : (encList encBits)

/-- Pre-sampled key/index/coin-tape record drawn in the first stage of `lsagGenericDLAdversary`. -/
@[ext]
structure LSAGSampledKeys where
  /-- Guessed honest-key embedding position `iTarget`. -/
  iTarget : ℕ
  /-- Tag-base exponent `β`. -/
  beta : ℕ
  /-- Sampled honest key exponents. -/
  sks : List ℕ
  /-- Saved random coin tape for the adversary machine. -/
  tape : List Bool
  deriving DecidableEq

/-- Framed word encoding of `LSAGSampledKeys`. -/
private enc_structure encLSAGSampledKeys : LSAGSampledKeys where
  iTarget : encUnary, beta : encNat, sks : (encList encNat), tape : encBits

/-- Pre-sampled simulation banks, answer tapes, and fork-index guesses drawn in the second stage
of `lsagGenericDLAdversary`. -/
@[ext]
structure LSAGSampledBanks where
  /-- Pre-sampled `Sign` simulation banks. -/
  simBanks : List WordLSAGSignBank
  /-- First-pass external `Hash` answer tape. -/
  answers : List (List Bool)
  /-- Second-pass replacement external `Hash` answer tape. -/
  answers' : List (List Bool)
  /-- Guessed ring step `k*`. -/
  kStarGuess : ℕ
  /-- Guessed query index `pos((k* + 1) % L)`. -/
  qNextGuess : ℕ
  deriving DecidableEq

/-- Framed word encoding of `LSAGSampledBanks`. -/
private enc_structure encLSAGSampledBanks : LSAGSampledBanks where
  simBanks : (encList encWordLSAGSignBank), answers : (encList encBits),
  answers' : (encList encBits), kStarGuess : encUnary, qNextGuess : encUnary

namespace DecodablePrimeOrderGroupFamily

/-! ### Compositional `@[local fun_prop]` bridges for `Scheme.lean` primitives -/

@[local fun_prop]
private theorem computableInPolyTime_lsagIsScalarWord_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {w : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => F.lsagIsScalarWord (d x) (w x)) enc encBool :=
  F.computableInPolyTime_lsagIsScalarWord.comp (hd.prod hw)

@[local fun_prop]
private theorem computableInPolyTime_lsagStepCommitWord_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {hWord ki pk s c : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hh : ComputableInPolyTime hWord enc encBits)
    (hki : ComputableInPolyTime ki enc encBits) (hpk : ComputableInPolyTime pk enc encBits)
    (hs : ComputableInPolyTime s enc encBits) (hc : ComputableInPolyTime c enc encBits) :
    ComputableInPolyTime
      (fun x => F.lsagStepCommitWord (d x) (hWord x) (ki x) (pk x) (s x) (c x))
      enc (encProd encBits encBits) :=
  F.computableInPolyTime_lsagStepCommitWord.comp (by
    exact (by realize_ppt : ComputableInPolyTime
      (fun x => (⟨d x, hWord x, ki x, pk x, s x, c x⟩ : WordLSAGStepInput F))
      enc (encWordLSAGStepInput F)))

@[local fun_prop]
private theorem computableInPolyTime_lsagHashPointWord_comp
    {α : Type} {enc : α ↪ List Bool} {ring : α → List (List Bool)}
    {ki msg lhs rhs : α → List Bool}
    (hr : ComputableInPolyTime ring enc (encList encBits))
    (hki : ComputableInPolyTime ki enc encBits) (hm : ComputableInPolyTime msg enc encBits)
    (hl : ComputableInPolyTime lhs enc encBits) (hrhs : ComputableInPolyTime rhs enc encBits) :
    ComputableInPolyTime
      (fun x => lsagHashPointWord (ring x) (ki x) (msg x) (lhs x) (rhs x)) enc encBits :=
  computableInPolyTime_lsagHashPointWord.comp (by
    exact (by realize_ppt : ComputableInPolyTime
      (fun x => (⟨ring x, ki x, msg x, lhs x, rhs x⟩ : WordLSAGHashQuery))
      enc encWordLSAGHashQuery))

@[local fun_prop]
private theorem computableInPolyTime_lsagVerifyFormat_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {m : α → ℕ} {hWord : α → List Bool}
    {ring : α → List (List Bool)} {sig : α → WordLSAGSig}
    (hd : ComputableInPolyTime d enc F.encDesc) (hm : ComputableInPolyTime m enc encUnary)
    (hh : ComputableInPolyTime hWord enc encBits)
    (hr : ComputableInPolyTime ring enc (encList encBits))
    (hs : ComputableInPolyTime sig enc encWordLSAGSig) :
    ComputableInPolyTime
      (fun x => F.lsagVerifyFormat (d x) (m x) (hWord x) (ring x) (sig x)) enc encBool :=
  F.computableInPolyTime_lsagVerifyFormat.comp (by
    exact (by realize_ppt : ComputableInPolyTime
      (fun x => (⟨d x, m x, hWord x, ring x, [], sig x⟩ : WordLSAGVerifyInput F))
      enc (encWordLSAGVerifyInput F)))

@[local fun_prop]
private theorem computableInPolyTime_lsagSignPrecheck_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {hWord : α → List Bool}
    {ring : α → List (List Bool)} {idx : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hh : ComputableInPolyTime hWord enc encBits)
    (hr : ComputableInPolyTime ring enc (encList encBits))
    (hi : ComputableInPolyTime idx enc encUnary) :
    ComputableInPolyTime
      (fun x => F.lsagSignPrecheck (d x) (hWord x) (ring x) (idx x)) enc encBool :=
  F.computableInPolyTime_lsagSignPrecheck.comp
    (hd.prod (hh.prod (hr.prod hi)))

/-! ### Fork-table insertion, replay step, and invariant bounds -/

/-- Insert `(k, v)` with tag `0` into `tbl` if `k` is not already present. -/
@[expose] def lsagInsertForkEntry (tbl : List WordLSAGForkEntry)
    (kv : List Bool × List Bool) : List WordLSAGForkEntry :=
  if (tbl.find? (fun e => e.point == kv.1)).isSome then tbl
  else ⟨kv.1, kv.2, 0⟩ :: tbl

/-- Fold `lsagInsertForkEntry` over a list of key-value pairs. -/
@[expose] def lsagInsertForkTable (entries : List (List Bool × List Bool))
    (table : List WordLSAGForkEntry) : List WordLSAGForkEntry :=
  entries.foldl lsagInsertForkEntry table

/-- Forget fork tags from a `WordLSAGForkState`, recovering the plain `LSAGOracleState`. -/
@[expose] def lsagForkEraseState (st : WordLSAGForkState) : LSAGOracleState :=
  ⟨st.table.map fun e => (e.point, e.ans), st.signedPairs, st.signedHonestKeys⟩

/-- Looking up `x` in the tag-erased table equals taking `.ans` from `find?` on the tagged table. -/
theorem lookup_eraseTags (tbl : List WordLSAGForkEntry) (x : List Bool) :
    (tbl.map fun e => (e.point, e.ans)).lookup x =
      (tbl.find? fun e => e.point == x).map WordLSAGForkEntry.ans := by
  induction tbl with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.lookup_cons, List.find?_cons, show (x == e.point) =
      (e.point == x) by simp [eq_comm]]
    cases e.point == x <;> simp [ih]

private theorem lsagInsertForkTable_eraseTags (entries : List (List Bool × List Bool))
    (tbl : List WordLSAGForkEntry) :
    (lsagInsertForkTable entries tbl).map (fun e => (e.point, e.ans)) =
      lsagInsertFreshTable entries (tbl.map fun e => (e.point, e.ans)) := by
  induction entries generalizing tbl with
  | nil => rfl
  | cons kv rest ih =>
    simp only [lsagInsertForkTable, List.foldl_cons, lsagInsertFreshTable, lsagInsertForkEntry]
    have hisSome : (tbl.find? fun e => e.point == kv.1).isSome =
        ((tbl.map fun e => (e.point, e.ans)).lookup kv.1).isSome := by
      rw [lookup_eraseTags]; cases tbl.find? (fun e => e.point == kv.1) <;> rfl
    cases hlu : (tbl.map fun e => (e.point, e.ans)).lookup kv.1 with
    | some a =>
      simp only [hlu, Option.isSome_some] at hisSome
      simp only [hisSome, ↓reduceIte]
      exact ih tbl
    | none =>
      simp only [hlu, Option.isSome_none] at hisSome
      simp only [hisSome, Bool.false_eq_true, ↓reduceIte]
      exact ih (⟨kv.1, kv.2, 0⟩ :: tbl)

private theorem lsagInsertForkTable_len_le (entries : List (List Bool × List Bool))
    (table : List WordLSAGForkEntry) :
    (encList encWordLSAGForkEntry (lsagInsertForkTable entries table)).length ≤
      (encList encWordLSAGForkEntry table).length +
        (entries.map fun kv => 2 * (encWordLSAGForkEntry ⟨kv.1, kv.2, 0⟩).length + 1).sum := by
  induction entries generalizing table with
  | nil => simp [lsagInsertForkTable]
  | cons kv rest ih =>
    simp only [lsagInsertForkTable, List.foldl_cons, List.map_cons, List.sum_cons]
    refine (ih (lsagInsertForkEntry table kv)).trans ?_
    unfold lsagInsertForkEntry
    split_ifs
    · omega
    · simp only [encList_cons, length_delimit, List.length_append]; omega

@[local fun_prop]
private theorem computableInPolyTime_lsagInsertForkEntry :
    ComputableInPolyTime (fun (tbl, kv) => lsagInsertForkEntry tbl kv)
      (encProd (encList encWordLSAGForkEntry) (encProd encBits encBits))
      (encList encWordLSAGForkEntry) := by
  realize_ppt [lsagInsertForkEntry]

private theorem computableInPolyTime_lsagInsertForkTable_pair :
    ComputableInPolyTime (fun (entries, tbl) => lsagInsertForkTable entries tbl)
      (encProd (encList (encProd encBits encBits)) (encList encWordLSAGForkEntry))
      (encList encWordLSAGForkEntry) := by
  unfold lsagInsertForkTable
  let E := encProd (encList (encProd encBits encBits)) (encList encWordLSAGForkEntry)
  let inv : List (List Bool × List Bool) × List WordLSAGForkEntry →
      List (List Bool × List Bool) → List WordLSAGForkEntry → Prop := fun x consumed acc =>
    acc.length ≤ x.2.length + consumed.length ∧
      ∀ e ∈ acc, e ∈ x.2 ∨ ∃ kv ∈ x.1, e = ⟨kv.1, kv.2, 0⟩
  let size : List (List Bool × List Bool) × List WordLSAGForkEntry → ℕ := fun x =>
    ((E x).length + 1) * (2 * (4 * ((E x).length + 1)) + 1)
  have hsize : PolyBounded (fun x => (E x).length) size := by
    have hcomp : ComputableInPolyTime size E encUnary := by dsimp only [size]; realize_ppt
    simpa only [encUnary_apply, List.length_replicate] using hcomp.polyBounded_length
  refine (ComputableInPolyTime.foldl_spec (by realize_ppt) (by realize_ppt)
    computableInPolyTime_lsagInsertForkEntry inv
    (fun x => ⟨Nat.le_add_right _ _, fun _ he => Or.inl he⟩)
    (fun x consumed acc kv hpre ⟨hlen, hmem⟩ => by
      have hkv : kv ∈ x.1 := hpre.subset (by simp)
      unfold lsagInsertForkEntry; split_ifs
      · exact ⟨hlen.trans (by simp), hmem⟩
      · exact ⟨by simp; omega, fun e he => (List.mem_cons.mp he).elim
          (fun h => Or.inr ⟨kv, hkv, h⟩) (hmem e)⟩)
    hsize fun x consumed acc hpre ⟨hlen, hmem⟩ => ?_).1
  have hL : acc.length ≤ (E x).length + 1 := by
    have h1 := length_le_length_encList encWordLSAGForkEntry x.2
    have h2 := length_le_length_encList (encProd encBits encBits) x.1
    have h3 := hpre.length_le
    enc_len [E] at hlen ⊢
  refine length_encList_le_mul encWordLSAGForkEntry hL fun e he => ?_
  rcases hmem e he with he2 | ⟨kv, hkv, rfl⟩
  · have := length_le_encList_of_mem encWordLSAGForkEntry he2; enc_len [E]
  · have hkvL := length_le_encList_of_mem (encProd encBits encBits) hkv
    have hE : (encList (encProd encBits encBits) x.1).length ≤ (E x).length := by enc_len [E]
    have hkvd : (encWordLSAGForkEntry ⟨kv.1, kv.2, 0⟩).length =
        2 * kv.1.length + 2 * kv.2.length + 2 := by enc_len [encWordLSAGForkEntry_apply]
    enc_len [encBits_apply] at hkvL

@[local fun_prop]
private theorem computableInPolyTime_lsagInsertForkTable_comp {α : Type} {enc : α ↪ List Bool}
    {entries : α → List (List Bool × List Bool)} {tbl : α → List WordLSAGForkEntry}
    (he : ComputableInPolyTime entries enc (encList (encProd encBits encBits)))
    (ht : ComputableInPolyTime tbl enc (encList encWordLSAGForkEntry)) :
    ComputableInPolyTime (fun x => lsagInsertForkTable (entries x) (tbl x)) enc
      (encList encWordLSAGForkEntry) :=
  computableInPolyTime_lsagInsertForkTable_pair.comp (he.prod ht)

@[local fun_prop]
private theorem computableInPolyTime_lsagIdealEntries_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {hWord ki msg : α → List Bool}
    {ring sWords cWords : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc) (hh : ComputableInPolyTime hWord enc encBits)
    (hki : ComputableInPolyTime ki enc encBits)
    (hr : ComputableInPolyTime ring enc (encList encBits))
    (hm : ComputableInPolyTime msg enc encBits)
    (hs : ComputableInPolyTime sWords enc (encList encBits))
    (hc : ComputableInPolyTime cWords enc (encList encBits)) :
    ComputableInPolyTime
      (fun x => F.lsagIdealEntries (d x) (hWord x) (ki x) (ring x) (msg x) (sWords x) (cWords x))
      enc (encList (encProd encBits encBits)) := by
  realize_ppt [lsagIdealEntries]

@[local fun_prop]
private theorem computableInPolyTime_getElem?_bits {α : Type} {enc : α ↪ List Bool}
    {xs : α → List (List Bool)} {i : α → ℕ}
    (hxs : ComputableInPolyTime xs enc (encList encBits))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => (xs x)[i x]?) enc (encOption encBits) :=
  ComputableInPolyTime.getElem? hxs hi

/-- Deterministic oracle step for native two-pass forking replay using pre-sampled banks. -/
@[expose] def lsagForkStep (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
    (request : Bool × List Bool) (state : WordLSAGForkState) :
    List Bool × WordLSAGForkState :=
  if request.1 then
    match state.table.find? (fun e => e.point == request.2) with
    | some e => (e.ans, { state with used := state.used + 1 })
    | none =>
      match banks.answers[state.hashCount]? with
      | some ans =>
        (ans, ⟨⟨request.2, ans, state.hashCount + 1⟩ :: state.table,
          state.signedPairs, state.signedHonestKeys, state.simIdx,
          state.hashCount + 1, state.used + 1⟩)
      | none => ([], { state with used := state.used + 1 })
  else
    let req := decoderWordLSAGSignReq.decode request.2
    if F.lsagSignPrecheck ctx.desc ctx.tagBase req.ring req.signerIdx then
      let pk := req.ring.getD req.signerIdx []
      if ctx.pkList.contains pk then
        let bank := banks.simBanks.getD state.used ⟨[], []⟩
        let keyImage := F.smul (ctx.desc, ctx.beta, pk)
        let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
          req.ring req.msg bank.sWords bank.cWords
        let outSig : WordLSAGSig :=
          ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take req.ring.length⟩
        (encWordLSAGSig outSig,
          ⟨lsagInsertForkTable entries state.table,
            (req.ring, req.msg) :: state.signedPairs,
            pk :: state.signedHonestKeys,
            state.simIdx + 1, state.hashCount, state.used + 1⟩)
      else ([], { state with used := state.used + 1 })
    else ([], { state with used := state.used + 1 })

private theorem computableInPolyTime_lsagForkStep (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun (caller, req, st) => F.lsagForkStep caller.ctx caller.banks req st)
      (encProd (encWordLSAGForkPassInput F)
        (encProd (encProd encBool encBits) encWordLSAGForkState))
      (encProd encBits encWordLSAGForkState) := by
  realize_ppt [lsagForkStep]

private def lsagForkInvariant (banks : WordLSAGForkBanks) (state : WordLSAGForkState) : Prop :=
  state.hashCount ≤ banks.answers.length ∧
    ∀ e ∈ state.table, e.ans.length ≤ (encWordLSAGForkBanks banks).length ∧
      e.tag ≤ banks.answers.length

private structure LSAGPolyBoundIn (F : DecodablePrimeOrderGroupFamily) where
  ctx : WordLSAGForkContext F
  banks : WordLSAGForkBanks
  reqWord : List Bool
  bank : WordLSAGSignBank

private enc_structure encLSAGPolyBoundIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGPolyBoundIn F where
  ctx : (encWordLSAGForkContext F), banks : encWordLSAGForkBanks,
  reqWord : encBits, bank : encWordLSAGSignBank

private theorem lsagIdealEntries_polyBounded (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
      (reqWord : List Bool) (used : ℕ),
      let req := decoderWordLSAGSignReq.decode reqWord
      let pk := req.ring.getD req.signerIdx []
      let bank := banks.simBanks.getD used ⟨[], []⟩
      let keyImage := F.smul (ctx.desc, ctx.beta, pk)
      let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
        req.ring req.msg bank.sWords bank.cWords
      let outSig : WordLSAGSig :=
        ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take req.ring.length⟩
      (encWordLSAGSig outSig).length ≤
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          reqWord.length + 1) ^ D ∧
      (entries.map fun kv => 2 * (encWordLSAGForkEntry ⟨kv.1, kv.2, 0⟩).length + 1).sum +
        (encProd (encList encBits) encBits (req.ring, req.msg)).length + pk.length ≤
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          reqWord.length + 1) ^ D := by
  have h1 : ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      let req := decoderWordLSAGSignReq.decode x.reqWord
      let pk := req.ring.getD req.signerIdx []
      (⟨F.smul (x.ctx.desc, x.ctx.beta, pk), x.bank.cWords.getD 0 [],
        x.bank.sWords.take req.ring.length⟩ : WordLSAGSig))
      (encLSAGPolyBoundIn F) encWordLSAGSig := by realize_ppt
  have h2 : ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      let req := decoderWordLSAGSignReq.decode x.reqWord
      let pk := req.ring.getD req.signerIdx []
      (F.lsagIdealEntries x.ctx.desc x.ctx.tagBase (F.smul (x.ctx.desc, x.ctx.beta, pk))
        req.ring req.msg x.bank.sWords x.bank.cWords).map fun kv =>
          (⟨kv.1, kv.2, 0⟩ : WordLSAGForkEntry))
      (encLSAGPolyBoundIn F) (encList encWordLSAGForkEntry) := by realize_ppt
  have h3 : ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      let req := decoderWordLSAGSignReq.decode x.reqWord
      (req.ring, req.msg))
      (encLSAGPolyBoundIn F) (encProd (encList encBits) encBits) := by realize_ppt
  have h4 : ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      let req := decoderWordLSAGSignReq.decode x.reqWord
      req.ring.getD req.signerIdx []) (encLSAGPolyBoundIn F) encBits := by realize_ppt
  obtain ⟨c1, d1, h1len⟩ := h1.polyBounded_length.exists_le
  obtain ⟨c2, d2, h2len⟩ := h2.polyBounded_length.exists_le
  obtain ⟨c3, d3, h3len⟩ := h3.polyBounded_length.exists_le
  obtain ⟨c4, d4, h4len⟩ := h4.polyBounded_length.exists_le
  let D := max (max d1 d2) (max d3 d4)
  refine ⟨12 ^ D * (c1 + c2 + c3 + c4 + 1), D, fun ctx banks reqWord used => ?_⟩
  let bank := banks.simBanks.getD used ⟨[], []⟩
  have hbankLen : (encWordLSAGSignBank bank).length ≤ (encWordLSAGForkBanks banks).length + 2 := by
    dsimp only [bank]; rw [List.getD_eq_getElem?_getD]
    cases hget : banks.simBanks[used]? with
    | none => simp
    | some b =>
      have := length_le_encList_of_mem encWordLSAGSignBank (List.mem_of_getElem? hget)
      simp only [Option.getD_some]; enc_len [encWordLSAGForkBanks_apply]
  have hIn : (encLSAGPolyBoundIn F ⟨ctx, banks, reqWord, bank⟩).length + 1 ≤
      12 * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
        reqWord.length + 1) := by
    enc_len [encLSAGPolyBoundIn_apply, encBits_apply] at hbankLen ⊢
  let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
    reqWord.length + 1
  have hpow (di : ℕ) (hdi : di ≤ D) :
      ((encLSAGPolyBoundIn F ⟨ctx, banks, reqWord, bank⟩).length + 1) ^ di ≤ 12 ^ D * W ^ D :=
    calc _ ≤ ((encLSAGPolyBoundIn F ⟨ctx, banks, reqWord, bank⟩).length + 1) ^ D :=
          Nat.pow_le_pow_right (by omega) hdi
      _ ≤ (12 * W) ^ D := Nat.pow_le_pow_left hIn D
      _ = 12 ^ D * W ^ D := Nat.mul_pow 12 W D
  have p1 := (h1len ⟨ctx, banks, reqWord, bank⟩).trans (Nat.mul_le_mul_left c1 (hpow d1 (by omega)))
  have p2 := (h2len ⟨ctx, banks, reqWord, bank⟩).trans (Nat.mul_le_mul_left c2 (hpow d2 (by omega)))
  have p3 := (h3len ⟨ctx, banks, reqWord, bank⟩).trans (Nat.mul_le_mul_left c3 (hpow d3 (by omega)))
  have p4 := (h4len ⟨ctx, banks, reqWord, bank⟩).trans (Nat.mul_le_mul_left c4 (hpow d4 (by omega)))
  rw [length_encList, List.map_map] at p2
  dsimp only [Function.comp_def, encBits_apply] at p2 p3 p4
  refine ⟨?_, ?_⟩
  · calc _ ≤ c1 * (12 ^ D * W ^ D) := p1
      _ ≤ (c1 + c2 + c3 + c4 + 1) * (12 ^ D * W ^ D) := Nat.mul_le_mul_right _ (by omega)
      _ = 12 ^ D * (c1 + c2 + c3 + c4 + 1) * W ^ D := by ring
  · calc _ ≤ (c2 + c3 + c4) * (12 ^ D * W ^ D) := by linarith
      _ ≤ (c1 + c2 + c3 + c4 + 1) * (12 ^ D * W ^ D) := Nat.mul_le_mul_right _ (by omega)
      _ = 12 ^ D * (c1 + c2 + c3 + c4 + 1) * W ^ D := by ring

private theorem lsagForkStep_insert_inv (banks : WordLSAGForkBanks)
    (es : List (List Bool × List Bool)) (tb : List WordLSAGForkEntry)
    (hes : ∀ kv ∈ es, kv.2.length ≤ (encWordLSAGForkBanks banks).length)
    (htb : ∀ e ∈ tb, e.ans.length ≤ (encWordLSAGForkBanks banks).length ∧
      e.tag ≤ banks.answers.length) :
    ∀ e ∈ lsagInsertForkTable es tb,
      e.ans.length ≤ (encWordLSAGForkBanks banks).length ∧ e.tag ≤ banks.answers.length := by
  induction es generalizing tb with
  | nil => exact htb
  | cons kv rest ih =>
    refine ih _ (fun k hk => hes k (List.mem_cons_of_mem _ hk)) fun z hz => ?_
    unfold lsagInsertForkEntry at hz
    split_ifs at hz
    · exact htb z hz
    · exact (List.mem_cons.mp hz).elim
        (fun h => h ▸ ⟨hes kv (List.mem_cons_self ..), Nat.zero_le _⟩) (htb z)

private theorem lsagForkStep_sign_mem_ans {F : DecodablePrimeOrderGroupFamily}
    (banks : WordLSAGForkBanks) (d : F.Desc) (hWord keyImage : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (used : ℕ) :
    let bank := banks.simBanks.getD used ⟨[], []⟩
    ∀ kv ∈ F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords,
      kv.2.length ≤ (encWordLSAGForkBanks banks).length := by
  intro bank kv hkv
  simp only [lsagIdealEntries, List.mem_map] at hkv
  rcases hkv with ⟨t, _, rfl⟩
  rw [List.getD_eq_getElem?_getD]
  cases hgc : bank.cWords[(t + 1) % ring.length]? with
  | none =>
    simp [List.getD_eq_getElem?_getD, hgc]
  | some cw =>
    have hcw := length_le_encList_of_mem encBits (List.mem_of_getElem? hgc)
    have hbl : (encWordLSAGSignBank bank).length ≤ (encWordLSAGForkBanks banks).length := by
      dsimp only [bank]; rw [List.getD_eq_getElem?_getD]
      cases hgb : banks.simBanks[used]? with
      | none =>
        have hnil : bank.cWords = [] := by simp [bank, hgb]
        simp [hnil] at hgc
      | some b =>
        have := length_le_encList_of_mem encWordLSAGSignBank (List.mem_of_getElem? hgb)
        simp only [Option.getD_some]; enc_len [encWordLSAGForkBanks_apply]
    simp only [List.getD_eq_getElem?_getD, hgc, Option.getD_some]
    simp only [encBits_apply] at hcw
    enc_len [encWordLSAGSignBank_apply] at hbl

private theorem lsagForkStep_sign_growth
    (state : WordLSAGForkState) (tbl' : List WordLSAGForkEntry)
    (pair : List (List Bool) × List Bool) (pk : List Bool) (B : ℕ)
    (htl : (encList encWordLSAGForkEntry tbl').length ≤
      (encList encWordLSAGForkEntry state.table).length + B)
    (hp : (encProd (encList encBits) encBits pair).length + pk.length ≤ B) :
    (encWordLSAGForkState ⟨tbl', pair :: state.signedPairs, pk :: state.signedHonestKeys,
      state.simIdx + 1, state.hashCount, state.used + 1⟩).length ≤
      (encWordLSAGForkState state).length + 10 * B + 20 := by
  simp only [encWordLSAGForkState_apply, length_encProd, encList_cons, List.length_append,
    length_delimit, encUnary_apply, List.length_replicate, encBits_apply]
  enc_len [encBits_apply] at hp

private theorem lsagForkState_used_len_le (ctxLen banksLen wordLen : ℕ)
    (state : WordLSAGForkState) :
    (encWordLSAGForkState { state with used := state.used + 1 }).length ≤
      (encWordLSAGForkState state).length + 20 * (ctxLen + banksLen + wordLen + 1) := by
  enc_len [encWordLSAGForkState_apply]

private theorem forkInvariant_lsagForkStep_sign (F : DecodablePrimeOrderGroupFamily)
    {C D : ℕ}
    (hpoly : ∀ (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
      (reqWord : List Bool) (used : ℕ),
      let req := decoderWordLSAGSignReq.decode reqWord
      let pk := req.ring.getD req.signerIdx []
      let bank := banks.simBanks.getD used ⟨[], []⟩
      let keyImage := F.smul (ctx.desc, ctx.beta, pk)
      let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
        req.ring req.msg bank.sWords bank.cWords
      let outSig : WordLSAGSig :=
        ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take req.ring.length⟩
      (encWordLSAGSig outSig).length ≤
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          reqWord.length + 1) ^ D ∧
      (entries.map fun kv => 2 * (encWordLSAGForkEntry ⟨kv.1, kv.2, 0⟩).length + 1).sum +
        (encProd (encList encBits) encBits (req.ring, req.msg)).length + pk.length ≤
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          reqWord.length + 1) ^ D)
    (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks) (word : List Bool)
    (state : WordLSAGForkState) (hinv : lsagForkInvariant banks state) :
    let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
      word.length + 1
    let res := F.lsagForkStep ctx banks (false, word) state
    lsagForkInvariant banks res.2 ∧ res.1.length ≤ C * W ^ D ∧
      (encWordLSAGForkState res.2).length ≤ (encWordLSAGForkState state).length +
        max 20 (10 * C + 20) * W ^ max 1 D := by
  rcases hinv with ⟨hc, htbl⟩
  let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
    word.length + 1
  have hWpos : 1 ≤ W := by dsimp only [W]; omega
  have hW1 : 20 * W ≤ max 20 (10 * C + 20) * W ^ max 1 D := by
    have hD := Nat.pow_le_pow_right hWpos (Nat.le_max_left 1 D)
    rw [pow_one] at hD
    exact (Nat.mul_le_mul_left 20 hD).trans (Nat.mul_le_mul_right _ (by omega))
  have h10 : 10 * (C * W ^ D) + 20 ≤ max 20 (10 * C + 20) * W ^ max 1 D := by
    have hD := Nat.pow_le_pow_right hWpos (Nat.le_max_right 1 D)
    have hWP : 1 ≤ W ^ max 1 D := Nat.one_le_pow (max 1 D) W hWpos
    nlinarith [le_max_right 20 (10 * C + 20)]
  simp only [lsagForkStep, Bool.false_eq_true, ↓reduceIte]
  let req := decoderWordLSAGSignReq.decode word
  split_ifs with hpre hpk
  · let pk := req.ring.getD req.signerIdx []
    let bank := banks.simBanks.getD state.used ⟨[], []⟩
    let keyImage := F.smul (ctx.desc, ctx.beta, pk)
    let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
      req.ring req.msg bank.sWords bank.cWords
    obtain ⟨hsig, hent⟩ := hpoly ctx banks word state.used
    have hmem := lsagForkStep_sign_mem_ans banks ctx.desc ctx.tagBase keyImage
      req.ring req.msg state.used
    have htl := lsagInsertForkTable_len_le entries state.table
    have hgr := lsagForkStep_sign_growth state (lsagInsertForkTable entries state.table)
      (req.ring, req.msg) pk (C * W ^ D)
      (by dsimp only [W, entries, keyImage, pk, bank, req] at htl hent ⊢; omega)
      (by dsimp only [W, pk, req] at hent ⊢; omega)
    exact ⟨⟨hc, lsagForkStep_insert_inv banks entries state.table hmem htbl⟩,
      hsig, hgr.trans (Nat.add_le_add_left h10 _)⟩
  · have hst := lsagForkState_used_len_le (encWordLSAGForkContext F ctx).length
      (encWordLSAGForkBanks banks).length word.length state
    exact ⟨⟨hc, htbl⟩, by simp, hst.trans (Nat.add_le_add_left hW1 _)⟩
  · have hst := lsagForkState_used_len_le (encWordLSAGForkContext F ctx).length
      (encWordLSAGForkBanks banks).length word.length state
    exact ⟨⟨hc, htbl⟩, by simp, hst.trans (Nat.add_le_add_left hW1 _)⟩

private theorem forkInvariant_lsagForkStep_hash (F : DecodablePrimeOrderGroupFamily)
    (C D : ℕ) (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks) (word : List Bool)
    (state : WordLSAGForkState) (hinv : lsagForkInvariant banks state) :
    let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
      word.length + 1
    let res := F.lsagForkStep ctx banks (true, word) state
    lsagForkInvariant banks res.2 ∧ res.1.length ≤ max 20 (10 * C + 20) * W ^ max 1 D ∧
      (encWordLSAGForkState res.2).length ≤ (encWordLSAGForkState state).length +
        max 20 (10 * C + 20) * W ^ max 1 D := by
  rcases hinv with ⟨hc, htbl⟩
  let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
    word.length + 1
  have hWpos : 1 ≤ W := by dsimp only [W]; omega
  have hW1 : 20 * W ≤ max 20 (10 * C + 20) * W ^ max 1 D := by
    have hD := Nat.pow_le_pow_right hWpos (Nat.le_max_left 1 D)
    rw [pow_one] at hD
    exact (Nat.mul_le_mul_left 20 hD).trans (Nat.mul_le_mul_right _ (by omega))
  simp only [lsagForkStep, ↓reduceIte]
  cases hfind : state.table.find? (fun e => e.point == word) with
  | some e =>
    have ⟨he1, _⟩ := htbl e (List.mem_of_find?_eq_some hfind)
    have hst := lsagForkState_used_len_le (encWordLSAGForkContext F ctx).length
      (encWordLSAGForkBanks banks).length word.length state
    exact ⟨⟨hc, htbl⟩, he1.trans ((by dsimp only [W]; omega : _ ≤ 20 * W).trans hW1),
      hst.trans (Nat.add_le_add_left hW1 _)⟩
  | none =>
    cases hget : banks.answers[state.hashCount]? with
    | none =>
      have hst := lsagForkState_used_len_le (encWordLSAGForkContext F ctx).length
        (encWordLSAGForkBanks banks).length word.length state
      exact ⟨⟨hc, htbl⟩, by simp, hst.trans (Nat.add_le_add_left hW1 _)⟩
    | some ans =>
      have hlt : state.hashCount < banks.answers.length := (List.getElem?_eq_some_iff.mp hget).1
      have hans := length_le_encList_of_mem encBits (List.mem_of_getElem? hget)
      simp only [encBits_apply] at hans
      have hbl : (encList encBits banks.answers).length ≤ (encWordLSAGForkBanks banks).length := by
        enc_len [encWordLSAGForkBanks_apply]
      have hbl2 : banks.answers.length ≤ (encWordLSAGForkBanks banks).length :=
        (length_le_length_encList encBits banks.answers).trans hbl
      have hst : (encWordLSAGForkState ⟨⟨word, ans, state.hashCount + 1⟩ :: state.table,
          state.signedPairs, state.signedHonestKeys, state.simIdx, state.hashCount + 1,
          state.used + 1⟩).length ≤ (encWordLSAGForkState state).length + 20 * W := by
        dsimp only [W]
        enc_len [encWordLSAGForkState_apply, encWordLSAGForkEntry_apply] at hans hbl hbl2 ⊢
      refine ⟨⟨hlt, fun e he => (List.mem_cons.mp he).elim
        (fun h => h ▸ ⟨hans.trans hbl, hlt⟩) (htbl e)⟩,
        (by dsimp only [W]; omega : ans.length ≤ 20 * W).trans hW1,
        hst.trans (Nat.add_le_add_left hW1 _)⟩

private theorem forkInvariant_lsagForkStep (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
      (request : Bool × List Bool) (state : WordLSAGForkState),
      lsagForkInvariant banks state →
      let res := F.lsagForkStep ctx banks request state
      lsagForkInvariant banks res.2 ∧
      res.1.length ≤ C * ((encWordLSAGForkContext F ctx).length +
        (encWordLSAGForkBanks banks).length + request.2.length + 1) ^ D ∧
      (encWordLSAGForkState res.2).length ≤ (encWordLSAGForkState state).length +
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          request.2.length + 1) ^ D := by
  obtain ⟨C, D, hpoly⟩ := F.lsagIdealEntries_polyBounded
  refine ⟨max 20 (10 * C + 20), max 1 D, fun ctx banks request state hinv => ?_⟩
  rcases request with ⟨_ | _, word⟩
  · obtain ⟨h1, h2, h3⟩ := F.forkInvariant_lsagForkStep_sign hpoly ctx banks word state hinv
    let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
      word.length + 1
    have hWC : C * W ^ D ≤ max 20 (10 * C + 20) * W ^ max 1 D :=
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_right
        (by dsimp only [W]; exact Nat.add_pos_right _ one_pos) (Nat.le_max_right 1 D))).trans
        (Nat.mul_le_mul_right _ (by omega))
    exact ⟨h1, h2.trans hWC, h3⟩
  · exact F.forkInvariant_lsagForkStep_hash C D ctx banks word state hinv

/-- Guarded saved-coin replay wrapper around a multi-tape PTM adversary. -/
@[expose] def lsagSavedReplay {F : DecodablePrimeOrderGroupFamily} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c d pubC pubD : ℕ) (input : WordLSAGForkContext F × List Bool) :
    FunctionOracleComp Bool (List Bool) :=
  let pub : WordLSAGPublicInput F := ⟨input.1.desc, input.1.tagBase, input.1.pkList⟩
  let fullIn := encProd encUnary (encWordLSAGPublicInput F) (input.1.secParam, pub)
  if fullIn.length ≤ pubC * (input.1.secParam + 1) ^ pubD then
    _root_.Turing.MultiTapePTM.runCoins machine
      (fun op word => ProbOracleComp.query (op, word))
      (input.2.take (c * (fullIn.length + 1) ^ d)) fullIn
  else pure []

private theorem isOraclePPTOn_lsagSavedReplay {F : DecodablePrimeOrderGroupFamily}
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c d pubC pubD : ℕ) :
    IsOraclePPTOn (encProd (encWordLSAGForkContext F) encBits) encBits
      (F.lsagSavedReplay machine c d pubC pubD) := by
  have _ := _root_.Turing.MultiTapePTM.isOraclePPTOn_runCoins machine
  realize_ppt [lsagSavedReplay]

/-- Execute `lsagSavedReplay` under the deterministic bank-backed oracle `lsagForkStep`. -/
@[expose] noncomputable def lsagForkRun {F : DecodablePrimeOrderGroupFamily}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c d pubC pubD : ℕ) (input : WordLSAGForkPassInput F) :
    ProbComp (List Bool × WordLSAGForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (fun req st => pure (F.lsagForkStep input.ctx input.banks req st)))
    (F.lsagSavedReplay machine c d pubC pubD (input.ctx, input.coins))).run ⟨[], [], [], 0, 0, 0⟩

private theorem isPPTOn_lsagForkRun {F : DecodablePrimeOrderGroupFamily}
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c d pubC pubD : ℕ) :
    IsPPTOn (encWordLSAGForkPassInput F) (encProd encBits encWordLSAGForkState)
      (F.lsagForkRun machine c d pubC pubD) := by
  obtain ⟨C, D, hstep⟩ := F.forkInvariant_lsagForkStep
  have hhandler : IsPPTOn
      (encProd (encWordLSAGForkPassInput F)
        (encProd (encProd encBool encBits) encWordLSAGForkState))
      (encProd encBits encWordLSAGForkState)
      (fun (caller, req, st) => pure (F.lsagForkStep caller.ctx caller.banks req st)) :=
    (F.computableInPolyTime_lsagForkStep).isPPTOn
  refine (F.isOraclePPTOn_lsagSavedReplay machine c d pubC pubD).run_interpret_preprocess
    (input := encWordLSAGForkPassInput F) (operationEncoding := encBool)
    (stateEncoding := encWordLSAGForkState)
    (handler := fun caller req st => pure (F.lsagForkStep caller.ctx caller.banks req st))
    (prepare := fun caller => (caller.ctx, caller.coins))
    (initial := fun _ => (⟨[], [], [], 0, 0, 0⟩ : WordLSAGForkState))
    (resources := fun caller word =>
      C * ((encWordLSAGForkPassInput F caller).length + word.length + 1) ^ D)
    (by realize_ppt) hhandler (ComputableInPolyTime.const _)
    (fun caller st => lsagForkInvariant caller.banks st) (fun _ => ⟨Nat.zero_le _, by simp⟩)
    (by realize_ppt) ?_
  intro caller req st hst res hres
  simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hres
  subst hres
  obtain ⟨hinv, hrep, hgro⟩ := hstep caller.ctx caller.banks req st hst
  have hle : (encWordLSAGForkContext F caller.ctx).length +
      (encWordLSAGForkBanks caller.banks).length + req.2.length + 1 ≤
      (encWordLSAGForkPassInput F caller).length + req.2.length + 1 := by
    enc_len [encWordLSAGForkPassInput_apply]
  have hpow := Nat.pow_le_pow_left hle D
  exact ⟨hinv, hrep.trans (Nat.mul_le_mul_left C hpow),
    hgro.trans (Nat.add_le_add_left (Nat.mul_le_mul_left C hpow) _)⟩

/-! ### Deterministic verification, tag walk, target selection, and fork finish -/

/-- Random-oracle query word at verification ring index `t` from current challenge `curC`. -/
@[expose] def lsagStepPt (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (hWord : List Bool) (fg : WordLSAGForge) (curC : List Bool) (t : ℕ) : List Bool :=
  let commit := F.lsagStepCommitWord d hWord fg.sig.keyImage
    (fg.ring.getD t []) (fg.sig.resp.getD t []) curC
  lsagHashPointWord fg.ring fg.sig.keyImage fg.msg commit.1 commit.2

@[local fun_prop]
private theorem computableInPolyTime_lsagStepPt_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {hWord curC : α → List Bool}
    {fg : α → WordLSAGForge} {t : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hh : ComputableInPolyTime hWord enc encBits)
    (hfg : ComputableInPolyTime fg enc encWordLSAGForge)
    (hc : ComputableInPolyTime curC enc encBits) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => F.lsagStepPt (d x) (hWord x) (fg x) (curC x) (t x))
      enc encBits := by
  realize_ppt [lsagStepPt]

private theorem ringSum_le_encList_forge (l : List WordLSAGForge) :
    (l.map fun fg => fg.ring.length).sum ≤ (encList encWordLSAGForge l).length := by
  induction l with
  | nil => simp
  | cons fg rest ih =>
    have hring := length_le_length_encList encBits fg.ring
    have hfg : fg.ring.length ≤ (encWordLSAGForge fg).length := by
      enc_len [encWordLSAGForge_apply]
    simp only [encList_cons, List.length_append, length_delimit, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

private structure LSAGStepPtIn (F : DecodablePrimeOrderGroupFamily) where
  desc : F.Desc
  tagBase : List Bool
  fg : WordLSAGForge
  curC : List Bool
  step : ℕ

private enc_structure encLSAGStepPtIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGStepPtIn F where
  desc : F.encDesc, tagBase : encBits, fg : encWordLSAGForge, curC : encBits, step : encUnary

private theorem lsagStepPt_polyBounded (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ (d : F.Desc) (hWord : List Bool) (fg : WordLSAGForge) (curC : List Bool)
      (m t : ℕ), t < fg.ring.length → curC.length ≤ m + fg.sig.c0.length →
      (F.lsagStepPt d hWord fg curC t).length ≤
        C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
          (d, m, hWord, fg)).length + 1) ^ D := by
  have hcomp : ComputableInPolyTime
      (fun x : LSAGStepPtIn F => F.lsagStepPt x.desc x.tagBase x.fg x.curC x.step)
      (encLSAGStepPtIn F) encBits := by realize_ppt
  obtain ⟨c, D, hlen⟩ := hcomp.polyBounded_length.exists_le
  refine ⟨8 ^ D * (c + 1), D, fun d hWord fg curC m t ht hcur => ?_⟩
  have hring := length_le_length_encList encBits fg.ring
  have ht2 : t ≤ (encWordLSAGForge fg).length := by enc_len [encWordLSAGForge_apply]
  have hc0 : fg.sig.c0.length ≤ (encWordLSAGForge fg).length := by
    enc_len [encWordLSAGForge_apply, encWordLSAGSig_apply]
  have hcur2 : curC.length ≤ m + (encWordLSAGForge fg).length := by omega
  have hIn : (encLSAGStepPtIn F ⟨d, hWord, fg, curC, t⟩).length + 1 ≤
      8 * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
        (d, m, hWord, fg)).length + 1) := by
    enc_len [encLSAGStepPtIn_apply, encBits_apply]
  have hp := (hlen ⟨d, hWord, fg, curC, t⟩).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hIn D))
  rw [Nat.mul_pow] at hp
  simpa only [encBits_apply] using hp.trans (by
    calc c * (8 ^ D * _) ≤ (c + 1) * (8 ^ D * _) := Nat.mul_le_mul_right _ (by omega)
      _ = 8 ^ D * (c + 1) * _ := by ring)

/-- Single deterministic ring-verification step advancing `LSAGVerifyAcc` using `answers`. -/
@[expose] def lsagVerifyStepDet (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (answers : List (List Bool)) (acc : LSAGVerifyAcc) (t : ℕ) : LSAGVerifyAcc :=
  let x := F.lsagStepPt d hWord fg acc.curC t
  (acc.tbl.find? (fun e => e.point == x)).elim
    ((answers[acc.count]?).elim
      { acc with curC := ([] : List Bool).take m }
      fun ans => ⟨ans.take m, ⟨x, ans, acc.count + 1⟩ :: acc.tbl, acc.count + 1⟩)
    fun e => { acc with curC := e.ans.take m }

private structure LSAGVerStepPar (F : DecodablePrimeOrderGroupFamily) where
  desc : F.Desc
  chalBits : ℕ
  tagBase : List Bool
  fg : WordLSAGForge
  answers : List (List Bool)

private enc_structure encLSAGVerStepPar (F : DecodablePrimeOrderGroupFamily) :
    LSAGVerStepPar F where
  desc : F.encDesc, chalBits : encUnary, tagBase : encBits,
  fg : encWordLSAGForge, answers : (encList encBits)

private theorem computableInPolyTime_lsagVerifyStepDet (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun ((p, acc), t) =>
        F.lsagVerifyStepDet p.desc p.chalBits p.tagBase p.fg p.answers acc t)
      (encProd (encProd (encLSAGVerStepPar F) encLSAGVerifyAcc) encUnary) encLSAGVerifyAcc := by
  realize_ppt [lsagVerifyStepDet]

private def lsagVerifyTableInv (answers : List (List Bool)) (stTbl : List WordLSAGForkEntry)
    (stCount B addedCap : ℕ) (tbl : List WordLSAGForkEntry) (count : ℕ) : Prop :=
  count ≤ stCount + addedCap ∧ tbl.length ≤ stTbl.length + addedCap ∧
    ∀ e ∈ tbl, e ∈ stTbl ∨ (e.ans ∈ answers ∧ e.tag ≤ stCount + addedCap ∧ e.point.length ≤ B)

private theorem lsagVerifyTableInv_mono {answers : List (List Bool)}
    {stTbl : List WordLSAGForkEntry} {stCount B a₁ a₂ : ℕ} {tbl : List WordLSAGForkEntry}
    {count : ℕ} (ha : a₁ ≤ a₂)
    (hinv : lsagVerifyTableInv answers stTbl stCount B a₁ tbl count) :
    lsagVerifyTableInv answers stTbl stCount B a₂ tbl count := by
  rcases hinv with ⟨h1, h2, h3⟩
  exact ⟨h1.trans (Nat.add_le_add_left ha _), h2.trans (Nat.add_le_add_left ha _),
    fun e he => (h3 e he).imp id fun ⟨ha1, ht, hp⟩ =>
      ⟨ha1, ht.trans (Nat.add_le_add_left ha _), hp⟩⟩

private theorem lsagVerifyTableInv_len {answers : List (List Bool)}
    {stTbl : List WordLSAGForkEntry} {stCount B cap : ℕ} {tbl : List WordLSAGForkEntry}
    {count : ℕ} (hinv : lsagVerifyTableInv answers stTbl stCount B cap tbl count) :
    (encList encWordLSAGForkEntry tbl).length ≤ (stTbl.length + cap) *
      (2 * ((encList encWordLSAGForkEntry stTbl).length +
        2 * (B + (encList encBits answers).length + (stCount + cap) + 4)) + 1) := by
  rcases hinv with ⟨_, hlen, hmem⟩
  refine length_encList_le_mul encWordLSAGForkEntry hlen fun e he => ?_
  rcases hmem e he with hm | ⟨hans, htag, hpt⟩
  · exact (length_le_encList_of_mem encWordLSAGForkEntry hm).trans (by omega)
  · have hansLen : e.ans.length ≤ (encList encBits answers).length := by
      simpa only [encBits_apply] using length_le_encList_of_mem encBits hans
    have heLen : (encWordLSAGForkEntry e).length ≤
        2 * (B + (encList encBits answers).length + (stCount + cap) + 4) := by
      enc_len [encWordLSAGForkEntry_apply, encBits_apply]
    omega

private theorem lsagVerifyStepDet_preserves_inv (F : DecodablePrimeOrderGroupFamily)
    {d : F.Desc} {m : ℕ} {hWord : List Bool} {fg : WordLSAGForge}
    {answers : List (List Bool)} {stTbl : List WordLSAGForkEntry} {stCount B cap t : ℕ}
    {acc : LSAGVerifyAcc}
    (hpt : (F.lsagStepPt d hWord fg acc.curC t).length ≤ B)
    (hinv : lsagVerifyTableInv answers stTbl stCount B cap acc.tbl acc.count) :
    let next := F.lsagVerifyStepDet d m hWord fg answers acc t
    next.curC.length ≤ m + fg.sig.c0.length ∧
      lsagVerifyTableInv answers stTbl stCount B (cap + 1) next.tbl next.count := by
  dsimp only [lsagVerifyStepDet]
  have hinv1 := lsagVerifyTableInv_mono (Nat.le_succ cap) hinv
  cases hfind : acc.tbl.find? (fun e => e.point == F.lsagStepPt d hWord fg acc.curC t) with
  | some e =>
    exact ⟨by simp only [Option.elim_some, List.length_take]; omega,
      by simpa only [Option.elim_some] using hinv1⟩
  | none =>
    cases hans : answers[acc.count]? with
    | none =>
      exact ⟨by simp only [Option.elim_none, List.length_take]; omega,
        by simpa only [Option.elim_none] using hinv1⟩
    | some ans =>
      rcases hinv with ⟨h1, h2, _⟩
      simp only [Option.elim_none, Option.elim_some]
      refine ⟨by simp only [List.length_take]; omega, by omega,
        by simp only [List.length_cons]; omega, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr ⟨List.mem_of_getElem? hans, by dsimp only; omega, hpt⟩
      · exact hinv1.2.2 e he

/-- Run the deterministic ring-verification fold for one forgery starting from `st`. -/
@[expose] def lsagVerifyOneAcc (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (st : LSAGVerifyRes) (fg : WordLSAGForge) : LSAGVerifyAcc :=
  (List.range fg.ring.length).foldl
    (F.lsagVerifyStepDet d m hWord fg answers) ⟨fg.sig.c0, st.table, st.count⟩

/-- Deterministically verify one forgery against `answers`, updating `LSAGVerifyRes`. -/
@[expose] def lsagVerifyOneDet (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (st : LSAGVerifyRes) (fg : WordLSAGForge) : LSAGVerifyRes :=
  if F.lsagVerifyFormat d m hWord fg.ring fg.sig then
    let acc := F.lsagVerifyOneAcc d m hWord answers st fg
    ⟨st.ok && (acc.curC == fg.sig.c0), acc.tbl, acc.count⟩
  else
    ⟨false, st.table, st.count⟩

private structure LSAGVerOnePar (F : DecodablePrimeOrderGroupFamily) where
  desc : F.Desc
  chalBits : ℕ
  tagBase : List Bool
  answers : List (List Bool)

private enc_structure encLSAGVerOnePar (F : DecodablePrimeOrderGroupFamily) :
    LSAGVerOnePar F where
  desc : F.encDesc, chalBits : encUnary, tagBase : encBits, answers : (encList encBits)

private theorem lsagVerifyOneDet_foldl_inv (F : DecodablePrimeOrderGroupFamily)
    {C D : ℕ}
    (hstep : ∀ (d : F.Desc) (hWord : List Bool) (fg : WordLSAGForge) (curC : List Bool)
      (m t : ℕ), t < fg.ring.length → curC.length ≤ m + fg.sig.c0.length →
      (F.lsagStepPt d hWord fg curC t).length ≤
        C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
          (d, m, hWord, fg)).length + 1) ^ D)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (stTbl : List WordLSAGForkEntry) (stCount B : ℕ) (fg : WordLSAGForge)
    (hB : C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
      (d, m, hWord, fg)).length + 1) ^ D ≤ B) :
    ∀ pref, pref <+: List.range fg.ring.length →
      let acc := pref.foldl (F.lsagVerifyStepDet d m hWord fg answers) ⟨fg.sig.c0, stTbl, stCount⟩
      acc.curC.length ≤ m + fg.sig.c0.length ∧
        lsagVerifyTableInv answers stTbl stCount B pref.length acc.tbl acc.count := by
  intro pref hpre
  induction pref using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, List.length_nil]
    exact ⟨by omega, le_rfl, le_rfl, fun _ h => Or.inl h⟩
  | append_singleton p t ih =>
    have hpt : t < fg.ring.length := List.mem_range.mp (hpre.subset (by simp))
    obtain ⟨hcur, hinv⟩ := ih (List.IsPrefix.trans ⟨[t], rfl⟩ hpre)
    have hstepPt := (hstep d hWord fg _ m t hpt hcur).trans hB
    simpa only [List.foldl_concat, List.length_append, List.length_singleton] using
      F.lsagVerifyStepDet_preserves_inv hstepPt hinv

private theorem lsagVerifyTableInv_step_sz_le {B k : ℕ}
    {answers : List (List Bool)} {tbl0 : List WordLSAGForkEntry} {cnt0 : ℕ}
    {tbl : List WordLSAGForkEntry} {cnt L : ℕ}
    (hinv : lsagVerifyTableInv answers tbl0 cnt0 B k tbl cnt)
    (hk : k ≤ L) (htblLen : tbl0.length ≤ L)
    (htblEnc : (encList encWordLSAGForkEntry tbl0).length ≤ L)
    (hanswers : (encList encBits answers).length ≤ L) (hcnt0 : cnt0 ≤ L) :
    2 * (encList encWordLSAGForkEntry tbl).length + cnt ≤
      2 * (2 * L * (2 * (L + 2 * (B + 5 * L + 4)) + 1)) + L + k := by
  have h1 : tbl0.length + k ≤ 2 * L := by omega
  have h2 : (encList encWordLSAGForkEntry tbl0).length +
      2 * (B + (encList encBits answers).length + (cnt0 + k) + 4) ≤ L + 2 * (B + 5 * L + 4) := by
    omega
  have hmul := (lsagVerifyTableInv_len hinv).trans
    (Nat.mul_le_mul h1 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h2) 1))
  have hc := hinv.1
  omega

private theorem polyBounded_lsagVerifySz {α : Type} (L : α → ℕ) (hL : PolyBounded L L)
    (C D curMul extra : ℕ) :
    PolyBounded L fun x =>
      2 * (2 * L x * (2 * (L x + 2 * (C * (2 * L x + 3) ^ D + 5 * L x + 4)) + 1)) +
        curMul * L x + extra := by
  have hB : PolyBounded L (fun x => C * (2 * L x + 3) ^ D) :=
    (PolyBounded.const C).mul (((PolyBounded.const 2).mul hL |>.add (.const 3)).pow D)
  exact ((((PolyBounded.const 2).mul (((PolyBounded.const 2).mul hL).mul (((PolyBounded.const 2).mul
    (hL.add ((PolyBounded.const 2).mul
      (hB.add (((PolyBounded.const 5).mul hL).add (.const 4)))))).add (.const 1)))).add
    ((PolyBounded.const curMul).mul hL)).add (.const extra))

@[local fun_prop]
private theorem computableInPolyTime_lsagVerifyOneAcc (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun ((p, st), fg) =>
        F.lsagVerifyOneAcc p.desc p.chalBits p.tagBase p.answers st fg)
      (encProd (encProd (encLSAGVerOnePar F) encLSAGVerifyRes) encWordLSAGForge)
      encLSAGVerifyAcc := by
  obtain ⟨C, D, hpt⟩ := F.lsagStepPt_polyBounded
  let E := encProd (encProd (encLSAGVerOnePar F) encLSAGVerifyRes) encWordLSAGForge
  let L := fun x : (LSAGVerOnePar F × LSAGVerifyRes) × WordLSAGForge => (E x).length
  let B := fun x : (LSAGVerOnePar F × LSAGVerifyRes) × WordLSAGForge => C * (2 * L x + 3) ^ D
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := encLSAGVerStepPar F) (encL := encList encUnary)
    (encB := encLSAGVerifyAcc) (encA := encUnary)
    (par := fun ((p, _), fg) => ⟨p.desc, p.chalBits, p.tagBase, fg, p.answers⟩)
    (list := fun (_, fg) => List.range fg.ring.length)
    (init := fun ((_, st), fg) => ⟨fg.sig.c0, st.table, st.count⟩)
    (step := fun p acc t => F.lsagVerifyStepDet p.desc p.chalBits p.tagBase p.fg p.answers acc t)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (F.computableInPolyTime_lsagVerifyStepDet)
    (fun ((p, st), fg) pref acc => acc.curC.length ≤ p.chalBits + fg.sig.c0.length ∧
      lsagVerifyTableInv p.answers st.table st.count (B ((p, st), fg)) pref.length
        acc.tbl acc.count)
    (fun ((_, _), _) => ⟨Nat.le_add_left _ _, le_rfl, le_rfl, fun _ he => Or.inl he⟩)
    (fun ((p, st), fg) pref acc t hpre ⟨hcur, hinv⟩ => by
      have ht : t < fg.ring.length := List.mem_range.mp (hpre.subset (by simp))
      have hB : C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
          (p.desc, p.chalBits, p.tagBase, fg)).length + 1) ^ D ≤ B ((p, st), fg) :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left
          (by dsimp only [L, E]; enc_len [encLSAGVerOnePar_apply]) D)
      simpa only [List.length_append, List.length_singleton] using
        F.lsagVerifyStepDet_preserves_inv ((hpt _ _ _ _ _ t ht hcur).trans hB) hinv)
    (polyBounded_lsagVerifySz L PolyBounded.self C D 6 4)
    (fun ((p, st), fg) pref acc hpre ⟨hcur, hinv⟩ => by
      have hp : pref.length ≤ fg.ring.length := by
        simpa only [List.length_range] using hpre.length_le
      have hrl := length_le_length_encList encBits fg.ring
      have hstTbl := length_le_length_encList encWordLSAGForkEntry st.table
      have hLen : fg.ring.length ≤ L ((p, st), fg) ∧ fg.sig.c0.length ≤ L ((p, st), fg) ∧
          (encList encWordLSAGForkEntry st.table).length ≤ L ((p, st), fg) ∧
          (encList encBits p.answers).length ≤ L ((p, st), fg) ∧
          st.count ≤ L ((p, st), fg) ∧ p.chalBits ≤ L ((p, st), fg) := by
        dsimp only [L, E]
        enc_len [encLSAGVerOnePar_apply, encLSAGVerifyRes_apply, encWordLSAGForge_apply,
          encWordLSAGSig_apply]
      obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ := hLen
      have hszTbl := lsagVerifyTableInv_step_sz_le hinv (hp.trans hl1) (hstTbl.trans hl3)
        hl3 hl4 hl5
      simp only [encLSAGVerifyAcc_apply, length_encProd, encBits_apply, encUnary_apply,
        List.length_replicate]
      dsimp only [B] at hszTbl
      omega)).1

private theorem computableInPolyTime_lsagVerifyOneDet (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun ((p, st), fg) =>
        F.lsagVerifyOneDet p.desc p.chalBits p.tagBase p.answers st fg)
      (encProd (encProd (encLSAGVerOnePar F) encLSAGVerifyRes) encWordLSAGForge)
      encLSAGVerifyRes := by
  have _ := F.computableInPolyTime_lsagVerifyOneAcc
  realize_ppt [lsagVerifyOneDet]

/-- Deterministically verify a list of forgeries against `answers`, starting from `(tbl, count)`. -/
@[expose] def lsagVerifyListDet (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (tbl : List WordLSAGForkEntry) (count : ℕ) (sigs : List WordLSAGForge) : LSAGVerifyRes :=
  sigs.foldl (F.lsagVerifyOneDet d m hWord answers) ⟨true, tbl, count⟩

private structure LSAGVerListIn (F : DecodablePrimeOrderGroupFamily) where
  par : LSAGVerOnePar F
  tbl : List WordLSAGForkEntry
  count : ℕ
  sigs : List WordLSAGForge

private enc_structure encLSAGVerListIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGVerListIn F where
  par : (encLSAGVerOnePar F), tbl : (encList encWordLSAGForkEntry),
  count : encUnary, sigs : (encList encWordLSAGForge)

private theorem lsagVerifyListDet_step_inv (F : DecodablePrimeOrderGroupFamily) {C D : ℕ}
    (hpt : ∀ (d : F.Desc) (hWord : List Bool) (fg : WordLSAGForge) (curC : List Bool) (m t : ℕ),
      t < fg.ring.length → curC.length ≤ m + fg.sig.c0.length →
      (F.lsagStepPt d hWord fg curC t).length ≤
        C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
          (d, m, hWord, fg)).length + 1) ^ D)
    (x : LSAGVerListIn F) (pref : List WordLSAGForge) (st : LSAGVerifyRes)
    (fg : WordLSAGForge) (hpre : pref ++ [fg] <+: x.sigs)
    (hinv : lsagVerifyTableInv x.par.answers x.tbl x.count
      (C * (2 * (encLSAGVerListIn F x).length + 3) ^ D)
      (pref.map fun fg => fg.ring.length).sum st.table st.count) :
    let st' := F.lsagVerifyOneDet x.par.desc x.par.chalBits x.par.tagBase x.par.answers st fg
    lsagVerifyTableInv x.par.answers x.tbl x.count
      (C * (2 * (encLSAGVerListIn F x).length + 3) ^ D)
      ((pref ++ [fg]).map fun fg => fg.ring.length).sum st'.table st'.count := by
  let L := (encLSAGVerListIn F x).length
  let B := C * (2 * L + 3) ^ D
  have hfg_le : (encWordLSAGForge fg).length ≤ (encList encWordLSAGForge x.sigs).length :=
    length_le_encList_of_mem encWordLSAGForge (hpre.subset (by simp))
  have hIn1 : (encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
      (x.par.desc, x.par.chalBits, x.par.tagBase, fg)).length ≤ 2 * L := by
    dsimp only [L]; enc_len [encLSAGVerListIn_apply, encLSAGVerOnePar_apply]
  have hB_fg : C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
      (x.par.desc, x.par.chalBits, x.par.tagBase, fg)).length + 1) ^ D ≤ B :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D)
  dsimp only [lsagVerifyOneDet]; split_ifs
  · have hsub := (F.lsagVerifyOneDet_foldl_inv hpt x.par.desc x.par.chalBits x.par.tagBase
      x.par.answers st.table st.count B fg hB_fg _ List.prefix_rfl).2
    rcases hinv with ⟨hi1, hi2, hi3⟩
    rcases hsub with ⟨hs1, hs2, hs3⟩
    simp only [lsagVerifyOneAcc, List.length_range, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton] at hs1 hs2 hs3 ⊢
    refine ⟨hs1.trans (by omega), hs2.trans (by omega), fun e he => ?_⟩
    rcases hs3 e he with hst | ⟨ha, ht, hp⟩
    · exact (hi3 e hst).imp id fun ⟨ha0, ht0, hp0⟩ => ⟨ha0, by omega, hp0⟩
    · exact Or.inr ⟨ha, ht.trans (by omega), hp⟩
  · exact lsagVerifyTableInv_mono (by simp) hinv

private theorem computableInPolyTime_lsagVerifyListDet_struct (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : LSAGVerListIn F =>
        F.lsagVerifyListDet x.par.desc x.par.chalBits x.par.tagBase x.par.answers
          x.tbl x.count x.sigs)
      (encLSAGVerListIn F) encLSAGVerifyRes := by
  obtain ⟨C, D, hpt⟩ := F.lsagStepPt_polyBounded
  let L := fun x : LSAGVerListIn F => (encLSAGVerListIn F x).length
  let B := fun x : LSAGVerListIn F => C * (2 * L x + 3) ^ D
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := encLSAGVerOnePar F) (encL := encList encWordLSAGForge)
    (encB := encLSAGVerifyRes) (encA := encWordLSAGForge)
    (par := fun x : LSAGVerListIn F => x.par) (list := fun x : LSAGVerListIn F => x.sigs)
    (init := fun x : LSAGVerListIn F => ⟨true, x.tbl, x.count⟩)
    (step := fun p st fg => F.lsagVerifyOneDet p.desc p.chalBits p.tagBase p.answers st fg)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (F.computableInPolyTime_lsagVerifyOneDet)
    (fun x pref st => lsagVerifyTableInv x.par.answers x.tbl x.count (B x)
      (pref.map fun fg => fg.ring.length).sum st.table st.count)
    (fun _ => ⟨le_rfl, le_rfl, fun _ he => Or.inl he⟩)
    (fun x pref st fg hpre hinv => F.lsagVerifyListDet_step_inv hpt x pref st fg hpre hinv)
    (polyBounded_lsagVerifySz L PolyBounded.self C D 2 6)
    (fun x pref st hpre hinv => by
      have hsum := (List.Sublist.sum_le_sum (hpre.sublist.map _) (fun _ _ => Nat.zero_le _)).trans
        (ringSum_le_encList_forge x.sigs)
      have hstTbl := length_le_length_encList encWordLSAGForkEntry x.tbl
      have hIn : (encList encWordLSAGForge x.sigs).length ≤ L x ∧
          (encList encWordLSAGForkEntry x.tbl).length ≤ L x ∧
          (encList encBits x.par.answers).length ≤ L x ∧ x.count ≤ L x := by
        dsimp only [L]; enc_len [encLSAGVerListIn_apply, encLSAGVerOnePar_apply]
      obtain ⟨hi1, hi2, hi3, hi4⟩ := hIn
      have hszTbl := lsagVerifyTableInv_step_sz_le hinv (hsum.trans hi1) (hstTbl.trans hi2)
        hi2 hi3 hi4
      simp only [encLSAGVerifyRes_apply, length_encProd, encBool_apply, encUnary_apply,
        List.length_replicate, List.length_singleton]
      dsimp only [B] at hszTbl
      omega)).1

@[local fun_prop]
private theorem computableInPolyTime_lsagVerifyListDet_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {m count : α → ℕ} {hWord : α → List Bool}
    {answers : α → List (List Bool)} {tbl : α → List WordLSAGForkEntry}
    {sigs : α → List WordLSAGForge}
    (hd : ComputableInPolyTime d enc F.encDesc) (hm : ComputableInPolyTime m enc encUnary)
    (hh : ComputableInPolyTime hWord enc encBits)
    (ha : ComputableInPolyTime answers enc (encList encBits))
    (ht : ComputableInPolyTime tbl enc (encList encWordLSAGForkEntry))
    (hc : ComputableInPolyTime count enc encUnary)
    (hs : ComputableInPolyTime sigs enc (encList encWordLSAGForge)) :
    ComputableInPolyTime
      (fun x => F.lsagVerifyListDet (d x) (m x) (hWord x) (answers x) (tbl x) (count x) (sigs x))
      enc encLSAGVerifyRes := by
  have harg : ComputableInPolyTime
      (fun x => (⟨⟨d x, m x, hWord x, answers x⟩, tbl x, count x, sigs x⟩ : LSAGVerListIn F))
      enc (encLSAGVerListIn F) := by fun_prop
  exact F.computableInPolyTime_lsagVerifyListDet_struct.comp harg

/-- Single deterministic ring-walk step recording the table tag and challenge at index `t`. -/
@[expose] def lsagWalkStep (F : DecodablePrimeOrderGroupFamily)
    (tbl : List WordLSAGForkEntry) (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (acc : LSAGWalkAcc) (t : ℕ) : LSAGWalkAcc :=
  let x := F.lsagStepPt d hWord fg acc.curC t
  (tbl.find? (fun e => e.point == x)).elim
    ⟨([] : List Bool).take m, 0 :: acc.tagsRev, acc.curC :: acc.csRev⟩
    fun e => ⟨e.ans.take m, e.tag :: acc.tagsRev, acc.curC :: acc.csRev⟩

private structure LSAGWalkIn (F : DecodablePrimeOrderGroupFamily) where
  tbl : List WordLSAGForkEntry
  desc : F.Desc
  chalBits : ℕ
  tagBase : List Bool
  fg : WordLSAGForge

private enc_structure encLSAGWalkIn (F : DecodablePrimeOrderGroupFamily) : LSAGWalkIn F where
  tbl : (encList encWordLSAGForkEntry), desc : F.encDesc, chalBits : encUnary,
  tagBase : encBits, fg : encWordLSAGForge

private theorem computableInPolyTime_lsagWalkStep (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun ((p, acc), t) => F.lsagWalkStep p.tbl p.desc p.chalBits p.tagBase p.fg acc t)
      (encProd (encProd (encLSAGWalkIn F) encLSAGWalkAcc) encUnary) encLSAGWalkAcc := by
  realize_ppt [lsagWalkStep]

/-- Fold `lsagWalkStep` across `0, …, fg.ring.length - 1`. -/
@[expose] def lsagWalkFold (F : DecodablePrimeOrderGroupFamily)
    (tbl : List WordLSAGForkEntry) (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge) :
    LSAGWalkAcc :=
  (List.range fg.ring.length).foldl
    (F.lsagWalkStep tbl d m hWord fg) ⟨fg.sig.c0, [], []⟩

/-- Ordered query tags and challenge words along the ring walk for `fg`. -/
@[expose] def lsagWalkTags (F : DecodablePrimeOrderGroupFamily)
    (tbl : List WordLSAGForkEntry) (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge) :
    List ℕ × List (List Bool) :=
  let acc := F.lsagWalkFold tbl d m hWord fg
  (acc.tagsRev.reverse, acc.csRev.reverse)

private theorem lsagWalkStep_fold_inv (F : DecodablePrimeOrderGroupFamily)
    (x : LSAGWalkIn F) (pref : List ℕ) (acc : LSAGWalkAcc) (t : ℕ)
    (h : acc.curC.length ≤ x.chalBits + x.fg.sig.c0.length ∧
      acc.tagsRev.length ≤ pref.length ∧ acc.csRev.length ≤ pref.length ∧
      (∀ tg ∈ acc.tagsRev, tg ≤ (encList encWordLSAGForkEntry x.tbl).length) ∧
      (∀ c ∈ acc.csRev, c.length ≤ x.chalBits + x.fg.sig.c0.length)) :
    let acc' := F.lsagWalkStep x.tbl x.desc x.chalBits x.tagBase x.fg acc t
    acc'.curC.length ≤ x.chalBits + x.fg.sig.c0.length ∧
      acc'.tagsRev.length ≤ (pref ++ [t]).length ∧ acc'.csRev.length ≤ (pref ++ [t]).length ∧
      (∀ tg ∈ acc'.tagsRev, tg ≤ (encList encWordLSAGForkEntry x.tbl).length) ∧
      (∀ c ∈ acc'.csRev, c.length ≤ x.chalBits + x.fg.sig.c0.length) := by
  rcases h with ⟨hcur, htl, hcl, htg, hcs⟩
  dsimp only [lsagWalkStep]
  cases hf : x.tbl.find? (fun e => e.point == F.lsagStepPt x.desc x.tagBase x.fg acc.curC t) with
  | none =>
    simp only [Option.elim_none]
    exact ⟨by simp only [List.length_take]; omega,
      by simp only [List.length_cons, List.length_append]; omega,
      by simp only [List.length_cons, List.length_append]; omega,
      fun tg ht => (List.mem_cons.mp ht).elim (fun h => h ▸ Nat.zero_le _) (htg tg),
      fun c hc => (List.mem_cons.mp hc).elim (fun h => h ▸ hcur) (hcs c)⟩
  | some e =>
    have htag : e.tag ≤ (encList encWordLSAGForkEntry x.tbl).length := by
      have := length_le_encList_of_mem encWordLSAGForkEntry (List.mem_of_find?_eq_some hf)
      enc_len [encWordLSAGForkEntry_apply] at this
    simp only [Option.elim_some]
    exact ⟨by simp only [List.length_take]; omega,
      by simp only [List.length_cons, List.length_append]; omega,
      by simp only [List.length_cons, List.length_append]; omega,
      fun tg ht => (List.mem_cons.mp ht).elim (fun h => h ▸ htag) (htg tg),
      fun c hc => (List.mem_cons.mp hc).elim (fun h => h ▸ hcur) (hcs c)⟩

private theorem computableInPolyTime_lsagWalkFold_struct (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : LSAGWalkIn F => F.lsagWalkFold x.tbl x.desc x.chalBits x.tagBase x.fg)
      (encLSAGWalkIn F) encLSAGWalkAcc := by
  let L := fun x : LSAGWalkIn F => (encLSAGWalkIn F x).length
  have hL : PolyBounded L L := PolyBounded.self
  have hsz : PolyBounded L fun x =>
      4 * (2 * L x) + 1 + 2 * (L x * (2 * L x + 1)) + 1 + L x * (2 * (2 * L x) + 1) + 4 :=
    (((((PolyBounded.const 4).mul ((PolyBounded.const 2).mul hL)).add (.const 1)).add
      (((PolyBounded.const 2).mul (hL.mul (((PolyBounded.const 2).mul hL).add (.const 1)))).add
        (.const 1))).add
      ((hL.mul (((PolyBounded.const 2).mul ((PolyBounded.const 2).mul hL)).add (.const 1))).add
        (.const 4)))
  exact (ComputableInPolyTime.foldlWith_spec
    (encP := encLSAGWalkIn F) (encL := encList encUnary)
    (encB := encLSAGWalkAcc) (encA := encUnary)
    (par := id) (list := fun x : LSAGWalkIn F => List.range x.fg.ring.length)
    (init := fun x : LSAGWalkIn F => ⟨x.fg.sig.c0, [], []⟩)
    (step := fun p acc t => F.lsagWalkStep p.tbl p.desc p.chalBits p.tagBase p.fg acc t)
    ComputableInPolyTime.id' (by realize_ppt) (by realize_ppt)
    (F.computableInPolyTime_lsagWalkStep)
    (fun x pref acc => acc.curC.length ≤ x.chalBits + x.fg.sig.c0.length ∧
      acc.tagsRev.length ≤ pref.length ∧ acc.csRev.length ≤ pref.length ∧
      (∀ tg ∈ acc.tagsRev, tg ≤ (encList encWordLSAGForkEntry x.tbl).length) ∧
      (∀ c ∈ acc.csRev, c.length ≤ x.chalBits + x.fg.sig.c0.length))
    (fun _ => ⟨Nat.le_add_left _ _, le_rfl, le_rfl,
      fun _ h => by simp at h, fun _ h => by simp at h⟩)
    (fun x pref acc t _ h => F.lsagWalkStep_fold_inv x pref acc t h)
    hsz fun x pref acc hpre ⟨hcur, htl, hcl, htg, hcs⟩ => by
      have hp : pref.length ≤ x.fg.ring.length := by
        simpa only [List.length_range] using hpre.length_le
      have hring := length_le_length_encList encBits x.fg.ring
      have hLen : x.fg.ring.length ≤ L x ∧ x.fg.sig.c0.length ≤ L x ∧
          x.chalBits ≤ L x ∧ (encList encWordLSAGForkEntry x.tbl).length ≤ L x := by
        dsimp only [L]; enc_len [encLSAGWalkIn_apply, encWordLSAGForge_apply, encWordLSAGSig_apply]
      obtain ⟨hl1, hl2, hl3, hl4⟩ := hLen
      have htags := length_encList_unary_le (htl.trans (hp.trans hl1))
        fun tg h => (htg tg h).trans hl4
      have hcsL := length_encList_le_mul encBits (b := 2 * L x) (hcl.trans (hp.trans hl1))
        fun c hc => by simp only [encBits_apply]; exact (hcs c hc).trans (by omega)
      simp only [encLSAGWalkAcc_apply, length_encProd, encBits_apply]; omega).1

@[local fun_prop]
private theorem computableInPolyTime_lsagWalkTags_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {tbl : α → List WordLSAGForkEntry}
    {d : α → F.Desc} {m : α → ℕ} {hWord : α → List Bool} {fg : α → WordLSAGForge}
    (ht : ComputableInPolyTime tbl enc (encList encWordLSAGForkEntry))
    (hd : ComputableInPolyTime d enc F.encDesc) (hm : ComputableInPolyTime m enc encUnary)
    (hh : ComputableInPolyTime hWord enc encBits)
    (hfg : ComputableInPolyTime fg enc encWordLSAGForge) :
    ComputableInPolyTime (fun x => F.lsagWalkTags (tbl x) (d x) (m x) (hWord x) (fg x))
      enc (encProd (encList encUnary) (encList encBits)) := by
  have harg : ComputableInPolyTime
      (fun x => (⟨tbl x, d x, m x, hWord x, fg x⟩ : LSAGWalkIn F)) enc (encLSAGWalkIn F) := by
    fun_prop
  have hfold : ComputableInPolyTime
      (fun x => F.lsagWalkFold (tbl x) (d x) (m x) (hWord x) (fg x)) enc encLSAGWalkAcc :=
    F.computableInPolyTime_lsagWalkFold_struct.comp harg
  realize_ppt [lsagWalkTags]

/-- Index attaining the maximum tag value in `tags` (earliest tie-breaker, `0` if all zero). -/
@[expose] def lsagArgmaxTag (tags : List ℕ) : ℕ :=
  ((List.range tags.length).foldl
    (fun (best : ℕ × ℕ) (t : ℕ) =>
      let v := tags.getD t 0
      if best.2 < v then (t, v) else best)
    (0, 0)).1

@[local fun_prop]
private theorem computableInPolyTime_lsagArgmaxTag :
    ComputableInPolyTime lsagArgmaxTag (encList encUnary) encUnary := by
  let L := fun tags : List ℕ => (encList encUnary tags).length
  let sz := fun tags : List ℕ => 2 * L tags + 1 + L tags
  have hL : PolyBounded L L := PolyBounded.self
  have hsz : PolyBounded L sz := (((PolyBounded.const 2).mul hL).add (.const 1)).add hL
  exact (ComputableInPolyTime.foldlWith_spec
    (encP := encList encUnary) (encL := encList encUnary)
    (encB := encProd encUnary encUnary) (encA := encUnary)
    (par := id) (list := fun tags : List ℕ => List.range tags.length)
    (init := fun _ : List ℕ => (0, 0))
    (step := fun tags (best : ℕ × ℕ) t =>
      let v := tags.getD t 0
      if best.2 < v then (t, v) else best)
    (by realize_ppt) (by realize_ppt) (ComputableInPolyTime.const (0, 0)) (by realize_ppt)
    (fun tags _ best => best.1 ≤ L tags ∧ best.2 ≤ L tags)
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun tags pref best t hpre ⟨hb1, hb2⟩ => by
      have ht : t < tags.length := List.mem_range.mp (hpre.subset (by simp))
      have htl : tags.length ≤ L tags := length_le_length_encList encUnary tags
      have hv : tags.getD t 0 ≤ L tags := by
        cases hg : tags[t]? with
        | none => simp only [List.getD, hg, Option.getD_none]; exact Nat.zero_le _
        | some v =>
          simp only [List.getD, hg, Option.getD_some]
          simpa only [encUnary_apply, List.length_replicate] using
            length_le_encList_of_mem encUnary (List.mem_of_getElem? hg)
      dsimp only
      split_ifs <;> exact ⟨by omega, by first | exact hv | exact hb2⟩)
    hsz (fun tags _ best _ ⟨hb1, hb2⟩ => by
      dsimp only [sz, L] at hb1 hb2 ⊢; enc_len)).1.fst'

/-- Sum of ring lengths across a list of forgeries to verify. -/
@[expose] def lsagTotalVerifyLen (sigs : List WordLSAGForge) : ℕ :=
  sigs.foldl (fun acc fg => acc + fg.ring.length) 0

/-- `lsagTotalVerifyLen` equals the sum of ring lengths. -/
theorem lsagTotalVerifyLen_eq_sum (sigs : List WordLSAGForge) :
    lsagTotalVerifyLen sigs = (sigs.map fun fg => fg.ring.length).sum := by
  have hgen : ∀ init, sigs.foldl (fun acc fg => acc + fg.ring.length) init =
      init + (sigs.map fun fg => fg.ring.length).sum := by
    induction sigs with
    | nil => intro init; simp
    | cons fg rest ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  exact (hgen 0).trans (Nat.zero_add _)

@[local fun_prop]
private theorem computableInPolyTime_lsagTotalVerifyLen :
    ComputableInPolyTime lsagTotalVerifyLen (encList encWordLSAGForge) encUnary := by
  let sz := fun sigs : List WordLSAGForge => (encList encWordLSAGForge sigs).length
  exact (ComputableInPolyTime.foldlWith_spec
    (encP := encUnit) (encL := encList encWordLSAGForge) (encB := encUnary)
    (encA := encWordLSAGForge)
    (par := fun _ : List WordLSAGForge => ()) (list := id)
    (init := fun _ : List WordLSAGForge => 0) (step := fun _ acc fg => acc + fg.ring.length)
    (ComputableInPolyTime.const ()) (by realize_ppt) (ComputableInPolyTime.const 0)
    (by realize_ppt)
    (fun _ pref acc => acc ≤ (pref.map fun fg => fg.ring.length).sum)
    (fun _ => Nat.zero_le _)
    (fun _ pref acc fg _ hacc => by
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]; omega)
    PolyBounded.self fun sigs pref acc hpre hacc => by
      simpa only [encUnary_apply, List.length_replicate] using
        hacc.trans ((List.Sublist.sum_le_sum (hpre.sublist.map _)
          (fun _ _ => Nat.zero_le _)).trans (ringSum_le_encList_forge sigs))).1

@[local fun_prop]
private theorem computableInPolyTime_lsagValidCorruptPairs_comp
    {F : DecodablePrimeOrderGroupFamily} {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pairs : α → List (List Bool × List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime pairs enc (encList (encProd encBits encBits))) :
    ComputableInPolyTime (fun x => F.lsagValidCorruptPairs (d x) (pairs x)) enc encBool := by
  realize_ppt [lsagValidCorruptPairs]

/-- Decode raw adversary output and select the verification list and target forgery. -/
@[expose] def lsagSelectTarget (F : DecodablePrimeOrderGroupFamily) (isLink : Bool)
    (ctx : WordLSAGForkContext F) (rawOut : List Bool) (st : WordLSAGForkState) :
    LSAGTargetSelection :=
  if isLink then
    let out := decoderWordLSAGLinkOut.decode rawOut
    let corruptPks := out.corruptKeys.map Prod.fst
    let knownKI := (out.corruptKeys.map fun p => F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
      (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk))
    let tOpt := out.sigs.find? fun fg => !knownKI.contains fg.sig.keyImage
    let preOk := (rawOut == encWordLSAGLinkOut out) &&
      F.lsagValidCorruptPairs ctx.desc out.corruptKeys &&
      out.sigs.all (fun fg => fg.ring.all fun pk =>
        ctx.pkList.contains pk || corruptPks.contains pk) &&
      tOpt.elim false (fun _ => true)
    ⟨preOk, out.sigs, tOpt.elim ⟨[], [], ⟨[], [], []⟩⟩ id⟩
  else
    let fg := decoderWordLSAGForge.decode rawOut
    let preOk := (rawOut == encWordLSAGForge fg) &&
      fg.ring.all (fun pk => ctx.pkList.contains pk) &&
      !st.signedPairs.contains (fg.ring, fg.msg)
    ⟨preOk, [fg], fg⟩

@[local fun_prop]
private theorem computableInPolyTime_lsagSelectTarget_comp
    {F : DecodablePrimeOrderGroupFamily} (isLink : Bool) {α : Type} {enc : α ↪ List Bool}
    {ctx : α → WordLSAGForkContext F} {rawOut : α → List Bool} {st : α → WordLSAGForkState}
    (hc : ComputableInPolyTime ctx enc (encWordLSAGForkContext F))
    (hr : ComputableInPolyTime rawOut enc encBits)
    (hs : ComputableInPolyTime st enc encWordLSAGForkState) :
    ComputableInPolyTime (fun x => F.lsagSelectTarget isLink (ctx x) (rawOut x) (st x))
      enc encLSAGTargetSelection := by
  cases isLink <;> realize_ppt [lsagSelectTarget]

/-- Run target selection, deterministic verification, and the ring-walk tag recorder. -/
@[expose] def lsagFinWalk (F : DecodablePrimeOrderGroupFamily) (isLink : Bool)
    (input : WordLSAGForkPassInput F) (runOut : List Bool × WordLSAGForkState) : LSAGFinWalkOut :=
  let (rawOut, st) := runOut
  let sel := F.lsagSelectTarget isLink input.ctx rawOut st
  let ver := F.lsagVerifyListDet input.ctx.desc input.ctx.chalBits
    input.ctx.tagBase input.banks.answers st.table st.hashCount sel.verifySigs
  let (tags, cs) := F.lsagWalkTags ver.table input.ctx.desc input.ctx.chalBits
    input.ctx.tagBase sel.target
  ⟨sel, ver, tags, cs⟩

@[local fun_prop]
private theorem computableInPolyTime_lsagFinWalk_comp
    {F : DecodablePrimeOrderGroupFamily} (isLink : Bool) {α : Type} {enc : α ↪ List Bool}
    {input : α → WordLSAGForkPassInput F} {runOut : α → List Bool × WordLSAGForkState}
    (hi : ComputableInPolyTime input enc (encWordLSAGForkPassInput F))
    (hr : ComputableInPolyTime runOut enc (encProd encBits encWordLSAGForkState)) :
    ComputableInPolyTime (fun x => F.lsagFinWalk isLink (input x) (runOut x))
      enc encLSAGFinWalkOut := by
  realize_ppt [lsagFinWalk]

/-- Post-process one replay run into a `WordLSAGForkOut` for two-pass DL extraction. -/
@[expose] def lsagGenericForkFinish (F : DecodablePrimeOrderGroupFamily) (isLink : Bool)
    (input : WordLSAGForkPassInput F) (runOut : List Bool × WordLSAGForkState) :
    WordLSAGForkOut :=
  let fw := F.lsagFinWalk isLink input runOut
  let kStar := lsagArgmaxTag fw.tags
  let maxTag := fw.tags.getD kStar 0
  let nextIdx := (kStar + 1) % fw.sel.target.ring.length
  let qNextTag := fw.tags.getD nextIdx 0
  if fw.sel.preOk && decide (0 < fw.sel.target.ring.length) &&
      decide (lsagTotalVerifyLen fw.sel.verifySigs ≤ input.ctx.maxVerify) && fw.ver.ok &&
      decide (kStar == input.ctx.kStarGuess) && decide (0 < maxTag) &&
      decide (0 < qNextTag) && decide (qNextTag - 1 == input.ctx.qNextGuess) &&
      decide (maxTag ≤ input.banks.answers.length) then
    ⟨maxTag, fw.sel.target.ring.getD nextIdx [], fw.sel.target.sig.keyImage,
      fw.sel.target.sig.resp.getD nextIdx [], fw.cs.getD nextIdx []⟩
  else
    ⟨0, [], [], [], []⟩

private theorem computableInPolyTime_lsagGenericForkFinish (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) :
    ComputableInPolyTime (fun (input, runOut) => F.lsagGenericForkFinish isLink input runOut)
      (encProd (encWordLSAGForkPassInput F) (encProd encBits encWordLSAGForkState))
      encWordLSAGForkOut := by
  realize_ppt [lsagGenericForkFinish]

/-- One complete native forking pass: replay under `lsagForkStep` followed by post-processing. -/
@[expose] noncomputable def lsagGenericForkPass (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c d pubC pubD : ℕ)
    (input : WordLSAGForkPassInput F) : ProbComp WordLSAGForkOut :=
  F.lsagGenericForkFinish isLink input <$> F.lsagForkRun machine c d pubC pubD input

private theorem isPPTOn_lsagGenericForkPass (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c d pubC pubD : ℕ) :
    IsPPTOn (encWordLSAGForkPassInput F) encWordLSAGForkOut
      (F.lsagGenericForkPass isLink machine c d pubC pubD) :=
  (F.isPPTOn_lsagForkRun machine c d pubC pubD).map_with
    (F.computableInPolyTime_lsagGenericForkFinish isLink)

/-- Extract the discrete-logarithm witness word from two forked `WordLSAGForkOut` passes. -/
@[expose] def lsagForkOutput {F : DecodablePrimeOrderGroupFamily}
    (d : F.Desc) (first second : WordLSAGForkOut) : List Bool :=
  if 0 < first.forkCode ∧ second.forkCode = first.forkCode ∧ first.cNext ≠ second.cNext then
    (PrimeOrderGroupFamily.extractNat (F.order d) (ofBits first.cNext) (ofBits second.sTarget)
      (ofBits second.cNext) (ofBits first.sTarget)).bits
  else
    []

@[local fun_prop]
private theorem computableInPolyTime_lsagForkOutput_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {f1 f2 : α → WordLSAGForkOut}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (h1 : ComputableInPolyTime f1 enc encWordLSAGForkOut)
    (h2 : ComputableInPolyTime f2 enc encWordLSAGForkOut) :
    ComputableInPolyTime (fun x => F.lsagForkOutput (d x) (f1 x) (f2 x)) enc encBits := by
  have hextract := PrimeOrderGroupFamily.computableInPolyTime_extractNat hd
    (by realize_ppt : ComputableInPolyTime (fun x => ofBits (f1 x).cNext) enc encNat)
    (by realize_ppt : ComputableInPolyTime (fun x => ofBits (f2 x).sTarget) enc encNat)
    (by realize_ppt : ComputableInPolyTime (fun x => ofBits (f2 x).cNext) enc encNat)
    (by realize_ppt : ComputableInPolyTime (fun x => ofBits (f1 x).sTarget) enc encNat)
  realize_ppt [lsagForkOutput]

/-! ### Simulation bank samplers, context builder, and generic DL adversary -/

/-- Sample one `WordLSAGSignBank` with `ringMax` scalar words and `ringMax` `m`-bit words. -/
@[expose] noncomputable def lsagSampleBank {F : DecodablePrimeOrderGroupFamily}
    (n : ℕ) (d : F.Desc) (m ringMax : ℕ) : ProbComp WordLSAGSignBank := do
  let sWords ← OracleComp.replicate ringMax
    ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)
  (fun cWords => (⟨sWords, cWords⟩ : WordLSAGSignBank)) <$>
    OracleComp.replicate ringMax (BitString.sampleList m)

/-- Ideal distribution matching `lsagSampleBank`, using uniform `ZMod (F.order d)` scalars. -/
@[expose] noncomputable def lsagIdealSignBankPMF (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m ringMax : ℕ) : PMF WordLSAGSignBank := do
  let sVec ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringMax
  let cVec ← PMF.iid (PMF.uniformOfFintype (BitString m)) ringMax
  return ⟨List.ofFn fun i => (sVec i).val.bits, List.ofFn fun i => List.ofFn (cVec i)⟩

private theorem eval_replicate_sampleExp_words (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (k : ℕ) :
    ProbComp.eval (OracleComp.replicate k ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)) =
      PMF.map (fun v : Fin k → ZMod (F.order d) => List.ofFn fun i => (v i).val.bits)
        (PMF.iid ((F.sampleExp n d).eval.map (Nat.cast : ℕ → ZMod (F.order d))) k) := by
  rw [ProbComp.eval_replicate_iid, ProbComp.eval_map, PMF.iid_map, PMF.iid_map,
    PMF.map_comp, PMF.map_comp]
  congr 1 with v
  simp [ZMod.val_natCast]

/-- `lsagSampleBank` is within `ringMax / 2 ^ n` statistical distance of `lsagIdealSignBankPMF`. -/
theorem closeTo_lsagSampleBank_ideal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m ringMax : ℕ) :
    CloseTo (F.lsagSampleBank n d m ringMax).eval (F.lsagIdealSignBankPMF d m ringMax)
      (((ringMax : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) := by
  have hsiid := ((F.closeTo_uniform_sampleExp n d).symm.iid ringMax).bind_left
    fun sVec : Fin ringMax → ZMod (F.order d) =>
      (PMF.iid (PMF.uniformOfFintype (BitString m)) ringMax).bind fun cVec =>
        PMF.pure (⟨List.ofFn fun i => (sVec i).val.bits,
          List.ofFn fun i => List.ofFn (cVec i)⟩ : WordLSAGSignBank)
  rw [ENNReal.coe_mul, ENNReal.coe_natCast]
  simpa only [lsagSampleBank, lsagIdealSignBankPMF, ProbComp.eval_bind,
    eval_replicate_sampleExp_words, ProbComp.eval_map, ProbComp.eval_replicate_sampleList,
    pmf_norm, PMF.iid_uniformOfFintype, ← PMF.bind_pure_comp,
    List.map_ofFn, Function.comp_def] using hsiid

private theorem lsagIdealSignBank_unenc_eq_lsagSignIdeal (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m ringMax : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List WordLSAGForkEntry)
    (hpos : 0 < ring.length) (hle : ring.length ≤ ringMax) :
    (F.lsagIdealSignBankPMF d m ringMax).map (fun bank =>
      let entries := F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords
      (⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take ring.length⟩,
        lsagInsertForkTable entries table |>.map fun e => (e.point, e.ans))) =
    F.lsagSignIdeal d m hWord keyImage ring msg (table.map fun e => (e.point, e.ans)) := by
  unfold lsagIdealSignBankPMF lsagSignIdeal lsagSignIdealWithCoins
  simp only [pmf_norm]
  rw [← Probability.PMF.iid_map_castLE (PMF.uniformOfFintype (ZMod (F.order d))) hle, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun sVec => ?_)
  dsimp only [Function.comp_def]
  rw [← Probability.PMF.iid_map_castLE (PMF.uniformOfFintype (BitString m)) hle, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun cVec => ?_)
  have hsTake : (List.ofFn fun i : Fin ringMax => (sVec i).val.bits).take ring.length =
      List.ofFn fun i : Fin ring.length => (sVec (Fin.castLE hle i)).val.bits :=
    List.ext_getElem (by simp [hle]) fun i hi1 _ => by simp
  have hc0 : (List.ofFn fun i : Fin ringMax => List.ofFn (cVec i)).getD 0 [] =
      (List.ofFn fun i : Fin ring.length => List.ofFn (cVec (Fin.castLE hle i))).getD 0 [] := by
    simp [List.getD_eq_getElem?_getD, hpos, hpos.trans_le hle]
  have hent : F.lsagIdealEntries d hWord keyImage ring msg
      (List.ofFn fun i : Fin ringMax => (sVec i).val.bits)
      (List.ofFn fun i : Fin ringMax => List.ofFn (cVec i)) =
      F.lsagIdealEntries d hWord keyImage ring msg
      (List.ofFn fun i : Fin ring.length => (sVec (Fin.castLE hle i)).val.bits)
      (List.ofFn fun i : Fin ring.length => List.ofFn (cVec (Fin.castLE hle i))) := by
    refine List.map_congr_left fun t ht => ?_
    have ht' : t < ring.length := List.mem_range.mp ht
    have hm : (t + 1) % ring.length < ring.length := Nat.mod_lt _ hpos
    simp [List.getD_eq_getElem?_getD, ht', hm, ht'.trans_le hle, hm.trans_le hle]
  have hsLen : (List.ofFn fun i : Fin ring.length =>
      (sVec (Fin.castLE hle i)).val.bits).take ring.length =
      List.ofFn fun i : Fin ring.length => (sVec (Fin.castLE hle i)).val.bits := by simp
  dsimp only [Function.comp_def]
  rw [lsagInsertForkTable_eraseTags, hsTake, hsLen, hc0, hent]

/-- Ideal bank sampling followed by encoded-signature and tag-erased fork-table insertion
reproduces `lsagSignIdeal`. -/
theorem lsagIdealSignBank_eq_lsagSignIdeal (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m ringMax : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List WordLSAGForkEntry)
    (hpos : 0 < ring.length) (hle : ring.length ≤ ringMax) :
    (F.lsagIdealSignBankPMF d m ringMax).map (fun bank =>
      let entries := F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords
      (encWordLSAGSig ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take ring.length⟩,
        lsagInsertForkTable entries table |>.map fun e => (e.point, e.ans))) =
    (F.lsagSignIdeal d m hWord keyImage ring msg (table.map fun e => (e.point, e.ans))).map
      (fun r => (encWordLSAGSig r.1, r.2)) := by
  have h := F.lsagIdealSignBank_unenc_eq_lsagSignIdeal d m ringMax hWord keyImage ring msg
    table hpos hle
  simpa only [PMF.map_comp, Function.comp_def] using
    congrArg (PMF.map fun r : WordLSAGSig × List (List Bool × List Bool) =>
      (encWordLSAGSig r.1, r.2)) h

private theorem isPPTOn_lsagSampleBank {F : DecodablePrimeOrderGroupFamily} :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary)))
      encWordLSAGSignBank (fun (n, d, m, ringMax) => F.lsagSampleBank n d m ringMax) := by
  realize_ppt [lsagSampleBank]

/-- Build a `WordLSAGForkContext` embedding the discrete-log challenge `uWord` at `iTarget`. -/
@[expose] def lsagBuildForkContext (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (uWord : List Bool)
    (beta iTarget maxVer kStarGuess qNextGuess : ℕ) (sks : List ℕ) :
    WordLSAGForkContext F :=
  let pkList₀ := sks.map fun s => F.smul (d, s, F.encode d (F.generator d))
  let pkList := if iTarget < sks.length then
      pkList₀.take iTarget ++ uWord :: pkList₀.drop (iTarget + 1)
    else pkList₀
  ⟨n, d, m, F.smul (d, beta, F.encode d (F.generator d)), pkList,
    beta, maxVer, kStarGuess, qNextGuess⟩

/-- Sample target index, tag-base exponent, honest key exponents, and adversary coin tape. -/
@[expose] noncomputable def lsagSampleKeys (F : DecodablePrimeOrderGroupFamily)
    (ringSize coinBudget : ℕ → ℕ) (n : ℕ) (d : F.Desc) : ProbComp LSAGSampledKeys := do
  let iTarget ← ProbComp.sampleDyadicIndex (ringSize n)
  let beta ← F.sampleExp n d
  let sks ← OracleComp.replicate (ringSize n) (F.sampleExp n d)
  (fun tape => (⟨iTarget, beta, sks, tape⟩ : LSAGSampledKeys)) <$>
    BitString.sampleList (coinBudget n)

/-- Sample simulation banks, two external `Hash` answer tapes, and fork-index guesses. -/
@[expose] noncomputable def lsagSampleBanks (F : DecodablePrimeOrderGroupFamily)
    (chalBits Q_adv ringMax maxVerify Q_fork : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) : ProbComp LSAGSampledBanks := do
  let simBanks ← OracleComp.replicate (Q_adv n)
    (F.lsagSampleBank n d (chalBits n) (ringMax n))
  let answers ← OracleComp.replicate (Q_fork n) (BitString.sampleList (chalBits n))
  let answers' ← OracleComp.replicate (Q_fork n) (BitString.sampleList (chalBits n))
  let kStarGuess ← ProbComp.sampleDyadicIndex (maxVerify n)
  (fun qNextGuess => (⟨simBanks, answers, answers', kStarGuess, qNextGuess⟩ : LSAGSampledBanks)) <$>
    ProbComp.sampleDyadicIndex (Q_fork n)

/-- Run two correlated native forking passes sharing `(ctx, tape, simBanks)` and splicing `answers'`
at `pass1.forkCode - 1`, returning the extracted discrete-log witness word. -/
@[expose] noncomputable def lsagTwoForkPasses (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c dm pubC pubD : ℕ)
    (ctx : WordLSAGForkContext F) (tape : List Bool)
    (simBanks : List WordLSAGSignBank) (answers answers' : List (List Bool)) :
    ProbComp (List Bool) := do
  let pass1 ← F.lsagGenericForkPass isLink machine c dm pubC pubD ⟨ctx, tape, ⟨simBanks, answers⟩⟩
  let answers2 := answers.take (pass1.forkCode - 1) ++ answers'.drop (pass1.forkCode - 1)
  (fun pass2 => F.lsagForkOutput ctx.desc pass1 pass2) <$>
    F.lsagGenericForkPass isLink machine c dm pubC pubD ⟨ctx, tape, ⟨simBanks, answers2⟩⟩

/-- Generic two-pass forking discrete-logarithm extractor targeting EUF-CMA (`isLink = false`) or
`t`-linkability (`isLink = true`) adversaries over explicit step and query budgets. -/
@[expose] noncomputable def lsagGenericDLAdversary (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) (ringSize chalBits Q_adv ringMax maxVerify Q_fork coinBudget : ℕ → ℕ)
    {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c dm pubC pubD : ℕ)
    (n : ℕ) (du : F.Desc × List Bool) : ProbComp (List Bool) := do
  let keys ← F.lsagSampleKeys ringSize coinBudget n du.1
  let banks ← F.lsagSampleBanks chalBits Q_adv ringMax maxVerify Q_fork n du.1
  F.lsagTwoForkPasses isLink machine c dm pubC pubD
    (F.lsagBuildForkContext n du.1 (chalBits n) du.2
      keys.beta keys.iTarget (maxVerify n) banks.kStarGuess banks.qNextGuess keys.sks)
    keys.tape banks.simBanks banks.answers banks.answers'

/-- `lsagGenericDLAdversary` is uniform strict PPT (`IsPPTOn`) on `F.encDiscreteLogInput`
whenever all ring, challenge, query, verification, and coin-budget schedules are polynomial-time
computable. -/
theorem isPPTOn_lsagGenericDLAdversary (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {ringSize chalBits Q_adv ringMax maxVerify Q_fork coinBudget : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hQadv : ComputableInPolyTime Q_adv encUnary encUnary)
    (hrmax : ComputableInPolyTime ringMax encUnary encUnary)
    (hmver : ComputableInPolyTime maxVerify encUnary encUnary)
    (hQfork : ComputableInPolyTime Q_fork encUnary encUnary)
    (hcoins : ComputableInPolyTime coinBudget encUnary encUnary)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c dm pubC pubD : ℕ) :
    IsPPTOn F.toPrimeOrderGroupFamily.encDiscreteLogInput encBits
      (fun x => F.lsagGenericDLAdversary isLink ringSize chalBits Q_adv ringMax maxVerify
        Q_fork coinBudget machine c dm pubC pubD x.1 x.2) := by
  have _ := F.isPPTOn_lsagSampleBank
  have _ := F.isPPTOn_lsagGenericForkPass isLink machine c dm pubC pubD
  have _ := @Cslib.Probability.isPPTOn_sampleDyadicIndex
  realize_ppt [lsagGenericDLAdversary, lsagSampleKeys, lsagSampleBanks, lsagTwoForkPasses,
    lsagBuildForkContext]

/-! ### Standalone strict-PPT ideal signing sampler (`lsagSampleIdealSign`) -/

/-- Sampled ideal LSAG signing using `lsagSampleBank` and `lsagSignIdealWithCoins` in `ProbComp`,
returning a simulated word signature and updated random-oracle table. -/
@[expose] noncomputable def lsagSampleIdealSign (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List (List Bool × List Bool)) :
    ProbComp (WordLSAGSig × List (List Bool × List Bool)) := do
  let bank ← F.lsagSampleBank n d m ring.length
  return F.lsagSignIdealWithCoins d hWord keyImage ring msg bank.sWords bank.cWords table

/-- Ideal signing parameters `(secParam, desc, chalBits, tagBase, keyImage, ring, msg)`. -/
@[ext]
structure LSAGSampleIdealSignParams (F : DecodablePrimeOrderGroupFamily) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Group family description. -/
  desc : F.Desc
  /-- Challenge bit-length. -/
  chalBits : ℕ
  /-- Linkability tag base word `h`. -/
  tagBase : List Bool
  /-- Key-image word `I`. -/
  keyImage : List Bool
  /-- Ring public-key list. -/
  ring : List (List Bool)
  /-- Message bit word. -/
  msg : List Bool

/-- Framed encoding of `LSAGSampleIdealSignParams`. -/
enc_structure encLSAGSampleIdealSignParams (F : DecodablePrimeOrderGroupFamily) :
    LSAGSampleIdealSignParams F where
  secParam : encUnary, desc : F.encDesc, chalBits : encUnary, tagBase : encBits,
  keyImage : encBits, ring : (encList encBits), msg : encBits

/-- Input `(params, table)` for `lsagSampleIdealSign`. -/
@[ext]
structure LSAGSampleIdealSignIn (F : DecodablePrimeOrderGroupFamily) where
  /-- Ideal signing parameters. -/
  params : LSAGSampleIdealSignParams F
  /-- Current random-oracle table. -/
  table : List (List Bool × List Bool)

/-- Framed encoding of `LSAGSampleIdealSignIn`. -/
enc_structure encLSAGSampleIdealSignIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGSampleIdealSignIn F where
  params : (encLSAGSampleIdealSignParams F), table : encLSAGROTable

private theorem computableInPolyTime_lsagInsertFreshTable_comp {α : Type} {enc : α ↪ List Bool}
    {entries table : α → List (List Bool × List Bool)}
    (he : ComputableInPolyTime entries enc (encList (encProd encBits encBits)))
    (ht : ComputableInPolyTime table enc (encList (encProd encBits encBits))) :
    ComputableInPolyTime (fun x => lsagInsertFreshTable (entries x) (table x))
      enc (encList (encProd encBits encBits)) := by
  have hfork : ComputableInPolyTime
      (fun x => (lsagInsertForkTable (entries x)
        ((table x).map fun kv => (⟨kv.1, kv.2, 0⟩ : WordLSAGForkEntry))).map
          fun e => (e.point, e.ans))
      enc (encList (encProd encBits encBits)) := by
    realize_ppt
  refine hfork.of_enc_eq fun x => congrArg (encList (encProd encBits encBits)) ?_
  have h := lsagInsertForkTable_eraseTags (entries x)
    ((table x).map fun kv => (⟨kv.1, kv.2, 0⟩ : WordLSAGForkEntry))
  have hmap : (((table x).map fun kv : List Bool × List Bool =>
      (⟨kv.1, kv.2, 0⟩ : WordLSAGForkEntry)).map fun e => (e.point, e.ans)) = table x := by
    simp [List.map_map, Function.comp_def]
  rw [hmap] at h
  exact h.symm

/-- `lsagSampleIdealSign` is uniform strict PPT on encoded parameters and table. -/
theorem isPPTOn_lsagSampleIdealSign (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encLSAGSampleIdealSignIn F) (encProd encWordLSAGSig encLSAGROTable)
      (fun x => F.lsagSampleIdealSign x.params.secParam x.params.desc x.params.chalBits
        x.params.tagBase x.params.keyImage x.params.ring x.params.msg x.table) := by
  have _ := F.isPPTOn_lsagSampleBank
  have _ := @computableInPolyTime_lsagInsertFreshTable_comp
  realize_ppt [lsagSampleIdealSign, lsagSignIdealWithCoins]

/-- Statistical closeness of `lsagSampleIdealSign` to ideal signing `lsagSignIdeal`
(`ring.length / 2 ^ n`). -/
theorem closeTo_lsagSampleIdealSign_ideal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List (List Bool × List Bool)) :
    CloseTo
      (ProbComp.eval (F.lsagSampleIdealSign n d m hWord keyImage ring msg table))
      (F.lsagSignIdeal d m hWord keyImage ring msg table)
      (((ring.length : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  by_cases hpos : 0 < ring.length
  · let tblF : List WordLSAGForkEntry := table.map fun kv => ⟨kv.1, kv.2, 0⟩
    have htbl : (tblF.map fun e => (e.point, e.ans)) = table := by
      simp [tblF, List.map_map, Function.comp_def]
    let f : WordLSAGSignBank → WordLSAGSig × List (List Bool × List Bool) := fun bank =>
      let entries := F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords
      (⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take ring.length⟩,
        lsagInsertForkTable entries tblF |>.map fun e => (e.point, e.ans))
    have hbank : CloseTo ((ProbComp.eval (F.lsagSampleBank n d m ring.length)).map f)
        ((F.lsagIdealSignBankPMF d m ring.length).map f)
        ((((ring.length : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
      ((F.closeTo_lsagSampleBank_ideal n d m ring.length).map f).mono
        (le_of_eq (congrArg ENNReal.ofNNReal (mul_one_div _ _)))
    have heq : (ProbComp.eval (F.lsagSampleBank n d m ring.length)).map f =
        ProbComp.eval (F.lsagSampleIdealSign n d m hWord keyImage ring msg table) := by
      simp only [lsagSampleIdealSign, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
        Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun bank => congrArg PMF.pure ?_)
      dsimp only [f, lsagSignIdealWithCoins]
      rw [lsagInsertForkTable_eraseTags _ tblF, htbl]
    rw [heq, F.lsagIdealSignBank_unenc_eq_lsagSignIdeal d m ring.length hWord keyImage ring
      msg tblF hpos le_rfl, htbl] at hbank
    exact hbank
  · have hnil : ring = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hpos)
    subst hnil
    simp [lsagSampleIdealSign, lsagSampleBank, OracleComp.replicate, lsagSignIdeal,
      lsagSignIdealWithCoins, lsagIdealEntries, List.ofFn_zero]

private theorem lsagInsertFreshTable_len_le (entries table : List (List Bool × List Bool)) :
    (encList (encProd encBits encBits) (lsagInsertFreshTable entries table)).length ≤
      (encList (encProd encBits encBits) table).length +
        (encList (encProd encBits encBits) entries).length := by
  induction entries generalizing table with
  | nil => simp [lsagInsertFreshTable]
  | cons kv rest ih =>
    simp only [lsagInsertFreshTable, encList_cons, length_delimit, List.length_append]
    refine (ih _).trans ?_
    split
    · omega
    · simp [encList_cons, length_delimit]; omega

private theorem lsagSampleIdealSign_nat_bound {ce de cb db w bl el : ℕ}
    (hw : 1 ≤ w) (hbl : bl ≤ cb * (12 * w) ^ db)
    (hel : el + 1 ≤ 10 * w + 10 * bl) :
    ce * (el + 1) ^ de ≤
      ce * (20 * (cb + 1) * 12 ^ db) ^ de * w ^ (de * max 1 db) := by
  have hW1 : w ≤ w ^ max 1 db :=
    le_self_pow₀ hw (Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
  have hWdb : w ^ db ≤ w ^ max 1 db := Nat.pow_le_pow_right hw (le_max_right 1 db)
  have h12pos : 1 ≤ 12 ^ db := Nat.one_le_pow _ _ (by omega)
  have hel' : el + 1 ≤ 20 * (cb + 1) * 12 ^ db * w ^ max 1 db := by
    rw [Nat.mul_pow] at hbl
    have hcb : 10 * (cb * (12 ^ db * w ^ db)) ≤ 10 * cb * 12 ^ db * w ^ max 1 db :=
      (by ring : 10 * (cb * (12 ^ db * w ^ db)) = 10 * cb * 12 ^ db * w ^ db) ▸
        Nat.mul_le_mul_left _ hWdb
    have hw10 : 10 * w ≤ 10 * 12 ^ db * w ^ max 1 db := by
      calc 10 * w ≤ 10 * (12 ^ db * w) := Nat.mul_le_mul_left 10 (Nat.le_mul_of_pos_left _ h12pos)
        _ ≤ 10 * (12 ^ db * w ^ max 1 db) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left _ hW1)
        _ = 10 * 12 ^ db * w ^ max 1 db := by ring
    calc el + 1 ≤ 10 * w + 10 * bl := hel
      _ ≤ 10 * w + 10 * (cb * (12 ^ db * w ^ db)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 10 hbl) _
      _ ≤ 10 * 12 ^ db * w ^ max 1 db + 10 * cb * 12 ^ db * w ^ max 1 db :=
          Nat.add_le_add hw10 hcb
      _ ≤ 20 * (cb + 1) * 12 ^ db * w ^ max 1 db := by
          rw [show 10 * 12 ^ db * w ^ max 1 db + 10 * cb * 12 ^ db * w ^ max 1 db =
              (10 + 10 * cb) * 12 ^ db * w ^ max 1 db by ring]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  calc ce * (el + 1) ^ de
      ≤ ce * (20 * (cb + 1) * 12 ^ db * w ^ max 1 db) ^ de :=
          Nat.mul_le_mul_left ce (Nat.pow_le_pow_left hel' de)
    _ = ce * (20 * (cb + 1) * 12 ^ db) ^ de * w ^ (de * max 1 db) := by
          rw [Nat.mul_pow, ← pow_mul]; ring

/-- Polynomial additive bound on the random-oracle table length growth across one call to
`lsagSampleIdealSign`, independent of `table`. -/
theorem length_lsagSampleIdealSign_table_le (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ n d m hWord keyImage ring msg table sig tbl',
      (sig, tbl') ∈
        (ProbComp.eval (F.lsagSampleIdealSign n d m hWord keyImage ring msg table)).support →
        (encLSAGROTable tbl').length ≤
          (encLSAGROTable table).length +
            C * ((encLSAGSampleIdealSignParams F
              ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1) ^ D := by
  obtain ⟨cb, db, hbankL⟩ := F.isPPTOn_lsagSampleBank.length_le
  have hentComp : ComputableInPolyTime
      (fun (p, bank) => F.lsagIdealEntries p.desc p.tagBase p.keyImage p.ring p.msg
        bank.sWords bank.cWords)
      (encProd (encLSAGSampleIdealSignParams F) encWordLSAGSignBank)
      (encList (encProd encBits encBits)) := by realize_ppt
  obtain ⟨ce, de, hentL⟩ := hentComp.polyBounded_length.exists_le
  refine ⟨ce * (20 * (cb + 1) * 12 ^ db) ^ de, de * max 1 db,
    fun n d m hWord keyImage ring msg table sig tbl' hmem => ?_⟩
  simp only [lsagSampleIdealSign, lsagSignIdealWithCoins, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmem
  rcases hmem with ⟨bank, hbank, heq⟩
  obtain ⟨_, rfl⟩ := Prod.mk.inj heq
  let params : LSAGSampleIdealSignParams F := ⟨n, d, m, hWord, keyImage, ring, msg⟩
  have hbIn : (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))
      (n, d, m, ring.length)).length + 1 ≤
      12 * ((encLSAGSampleIdealSignParams F params).length + 1) := by
    have hrl : ring.length ≤ (encList encBits ring).length := length_le_length_encList encBits ring
    dsimp only [params]
    enc_len [encUnary_apply, encLSAGSampleIdealSignParams_apply]
  have hbl : (encWordLSAGSignBank bank).length ≤
      cb * (12 * ((encLSAGSampleIdealSignParams F params).length + 1)) ^ db :=
    (hbankL (n, d, m, ring.length) bank hbank).trans
      (Nat.mul_le_mul_left cb (Nat.pow_le_pow_left hbIn db))
  have hel : (encProd (encLSAGSampleIdealSignParams F) encWordLSAGSignBank
      (params, bank)).length + 1 ≤
      10 * ((encLSAGSampleIdealSignParams F params).length + 1) +
        10 * (encWordLSAGSignBank bank).length := by
    enc_len
  have heLen : (encList (encProd encBits encBits)
      (F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords)).length ≤
      ce * (20 * (cb + 1) * 12 ^ db) ^ de *
        ((encLSAGSampleIdealSignParams F params).length + 1) ^ (de * max 1 db) :=
    (hentL (params, bank)).trans (lsagSampleIdealSign_nat_bound (by omega) hbl hel)
  exact (lsagInsertFreshTable_len_le _ table).trans (Nat.add_le_add_left heLen _)

/-- Polynomial bound on the signature encoding length produced by `lsagSampleIdealSign`,
independent of `table`. -/
theorem length_lsagSampleIdealSign_sig_le (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ n d m hWord keyImage ring msg table sig tbl',
      (sig, tbl') ∈
        (ProbComp.eval (F.lsagSampleIdealSign n d m hWord keyImage ring msg table)).support →
        (encWordLSAGSig sig).length ≤
          C * ((encLSAGSampleIdealSignParams F
            ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1) ^ D := by
  obtain ⟨cs, ds, hsOut⟩ := F.isPPTOn_lsagSampleIdealSign.length_le
  refine ⟨cs * 4 ^ ds, ds, fun n d m hWord keyImage ring msg table sig tbl' hmem => ?_⟩
  simp only [lsagSampleIdealSign, lsagSignIdealWithCoins, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmem
  rcases hmem with ⟨bank, hbank, heq⟩
  obtain ⟨hsig, _⟩ := Prod.mk.inj heq
  let res0 := F.lsagSignIdealWithCoins d hWord keyImage ring msg bank.sWords bank.cWords []
  have hmem0 : res0 ∈ (ProbComp.eval
      (F.lsagSampleIdealSign n d m hWord keyImage ring msg [])).support := by
    simp only [lsagSampleIdealSign, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
    exact ⟨bank, hbank, rfl⟩
  have h1 := hsOut ⟨⟨n, d, m, hWord, keyImage, ring, msg⟩, []⟩ res0 hmem0
  have h2 : (encWordLSAGSig sig).length ≤
      (encProd encWordLSAGSig (encList (encProd encBits encBits)) res0).length := by
    rw [show sig = res0.1 by simpa only [res0, lsagSignIdealWithCoins] using hsig]; enc_len
  have h3 : (encLSAGSampleIdealSignIn F ⟨⟨n, d, m, hWord, keyImage, ring, msg⟩, []⟩).length + 1 ≤
      4 * ((encLSAGSampleIdealSignParams F
        ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1) := by
    enc_len [encLSAGSampleIdealSignIn_apply, encList_nil]
  simpa only [mul_pow, ← mul_assoc] using
    h2.trans (h1.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left h3 ds)))

/-! ### Request, verification, argmax, and public-input length bounds -/

/-- Polynomial upper bound on the decoded signing-request ring length as a function of the query
word length. -/
theorem length_decoderWordLSAGSignReq_ring_le :
    ∃ dc dd : ℕ, ∀ w : List Bool,
      (decoderWordLSAGSignReq.decode w).ring.length ≤ dc * (w.length + 1) ^ dd := by
  have hcomp : ComputableInPolyTime decoderWordLSAGSignReq.decode encBits encWordLSAGSignReq := by
    realize_ppt
  obtain ⟨dc, dd, hle⟩ := (ComputableInPolyTime.isPPTOn hcomp).length_le
  refine ⟨dc, dd, fun w => ?_⟩
  have h1 := length_le_length_encList encBits (decoderWordLSAGSignReq.decode w).ring
  have h2 : (encList encBits (decoderWordLSAGSignReq.decode w).ring).length ≤
      (encWordLSAGSignReq (decoderWordLSAGSignReq.decode w)).length := by
    rw [encWordLSAGSignReq_apply]
    exact length_le_encProd_left (encList encBits) (encProd encBits encUnary)
      ((decoderWordLSAGSignReq.decode w).ring,
        (decoderWordLSAGSignReq.decode w).msg, (decoderWordLSAGSignReq.decode w).signerIdx)
  exact h1.trans (h2.trans (by simpa only [encBits_apply] using hle w _ (by simp)))

/-- Total verification ring length of a singleton forgery list is bounded by its encoding length. -/
theorem lsagTotalVerifyLen_le_encForge (fg : WordLSAGForge) :
    lsagTotalVerifyLen [fg] ≤ (encWordLSAGForge fg).length := by
  have h1 : lsagTotalVerifyLen [fg] = fg.ring.length := by simp [lsagTotalVerifyLen]
  have h2 := length_le_length_encList encBits fg.ring
  have h3 : (encList encBits fg.ring).length ≤ (encWordLSAGForge fg).length := by
    rw [encWordLSAGForge_apply]
    exact length_le_encProd_left (encList encBits) (encProd encBits encWordLSAGSig)
      (fg.ring, fg.msg, fg.sig)
  exact h1 ▸ h2.trans h3

/-- Total verification ring length of a linkability output is bounded by its encoding length. -/
theorem lsagTotalVerifyLen_le_encLinkOut (out : WordLSAGLinkOut) :
    lsagTotalVerifyLen out.sigs ≤ (encWordLSAGLinkOut out).length := by
  have h1 : lsagTotalVerifyLen out.sigs ≤ (encList encWordLSAGForge out.sigs).length := by
    rw [lsagTotalVerifyLen_eq_sum]
    refine (List.sum_le_sum fun fg _ => ?_).trans
      (sum_length_le_length_encList encWordLSAGForge out.sigs)
    simpa [lsagTotalVerifyLen] using lsagTotalVerifyLen_le_encForge fg
  have h2 : (encList encWordLSAGForge out.sigs).length ≤ (encWordLSAGLinkOut out).length := by
    rw [encWordLSAGLinkOut_apply]
    exact length_le_encProd_right (encList (encProd encBits encBits)) (encList encWordLSAGForge)
      (out.corruptKeys, out.sigs)
  exact h1.trans h2

/-- `lsagArgmaxTag tags` is strictly less than `tags.length` whenever `tags` is nonempty. -/
theorem lsagArgmaxTag_lt {tags : List ℕ} (ht : 0 < tags.length) :
    lsagArgmaxTag tags < tags.length := by
  have hfold : ∀ (xs : List ℕ) (best : ℕ × ℕ),
      (∀ x ∈ xs, x < tags.length) → best.1 < tags.length →
      (xs.foldl (fun (best : ℕ × ℕ) (t : ℕ) =>
        let v := tags.getD t 0
        if best.2 < v then (t, v) else best) best).1 < tags.length := by
    intro xs
    induction xs with
    | nil => intro best _ hbest; exact hbest
    | cons x rest ih =>
      intro best hxs hbest
      refine ih _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) ?_
      dsimp only
      split_ifs
      · exact hxs x (List.mem_cons_self ..)
      · exact hbest
  exact hfold (List.range tags.length) (0, 0) (fun x hx => List.mem_range.mp hx) ht

/-- Any real-setup public input `(n, d, hWord, kp.map Prod.fst)` obeys any length bound `pubBound`
that holds uniformly over ideal group-element public inputs. -/
theorem encWordLSAGPublicInput_real_length_le_of_ideal
    (F : DecodablePrimeOrderGroupFamily) {n ringLen pubBound : ℕ} {d : F.Desc}
    (hlenIdeal : ∀ (beta : ZMod (F.order d)) (sks : Fin ringLen → ZMod (F.order d)),
      (encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤ pubBound)
    {hWord : List Bool} (hh : hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support)
    {kp : List (List Bool × List Bool)}
    (hkp : kp ∈ (ProbComp.eval (F.lsagKeysGen ringLen n d)).support) :
    (encProd encUnary (encWordLSAGPublicInput F)
      (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubBound := by
  rw [lsagTagBaseGen, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hh
  obtain ⟨βRaw, _, hβeq⟩ := hh
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hβeq
  subst hβeq
  rw [F.smul_encode]
  have hmem := (ProbComp.mem_support_replicate_iff ringLen (F.schnorrSigKeyGen n d) kp).mp hkp
  have hlen := hmem.1
  have hex : ∀ i : Fin ringLen, ∃ α : ZMod (F.order d),
      (kp[i.val]'(by omega)).1 = F.encode d (α • F.generator d) := fun i => by
    have hi := hmem.2 (kp[i.val]'(by omega)) (List.getElem_mem (by omega))
    rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hi
    obtain ⟨α, _, hα⟩ := hi
    exact ⟨α, congrArg Prod.fst hα.symm⟩
  choose sks hsks using hex
  have hpkList : kp.map Prod.fst =
      List.ofFn fun i : Fin ringLen => F.encode d (sks i • F.generator d) :=
    List.ext_getElem (by simp [hlen]) fun i hi _ => by
      have hi' : i < ringLen := by simpa [hlen] using hi
      simpa [List.getElem_map, List.getElem_ofFn] using hsks ⟨i, hi'⟩
  rw [hpkList]
  exact hlenIdeal (βRaw : ZMod (F.order d)) sks

private theorem exists_length_encWordLSAGPublicInput_ideal_le
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {ringSize : ℕ → ℕ} (hring : ComputableInPolyTime ringSize encUnary encUnary) :
    ∃ pubC pubD : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F)
          (n, ⟨d, F.encode d (beta • F.generator d),
            List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          pubC * (n + 1) ^ pubD := by
  obtain ⟨dc, dk, hdescB⟩ := hdesc
  obtain ⟨rc, rk, hringB⟩ := hring.polyBounded_length.exists_le
  obtain ⟨ec, ek, hencB⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  have hpoly : PolynomiallyBounded (fun n =>
      let dl := dc * (n + 1) ^ dk
      let rl := rc * (n + 1) ^ rk
      let el := ec * (dl + 1) ^ ek
      let kl := rl * (2 * el + 3)
      2 * n + 2 * dl + 2 * el + 2 * kl + 12) := by dsimp only; fun_prop
  obtain ⟨pubC, pubD, hpubB⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨pubC, pubD, fun n d hd beta sks => ?_⟩
  have hdn : (F.encDesc d).length ≤ dc * (n + 1) ^ dk := hdescB n d hd
  have hrn : ringSize n ≤ rc * (n + 1) ^ rk := by simpa using hringB n
  have hel : ∀ x : F.Carrier d, (F.encode d x).length ≤ ec * (dc * (n + 1) ^ dk + 1) ^ ek :=
    fun x => (hencB d x).trans (Nat.mul_le_mul_left ec (Nat.pow_le_pow_left (by omega) ek))
  have hpkL : (encList encBits (List.ofFn fun i : Fin (ringSize n) =>
      F.encode d (sks i • F.generator d))).length ≤
      rc * (n + 1) ^ rk * (2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) + 3) := by
    rw [length_encList]
    have hsum : (List.map (fun a => 2 * (encBits a).length + 1)
        (List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d))).sum ≤
        (List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)).length *
          (2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) + 3) := by
      refine (List.sum_le_length_nsmul _ (2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) + 3)
        fun w hw => ?_).trans_eq (by rw [List.length_map, smul_eq_mul])
      rcases List.mem_map.mp hw with ⟨pk, hpk, rfl⟩
      rcases List.mem_ofFn.mp hpk with ⟨i, rfl⟩
      have hi := hel (sks i • F.generator d)
      simp only [encBits_apply]; omega
    rw [List.length_ofFn] at hsum
    exact hsum.trans (Nat.mul_le_mul_right _ hrn)
  have hh := hel (beta • F.generator d)
  have htot : (encProd encUnary (encWordLSAGPublicInput F)
      (n, ⟨d, F.encode d (beta • F.generator d),
        List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
      2 * n + 2 * (dc * (n + 1) ^ dk) + 2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) +
      2 * (rc * (n + 1) ^ rk * (2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) + 3)) + 12 := by
    rw [length_encProd, encWordLSAGPublicInput_apply]; enc_len
  exact htot.trans (hpubB n)

/-- Common polynomial bit-length bound on `n` and `WordLSAGPublicInput F` pairs across both the
real setup (`lsagTagBaseGen`, `lsagKeysGen`) and the ideal discrete-log simulator input. -/
theorem exists_length_encWordLSAGPublicInput_both_le
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {ringSize : ℕ → ℕ} (hring : ComputableInPolyTime ringSize encUnary encUnary) :
    ∃ pubC pubD : ℕ,
      (∀ n, ∀ d ∈ (setup n).support,
        ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
        ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
          (encProd encUnary (encWordLSAGPublicInput F)
            (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubC * (n + 1) ^ pubD) ∧
      (∀ n, ∀ d ∈ (setup n).support,
        ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
          (encProd encUnary (encWordLSAGPublicInput F)
            (n, ⟨d, F.encode d (beta • F.generator d),
              List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
            pubC * (n + 1) ^ pubD) := by
  obtain ⟨pubC, pubD, hIdeal⟩ := F.exists_length_encWordLSAGPublicInput_ideal_le setup hdesc hring
  exact ⟨pubC, pubD, fun n d hd _ hh _ hkp =>
    F.encWordLSAGPublicInput_real_length_le_of_ideal (hIdeal n d hd) hh hkp, hIdeal⟩

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
