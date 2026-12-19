/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkExtractor
public import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Computability.Probabilistic.QueryBounds
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Data.List.GetD

/-!
# Typed Forking Replay, Bank Equivalence, and Discrete-Log Extraction for Word-Level LSAG

This module connects the native deterministic two-pass forking extractor (`ForkExtractor.lean`)
to the typed `OracleComp.forkingAlgorithm` interface and the ideal-signing random-oracle world:

* Ring-walk and deterministic-verification invariants (`lsagVerifyListDet_mem_spec`,
  `LSAGTableQuerySpec`, `LSAGZeroTagInv`).
* Typed forking program (`lsagTypedForkProg`), exact `runWithAnswers` correspondence
  (`lsagTypedForkProg_runWithAnswers`), and two-equation discrete-logarithm extraction
  (`lsag_extractNat_of_fork`, `lsag_extractNat_of_onTapes`).
* Pre-sampled simulation-bank equivalence to `lsagIdealROHandler`
  (`lsag_idealRO_eq_bankReplay`), verification equivalence (`lsagTypedVerifyList_interpret_eq`),
  and saved-coin replay guards (`lsagReplayGuardProg`, `lsagReplayCore_guard_eq_program`).
-/

public section

namespace Cslib.Crypto

open scoped NNReal ENNReal
open Cslib.Encoding Cslib.Probability
open _root_.Turing.MultiTapeTM (ComputableInPolyTime Decoder encUnary ofBits)

/-- Typed seed sampled by the outer experiment of `OracleComp.forkingAlgorithm`. -/
@[ext]
structure LSAGTypedSeed (F : DecodablePrimeOrderGroupFamily) (m ringSize Q_adv : ℕ) where
  /-- Group family description `d`. -/
  desc : F.Desc
  /-- Tag-base exponent `β` with `h = β • g`. -/
  beta : ZMod (F.order desc)
  /-- Honest secret keys `sk_0, …, sk_{ringSize - 1}`. -/
  sks : Fin ringSize → ZMod (F.order desc)
  /-- Guarded saved-coin tape for the adversary machine. -/
  tape : List Bool
  /-- Pre-sampled ideal-signing banks (one per adversary oracle call). -/
  simBanks : Fin Q_adv → WordLSAGSignBank
  /-- Guessed ring step `k*`. -/
  kStarGuess : ℕ
  /-- Guessed query index `pos((k* + 1) % L)`. -/
  qNextGuess : ℕ

/-- Core output of one typed forking pass before checking the guessed indices `(k*, qNext)`. -/
@[ext]
structure LSAGTypedForkCoreOut where
  /-- Whether deterministic list verification succeeded. -/
  ok : Bool
  /-- Argmax ring index `k*`. -/
  kStar : ℕ
  /-- Maximum query tag `maxTag = tags[k*]`. -/
  maxTag : ℕ
  /-- Query tag at `(k* + 1) % L`. -/
  qNextTag : ℕ
  /-- Extracted `WordLSAGForkOut` payload. -/
  out : WordLSAGForkOut
  deriving DecidableEq

/-- Invariant linking a tagged fork table to the external query/answer transcript. -/
@[expose] def LSAGTableQuerySpec (queries answers : List (List Bool))
    (tbl : List WordLSAGForkEntry) (count : ℕ) : Prop :=
  count = queries.length ∧ count ≤ answers.length ∧
  ∀ e ∈ tbl, 0 < e.tag →
    1 ≤ e.tag ∧ e.tag ≤ queries.length ∧
    queries[e.tag - 1]? = some e.point ∧
    answers[e.tag - 1]? = some e.ans

/-- Multi-tape PTM adversary together with its step-polynomial and public-input length bounds. -/
structure LSAGReplayMachine where
  /-- Number of work tapes. -/
  k : ℕ
  /-- Control state type. -/
  Control : Type
  /-- Underlying multi-tape probabilistic Turing machine. -/
  machine : _root_.Turing.MultiTapePTM k Bool Control Bool
  /-- Multiplicative step-polynomial constant. -/
  c : ℕ
  /-- Step-polynomial degree. -/
  dm : ℕ
  /-- Multiplicative public-input length constant. -/
  pubC : ℕ
  /-- Public-input length degree. -/
  pubD : ℕ

/-- Step and query budget `M.c * (M.pubC * (n + 1) ^ M.pubD + 1) ^ M.dm` at security parameter `n`.
-/
@[expose] def LSAGReplayMachine.stepBudget (M : LSAGReplayMachine) (n : ℕ) : ℕ :=
  M.c * (M.pubC * (n + 1) ^ M.pubD + 1) ^ M.dm

/-- Saved-coin execution equivalence between an oracle program `program` and `M` on input `a`. -/
@[expose] def LSAGReplayMachine.RunsProgram (M : LSAGReplayMachine)
    {F : DecodablePrimeOrderGroupFamily} {Out : Type} (encOut : Out ↪ List Bool)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (a : ℕ × WordLSAGPublicInput F) : Prop :=
  ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
    ProbOracleComp.runWith oracle (encOut <$> program a) s =
      (BitString.uniformList (M.c * ((encProd encUnary (encWordLSAGPublicInput F) a).length +
        1) ^ M.dm)).bind fun coins =>
        ProbOracleComp.runWith oracle
          (M.machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
            (encProd encUnary (encWordLSAGPublicInput F) a)) s

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Argmax, verification-walk, and table-preservation lemmas -/

private theorem lsagVerifyFormat_ring_pos {d : F.Desc} {m : ℕ} {hWord : List Bool}
    {ring : List (List Bool)} {sig : WordLSAGSig}
    (hfmt : F.lsagVerifyFormat d m hWord ring sig = true) : 0 < ring.length := by
  cases hr : ring with
  | nil => simp [lsagVerifyFormat, hr] at hfmt
  | cons _ _ => exact Nat.succ_pos _

private theorem lsagArgmaxFold_mono (tags xs : List ℕ) (b : ℕ × ℕ) :
    b.2 ≤ (xs.foldl (fun (b : ℕ × ℕ) (k : ℕ) =>
      if b.2 < tags.getD k 0 then (k, tags.getD k 0) else b) b).2 := by
  induction xs generalizing b with
  | nil => exact le_rfl
  | cons z zs ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hz
    · exact (le_of_lt hz).trans (ih (z, tags.getD z 0))
    · exact ih b

private theorem lsagArgmaxFold_spec (tags xs : List ℕ) (best : ℕ × ℕ)
    (hb : best.2 ≤ tags.getD best.1 0) :
    (∀ y ∈ xs, tags.getD y 0 ≤
      (xs.foldl (fun (b : ℕ × ℕ) (k : ℕ) =>
        if b.2 < tags.getD k 0 then (k, tags.getD k 0) else b) best).2) ∧
    (xs.foldl (fun (b : ℕ × ℕ) (k : ℕ) =>
      if b.2 < tags.getD k 0 then (k, tags.getD k 0) else b) best).2 ≤
    tags.getD (xs.foldl (fun (b : ℕ × ℕ) (k : ℕ) =>
      if b.2 < tags.getD k 0 then (k, tags.getD k 0) else b) best).1 0 := by
  induction xs generalizing best with
  | nil => exact ⟨fun _ hy => absurd hy List.not_mem_nil, hb⟩
  | cons z rest ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hrest, hfin⟩ := ih (z, tags.getD z 0) le_rfl
      refine ⟨fun y hy => ?_, hfin⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact lsagArgmaxFold_mono tags rest (y, tags.getD y 0)
      · exact hrest y hy'
    · obtain ⟨hrest, hfin⟩ := ih best hb
      refine ⟨fun y hy => ?_, hfin⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (not_lt.mp hlt).trans (lsagArgmaxFold_mono tags rest best)
      · exact hrest y hy'

/-- Every entry `tags[t]` (`t < tags.length`) is at most `tags[lsagArgmaxTag tags]`. -/
theorem lsagArgmaxTag_getD_ge {tags : List ℕ} (t : ℕ) (ht : t < tags.length) :
    tags.getD t 0 ≤ tags.getD (lsagArgmaxTag tags) 0 := by
  obtain ⟨hmem, hval⟩ := lsagArgmaxFold_spec tags (List.range tags.length) (0, 0) (Nat.zero_le _)
  have h1 := hmem t (List.mem_range.mpr ht)
  dsimp only [lsagArgmaxTag]
  omega

private theorem lsagVerifyStepDet_find?_preserve
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (answers : List (List Bool)) (acc : LSAGVerifyAcc) (t : ℕ)
    {x : List Bool} {e : WordLSAGForkEntry}
    (hfind : acc.tbl.find? (fun y => y.point == x) = some e) :
    (F.lsagVerifyStepDet d m hWord fg answers acc t).tbl.find? (fun y => y.point == x) =
      some e := by
  dsimp only [lsagVerifyStepDet]
  set pt := F.lsagStepPt d hWord fg acc.curC t
  cases hlu : acc.tbl.find? (fun y => y.point == pt) with
  | some _ => simpa only [Option.elim_some] using hfind
  | none =>
    cases hans : answers[acc.count]? with
    | none => simpa only [Option.elim_none] using hfind
    | some ans =>
      have hne : (pt == x) = false := by
        by_cases heq : pt = x
        · subst heq; rw [hlu] at hfind; cases hfind
        · simp [heq]
      simp only [Option.elim_some, Option.elim_none]
      rw [List.find?_cons_of_neg (by simpa [Bool.not_eq_true] using hne)]
      exact hfind

private theorem lsagVerifyFold_find?_preserve
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (xs : List ℕ) (acc : LSAGVerifyAcc)
    {x : List Bool} {e : WordLSAGForkEntry}
    (hfind : acc.tbl.find? (fun y => y.point == x) = some e) :
    (xs.foldl (F.lsagVerifyStepDet d m hWord fg answers) acc).tbl.find?
      (fun y => y.point == x) = some e := by
  induction xs generalizing acc with
  | nil => exact hfind
  | cons k rest ih =>
    exact ih _ (F.lsagVerifyStepDet_find?_preserve d m hWord fg answers acc k hfind)

private theorem lsagVerifyListDet_find?_preserve
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (tbl : List WordLSAGForkEntry) (count : ℕ) (sigs : List WordLSAGForge)
    {x : List Bool} {e : WordLSAGForkEntry}
    (hfind : tbl.find? (fun y => y.point == x) = some e) :
    (F.lsagVerifyListDet d m hWord answers tbl count sigs).table.find?
      (fun y => y.point == x) = some e := by
  have hfold : ∀ (xs : List WordLSAGForge) (st : LSAGVerifyRes),
      st.table.find? (fun y => y.point == x) = some e →
      (xs.foldl (F.lsagVerifyOneDet d m hWord answers) st).table.find?
        (fun y => y.point == x) = some e := by
    intro xs
    induction xs with
    | nil => intro st h; exact h
    | cons fg rest ih =>
      intro st h
      dsimp only [List.foldl_cons, lsagVerifyOneDet]
      split_ifs
      · exact ih _ (F.lsagVerifyFold_find?_preserve d m hWord answers fg _ _ h)
      · exact ih _ h
  exact hfold sigs ⟨true, tbl, count⟩ hfind

private theorem lsagVerifyListDet_fold_ok_iff
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (sigs : List WordLSAGForge) (st : LSAGVerifyRes)
    (hok : (sigs.foldl (F.lsagVerifyOneDet d m hWord answers) st).ok = true) :
    st.ok = true := by
  induction sigs generalizing st with
  | nil => exact hok
  | cons fg rest ih =>
    have h1 := ih _ hok
    dsimp only [lsagVerifyOneDet] at h1
    split_ifs at h1
    · exact (Bool.and_eq_true _ _ |>.mp h1).1

private theorem lsagVerifyStepDet_curC_in_tbl
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (acc : LSAGVerifyAcc) (t : ℕ)
    (hlen : acc.count < answers.length) :
    let acc' := F.lsagVerifyStepDet d m hWord fg answers acc t
    let pt := F.lsagStepPt d hWord fg acc.curC t
    ∃ e, acc'.tbl.find? (fun y => y.point == pt) = some e ∧ acc'.curC = e.ans.take m := by
  dsimp only [lsagVerifyStepDet]
  set pt := F.lsagStepPt d hWord fg acc.curC t
  cases hlu : acc.tbl.find? (fun y => y.point == pt) with
  | some e => exact ⟨e, by simpa only [Option.elim_some] using hlu, rfl⟩
  | none =>
    cases hans : answers[acc.count]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hans) (not_le.mpr hlen)
    | some ans =>
      refine ⟨⟨pt, ans, acc.count + 1⟩, ?_, rfl⟩
      simp only [Option.elim_some, Option.elim_none, List.find?_cons_of_pos, beq_self_eq_true]

private theorem lsagVerifyFold_count_le
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (xs : List ℕ) (acc : LSAGVerifyAcc) :
    acc.count ≤ (xs.foldl (F.lsagVerifyStepDet d m hWord fg answers) acc).count ∧
    (xs.foldl (F.lsagVerifyStepDet d m hWord fg answers) acc).count ≤ acc.count + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    have h1 : acc.count ≤ (F.lsagVerifyStepDet d m hWord fg answers acc k).count ∧
        (F.lsagVerifyStepDet d m hWord fg answers acc k).count ≤ acc.count + 1 := by
      dsimp only [lsagVerifyStepDet]
      cases acc.tbl.find? _ with
      | some _ => simp
      | none => cases answers[acc.count]? <;> simp
    have h2 := ih (F.lsagVerifyStepDet d m hWord fg answers acc k)
    simp only [List.foldl_cons, List.length_cons]
    omega

private theorem lsagVerifyOneAcc_find?_mono_prefix
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (tbl0 : List WordLSAGForkEntry) (cnt0 k : ℕ) (hk : k ≤ fg.ring.length)
    {x : List Bool} {e : WordLSAGForkEntry}
    (hfind : ((List.range k).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e) :
    ((List.range fg.ring.length).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e := by
  obtain ⟨r, hr⟩ : ∃ r, fg.ring.length = k + r := ⟨fg.ring.length - k, by omega⟩
  rw [hr, List.range_add, List.foldl_append]
  exact F.lsagVerifyFold_find?_preserve d m hWord answers fg _ _ hfind

private theorem lsagWalkFold_prefix_step
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (tbl0 tbl' : List WordLSAGForkEntry) (cnt0 k : ℕ)
    (hk : k + 1 ≤ fg.ring.length) (hlen : cnt0 + fg.ring.length ≤ answers.length)
    (hmono : ∀ {x e},
      ((List.range fg.ring.length).foldl (F.lsagVerifyStepDet d m hWord fg answers)
        ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e →
      tbl'.find? (fun y => y.point == x) = some e)
    (hc : ((List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg) ⟨fg.sig.c0, [], []⟩).curC =
      ((List.range k).foldl (F.lsagVerifyStepDet d m hWord fg answers)
        ⟨fg.sig.c0, tbl0, cnt0⟩).curC) :
    let vPre := (List.range k).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩
    let wPre := (List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg) ⟨fg.sig.c0, [], []⟩
    let vNext := F.lsagVerifyStepDet d m hWord fg answers vPre k
    let wNext := F.lsagWalkStep tbl' d m hWord fg wPre k
    let pt := F.lsagStepPt d hWord fg wPre.curC k
    ∃ e, tbl'.find? (fun y => y.point == pt) = some e ∧
      wNext.curC = vNext.curC ∧ vNext.curC = e.ans.take m ∧
      wNext.tagsRev = e.tag :: wPre.tagsRev ∧ wNext.csRev = wPre.curC :: wPre.csRev := by
  intro vPre wPre vNext wNext pt
  have hcnt : vPre.count ≤ cnt0 + k := by
    simpa only [List.length_range] using
      (F.lsagVerifyFold_count_le d m hWord answers fg (List.range k) ⟨fg.sig.c0, tbl0, cnt0⟩).2
  obtain ⟨e, heFind, heCur⟩ :=
    F.lsagVerifyStepDet_curC_in_tbl d m hWord answers fg vPre k (by omega)
  have heMid : ((List.range (k + 1)).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find?
      (fun y => y.point == F.lsagStepPt d hWord fg vPre.curC k) = some e := by
    rw [List.range_succ, List.foldl_concat]; exact heFind
  have heTbl : tbl'.find? (fun y => y.point == pt) = some e := by
    rw [show pt = F.lsagStepPt d hWord fg vPre.curC k by dsimp only [pt]; rw [hc]]
    exact hmono (F.lsagVerifyOneAcc_find?_mono_prefix d m hWord answers fg tbl0 cnt0 (k + 1)
      hk heMid)
  refine ⟨e, heTbl, ?_⟩
  dsimp only [wNext, lsagWalkStep]
  rw [heTbl]
  exact ⟨heCur.symm, heCur, rfl, rfl⟩

private theorem lsagWalkFold_prefix_match
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (tbl0 tbl' : List WordLSAGForkEntry) (cnt0 k : ℕ)
    (hk : k ≤ fg.ring.length) (hlen : cnt0 + fg.ring.length ≤ answers.length)
    (hmono : ∀ {x e},
      ((List.range fg.ring.length).foldl (F.lsagVerifyStepDet d m hWord fg answers)
        ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e →
      tbl'.find? (fun y => y.point == x) = some e) :
    let vAcc := (List.range k).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩
    let wAcc := (List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg) ⟨fg.sig.c0, [], []⟩
    wAcc.curC = vAcc.curC ∧ wAcc.tagsRev.length = k ∧ wAcc.csRev.length = k ∧
    ∀ t (_ht : t < k),
      let pt := F.lsagStepPt d hWord fg (wAcc.csRev.reverse.getD t []) t
      ∃ e, tbl'.find? (fun y => y.point == pt) = some e ∧
        wAcc.tagsRev.reverse.getD t 0 = e.tag ∧
        (t + 1 < k → wAcc.csRev.reverse.getD (t + 1) [] = e.ans.take m) ∧
        (t + 1 = k → vAcc.curC = e.ans.take m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hc, htLen, hcLen, hprev⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨e, heTbl, hcurEq, hvCur, hwTags, hwCs⟩ :=
      F.lsagWalkFold_prefix_step d m hWord answers fg tbl0 tbl' cnt0 k hk hlen hmono hc
    set wPre := (List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg) ⟨fg.sig.c0, [], []⟩
    set wNext := (List.range (k + 1)).foldl (F.lsagWalkStep tbl' d m hWord fg)
      ⟨fg.sig.c0, [], []⟩
    have hwNextEq : wNext = F.lsagWalkStep tbl' d m hWord fg wPre k := by
      simp only [wNext, wPre, List.range_succ, List.foldl_concat]
    refine ⟨by rw [hwNextEq, List.range_succ, List.foldl_concat]; exact hcurEq,
      by rw [hwNextEq, hwTags, List.length_cons, htLen],
      by rw [hwNextEq, hwCs, List.length_cons, hcLen], fun t ht => ?_⟩
    have hcsRevLen : wPre.csRev.reverse.length = k := by rw [List.length_reverse, hcLen]
    have htagsRevLen : wPre.tagsRev.reverse.length = k := by rw [List.length_reverse, htLen]
    rw [hwNextEq, hwCs, hwTags, List.reverse_cons, List.reverse_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
    · obtain ⟨et, hetTbl, hetTag, hetNext, hetLast⟩ := hprev t ht'
      have hcsT := List.getD_append wPre.csRev.reverse [wPre.curC] [] t (hcsRevLen ▸ ht')
      have htagT := List.getD_append wPre.tagsRev.reverse [e.tag] 0 t (htagsRevLen ▸ ht')
      refine ⟨et, by rwa [hcsT], by rwa [htagT], fun hlt => ?_, fun heq => by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq'
      · rw [List.getD_append _ _ _ _ (hcsRevLen ▸ hlt')]; exact hetNext hlt'
      · rw [heq', List.getD_append_right _ _ _ _ (hcsRevLen ▸ le_rfl)]
        simp only [hcsRevLen, Nat.sub_self, List.getD_cons_zero, hc]
        exact hetLast heq'
    · rw [List.getD_append_right _ _ _ _ (hcsRevLen ▸ le_rfl),
        List.getD_append_right _ _ _ _ (htagsRevLen ▸ le_rfl)]
      simp only [hcsRevLen, htagsRevLen, Nat.sub_self, List.getD_cons_zero]
      exact ⟨e, heTbl, rfl, fun hlt => by omega, fun _ => by
        simpa only [List.range_succ, List.foldl_concat] using hvCur⟩

private theorem lsagWalkFold_csRev_length (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (fg : WordLSAGForge) (tbl' : List WordLSAGForkEntry) (k : ℕ) :
    ((List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg)
      ⟨fg.sig.c0, [], []⟩).csRev.length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_concat]
    dsimp only [lsagWalkStep]
    cases tbl'.find? _ <;> simp [ih]

private theorem lsagWalkFold_csRev_getD_zero (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (fg : WordLSAGForge) (tbl' : List WordLSAGForkEntry) (k : ℕ) (hkPos : 0 < k) :
    ((List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg)
      ⟨fg.sig.c0, [], []⟩).csRev.reverse.getD 0 [] = fg.sig.c0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_concat]
    cases k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, lsagWalkStep]
      cases tbl'.find? _ <;> simp
    | succ k' =>
      set wPre := (List.range (k' + 1)).foldl (F.lsagWalkStep tbl' d m hWord fg)
        ⟨fg.sig.c0, [], []⟩
      have hwLen := F.lsagWalkFold_csRev_length d m hWord fg tbl' (k' + 1)
      dsimp only [lsagWalkStep]
      cases tbl'.find? _ <;>
        · dsimp only [Option.elim]
          rw [List.reverse_cons]
          exact (List.getD_append wPre.csRev.reverse [wPre.curC] [] 0
            (by rw [List.length_reverse, hwLen]; exact Nat.succ_pos k')).trans
            (ih (Nat.succ_pos k'))

private theorem lsagVerifyListDet_cons_step
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (hd : WordLSAGForge) (rest : List WordLSAGForge) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ)
    (hlen : cnt0 + lsagTotalVerifyLen (hd :: rest) ≤ answers.length)
    (hok : (F.lsagVerifyListDet d m hWord answers tbl0 cnt0 (hd :: rest)).ok = true) :
    let st1 := F.lsagVerifyOneDet d m hWord answers ⟨true, tbl0, cnt0⟩ hd
    F.lsagVerifyFormat d m hWord hd.ring hd.sig = true ∧
      st1.count + lsagTotalVerifyLen rest ≤ answers.length ∧
      st1 = ⟨true, st1.table, st1.count⟩ := by
  dsimp only [lsagVerifyListDet, List.foldl_cons] at hok
  have hhd_ok : (F.lsagVerifyOneDet d m hWord answers ⟨true, tbl0, cnt0⟩ hd).ok = true :=
    F.lsagVerifyListDet_fold_ok_iff d m hWord answers rest _ hok
  have hfmtHd : F.lsagVerifyFormat d m hWord hd.ring hd.sig = true := by
    dsimp only [lsagVerifyOneDet] at hhd_ok
    split_ifs at hhd_ok with hfmt
    exact hfmt
  have hsum : lsagTotalVerifyLen (hd :: rest) = hd.ring.length + lsagTotalVerifyLen rest := by
    simp [lsagTotalVerifyLen_eq_sum]
  set st1 := F.lsagVerifyOneDet d m hWord answers ⟨true, tbl0, cnt0⟩ hd
  have hcnt1 : st1.count ≤ cnt0 + hd.ring.length := by
    simp only [st1, lsagVerifyOneDet, hfmtHd, ↓reduceIte]
    simpa only [lsagVerifyOneAcc, List.length_range] using
      (F.lsagVerifyFold_count_le d m hWord answers hd (List.range hd.ring.length)
        ⟨hd.sig.c0, tbl0, cnt0⟩).2
  exact ⟨hfmtHd, by omega, by rcases st1 with ⟨a, b, c⟩; subst hhd_ok; rfl⟩

private theorem lsagVerifyListDet_mem_head
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (hd : WordLSAGForge) (rest : List WordLSAGForge) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ)
    (hlen : cnt0 + lsagTotalVerifyLen (hd :: rest) ≤ answers.length)
    (hok : (F.lsagVerifyListDet d m hWord answers tbl0 cnt0 (hd :: rest)).ok = true) :
    let ver := F.lsagVerifyListDet d m hWord answers tbl0 cnt0 (hd :: rest)
    F.lsagVerifyFormat d m hWord hd.ring hd.sig = true ∧
    let wc := F.lsagWalkTags ver.table d m hWord hd
    wc.1.length = hd.ring.length ∧ wc.2.length = hd.ring.length ∧
    ∀ t (_ht : t < hd.ring.length),
      let pt := F.lsagStepPt d hWord hd (wc.2.getD t []) t
      ∃ e, ver.table.find? (fun y => y.point == pt) = some e ∧
        wc.1.getD t 0 = e.tag ∧
        wc.2.getD ((t + 1) % hd.ring.length) [] = e.ans.take m := by
  dsimp only [lsagVerifyListDet, List.foldl_cons]
  have hsum : lsagTotalVerifyLen (hd :: rest) = hd.ring.length + lsagTotalVerifyLen rest := by
    simp [lsagTotalVerifyLen_eq_sum]
  set st1 := F.lsagVerifyOneDet d m hWord answers ⟨true, tbl0, cnt0⟩ hd
  obtain ⟨hfmtHd, _, hst1Eq⟩ :=
    F.lsagVerifyListDet_cons_step d m hWord answers hd rest tbl0 cnt0 hlen hok
  set tblEnd := (rest.foldl (F.lsagVerifyOneDet d m hWord answers) st1).table
  have hmono : ∀ {x e},
      ((List.range hd.ring.length).foldl (F.lsagVerifyStepDet d m hWord hd answers)
        ⟨hd.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e →
      tblEnd.find? (fun y => y.point == x) = some e := fun hx => by
    dsimp only [tblEnd, st1]; rw [hst1Eq]
    exact F.lsagVerifyListDet_find?_preserve d m hWord answers st1.table st1.count rest
      (by simpa [st1, lsagVerifyOneDet, hfmtHd, lsagVerifyOneAcc] using hx)
  obtain ⟨_, htl, hcl, hwalk⟩ := F.lsagWalkFold_prefix_match d m hWord answers hd tbl0 tblEnd
    cnt0 hd.ring.length le_rfl (by omega) hmono
  have hcur : ((List.range hd.ring.length).foldl (F.lsagVerifyStepDet d m hWord hd answers)
      ⟨hd.sig.c0, tbl0, cnt0⟩).curC = hd.sig.c0 := by
    have hhd_ok : st1.ok = true := congrArg LSAGVerifyRes.ok hst1Eq
    simpa only [st1, lsagVerifyOneDet, hfmtHd, ↓reduceIte, Bool.true_and, beq_iff_eq,
      lsagVerifyOneAcc] using hhd_ok
  have hc0 := F.lsagWalkFold_csRev_getD_zero d m hWord hd tblEnd hd.ring.length
    (F.lsagVerifyFormat_ring_pos hfmtHd)
  refine ⟨hfmtHd, by simpa only [lsagWalkTags, lsagWalkFold, List.length_reverse] using htl,
    by simpa only [lsagWalkTags, lsagWalkFold, List.length_reverse] using hcl, fun t ht => ?_⟩
  obtain ⟨e, heF, heTag, heNext, heLast⟩ := hwalk t ht
  refine ⟨e, heF, heTag, ?_⟩
  dsimp only [lsagWalkTags, lsagWalkFold] at hc0 ⊢
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ht) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]; exact heNext hlt
  · have heq' : t + 1 = hd.ring.length := heq
    rw [heq', Nat.mod_self, hc0, ← hcur]; exact heLast heq

/-- If deterministic list verification succeeds on `sigs`, every `fg ∈ sigs` passes format checks
and its ring walk matches cached entries in `ver.table`. -/
theorem lsagVerifyListDet_mem_spec
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (sigs : List WordLSAGForge) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ)
    (hlen : cnt0 + lsagTotalVerifyLen sigs ≤ answers.length)
    (hok : (F.lsagVerifyListDet d m hWord answers tbl0 cnt0 sigs).ok = true)
    {fg : WordLSAGForge} (hfg : fg ∈ sigs) :
    let ver := F.lsagVerifyListDet d m hWord answers tbl0 cnt0 sigs
    F.lsagVerifyFormat d m hWord fg.ring fg.sig = true ∧
    let wc := F.lsagWalkTags ver.table d m hWord fg
    wc.1.length = fg.ring.length ∧ wc.2.length = fg.ring.length ∧
    ∀ t (_ht : t < fg.ring.length),
      let pt := F.lsagStepPt d hWord fg (wc.2.getD t []) t
      ∃ e, ver.table.find? (fun y => y.point == pt) = some e ∧
        wc.1.getD t 0 = e.tag ∧
        wc.2.getD ((t + 1) % fg.ring.length) [] = e.ans.take m := by
  induction sigs generalizing tbl0 cnt0 with
  | nil => cases hfg
  | cons hd rest ih =>
    rcases List.mem_cons.mp hfg with rfl | hmem
    · exact F.lsagVerifyListDet_mem_head d m hWord answers fg rest tbl0 cnt0 hlen hok
    · dsimp only [lsagVerifyListDet, List.foldl_cons]
      set st1 := F.lsagVerifyOneDet d m hWord answers ⟨true, tbl0, cnt0⟩ hd
      obtain ⟨_, hrem, hst1Eq⟩ :=
        F.lsagVerifyListDet_cons_step d m hWord answers hd rest tbl0 cnt0 hlen hok
      dsimp only [st1]
      rw [hst1Eq]
      exact ih st1.table st1.count hrem
        (by
          dsimp only [lsagVerifyListDet, st1] at hok ⊢
          rw [← hst1Eq]
          exact hok) hmem

private theorem lsagTableQuerySpec_append_query {queries answers : List (List Bool)}
    {tbl : List WordLSAGForkEntry} {count : ℕ}
    (hspec : LSAGTableQuerySpec queries answers tbl count)
    {pt ans : List Bool} (hlen : count + 1 ≤ answers.length)
    (hans : answers[count]? = some ans) :
    LSAGTableQuerySpec (queries ++ [pt]) answers (⟨pt, ans, count + 1⟩ :: tbl) (count + 1) := by
  rcases hspec with ⟨rfl, _, hent⟩
  refine ⟨by simp, hlen, fun e he hpos => ?_⟩
  rcases List.mem_cons.mp he with rfl | heOld
  · refine ⟨by omega, by simp, ?_, by simpa using hans⟩
    dsimp only
    rw [Nat.add_sub_cancel, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero]
  · obtain ⟨h1, h2, hq, ha⟩ := hent e heOld hpos
    exact ⟨h1, by simp; omega, by rw [List.getElem?_append_left (by omega)]; exact hq, ha⟩

private theorem lsagInsertForkTable_tableSpec {queries answers : List (List Bool)}
    {entries : List (List Bool × List Bool)} {tbl : List WordLSAGForkEntry} {count : ℕ}
    (hspec : LSAGTableQuerySpec queries answers tbl count) :
    LSAGTableQuerySpec queries answers (lsagInsertForkTable entries tbl) count := by
  induction entries generalizing tbl with
  | nil => exact hspec
  | cons kv rest ih =>
    apply ih
    dsimp only [lsagInsertForkEntry]
    split_ifs
    · exact hspec
    · rcases hspec with ⟨hc, hle, hent⟩
      refine ⟨hc, hle, fun e he hpos => ?_⟩
      rcases List.mem_cons.mp he with rfl | heOld
      · cases hpos
      · exact hent e heOld hpos

private theorem lsagForkStep_tableSpec
    (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
    (req : Bool × List Bool) (st : WordLSAGForkState)
    {queries : List (List Bool)}
    (hspec : LSAGTableQuerySpec queries banks.answers st.table st.hashCount)
    (hlen : req.1 = true → (st.table.find? (fun e => e.point == req.2)).isNone = true →
      st.hashCount < banks.answers.length) :
    let queries' := if req.1 && (st.table.find? (fun e => e.point == req.2)).isNone
      then queries ++ [req.2] else queries
    LSAGTableQuerySpec queries' banks.answers (F.lsagForkStep ctx banks req st).2.table
      (F.lsagForkStep ctx banks req st).2.hashCount := by
  rcases req with ⟨_ | _, word⟩
  · simp only [lsagForkStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact lsagInsertForkTable_tableSpec hspec
    · exact hspec
    · exact hspec
  · simp only [lsagForkStep, ↓reduceIte]
    cases hlu : st.table.find? (fun e => e.point == word) with
    | some e =>
      simpa only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using hspec
    | none =>
      have hlen' : st.hashCount < banks.answers.length := hlen rfl (by simp [hlu])
      cases hans : banks.answers[st.hashCount]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp hans) (not_le.mpr hlen')
      | some ans =>
        simpa only [Option.isNone_none, Bool.and_true, ↓reduceIte] using
          lsagTableQuerySpec_append_query hspec hlen' hans

/-! ### Typed forking program and exact replay correspondence -/

/-- Guarded saved-coin `OracleComp` adversary core matching `lsagSavedReplay`. -/
@[expose] def lsagReplayCore (M : LSAGReplayMachine) (ctx : WordLSAGForkContext F)
    (tape : List Bool) : OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool) :=
  let pub : WordLSAGPublicInput F := ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩
  let fullIn := encProd encUnary (encWordLSAGPublicInput F) (ctx.secParam, pub)
  if fullIn.length ≤ M.pubC * (ctx.secParam + 1) ^ M.pubD then
    M.machine.runCoins (fun op word => OracleComp.query (op, word))
      (tape.take (M.c * (fullIn.length + 1) ^ M.dm)) fullIn
  else pure []

private theorem lsagSavedReplay_eq_interpret_lift (M : LSAGReplayMachine)
    (ctx : WordLSAGForkContext F) (tape : List Bool) :
    F.lsagSavedReplay M.machine M.c M.dm M.pubC M.pubD (ctx, tape) =
      OracleComp.interpret (fun q => ProbOracleComp.query q) (F.lsagReplayCore M ctx tape) := by
  dsimp only [lsagSavedReplay, lsagReplayCore]
  split_ifs with hlen
  · rw [_root_.Turing.MultiTapePTM.interpret_runCoins]
    rfl
  · simp

/-- `lsagReplayCore` makes at most `M.stepBudget ctx.secParam` oracle calls. -/
theorem isQueryBounded_lsagReplayCore (M : LSAGReplayMachine) (ctx : WordLSAGForkContext F)
    (tape : List Bool) :
    (F.lsagReplayCore M ctx tape).IsQueryBounded (M.stepBudget ctx.secParam) := by
  dsimp only [lsagReplayCore, LSAGReplayMachine.stepBudget]
  set fullIn := encProd encUnary (encWordLSAGPublicInput F)
    (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)
  split_ifs with hlen
  · have hb : (M.machine.runCoins
        (fun op word => OracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (op, word))
        (tape.take (M.c * (fullIn.length + 1) ^ M.dm)) fullIn).IsQueryBounded
        ((tape.take (M.c * (fullIn.length + 1) ^ M.dm)).length * 1) :=
      M.machine.isCostBounded_runCoins (spec := fun _ : Bool × List Bool => List Bool)
        (cost := fun _ => 1)
        (fun op word => OracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (op, word))
        1 (fun op word => OracleComp.IsCostBounded.query (op, word))
        (tape.take (M.c * (fullIn.length + 1) ^ M.dm)) fullIn
    have h1 := List.length_take_le (M.c * (fullIn.length + 1) ^ M.dm) tape
    have h2 := Nat.mul_le_mul_left M.c (Nat.pow_le_pow_left
      (by omega : fullIn.length + 1 ≤ M.pubC * (ctx.secParam + 1) ^ M.pubD + 1) M.dm)
    exact hb.mono (by omega)
  · exact OracleComp.IsCostBounded.pure [] _

/-- Every query emitted by `lsagReplayCore` has length bounded by `M.stepBudget ctx.secParam`. -/
theorem queriesSatisfy_lsagReplayCore (M : LSAGReplayMachine) (ctx : WordLSAGForkContext F)
    (tape : List Bool) :
    (F.lsagReplayCore M ctx tape).QueriesSatisfy
      (fun req => req.2.length ≤ M.stepBudget ctx.secParam) := by
  dsimp only [lsagReplayCore, LSAGReplayMachine.stepBudget]
  set fullIn := encProd encUnary (encWordLSAGPublicInput F)
    (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)
  split_ifs with hlen
  · unfold _root_.Turing.MultiTapePTM.runCoins _root_.Turing.MultiTapePTM.runFromCoins
    rw [OracleComp.queriesSatisfy_map_iff]
    have hq := _root_.Turing.MultiTapePTM.queriesSatisfy_runConfigFromCoins M.machine
      (tape.take (M.c * (fullIn.length + 1) ^ M.dm)) (M.machine.initialConfig fullIn) 0
      (by simp [_root_.Turing.MultiTapeMachine.initialConfig])
    refine hq.mono fun req hreq => ?_
    have h1 := List.length_take_le (M.c * (fullIn.length + 1) ^ M.dm) tape
    have h2 := Nat.mul_le_mul_left M.c (Nat.pow_le_pow_left
      (by omega : fullIn.length + 1 ≤ M.pubC * (ctx.secParam + 1) ^ M.pubD + 1) M.dm)
    omega
  · exact OracleComp.QueriesSatisfy.pure []

/-- Build the `WordLSAGForkContext` corresponding to a typed seed `s`. -/
@[expose] def lsagTypedSeedCtx {m ringSize Q_adv : ℕ} (n maxVerify : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) : WordLSAGForkContext F :=
  let hWord := F.encode s.desc (s.beta • F.generator s.desc)
  let pkList := List.ofFn fun i : Fin ringSize =>
    F.encode s.desc (s.sks i • F.generator s.desc)
  ⟨n, s.desc, m, hWord, pkList, s.beta.val, maxVerify, s.kStarGuess, s.qNextGuess⟩

/-- Single typed replay step using an explicit pre-sampled simulation bank `bank`. -/
@[expose] def lsagTypedForkStepWithBank
    (ctx : WordLSAGForkContext F) (bank : WordLSAGSignBank) (m : ℕ)
    (req : Bool × List Bool) :
    StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  fun st =>
  if req.1 then
    match st.table.find? (fun e => e.point == req.2) with
    | some e => pure (e.ans, { st with used := st.used + 1 })
    | none => do
      let ansBits ← OracleComp.query (spec := fun _ : List Bool => BitString m) req.2
      let ans := List.ofFn ansBits
      return (ans, ⟨⟨req.2, ans, st.hashCount + 1⟩ :: st.table,
        st.signedPairs, st.signedHonestKeys, st.simIdx, st.hashCount + 1, st.used + 1⟩)
  else
    let r := decoderWordLSAGSignReq.decode req.2
    if F.lsagSignPrecheck ctx.desc ctx.tagBase r.ring r.signerIdx then
      let pk := r.ring.getD r.signerIdx []
      if ctx.pkList.contains pk then
        let keyImage := F.smul (ctx.desc, ctx.beta, pk)
        let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
          r.ring r.msg bank.sWords bank.cWords
        let outSig : WordLSAGSig :=
          ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take r.ring.length⟩
        pure (encWordLSAGSig outSig,
          ⟨lsagInsertForkTable entries st.table, (r.ring, r.msg) :: st.signedPairs,
            pk :: st.signedHonestKeys, st.simIdx + 1, st.hashCount, st.used + 1⟩)
      else pure ([], { st with used := st.used + 1 })
    else pure ([], { st with used := st.used + 1 })

/-- Single typed replay step indexing into `simBanks` at `st.used`. -/
@[expose] def lsagTypedForkStep
    (ctx : WordLSAGForkContext F) (simBanks : List WordLSAGSignBank) (m : ℕ)
    (req : Bool × List Bool) :
    StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  fun st => F.lsagTypedForkStepWithBank ctx (simBanks.getD st.used ⟨[], []⟩) m req st

/-- Single typed ring-verification step issuing fresh external `Hash` queries on cache misses. -/
@[expose] def lsagTypedVerifyStep (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (acc : LSAGVerifyAcc) (t : ℕ) :
    OracleComp (fun _ : List Bool => BitString m) LSAGVerifyAcc :=
  let x := F.lsagStepPt d hWord fg acc.curC t
  match acc.tbl.find? (fun e => e.point == x) with
  | some e => pure { acc with curC := e.ans.take m }
  | none => do
    let ansBits ← OracleComp.query (spec := fun _ : List Bool => BitString m) x
    let ans := List.ofFn ansBits
    return ⟨ans.take m, ⟨x, ans, acc.count + 1⟩ :: acc.tbl, acc.count + 1⟩

/-- Verify one forgery in the typed external `Hash` oracle model, updating `LSAGVerifyRes`. -/
@[expose] def lsagTypedVerifyOne (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (st : LSAGVerifyRes) (fg : WordLSAGForge) :
    OracleComp (fun _ : List Bool => BitString m) LSAGVerifyRes :=
  if F.lsagVerifyFormat d m hWord fg.ring fg.sig then do
    let acc ← (List.range fg.ring.length).foldlM
      (F.lsagTypedVerifyStep d m hWord fg) ⟨fg.sig.c0, st.table, st.count⟩
    return ⟨st.ok && (acc.curC == fg.sig.c0), acc.tbl, acc.count⟩
  else
    return ⟨false, st.table, st.count⟩

/-- Verify a list of forgeries sequentially in the typed external `Hash` oracle model. -/
@[expose] def lsagTypedVerifyList (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (tbl : List WordLSAGForkEntry) (count : ℕ) (sigs : List WordLSAGForge) :
    OracleComp (fun _ : List Bool => BitString m) LSAGVerifyRes :=
  sigs.foldlM (F.lsagTypedVerifyOne d m hWord) ⟨true, tbl, count⟩

/-- Core typed forking pass returning verification status, argmax tags, and `WordLSAGForkOut`. -/
@[expose] def lsagTypedForkCore (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify : ℕ) (s : LSAGTypedSeed F m ringSize Q_adv) :
    OracleComp (fun _ : List Bool => BitString m) LSAGTypedForkCoreOut := do
  let ctx := F.lsagTypedSeedCtx n maxVerify s
  let run ← (OracleComp.interpret
    (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
    (F.lsagTypedForkStep ctx (List.ofFn s.simBanks) m)
    (F.lsagReplayCore M ctx s.tape)).run ⟨[], [], [], 0, 0, 0⟩
  let sel := F.lsagSelectTarget isLink ctx run.1 run.2
  if sel.preOk && decide (0 < sel.target.ring.length) &&
      decide (lsagTotalVerifyLen sel.verifySigs ≤ maxVerify) then
    let ver ← F.lsagTypedVerifyList ctx.desc m ctx.tagBase run.2.table run.2.hashCount
      sel.verifySigs
    let wc := F.lsagWalkTags ver.table ctx.desc m ctx.tagBase sel.target
    let kStar := lsagArgmaxTag wc.1
    let maxTag := wc.1.getD kStar 0
    let nextIdx := (kStar + 1) % sel.target.ring.length
    let qNextTag := wc.1.getD nextIdx 0
    let out : WordLSAGForkOut :=
      ⟨maxTag, sel.target.ring.getD nextIdx [], sel.target.sig.keyImage,
        sel.target.sig.resp.getD nextIdx [], wc.2.getD nextIdx []⟩
    return ⟨ver.ok, kStar, maxTag, qNextTag, out⟩
  else
    return ⟨false, 0, 0, 0, ⟨0, [], [], [], []⟩⟩

/-- Typed forking program passed to `OracleComp.forkingAlgorithm`. -/
@[expose] def lsagTypedForkProg (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify : ℕ) (s : LSAGTypedSeed F m ringSize Q_adv) :
    OracleComp (fun _ : List Bool => BitString m) (Option ℕ × WordLSAGForkOut) := do
  let res ← F.lsagTypedForkCore isLink M n m ringSize Q_adv maxVerify s
  if res.ok && decide (res.kStar == s.kStarGuess) && decide (0 < res.maxTag) &&
      decide (0 < res.qNextTag) && decide (res.qNextTag - 1 == s.qNextGuess) then
    return (some (res.maxTag - 1), res.out)
  else
    return (none, ⟨0, [], [], [], []⟩)

private theorem isCostBounded_foldlM {ι : Type} {spec : OracleSpec ι} {α σ : Type}
    {cost : ι → ℕ} (w : α → ℕ) (f : σ → α → OracleComp spec σ)
    (hf : ∀ s a, OracleComp.IsCostBounded cost (f s a) (w a))
    (xs : List α) (init : σ) :
    OracleComp.IsCostBounded cost (xs.foldlM f init) (xs.map w).sum := by
  induction xs generalizing init with
  | nil => exact .pure init 0
  | cons a rest ih =>
    simpa only [List.foldlM_cons, List.map_cons, List.sum_cons] using
      (hf init a).bind (fun s => ih s)

/-- Each `lsagTypedForkStep` issues at most `1` external `Hash` query. -/
theorem isQueryBounded_lsagTypedForkStep
    (ctx : WordLSAGForkContext F) (simBanks : List WordLSAGSignBank) (m : ℕ)
    (req : Bool × List Bool) (st : WordLSAGForkState) :
    ((F.lsagTypedForkStep ctx simBanks m req).run st).IsQueryBounded 1 := by
  dsimp only [lsagTypedForkStep, lsagTypedForkStepWithBank, StateT.run]
  split_ifs
  · cases st.table.find? (fun e => e.point == req.2) with
    | some _ => exact .pure _ 1
    | none =>
      exact (OracleComp.IsCostBounded.query (spec := fun _ : List Bool => BitString m) req.2).bind
        fun _ => .pure _ 0
  · exact .pure _ 1
  · exact .pure _ 1
  · exact .pure _ 1

private theorem isQueryBounded_lsagTypedVerifyStep (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (fg : WordLSAGForge) (acc : LSAGVerifyAcc) (t : ℕ) :
    (F.lsagTypedVerifyStep d m hWord fg acc t).IsQueryBounded 1 := by
  dsimp only [lsagTypedVerifyStep]
  cases acc.tbl.find? _ with
  | some _ => exact .pure _ 1
  | none =>
    exact (OracleComp.IsCostBounded.query (spec := fun _ : List Bool => BitString m) _).bind
      fun _ => .pure _ 0

/-- `lsagTypedVerifyList` issues at most `lsagTotalVerifyLen sigs` external `Hash` queries. -/
theorem isQueryBounded_lsagTypedVerifyList (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (tbl : List WordLSAGForkEntry) (count : ℕ) (sigs : List WordLSAGForge) :
    (F.lsagTypedVerifyList d m hWord tbl count sigs).IsQueryBounded (lsagTotalVerifyLen sigs) := by
  rw [lsagTotalVerifyLen_eq_sum]
  refine isCostBounded_foldlM (fun fg => fg.ring.length) _ (fun st fg => ?_) sigs _
  dsimp only [lsagTypedVerifyOne]
  split_ifs
  · have hsum : ((List.range fg.ring.length).map fun _ => 1).sum = fg.ring.length := by simp
    refine (hsum ▸ isCostBounded_foldlM (fun _ => 1) _
      (fun acc t => F.isQueryBounded_lsagTypedVerifyStep d m hWord fg acc t)
      (List.range fg.ring.length) ⟨fg.sig.c0, st.table, st.count⟩).bind fun acc => .pure _ 0
  · exact .pure _ fg.ring.length

/-- `lsagTypedForkProg` issues at most `Q_adv + maxVerify + 1` external `Hash` queries. -/
theorem isQueryBounded_lsagTypedForkProg (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify : ℕ) (hadv : M.stepBudget n ≤ Q_adv)
    (s : LSAGTypedSeed F m ringSize Q_adv) :
    (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s).IsQueryBounded
      (Q_adv + maxVerify + 1) := by
  unfold lsagTypedForkProg lsagTypedForkCore
  set ctx := F.lsagTypedSeedCtx n maxVerify s
  have hrep : ((OracleComp.interpret
        (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
        (F.lsagTypedForkStep ctx (List.ofFn s.simBanks) m)
        (F.lsagReplayCore M ctx s.tape)).run
      ⟨[], [], [], 0, 0, 0⟩).IsQueryBounded Q_adv :=
    ((F.isQueryBounded_lsagReplayCore M ctx s.tape).mono hadv).run_interpret
      (fun q st => F.isQueryBounded_lsagTypedForkStep ctx (List.ofFn s.simBanks) m q st)
      ⟨[], [], [], 0, 0, 0⟩
  have hcore : (F.lsagTypedForkCore isLink M n m ringSize Q_adv maxVerify s).IsQueryBounded
      (Q_adv + maxVerify) := by
    refine hrep.bind fun run => ?_
    dsimp only
    split_ifs with hguard
    · have hle : lsagTotalVerifyLen
          (F.lsagSelectTarget isLink ctx run.1 run.2).verifySigs ≤ maxVerify := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
        exact hguard.2
      exact ((F.isQueryBounded_lsagTypedVerifyList _ m _ run.2.table run.2.hashCount _).mono
        hle).bind fun _ => .pure _ 0
    · exact .pure _ maxVerify
  refine hcore.bind fun res => ?_
  split_ifs <;> exact .pure _ 1

/-- Pure deterministic interpreter of an oracle program against `lsagForkStep`. -/
@[expose] def lsagDetRun (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks) {α : Type} :
    OracleComp (fun _ : Bool × List Bool => List Bool) α → WordLSAGForkState →
      α × WordLSAGForkState
  | .pure a, st => (a, st)
  | .liftBind q cont, st =>
    let res := F.lsagForkStep ctx banks q st
    lsagDetRun ctx banks (cont res.1) res.2

/-- Deterministic replay state of `M` on typed seed `s` and answer tape `ans`. -/
private def lsagSeedDetRun (M : LSAGReplayMachine) {m ringSize Q_adv Q_fork : ℕ}
    (n maxVerify : ℕ) (s : LSAGTypedSeed F m ringSize Q_adv) (ans : Fin Q_fork → BitString m) :
    List Bool × WordLSAGForkState :=
  let ctx := F.lsagTypedSeedCtx n maxVerify s
  F.lsagDetRun ctx ⟨List.ofFn s.simBanks, List.ofFn fun i => List.ofFn (ans i)⟩
    (F.lsagReplayCore M ctx s.tape) ⟨[], [], [], 0, 0, 0⟩

private theorem lsagForkRun_eq_pure_lsagDetRun (M : LSAGReplayMachine)
    (input : WordLSAGForkPassInput F) :
    F.lsagForkRun M.machine M.c M.dm M.pubC M.pubD input =
      pure (F.lsagDetRun input.ctx input.banks
        (F.lsagReplayCore M input.ctx input.coins) ⟨[], [], [], 0, 0, 0⟩) := by
  have hgen : ∀ {α : Type} (prog : OracleComp (fun _ : Bool × List Bool => List Bool) α)
      (st : WordLSAGForkState),
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st => pure (F.lsagForkStep input.ctx input.banks req st)))
        (OracleComp.interpret (fun q => ProbOracleComp.query q) prog)).run st =
        pure (F.lsagDetRun input.ctx input.banks prog st) := by
    intro α prog
    induction prog using OracleComp.induction with
    | pure a => intro st; rfl
    | query_bind q cont ih =>
      intro st
      simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, ProbOracleComp.query, StateT.run_bind]
      rw [OracleComp.sumHandler_inr]
      dsimp only [StateT.run, lsagDetRun]
      rw [pure_bind]
      exact ih (F.lsagForkStep input.ctx input.banks q st).1
        (F.lsagForkStep input.ctx input.banks q st).2
  unfold lsagForkRun
  rw [F.lsagSavedReplay_eq_interpret_lift M input.ctx input.coins]
  exact hgen _ _

private theorem lsagTableQuerySpec_headD_append {m Q_fork : ℕ}
    {ansVec : Fin Q_fork → BitString m} {queries : List (List Bool)}
    {tbl : List WordLSAGForkEntry} {count : ℕ} (pt : List Bool)
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) tbl count)
    (hq : count < Q_fork) :
    ((List.ofFn ansVec).drop queries.length).headD (fun _ => false) =
      ansVec ⟨queries.length, hspec.1.symm ▸ hq⟩ ∧
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))[count]? =
        some (List.ofFn (ansVec ⟨queries.length, hspec.1.symm ▸ hq⟩)) ∧
      LSAGTableQuerySpec (queries ++ [pt])
        (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))
        (⟨pt, List.ofFn (ansVec ⟨queries.length, hspec.1.symm ▸ hq⟩), count + 1⟩ :: tbl)
        (count + 1) := by
  have hlen : queries.length = count := hspec.1.symm
  have hlt : queries.length < Q_fork := hlen ▸ hq
  have hhead : (((List.ofFn ansVec).drop queries.length).headD (fun _ => false)) =
      ansVec ⟨queries.length, hlt⟩ := by
    rw [List.headD_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_drop, Nat.add_zero, List.getElem?_ofFn, dite_eq_left hlt]
    rfl
  have hans : (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))[count]? =
      some (List.ofFn (ansVec ⟨queries.length, hlt⟩)) := by
    simp only [List.getElem?_ofFn, hlen, dite_eq_left hq]
  exact ⟨hhead, hans,
    lsagTableQuerySpec_append_query (pt := pt) hspec (by simpa using Nat.succ_le_of_lt hq) hans⟩

private theorem lsagTypedForkStep_runWithAnswers
    (ctx : WordLSAGForkContext F) (simBanks : List WordLSAGSignBank)
    {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    (q : Bool × List Bool) (st : WordLSAGForkState) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) st.table st.hashCount)
    (hq : st.hashCount < Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let banks : WordLSAGForkBanks := ⟨simBanks, answers⟩
    let rw := OracleComp.runWithAnswers defaultAns
      ((F.lsagTypedForkStep ctx simBanks m q).run st) ((List.ofFn ansVec).drop queries.length)
    rw.1 = F.lsagForkStep ctx banks q st ∧
    LSAGTableQuerySpec (queries ++ rw.2) answers rw.1.2.table rw.1.2.hashCount ∧
    rw.1.2.hashCount ≤ st.hashCount + 1 := by
  intro defaultAns answers banks rw
  rcases q with ⟨_ | _, word⟩
  · have hr1 : rw.1 = F.lsagForkStep ctx banks (false, word) st := by
      simp only [rw, lsagTypedForkStep, lsagTypedForkStepWithBank, StateT.run, Bool.false_eq_true,
        ↓reduceIte, lsagForkStep]
      split_ifs <;> rfl
    have hnil : rw.2 = [] := by
      simp only [rw, lsagTypedForkStep, lsagTypedForkStepWithBank, StateT.run, Bool.false_eq_true,
        ↓reduceIte]
      split_ifs <;> rfl
    refine ⟨hr1, ?_, ?_⟩
    · rw [hnil, List.append_nil, hr1]
      simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] using
        F.lsagForkStep_tableSpec ctx banks (false, word) st hspec (fun h => by cases h)
    · rw [hr1]
      simp only [lsagForkStep, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> dsimp only <;> omega
  · simp only [rw, lsagTypedForkStep, lsagTypedForkStepWithBank, StateT.run, ↓reduceIte]
    cases hlu : st.table.find? (fun e => e.point == word) with
    | some e =>
      have hts := F.lsagForkStep_tableSpec ctx banks (true, word) st hspec
        (fun _ hnone => by simp [hlu] at hnone)
      simp only [OracleComp.runWithAnswers_pure, List.append_nil, lsagForkStep, hlu, ↓reduceIte,
        Option.isNone_some, Bool.and_false, Bool.false_eq_true] at hts ⊢
      exact ⟨trivial, hts, Nat.le_succ _⟩
    | none =>
      obtain ⟨hhead, hans, hts⟩ := lsagTableQuerySpec_headD_append word hspec hq
      dsimp only [rw, defaultAns, banks, answers]
      simp only [hlu, OracleComp.runWithAnswers_query_bind, OracleComp.runWithAnswers_pure,
        lsagForkStep, ↓reduceIte]
      rw [hhead, hans]
      exact ⟨rfl, hts, le_rfl⟩

/-- `OracleComp.runWithAnswers` of `lsagReplayCore` under `lsagTypedForkStep` matches `lsagDetRun`
and preserves `LSAGTableQuerySpec`. -/
theorem lsagReplayCore_runWithAnswers
    (ctx : WordLSAGForkContext F) (simBanks : List WordLSAGSignBank)
    {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    {α : Type} (prog : OracleComp (fun _ : Bool × List Bool => List Bool) α)
    (rem : ℕ) (hrem : prog.IsQueryBounded rem)
    (st : WordLSAGForkState) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) st.table st.hashCount)
    (hq : st.hashCount + rem ≤ Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let banks : WordLSAGForkBanks := ⟨simBanks, answers⟩
    let res := OracleComp.runWithAnswers defaultAns
      ((OracleComp.interpret
        (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
        (F.lsagTypedForkStep ctx simBanks m) prog).run st)
      ((List.ofFn ansVec).drop queries.length)
    let ((out, st'), rwQueries) := res
    (out, st') = F.lsagDetRun ctx banks prog st ∧
    LSAGTableQuerySpec (queries ++ rwQueries) answers st'.table st'.hashCount ∧
    st'.hashCount ≤ st.hashCount + rem := by
  induction hrem generalizing st queries with
  | pure a n =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, OracleComp.runWithAnswers_pure,
      List.append_nil]
    exact ⟨rfl, hspec, by omega⟩
  | liftBind q cont n hcont ih =>
    intro defaultAns answers banks res
    obtain ⟨hstep1, hstepSpec, hstepHash⟩ :=
      F.lsagTypedForkStep_runWithAnswers ctx simBanks ansVec q st queries hspec (by omega)
    set rwStep := OracleComp.runWithAnswers defaultAns
      ((F.lsagTypedForkStep ctx simBanks m q).run st) ((List.ofFn ansVec).drop queries.length)
    set restProg := (OracleComp.interpret
      (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
      (F.lsagTypedForkStep ctx simBanks m) (cont rwStep.1.1)).run rwStep.1.2
    set rwRest := OracleComp.runWithAnswers defaultAns restProg
      ((List.ofFn ansVec).drop (queries ++ rwStep.2).length)
    have hrwEq : res = (rwRest.1, rwStep.2 ++ rwRest.2) := by
      dsimp only [res, rwRest, restProg, rwStep]
      rw [OracleComp.interpret_bind, OracleComp.interpret_query,
        StateT.run_bind, OracleComp.runWithAnswers_bind, List.drop_drop, List.length_append]
    obtain ⟨hrest1, hrestSpec, hrestHash⟩ :=
      ih rwStep.1.1 rwStep.1.2 (queries ++ rwStep.2) hstepSpec (by omega)
    rw [hrwEq]
    refine ⟨?_, by rw [← List.append_assoc]; exact hrestSpec,
      by dsimp only [rwRest, restProg, defaultAns]; omega⟩
    change rwRest.1 = F.lsagDetRun ctx banks (cont (F.lsagForkStep ctx banks q st).1)
      (F.lsagForkStep ctx banks q st).2
    rw [← hstep1]
    exact hrest1

private theorem foldlM_runWithAnswers_spec {m Q_fork : ℕ} {α σ : Type}
    (ansVec : Fin Q_fork → BitString m)
    (stepM : σ → α → OracleComp (fun _ : List Bool => BitString m) σ)
    (stepDet : σ → α → σ)
    (tblOf : σ → List WordLSAGForkEntry) (cntOf : σ → ℕ) (weight : α → ℕ)
    (hstep : ∀ s a queries,
      LSAGTableQuerySpec queries (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))
        (tblOf s) (cntOf s) →
      cntOf s + weight a ≤ Q_fork →
      let rw := OracleComp.runWithAnswers (fun _ : Fin m => false) (stepM s a)
        ((List.ofFn ansVec).drop queries.length)
      rw.1 = stepDet s a ∧
      LSAGTableQuerySpec (queries ++ rw.2)
        (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) (tblOf rw.1) (cntOf rw.1) ∧
      cntOf rw.1 ≤ cntOf s + weight a)
    (xs : List α) (s0 : σ) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))
      (tblOf s0) (cntOf s0))
    (hq : cntOf s0 + (xs.map weight).sum ≤ Q_fork) :
    let rw := OracleComp.runWithAnswers (fun _ : Fin m => false) (xs.foldlM stepM s0)
      ((List.ofFn ansVec).drop queries.length)
    rw.1 = xs.foldl stepDet s0 ∧
    LSAGTableQuerySpec (queries ++ rw.2) (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))
      (tblOf rw.1) (cntOf rw.1) ∧
    cntOf rw.1 ≤ cntOf s0 + (xs.map weight).sum := by
  induction xs generalizing s0 queries with
  | nil =>
    simp only [List.foldlM_nil, OracleComp.runWithAnswers_pure, List.foldl_nil, List.append_nil,
      List.map_nil, List.sum_nil]
    exact ⟨trivial, hspec, by omega⟩
  | cons a rest ih =>
    intro rw
    simp only [List.map_cons, List.sum_cons] at hq ⊢
    obtain ⟨h1, hspec1, hcnt1⟩ := hstep s0 a queries hspec (by omega)
    set r1 := OracleComp.runWithAnswers (fun _ : Fin m => false) (stepM s0 a)
      ((List.ofFn ansVec).drop queries.length)
    set r2 := OracleComp.runWithAnswers (fun _ : Fin m => false) (rest.foldlM stepM r1.1)
      ((List.ofFn ansVec).drop (queries ++ r1.2).length)
    have hrwEq : rw = (r2.1, r1.2 ++ r2.2) := by
      dsimp only [rw, r2, r1]
      rw [List.foldlM_cons, OracleComp.runWithAnswers_bind, List.drop_drop, List.length_append]
    obtain ⟨h2, hspec2, hcnt2⟩ := ih r1.1 (queries ++ r1.2) hspec1 (by omega)
    rw [hrwEq]
    exact ⟨by rw [List.foldl_cons, ← h1]; exact h2, by rwa [← List.append_assoc],
      by dsimp only [r2] at hcnt2 ⊢; omega⟩

private theorem lsagTypedVerifyStep_runWithAnswers
    (d : F.Desc) (hWord : List Bool) (fg : WordLSAGForge)
    {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    (acc : LSAGVerifyAcc) (t : ℕ) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) acc.tbl acc.count)
    (hq : acc.count < Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let rw := OracleComp.runWithAnswers defaultAns
      (F.lsagTypedVerifyStep d m hWord fg acc t) ((List.ofFn ansVec).drop queries.length)
    rw.1 = F.lsagVerifyStepDet d m hWord fg answers acc t ∧
    LSAGTableQuerySpec (queries ++ rw.2) answers rw.1.tbl rw.1.count ∧
    rw.1.count ≤ acc.count + 1 := by
  intro defaultAns answers rw
  dsimp only [rw, lsagTypedVerifyStep]
  set pt := F.lsagStepPt d hWord fg acc.curC t
  cases hlu : acc.tbl.find? (fun e => e.point == pt) with
  | some e =>
    dsimp only [pt] at hlu
    simp only [OracleComp.runWithAnswers_pure, List.append_nil, lsagVerifyStepDet, hlu,
      Option.elim_some]
    exact ⟨trivial, hspec, by omega⟩
  | none =>
    obtain ⟨hhead, hans, hts⟩ := lsagTableQuerySpec_headD_append pt hspec hq
    dsimp only [pt] at hlu ⊢
    dsimp only [rw, defaultAns, answers]
    simp only [hlu, Option.elim_none, OracleComp.runWithAnswers_query_bind,
      OracleComp.runWithAnswers_pure, lsagVerifyStepDet]
    rw [hhead, hans]
    exact ⟨rfl, hts, le_rfl⟩

private theorem lsagTypedVerifyOne_runWithAnswers
    (d : F.Desc) (hWord : List Bool) {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    (st : LSAGVerifyRes) (fg : WordLSAGForge) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) st.table st.count)
    (hq : st.count + fg.ring.length ≤ Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let rw := OracleComp.runWithAnswers defaultAns
      (F.lsagTypedVerifyOne d m hWord st fg) ((List.ofFn ansVec).drop queries.length)
    rw.1 = F.lsagVerifyOneDet d m hWord answers st fg ∧
    LSAGTableQuerySpec (queries ++ rw.2) answers rw.1.table rw.1.count ∧
    rw.1.count ≤ st.count + fg.ring.length := by
  intro defaultAns answers rw
  dsimp only [rw, lsagTypedVerifyOne, lsagVerifyOneDet]
  split_ifs
  · rw [OracleComp.runWithAnswers_bind]
    have hsum : ((List.range fg.ring.length).map fun _ => 1).sum = fg.ring.length := by simp
    obtain ⟨hf1, hfSpec, hfCnt⟩ := foldlM_runWithAnswers_spec ansVec
      (F.lsagTypedVerifyStep d m hWord fg) (F.lsagVerifyStepDet d m hWord fg answers)
      LSAGVerifyAcc.tbl LSAGVerifyAcc.count (fun _ => 1)
      (fun acc k q hs hle => F.lsagTypedVerifyStep_runWithAnswers d hWord fg ansVec acc k q hs
        (by omega))
      (List.range fg.ring.length) ⟨fg.sig.c0, st.table, st.count⟩ queries hspec (hsum.symm ▸ hq)
    simp only [OracleComp.runWithAnswers_pure, List.append_nil, lsagVerifyOneAcc]
    rw [hf1] at hfSpec hfCnt ⊢
    exact ⟨rfl, hfSpec, by simpa only [hsum] using hfCnt⟩
  · simp only [OracleComp.runWithAnswers_pure, List.append_nil]
    exact ⟨trivial, hspec, by omega⟩

/-- `OracleComp.runWithAnswers` of `lsagTypedVerifyList` matches `lsagVerifyListDet` and preserves
`LSAGTableQuerySpec`. -/
theorem lsagTypedVerifyList_runWithAnswers
    (d : F.Desc) (hWord : List Bool) {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    (sigs : List WordLSAGForge) (st : LSAGVerifyRes) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) st.table st.count)
    (hq : st.count + lsagTotalVerifyLen sigs ≤ Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let rw := OracleComp.runWithAnswers defaultAns
      (sigs.foldlM (F.lsagTypedVerifyOne d m hWord) st) ((List.ofFn ansVec).drop queries.length)
    rw.1 = sigs.foldl (F.lsagVerifyOneDet d m hWord answers) st ∧
    LSAGTableQuerySpec (queries ++ rw.2) answers rw.1.table rw.1.count ∧
    rw.1.count ≤ st.count + lsagTotalVerifyLen sigs := by
  rw [lsagTotalVerifyLen_eq_sum] at hq ⊢
  exact foldlM_runWithAnswers_spec ansVec (F.lsagTypedVerifyOne d m hWord)
    (F.lsagVerifyOneDet d m hWord _) LSAGVerifyRes.table LSAGVerifyRes.count
    (fun fg => fg.ring.length)
    (fun s fg q hs hle => F.lsagTypedVerifyOne_runWithAnswers d hWord ansVec s fg q hs hle)
    sigs st queries hspec hq

/-- Exact `runWithAnswers` characterization of `lsagTypedForkCore`. -/
theorem lsagTypedForkCore_runWithAnswers (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify Q_fork : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ansVec : Fin Q_fork → BitString m)
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hq : Q_adv + maxVerify ≤ Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let detRun := F.lsagDetRun ctx ⟨List.ofFn s.simBanks, answers⟩
      (F.lsagReplayCore M ctx s.tape) ⟨[], [], [], 0, 0, 0⟩
    let sel := F.lsagSelectTarget isLink ctx detRun.1 detRun.2
    let rw := OracleComp.runWithAnswers defaultAns
      (F.lsagTypedForkCore isLink M n m ringSize Q_adv maxVerify s) (List.ofFn ansVec)
    LSAGTableQuerySpec rw.2 answers
      (if sel.preOk && decide (0 < sel.target.ring.length) &&
          decide (lsagTotalVerifyLen sel.verifySigs ≤ maxVerify)
        then (F.lsagVerifyListDet ctx.desc m ctx.tagBase answers
          detRun.2.table detRun.2.hashCount sel.verifySigs).table
        else detRun.2.table)
      rw.2.length ∧
    rw.2.length ≤ Q_fork ∧
    if sel.preOk && decide (0 < sel.target.ring.length) &&
        decide (lsagTotalVerifyLen sel.verifySigs ≤ maxVerify) then
      let ver := F.lsagVerifyListDet ctx.desc m ctx.tagBase answers
        detRun.2.table detRun.2.hashCount sel.verifySigs
      let wc := F.lsagWalkTags ver.table ctx.desc m ctx.tagBase sel.target
      let kStar := lsagArgmaxTag wc.1
      let maxTag := wc.1.getD kStar 0
      let nextIdx := (kStar + 1) % sel.target.ring.length
      let qNextTag := wc.1.getD nextIdx 0
      rw.1 = ⟨ver.ok, kStar, maxTag, qNextTag,
        ⟨maxTag, sel.target.ring.getD nextIdx [], sel.target.sig.keyImage,
          sel.target.sig.resp.getD nextIdx [], wc.2.getD nextIdx []⟩⟩ ∧
      ver.count = rw.2.length
    else rw.1 = ⟨false, 0, 0, 0, ⟨0, [], [], [], []⟩⟩ := by
  intro defaultAns ctx answers detRun sel rw
  have hspec0 : LSAGTableQuerySpec [] answers [] 0 :=
    ⟨rfl, Nat.zero_le _, fun _ he _ => by cases he⟩
  obtain ⟨hrun1, hrunSpec, hrunCnt⟩ := F.lsagReplayCore_runWithAnswers ctx (List.ofFn s.simBanks)
    ansVec (F.lsagReplayCore M ctx s.tape) Q_adv hadv
    ⟨[], [], [], 0, 0, 0⟩ [] hspec0 (by simpa using le_trans (Nat.le_add_right _ _) hq)
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hrun1 hrunSpec hrunCnt
  set rwRun := OracleComp.runWithAnswers defaultAns
    ((OracleComp.interpret
      (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
      (F.lsagTypedForkStep ctx (List.ofFn s.simBanks) m)
      (F.lsagReplayCore M ctx s.tape)).run ⟨[], [], [], 0, 0, 0⟩)
    (List.ofFn ansVec)
  have hrwRunEq : rwRun.1 = detRun := hrun1
  have hrwRunSpec : LSAGTableQuerySpec rwRun.2 answers detRun.2.table detRun.2.hashCount := by
    have hst : rwRun.1.2 = detRun.2 := congrArg Prod.snd hrwRunEq
    rwa [← hst]
  have hcntRun : detRun.2.hashCount ≤ Q_adv := by
    have hst : rwRun.1.2 = detRun.2 := congrArg Prod.snd hrwRunEq
    rw [← hst]
    simpa using hrunCnt
  dsimp only [rw, lsagTypedForkCore]
  rw [OracleComp.runWithAnswers_bind]
  change (let run := rwRun.1; _) ∧ _
  rw [hrwRunEq]
  split_ifs with hguard
  · have hmv : lsagTotalVerifyLen sel.verifySigs ≤ maxVerify := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      exact hguard.2
    obtain ⟨hver1, hverSpec, hverCnt⟩ := F.lsagTypedVerifyList_runWithAnswers
      ctx.desc ctx.tagBase ansVec sel.verifySigs ⟨true, detRun.2.table, detRun.2.hashCount⟩
      rwRun.2 hrwRunSpec (by dsimp only; omega)
    dsimp only [lsagTypedVerifyList]
    rw [OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure, List.append_nil, hver1]
    rw [hver1] at hverSpec hverCnt
    refine ⟨?_, ?_, rfl, hverSpec.1⟩
    · simpa only [lsagVerifyListDet, defaultAns, answers, sel, ctx, ← List.length_append,
        hverSpec.1] using hverSpec
    · rw [← hverSpec.1]
      dsimp only at hverCnt
      omega
  · rw [OracleComp.runWithAnswers_pure, List.append_nil, ← hrwRunSpec.1]
    exact ⟨hrwRunSpec, by omega, rfl⟩

private theorem lsagSelectTarget_link_spec
    (ctx : WordLSAGForkContext F) (rawOut : List Bool) (st : WordLSAGForkState)
    (hsel : (F.lsagSelectTarget true ctx rawOut st).preOk = true) :
    let out := decoderWordLSAGLinkOut.decode rawOut
    let knownKI := (out.corruptKeys.map fun p => F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
      (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk))
    ∃ tfg ∈ out.sigs,
      out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage) = some tfg ∧
      (F.lsagSelectTarget true ctx rawOut st).verifySigs = out.sigs ∧
      (F.lsagSelectTarget true ctx rawOut st).target = tfg ∧
      knownKI.contains tfg.sig.keyImage = false ∧
      F.lsagValidCorruptPairs ctx.desc out.corruptKeys = true ∧
      ∀ fg ∈ out.sigs, ∀ pk ∈ fg.ring,
        pk ∈ ctx.pkList ∨ ∃ skWord, (pk, skWord) ∈ out.corruptKeys := by
  dsimp only [lsagSelectTarget] at hsel ⊢
  simp only [↓reduceIte] at hsel
  set out := decoderWordLSAGLinkOut.decode rawOut
  set knownKI := (out.corruptKeys.map fun p => F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
    (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk))
  have hselAnd : (rawOut == encWordLSAGLinkOut out &&
      F.lsagValidCorruptPairs ctx.desc out.corruptKeys &&
      out.sigs.all (fun fg => fg.ring.all fun pk =>
        ctx.pkList.contains pk || (out.corruptKeys.map Prod.fst).contains pk) &&
      (out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage)).elim false (fun _ => true)) =
      true := hsel
  simp only [Bool.and_eq_true] at hselAnd
  obtain ⟨⟨⟨_, hvalid⟩, hallRings⟩, hoptSome⟩ := hselAnd
  cases hopt : out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage) with
  | none => simp only [hopt, Option.elim_none, Bool.false_eq_true] at hoptSome
  | some tfg =>
    refine ⟨tfg, List.mem_of_find?_eq_some hopt, rfl, rfl, rfl, ?_, hvalid, ?_⟩
    · simpa [Bool.not_eq_true'] using List.find?_some hopt
    · intro fg hfg pk hpk
      have hall := List.all_eq_true.mp (List.all_eq_true.mp hallRings fg hfg) pk hpk
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_map] at hall
      rcases hall with h1 | ⟨⟨p, sk⟩, hmem, rfl⟩
      · exact Or.inl h1
      · exact Or.inr ⟨sk, hmem⟩

/-- Whenever `sel.preOk = true`, the selected target forgery belongs to `sel.verifySigs`. -/
theorem lsagSelectTarget_mem (isLink : Bool) (ctx : WordLSAGForkContext F) (rawOut : List Bool)
    (st : WordLSAGForkState) (hsel : (F.lsagSelectTarget isLink ctx rawOut st).preOk = true) :
    (F.lsagSelectTarget isLink ctx rawOut st).target ∈
      (F.lsagSelectTarget isLink ctx rawOut st).verifySigs := by
  cases isLink
  · simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_singleton_self _
  · obtain ⟨tfg, hmem, _, hvs, htg, _⟩ := F.lsagSelectTarget_link_spec ctx rawOut st hsel
    rw [hvs, htg]
    exact hmem

private theorem lsag_fork_detRun_hashCnt_le (M : LSAGReplayMachine)
    {m ringSize Q_adv Q_fork : ℕ} (n maxVerify : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ans : Fin Q_fork → BitString m)
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hle : Q_adv ≤ Q_fork) :
    (F.lsagSeedDetRun M n maxVerify s ans).2.hashCount ≤ Q_adv := by
  obtain ⟨hrun1, _, hrunCnt⟩ := F.lsagReplayCore_runWithAnswers (F.lsagTypedSeedCtx n maxVerify s)
    (List.ofFn s.simBanks) ans _ Q_adv hadv ⟨[], [], [], 0, 0, 0⟩ []
    ⟨rfl, Nat.zero_le _, fun _ h _ => by cases h⟩ (by simpa using hle)
  simp only [List.length_nil, List.drop_zero] at hrun1 hrunCnt
  have hst := congrArg Prod.snd hrun1
  dsimp only [lsagSeedDetRun]
  rw [← hst]
  simpa using hrunCnt

/-- Named witness bundle characterizing a successful `some j` output of `lsagTypedForkProg`. -/
private structure LSAGForkRunWitness (ctx : WordLSAGForkContext F)
    (answers : List (List Bool)) (sel : LSAGTargetSelection) (ver : LSAGVerifyRes)
    (wc : List ℕ × List (List Bool)) (Q_fork j : ℕ)
    (rwOut : WordLSAGForkOut) (rwQueries : List (List Bool)) : Prop where
  j_lt : j < rwQueries.length
  len_le : rwQueries.length ≤ Q_fork
  preOk : sel.preOk = true
  ring_pos : 0 < sel.target.ring.length
  totalVerify_le : lsagTotalVerifyLen sel.verifySigs ≤ ctx.maxVerify
  ver_ok : ver.ok = true
  kStar_eq : lsagArgmaxTag wc.1 = ctx.kStarGuess
  maxTag_eq : wc.1.getD (lsagArgmaxTag wc.1) 0 = j + 1
  qNext_pos : 0 < wc.1.getD ((lsagArgmaxTag wc.1 + 1) % sel.target.ring.length) 0
  qNext_eq : wc.1.getD ((lsagArgmaxTag wc.1 + 1) % sel.target.ring.length) 0 - 1 = ctx.qNextGuess
  qNext_le : wc.1.getD ((lsagArgmaxTag wc.1 + 1) % sel.target.ring.length) 0 ≤ j + 1
  tableSpec : LSAGTableQuerySpec rwQueries answers ver.table ver.count
  ver_count_eq : ver.count = rwQueries.length
  out_eq :
    let nextIdx := (lsagArgmaxTag wc.1 + 1) % sel.target.ring.length
    rwOut = ⟨j + 1, sel.target.ring.getD nextIdx [], sel.target.sig.keyImage,
      sel.target.sig.resp.getD nextIdx [], wc.2.getD nextIdx []⟩

private theorem lsagTypedForkProg_runWithAnswers (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify Q_fork : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ansVec : Fin Q_fork → BitString m)
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hq : Q_adv + maxVerify ≤ Q_fork) :
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let detRun := F.lsagSeedDetRun M n maxVerify s ansVec
    let sel := F.lsagSelectTarget isLink ctx detRun.1 detRun.2
    let ver := F.lsagVerifyListDet ctx.desc m ctx.tagBase answers
      detRun.2.table detRun.2.hashCount sel.verifySigs
    let wc := F.lsagWalkTags ver.table ctx.desc m ctx.tagBase sel.target
    let ((idxOpt, forkOut), rwQueries) := OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s) (List.ofFn ansVec)
    (∀ j, idxOpt = some j →
      F.LSAGForkRunWitness ctx answers sel ver wc Q_fork j forkOut rwQueries) ∧
    (idxOpt = none → forkOut = ⟨0, [], [], [], []⟩) := by
  intro ctx answers detRun sel ver wc
  obtain ⟨hspec, hlenLe, hbody⟩ := F.lsagTypedForkCore_runWithAnswers isLink M
    n m ringSize Q_adv maxVerify Q_fork s ansVec hadv hq
  dsimp only [lsagTypedForkProg]
  rw [OracleComp.runWithAnswers_bind]
  split_ifs at hbody with hguard
  · rcases hbody with ⟨hrwCore1, hverCnt⟩
    have hcntRun : detRun.2.hashCount ≤ Q_adv :=
      F.lsag_fork_detRun_hashCnt_le M n maxVerify s ansVec hadv (by omega)
    rw [hrwCore1]
    simp only [hguard, ↓reduceIte] at hspec
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    obtain ⟨⟨hselPre, hringPos⟩, hmv⟩ := hguard
    have hmv' : lsagTotalVerifyLen sel.verifySigs ≤ maxVerify := hmv
    split_ifs with hcond
    · rw [OracleComp.runWithAnswers_pure, List.append_nil]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      dsimp only at hcond ⊢
      obtain ⟨⟨⟨⟨hverOk, hkStar⟩, hmaxPos⟩, hqnPos⟩, hqnEq⟩ := hcond
      refine ⟨fun j hj => ?_, fun hnone => by cases hnone⟩
      have hjEq : j = wc.1.getD (lsagArgmaxTag wc.1) 0 - 1 := (Option.some.inj hj).symm
      obtain ⟨_, hwcLen, _, hwalk⟩ := F.lsagVerifyListDet_mem_spec ctx.desc m ctx.tagBase answers
        sel.verifySigs detRun.2.table detRun.2.hashCount
        (by simp only [answers, List.length_ofFn]; omega)
        hverOk (F.lsagSelectTarget_mem isLink ctx detRun.1 detRun.2 hselPre)
      have hklt : lsagArgmaxTag wc.1 < wc.1.length :=
        lsagArgmaxTag_lt (by rw [hwcLen]; exact hringPos)
      obtain ⟨eMax, heMaxF, heMaxTag, _⟩ := hwalk (lsagArgmaxTag wc.1) (hwcLen ▸ hklt)
      have hverCnt' : ver.count =
          (OracleComp.runWithAnswers (fun _ : Fin m => false)
            (F.lsagTypedForkCore isLink M n m ringSize Q_adv maxVerify s)
            (List.ofFn ansVec)).2.length := hverCnt
      have hmaxLe : wc.1.getD (lsagArgmaxTag wc.1) 0 ≤ ver.count := by
        rw [hverCnt', heMaxTag]
        exact (hspec.2.2 eMax (List.mem_of_find?_eq_some heMaxF) (heMaxTag ▸ hmaxPos)).2.1
      have hqnLe : wc.1.getD ((lsagArgmaxTag wc.1 + 1) % sel.target.ring.length) 0 ≤
          wc.1.getD (lsagArgmaxTag wc.1) 0 :=
        lsagArgmaxTag_getD_ge _ (by rw [hwcLen]; exact Nat.mod_lt _ hringPos)
      rw [← hverCnt] at hspec
      have hmaxPos' : 0 < wc.1.getD (lsagArgmaxTag wc.1) 0 := hmaxPos
      refine ⟨by omega, hlenLe, hselPre, hringPos, hmv', hverOk, hkStar,
        by omega, hqnPos, hqnEq, by omega, hspec, hverCnt', ?_⟩
      simp only [WordLSAGForkOut.mk.injEq]
      exact ⟨by rw [hjEq]; exact (Nat.sub_add_cancel hmaxPos').symm, rfl, rfl, rfl, rfl⟩
    · rw [OracleComp.runWithAnswers_pure, List.append_nil]
      exact ⟨(fun _ hj => by cases hj), fun _ => rfl⟩
  · rw [hbody]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [OracleComp.runWithAnswers_pure, List.append_nil]
    exact ⟨(fun _ hj => by cases hj), fun _ => rfl⟩

/-! ### Zero-tag invariant and two-equation discrete-logarithm extraction -/

/-- Every tag-`0` entry in `st.table` was programmed by a simulated `Sign` query in `st`. -/
@[expose] def LSAGZeroTagInv (ctx : WordLSAGForkContext F) (st : WordLSAGForkState) : Prop :=
  ∀ e ∈ st.table, e.tag = 0 →
    ∃ ring msg pk lhs rhs,
      (ring, msg) ∈ st.signedPairs ∧ pk ∈ st.signedHonestKeys ∧
      e.point = lsagHashPointWord ring (F.smul (ctx.desc, ctx.beta, pk)) msg lhs rhs

private theorem lsagInsertForkTable_zeroTagInv (ctx : WordLSAGForkContext F)
    (entries : List (List Bool × List Bool)) (tbl : List WordLSAGForkEntry)
    (pairs : List (List (List Bool) × List Bool)) (keys : List (List Bool))
    (hold : ∀ e ∈ tbl, e.tag = 0 →
      ∃ ring msg pk lhs rhs, (ring, msg) ∈ pairs ∧ pk ∈ keys ∧
      e.point = lsagHashPointWord ring (F.smul (ctx.desc, ctx.beta, pk)) msg lhs rhs)
    (hnew : ∀ kv ∈ entries,
      ∃ ring msg pk lhs rhs, (ring, msg) ∈ pairs ∧ pk ∈ keys ∧
      kv.1 = lsagHashPointWord ring (F.smul (ctx.desc, ctx.beta, pk)) msg lhs rhs) :
    ∀ e ∈ lsagInsertForkTable entries tbl, e.tag = 0 →
      ∃ ring msg pk lhs rhs, (ring, msg) ∈ pairs ∧ pk ∈ keys ∧
      e.point = lsagHashPointWord ring (F.smul (ctx.desc, ctx.beta, pk)) msg lhs rhs := by
  induction entries generalizing tbl with
  | nil => exact hold
  | cons kv rest ih =>
    apply ih
    · intro e he hz
      dsimp only [lsagInsertForkEntry] at he
      split_ifs at he
      · exact hold e he hz
      · rcases List.mem_cons.mp he with rfl | heOld
        · exact hnew kv List.mem_cons_self
        · exact hold e heOld hz
    · exact fun x hx => hnew x (List.mem_cons_of_mem _ hx)

private theorem lsagForkStep_zeroTagInv (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
    (q : Bool × List Bool) {st : WordLSAGForkState} (hinv : F.LSAGZeroTagInv ctx st) :
    F.LSAGZeroTagInv ctx (F.lsagForkStep ctx banks q st).2 := by
  rcases q with ⟨_ | _, word⟩
  · simp only [lsagForkStep, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · refine F.lsagInsertForkTable_zeroTagInv ctx _ _ _ _ ?_ ?_
      · intro e he hz
        obtain ⟨r, m, p, l, rh, hr, hp, hpt⟩ := hinv e he hz
        exact ⟨r, m, p, l, rh, List.mem_cons_of_mem _ hr, List.mem_cons_of_mem _ hp, hpt⟩
      · intro kv hkv
        dsimp only [lsagIdealEntries] at hkv
        rcases List.mem_map.mp hkv with ⟨t, _, rfl⟩
        exact ⟨_, _, _, _, _, List.mem_cons_self, List.mem_cons_self, rfl⟩
    · exact hinv
    · exact hinv
  · simp only [lsagForkStep, ↓reduceIte]
    cases st.table.find? (fun e => e.point == word) with
    | some _ => exact hinv
    | none =>
      cases banks.answers[st.hashCount]? with
      | none => exact hinv
      | some ans =>
        intro e he hz
        rcases List.mem_cons.mp he with rfl | heOld
        · simp at hz
        · exact hinv e heOld hz

/-- `lsagDetRun` preserves `LSAGZeroTagInv`. -/
theorem lsagDetRun_zeroTagInv (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks) {α : Type}
    (prog : OracleComp (fun _ : Bool × List Bool => List Bool) α) (st : WordLSAGForkState)
    (hinv : F.LSAGZeroTagInv ctx st) :
    F.LSAGZeroTagInv ctx (F.lsagDetRun ctx banks prog st).2 := by
  induction prog generalizing st with
  | pure a => exact hinv
  | liftBind q cont ih => exact ih _ _ (F.lsagForkStep_zeroTagInv ctx banks q hinv)

private theorem lsagVerifyStepDet_zeroTag_mem (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (answers : List (List Bool)) (fg : WordLSAGForge) (acc : LSAGVerifyAcc) (t : ℕ)
    {e : WordLSAGForkEntry}
    (he : e ∈ (F.lsagVerifyStepDet d m hWord fg answers acc t).tbl) (hz : e.tag = 0) :
    e ∈ acc.tbl := by
  dsimp only [lsagVerifyStepDet] at he
  cases hlu : acc.tbl.find? (fun y => y.point == F.lsagStepPt d hWord fg acc.curC t) with
  | some _ => simpa only [hlu, Option.elim_some] using he
  | none =>
    cases hans : answers[acc.count]? with
    | none => simpa only [hlu, hans, Option.elim_none] using he
    | some _ =>
      simp only [hlu, hans, Option.elim_none, Option.elim_some, List.mem_cons] at he
      rcases he with rfl | heOld
      · simp at hz
      · exact heOld

private theorem lsagVerifyListDet_zeroTag_mem (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (answers : List (List Bool)) (sigs : List WordLSAGForge)
    (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ) {e : WordLSAGForkEntry}
    (he : e ∈ (F.lsagVerifyListDet d m hWord answers tbl0 cnt0 sigs).table) (hz : e.tag = 0) :
    e ∈ tbl0 := by
  have hfold : ∀ (xs : List WordLSAGForge) (st : LSAGVerifyRes),
      e ∈ (xs.foldl (F.lsagVerifyOneDet d m hWord answers) st).table → e ∈ st.table := by
    intro xs
    induction xs with
    | nil => intro st h; exact h
    | cons fg rest ih =>
      intro st h
      have h1 := ih _ h
      dsimp only [lsagVerifyOneDet] at h1
      split_ifs at h1
      · suffices ∀ (ys : List ℕ) (a : LSAGVerifyAcc),
            e ∈ (ys.foldl (F.lsagVerifyStepDet d m hWord fg answers) a).tbl → e ∈ a.tbl from
          this (List.range fg.ring.length) ⟨fg.sig.c0, st.table, st.count⟩ h1
        intro ys
        induction ys with
        | nil => intro a ha; exact ha
        | cons k ks ihk =>
          intro a ha
          exact F.lsagVerifyStepDet_zeroTag_mem d m hWord answers fg a k (ihk _ ha) hz
      · exact h1
  exact hfold sigs ⟨true, tbl0, cnt0⟩ he

/-- Every table entry visited on the selected target forgery's walk has a strictly positive tag. -/
theorem lsag_entry_tag_pos_of_sel (isLink : Bool) (ctx : WordLSAGForkContext F)
    (rawOut : List Bool) (st : WordLSAGForkState) (hinv : F.LSAGZeroTagInv ctx st)
    (answers : List (List Bool))
    (hsel : (F.lsagSelectTarget isLink ctx rawOut st).preOk = true)
    {e : WordLSAGForkEntry}
    (he : e ∈ (F.lsagVerifyListDet ctx.desc ctx.chalBits ctx.tagBase answers
      st.table st.hashCount (F.lsagSelectTarget isLink ctx rawOut st).verifySigs).table)
    {curC : List Bool} {t : ℕ}
    (hpt : e.point = F.lsagStepPt ctx.desc ctx.tagBase
      (F.lsagSelectTarget isLink ctx rawOut st).target curC t) :
    0 < e.tag := by
  by_contra hnpos
  have hz : e.tag = 0 := Nat.eq_zero_of_not_pos hnpos
  have heSt : e ∈ st.table := F.lsagVerifyListDet_zeroTag_mem ctx.desc ctx.chalBits ctx.tagBase
    answers _ st.table st.hashCount he hz
  obtain ⟨reqRing, reqMsg, reqPk, lhs, rhs, hpair, hpk, heq⟩ := hinv e heSt hz
  rw [hpt, lsagStepPt, lsagHashPointWord, lsagHashPointWord] at heq
  have hinj := encWordLSAGHashQuery.injective heq
  have hringEq := congrArg WordLSAGHashQuery.ring hinj
  have hkiEq := congrArg WordLSAGHashQuery.keyImage hinj
  have hmsgEq := congrArg WordLSAGHashQuery.msg hinj
  dsimp only at hringEq hkiEq hmsgEq
  cases isLink
  · simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte] at hringEq hmsgEq
    simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_true'] at hsel
    have hmem : st.signedPairs.contains (reqRing, reqMsg) = true := List.contains_iff_mem.mpr hpair
    rw [hringEq, hmsgEq, hmem] at hsel
    exact Bool.false_ne_true hsel.2.symm
  · obtain ⟨tfg, _, _, _, hselTfg, hnot, _⟩ := F.lsagSelectTarget_link_spec ctx rawOut st hsel
    have hmemKi : F.smul (ctx.desc, ctx.beta, reqPk) ∈
        ((decoderWordLSAGLinkOut.decode rawOut).corruptKeys.map fun p =>
          F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
        (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨reqPk, hpk, rfl⟩)
    rw [hselTfg] at hkiEq; rw [hkiEq, List.contains_iff_mem.mpr hmemKi] at hnot
    exact Bool.false_ne_true hnot.symm

private theorem lsag_extractNat_from_eq (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (h pkElem IElem : F.Carrier d) (c1 c2 s1 s2 : List Bool)
    (hc1 : c1.length = m) (hc2 : c2.length = m) (hne : c1 ≠ c2)
    (heq : F.lsagStepCommitWord d (F.encode d h) (F.encode d IElem) (F.encode d pkElem) s1 c1 =
      F.lsagStepCommitWord d (F.encode d h) (F.encode d IElem) (F.encode d pkElem) s2 c2) :
    let skExt := PrimeOrderGroupFamily.extractNat (F.order d)
      (ofBits c1) (ofBits s2) (ofBits c2) (ofBits s1)
    (skExt : ZMod (F.order d)) • F.generator d = pkElem ∧
      (skExt : ZMod (F.order d)) • h = IElem := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hlt1 : ofBits c1 < F.order d :=
    lt_of_lt_of_le (hc1 ▸ _root_.Turing.MultiTapeTM.ofBits_lt_two_pow c1) hm
  have hlt2 : ofBits c2 < F.order d :=
    lt_of_lt_of_le (hc2 ▸ _root_.Turing.MultiTapeTM.ofBits_lt_two_pow c2) hm
  have hcZ : ((ofBits c1 : ℕ) : ZMod (F.order d)) ≠ ((ofBits c2 : ℕ) : ZMod (F.order d)) := by
    intro hcast
    apply hne (_root_.Turing.MultiTapeTM.ofBits_injective_of_length_eq (hc1.trans hc2.symm) ?_)
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  simp only [lsagStepCommitWord, F.smul_encode, F.add_encode, Prod.mk.injEq] at heq
  have hextract : ∀ {A B : F.Carrier d},
      (ofBits s1 : ZMod (F.order d)) • A + (ofBits c1 : ZMod (F.order d)) • B =
        (ofBits s2 : ZMod (F.order d)) • A + (ofBits c2 : ZMod (F.order d)) • B →
      (PrimeOrderGroupFamily.extractNat (F.order d)
        (ofBits c1) (ofBits s2) (ofBits c2) (ofBits s1) : ZMod (F.order d)) • A = B := by
    intro A B hAB
    have hdiff : ((ofBits c1 : ZMod (F.order d)) - (ofBits c2 : ZMod (F.order d))) • B =
        ((ofBits s2 : ZMod (F.order d)) - (ofBits s1 : ZMod (F.order d))) • A := by
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add,
        add_comm ((ofBits c1 : ZMod (F.order d)) • B) _]
      exact hAB
    calc (PrimeOrderGroupFamily.extractNat (F.order d)
          (ofBits c1) (ofBits s2) (ofBits c2) (ofBits s1) : ZMod (F.order d)) • A
        = (((ofBits c1 : ZMod (F.order d)) - (ofBits c2 : ZMod (F.order d)))⁻¹ *
            ((ofBits s2 : ZMod (F.order d)) - (ofBits s1 : ZMod (F.order d)))) • A := by
          rw [PrimeOrderGroupFamily.extractNat_cast hcZ]
      _ = ((ofBits c1 : ZMod (F.order d)) - (ofBits c2 : ZMod (F.order d)))⁻¹ •
            (((ofBits c1 : ZMod (F.order d)) - (ofBits c2 : ZMod (F.order d))) • B) := by
          rw [mul_smul, hdiff]
      _ = B := by rw [← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcZ), one_smul]
  exact ⟨hextract (F.encode_injective d heq.1), hextract (F.encode_injective d heq.2)⟩

private theorem lsag_pkTarget_mem_pkList_of_sel (isLink : Bool) (ctx : WordLSAGForkContext F)
    (rawOut : List Bool) (st : WordLSAGForkState)
    (hsel : (F.lsagSelectTarget isLink ctx rawOut st).preOk = true)
    (htb : ctx.tagBase = F.encode ctx.desc (ctx.beta • F.generator ctx.desc))
    {nextIdx : ℕ} (hnext : nextIdx < (F.lsagSelectTarget isLink ctx rawOut st).target.ring.length)
    {skExt : ℕ}
    (hpkEq : F.encode ctx.desc ((skExt : ZMod (F.order ctx.desc)) • F.generator ctx.desc) =
      (F.lsagSelectTarget isLink ctx rawOut st).target.ring.getD nextIdx [])
    (hkiEq : F.encode ctx.desc
        ((skExt : ZMod (F.order ctx.desc)) • (ctx.beta • F.generator ctx.desc)) =
      (F.lsagSelectTarget isLink ctx rawOut st).target.sig.keyImage) :
    (F.lsagSelectTarget isLink ctx rawOut st).target.ring.getD nextIdx [] ∈ ctx.pkList := by
  have hget : (F.lsagSelectTarget isLink ctx rawOut st).target.ring.getD nextIdx [] ∈
      (F.lsagSelectTarget isLink ctx rawOut st).target.ring := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnext]; exact List.getElem_mem hnext
  cases isLink
  · simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      List.all_eq_true, List.contains_iff_mem] at hsel
    exact hsel.1.2 _ hget
  · obtain ⟨tfg, htfgMem, _, _, hselTfg, hnot, hvalidPairs, hrings⟩ :=
      F.lsagSelectTarget_link_spec ctx rawOut st hsel
    rcases hrings tfg htfgMem _ (hselTfg ▸ hget) with hpkList | ⟨skWord, hpairMem⟩
    · exact hselTfg ▸ hpkList
    · have hvalid := List.all_eq_true.mp hvalidPairs (tfg.ring.getD nextIdx [], skWord) hpairMem
      simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
      have hpkSM := hvalid.2
      have hpkTfg := hpkEq.symm
      rw [hselTfg] at hpkTfg
      rw [F.smul_encode, hpkTfg] at hpkSM
      have hskEq := F.smul_generator_injective ctx.desc (F.encode_injective ctx.desc hpkSM)
      have hkiIn : tfg.sig.keyImage ∈
          ((decoderWordLSAGLinkOut.decode rawOut).corruptKeys.map fun p =>
            F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
          (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)) := by
        refine List.mem_append_left _ (List.mem_map.mpr
          ⟨(tfg.ring.getD nextIdx [], skWord), hpairMem, ?_⟩)
        have hkiTfg := hkiEq
        rw [hselTfg] at hkiTfg
        rw [htb, F.smul_encode, ← hskEq, hkiTfg]
      rw [List.contains_iff_mem.mpr hkiIn] at hnot
      exact absurd hnot.symm Bool.false_ne_true

private theorem lsag_fork_cNext_eq (d : F.Desc) {m Q_fork : ℕ} (hWord : List Bool)
    (ansVec : Fin Q_fork → BitString m) (tbl0 verTbl : List WordLSAGForkEntry)
    (cnt0 verCnt : ℕ) (sigs : List WordLSAGForge) (fg : WordLSAGForge)
    (queries : List (List Bool)) (j : Fin Q_fork)
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) verTbl verCnt)
    (hverOk : (F.lsagVerifyListDet d m hWord
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) tbl0 cnt0 sigs).ok = true)
    (hverTbl : (F.lsagVerifyListDet d m hWord
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) tbl0 cnt0 sigs).table = verTbl)
    (hfg : fg ∈ sigs) (hlen : cnt0 + lsagTotalVerifyLen sigs ≤ Q_fork)
    (hpos : 0 < fg.ring.length)
    (hmax : ((F.lsagWalkTags verTbl d m hWord fg).1.getD
      (lsagArgmaxTag (F.lsagWalkTags verTbl d m hWord fg).1) 0) = j.val + 1) :
    (F.lsagWalkTags verTbl d m hWord fg).2.getD
      ((lsagArgmaxTag (F.lsagWalkTags verTbl d m hWord fg).1 + 1) % fg.ring.length) [] =
      List.ofFn (ansVec j) := by
  obtain ⟨_, htl, _, hwalk⟩ := F.lsagVerifyListDet_mem_spec d m hWord _ sigs tbl0 cnt0
    (by simpa [List.length_ofFn] using hlen) hverOk hfg
  simp only [hverTbl] at htl hwalk
  have hklt : lsagArgmaxTag (F.lsagWalkTags verTbl d m hWord fg).1 < fg.ring.length :=
    htl ▸ lsagArgmaxTag_lt (by simpa [htl] using hpos)
  obtain ⟨eMax, heMaxF, heMaxTag, heMaxNext⟩ := hwalk _ hklt
  have htagPos : 0 < eMax.tag := by rw [← heMaxTag, hmax]; exact Nat.succ_pos _
  have hans := (hspec.2.2 eMax (List.mem_of_find?_eq_some heMaxF) htagPos).2.2.2
  have heqTag : eMax.tag - 1 = j.val := by rw [← heMaxTag, hmax, Nat.add_sub_cancel]
  rw [heqTag, List.getElem?_ofFn, dite_eq_left j.isLt] at hans
  rw [← Option.some.inj hans] at heMaxNext
  rw [heMaxNext, List.take_of_length_le (by simp)]

private theorem lsag_fork_pt_of_run (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify Q_fork : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ans : Fin Q_fork → BitString m) (j : Fin Q_fork)
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hq : Q_adv + maxVerify ≤ Q_fork)
    (hout : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s)
      (List.ofFn ans)).1.1 = some j.val) :
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    let det := F.lsagSeedDetRun M n maxVerify s ans
    let sel := F.lsagSelectTarget isLink ctx det.1 det.2
    let ver := F.lsagVerifyListDet ctx.desc m ctx.tagBase (List.ofFn fun i => List.ofFn (ans i))
      det.2.table det.2.hashCount sel.verifySigs
    let wc := F.lsagWalkTags ver.table ctx.desc m ctx.tagBase sel.target
    let nextIdx := (s.kStarGuess + 1) % sel.target.ring.length
    ∃ e : WordLSAGForkEntry,
      sel.preOk = true ∧ 0 < sel.target.ring.length ∧
      F.lsagVerifyFormat ctx.desc m ctx.tagBase sel.target.ring sel.target.sig = true ∧
      wc.2.getD nextIdx [] = List.ofFn (ans j) ∧
      e.point = F.lsagStepPt ctx.desc ctx.tagBase sel.target (List.ofFn (ans j)) nextIdx ∧
      (OracleComp.runWithAnswers (fun _ : Fin m => false)
        (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s)
        (List.ofFn ans)).2[s.qNextGuess]? = some e.point := by
  have hp := (F.lsagTypedForkProg_runWithAnswers isLink M n m ringSize Q_adv maxVerify Q_fork
    s ans hadv hq).1 j.val hout
  set ctx := F.lsagTypedSeedCtx n maxVerify s
  set det := F.lsagSeedDetRun M n maxVerify s ans
  set sel := F.lsagSelectTarget isLink ctx det.1 det.2
  set ver := F.lsagVerifyListDet ctx.desc m ctx.tagBase _ det.2.table det.2.hashCount sel.verifySigs
  have hcnt : det.2.hashCount ≤ Q_adv := F.lsag_fork_detRun_hashCnt_le M n maxVerify s ans hadv
    (by omega)
  have hmv : lsagTotalVerifyLen sel.verifySigs ≤ maxVerify := hp.totalVerify_le
  obtain ⟨hfmt, _, _, hwalk⟩ := F.lsagVerifyListDet_mem_spec ctx.desc m ctx.tagBase _ sel.verifySigs
    det.2.table det.2.hashCount (by simp [List.length_ofFn]; omega) hp.ver_ok
    (F.lsagSelectTarget_mem _ _ _ _ hp.preOk)
  have hc := F.lsag_fork_cNext_eq ctx.desc ctx.tagBase ans det.2.table ver.table det.2.hashCount
    ver.count sel.verifySigs sel.target _ j hp.tableSpec hp.ver_ok rfl
    (F.lsagSelectTarget_mem _ _ _ _ hp.preOk) (by omega) hp.ring_pos hp.maxTag_eq
  have hk := hp.kStar_eq
  have hqnPos := hp.qNext_pos
  have hqnG := hp.qNext_eq
  dsimp only [ver, sel, det, ctx, lsagTypedSeedCtx] at hc hk hqnPos hqnG
  rw [hk] at hc hqnPos hqnG
  obtain ⟨e, heF, heTag, _⟩ := hwalk ((s.kStarGuess + 1) % sel.target.ring.length)
    (Nat.mod_lt _ hp.ring_pos)
  have hqIdx := (hp.tableSpec.2.2 e (List.mem_of_find?_eq_some heF) (heTag ▸ hqnPos)).2.2.1
  dsimp only [ver, sel, det, ctx, lsagTypedSeedCtx] at heTag
  rw [← heTag, hqnG] at hqIdx
  have hfind := List.find?_some heF
  simp only [beq_iff_eq] at hfind
  refine ⟨e, hp.preOk, hp.ring_pos, hfmt, hc, ?_, hqIdx⟩
  rw [hfind]
  dsimp only [ver, sel, det, ctx, lsagTypedSeedCtx]
  rw [hc]

private theorem lsag_fork_pt_eq_of_take (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify Q_fork : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ans1 ans2 : Fin Q_fork → BitString m) (j : Fin Q_fork)
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hq : Q_adv + maxVerify ≤ Q_fork)
    (hout1 : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s) (List.ofFn ans1)).1.1 =
      some j.val)
    (hout2 : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s) (List.ofFn ans2)).1.1 =
      some j.val)
    (htake : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s)
      (List.ofFn ans1)).2.take (j.val + 1) =
      (OracleComp.runWithAnswers (fun _ : Fin m => false)
        (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s)
        (List.ofFn ans2)).2.take (j.val + 1)) :
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    let det1 := F.lsagSeedDetRun M n maxVerify s ans1
    let det2 := F.lsagSeedDetRun M n maxVerify s ans2
    let sel1 := F.lsagSelectTarget isLink ctx det1.1 det1.2
    let sel2 := F.lsagSelectTarget isLink ctx det2.1 det2.2
    let ver1 := F.lsagVerifyListDet ctx.desc m ctx.tagBase (List.ofFn fun i => List.ofFn (ans1 i))
      det1.2.table det1.2.hashCount sel1.verifySigs
    let ver2 := F.lsagVerifyListDet ctx.desc m ctx.tagBase (List.ofFn fun i => List.ofFn (ans2 i))
      det2.2.table det2.2.hashCount sel2.verifySigs
    let nextIdx1 := (s.kStarGuess + 1) % sel1.target.ring.length
    let nextIdx2 := (s.kStarGuess + 1) % sel2.target.ring.length
    sel1.preOk = true ∧ 0 < sel1.target.ring.length ∧
      F.lsagVerifyFormat ctx.desc m ctx.tagBase sel1.target.ring sel1.target.sig = true ∧
      (F.lsagWalkTags ver1.table ctx.desc m ctx.tagBase sel1.target).2.getD nextIdx1 [] =
        List.ofFn (ans1 j) ∧
      (F.lsagWalkTags ver2.table ctx.desc m ctx.tagBase sel2.target).2.getD nextIdx2 [] =
        List.ofFn (ans2 j) ∧
      sel1.target.ring = sel2.target.ring ∧
      sel1.target.sig.keyImage = sel2.target.sig.keyImage ∧
      F.lsagStepCommitWord ctx.desc ctx.tagBase sel1.target.sig.keyImage
        (sel1.target.ring.getD nextIdx1 []) (sel1.target.sig.resp.getD nextIdx1 [])
        (List.ofFn (ans1 j)) =
      F.lsagStepCommitWord ctx.desc ctx.tagBase sel2.target.sig.keyImage
        (sel2.target.ring.getD nextIdx2 []) (sel2.target.sig.resp.getD nextIdx2 [])
        (List.ofFn (ans2 j)) := by
  have hp1 := (F.lsagTypedForkProg_runWithAnswers isLink M n m ringSize Q_adv maxVerify Q_fork
    s ans1 hadv hq).1 j.val hout1
  have hqnPos := hp1.qNext_pos
  have hqnEq := hp1.qNext_eq
  have hqnLe := hp1.qNext_le
  dsimp only [lsagTypedSeedCtx] at hqnPos hqnEq hqnLe
  obtain ⟨e1, hsel1, hring1, hfmt1, hc1, hePt1, hq1⟩ := F.lsag_fork_pt_of_run isLink M n m
    ringSize Q_adv maxVerify Q_fork s ans1 j hadv hq hout1
  obtain ⟨e2, _, _, _, hc2, hePt2, hq2⟩ := F.lsag_fork_pt_of_run isLink M n m
    ringSize Q_adv maxVerify Q_fork s ans2 j hadv hq hout2
  have hltTake : s.qNextGuess < j.val + 1 := by omega
  have hptEq : e1.point = e2.point := by
    rw [← List.getElem?_take_of_lt (l := _) hltTake, htake,
      List.getElem?_take_of_lt (l := _) hltTake] at hq1
    exact Option.some.inj (hq1.symm.trans hq2)
  rw [hePt1, hePt2, lsagStepPt, lsagStepPt, lsagHashPointWord, lsagHashPointWord] at hptEq
  have hinj := encWordLSAGHashQuery.injective hptEq
  exact ⟨hsel1, hring1, hfmt1, hc1, hc2, congrArg WordLSAGHashQuery.ring hinj,
    congrArg WordLSAGHashQuery.keyImage hinj,
    Prod.ext (congrArg WordLSAGHashQuery.lhs hinj) (congrArg WordLSAGHashQuery.rhs hinj)⟩

private theorem lsag_fork_witness_extract (isLink : Bool) {m ringSize Q_adv : ℕ}
    (s : LSAGTypedSeed F m ringSize Q_adv) {n maxVerify : ℕ}
    (hmOrd : 2 ^ m ≤ F.order s.desc) (rawOut : List Bool) (st : WordLSAGForkState) :
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    let sel := F.lsagSelectTarget isLink ctx rawOut st
    let nextIdx := (s.kStarGuess + 1) % sel.target.ring.length
    sel.preOk = true →
    F.lsagVerifyFormat s.desc m ctx.tagBase sel.target.ring sel.target.sig = true →
    0 < sel.target.ring.length →
    ∀ (c1 c2 : List Bool), c1.length = m → c2.length = m → c1 ≠ c2 →
    ∀ (s1 s2 : List Bool),
      F.lsagStepCommitWord s.desc ctx.tagBase sel.target.sig.keyImage
        (sel.target.ring.getD nextIdx []) s1 c1 =
      F.lsagStepCommitWord s.desc ctx.tagBase sel.target.sig.keyImage
        (sel.target.ring.getD nextIdx []) s2 c2 →
    ∃ i₀ : Fin ringSize,
      (PrimeOrderGroupFamily.extractNat (F.order s.desc)
        (ofBits c1) (ofBits s2) (ofBits c2) (ofBits s1) : ZMod (F.order s.desc)) = s.sks i₀ := by
  intro ctx sel nextIdx hsel hfmt hringPos c1 c2 hc1 hc2 hne s1 s2 hcommitEq
  have hnextLt : nextIdx < sel.target.ring.length := Nat.mod_lt _ hringPos
  simp only [lsagVerifyFormat, Bool.and_eq_true, List.all_eq_true] at hfmt
  obtain ⟨⟨⟨⟨_, hkiElem⟩, _⟩, hringElem⟩, _⟩ := hfmt
  have hpkWord : F.isElem (s.desc, sel.target.ring.getD nextIdx []) = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnextLt]
    exact hringElem _ (List.getElem_mem hnextLt)
  obtain ⟨pkElem, _, hpkEnc⟩ := F.exists_decode_eq_some_of_isElem hpkWord
  obtain ⟨IElem, _, hkiEnc⟩ := F.exists_decode_eq_some_of_isElem hkiElem
  have htb : ctx.tagBase = F.encode ctx.desc (ctx.beta • F.generator ctx.desc) := by
    change F.encode s.desc (s.beta • F.generator s.desc) =
      F.encode s.desc (s.beta.val • F.generator s.desc)
    rw [← Nat.cast_smul_eq_nsmul (ZMod (F.order s.desc)), ZMod.natCast_zmod_val]
  have htbS : ctx.tagBase = F.encode s.desc (s.beta.val • F.generator s.desc) := htb
  obtain ⟨hskPk, hskKi⟩ := F.lsag_extractNat_from_eq s.desc hmOrd (s.beta.val • F.generator s.desc)
    pkElem IElem c1 c2 s1 s2 hc1 hc2 hne (by simpa only [htbS, hpkEnc, hkiEnc] using hcommitEq)
  have hmemPk := F.lsag_pkTarget_mem_pkList_of_sel isLink ctx rawOut st hsel htb hnextLt
    (by
      change F.encode s.desc
        ((PrimeOrderGroupFamily.extractNat (F.order s.desc) (ofBits c1) (ofBits s2)
          (ofBits c2) (ofBits s1) : ZMod (F.order s.desc)) • F.generator s.desc) =
        sel.target.ring.getD nextIdx []
      rw [hskPk, hpkEnc])
    (by
      change F.encode s.desc
        ((PrimeOrderGroupFamily.extractNat (F.order s.desc) (ofBits c1) (ofBits s2)
          (ofBits c2) (ofBits s1) : ZMod (F.order s.desc)) • (s.beta.val • F.generator s.desc)) =
        sel.target.sig.keyImage
      rw [hskKi, hkiEnc])
  obtain ⟨i₀, hi₀⟩ := List.mem_ofFn.mp (by simpa [ctx, lsagTypedSeedCtx] using hmemPk)
  have hpkEnc' : F.encode s.desc pkElem = sel.target.ring.getD nextIdx [] := hpkEnc
  rw [List.getD_eq_getElem?_getD] at hpkEnc'
  dsimp only [sel, nextIdx, ctx, lsagTypedSeedCtx] at hpkEnc' hi₀
  exact ⟨i₀, F.smul_generator_injective s.desc (F.encode_injective s.desc
    (by dsimp only; rw [hskPk, hpkEnc', ← hi₀]))⟩

private theorem lsagForkProg_onTapes_spec (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv Q_fork : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ans1 ans2 : Fin Q_fork → BitString m)
    {j : Fin Q_fork} {idx1 idx2 : Option ℕ} {f1 f2 : WordLSAGForkOut} {q1 q2 : List (List Bool)}
    (hon : Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
        (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv))
      s ans1 ans2 = some (j, ((idx1, f1), q1), ((idx2, f2), q2))) :
    let prog := F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv s
    let rw1 := OracleComp.runWithAnswers (fun _ : Fin m => false) prog (List.ofFn ans1)
    let rw2 := OracleComp.runWithAnswers (fun _ : Fin m => false) prog
      (List.ofFn (Probability.Forking.splice j ans1 ans2))
    rw1.1.1 = some j.val ∧ rw2.1.1 = some j.val ∧ f1 = rw1.1.2 ∧ f2 = rw2.1.2 ∧
      ans1 j ≠ ans2 j ∧ rw1.2.take (j.val + 1) = rw2.2.take (j.val + 1) := by
  intro prog rw1 rw2
  dsimp only [Probability.Forking.onTapes, OracleComp.forkingAlgorithm] at hon
  cases h1 : OracleComp.validIndex Q_fork rw1.2.length (OracleComp.forkNamedPosition rw1) with
  | none =>
    dsimp only [rw1, prog] at h1
    rw [h1] at hon
    simp at hon
  | some j1 =>
    dsimp only [rw1, prog] at h1
    rw [h1] at hon
    dsimp only at hon
    split_ifs at hon with hcond
    rcases Option.some.inj hon with hprod
    have hj1 : j1 = j := congrArg Prod.fst hprod
    subst hj1
    have hout1 : ((idx1, f1), q1) = rw1 := (congrArg (Prod.fst ∘ Prod.snd) hprod).symm
    have hout2 : ((idx2, f2), q2) = rw2 := (congrArg (Prod.snd ∘ Prod.snd) hprod).symm
    refine ⟨(OracleComp.validIndex_eq_some h1).1,
      (OracleComp.validIndex_eq_some hcond.1).1,
      congrArg (fun p => p.1.2) hout1, congrArg (fun p => p.1.2) hout2, hcond.2,
      OracleComp.take_runWithAnswers _ prog ?_⟩
    rw [Probability.Forking.ofFn_splice,
      List.take_append_of_le_length (by simp [Nat.le_of_lt j1.isLt]),
      List.take_take, Nat.min_self]

/-- Pointwise `onTapes` discrete-logarithm extraction for a fixed seed `s`. -/
theorem lsag_extractNat_of_onTapes (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv Q_fork : ℕ) (hq : Q_adv + Q_adv ≤ Q_fork)
    (s : LSAGTypedSeed F m ringSize Q_adv) (hmOrd : 2 ^ m ≤ F.order s.desc)
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n Q_adv s) s.tape).IsQueryBounded Q_adv)
    (ans1 ans2 : Fin Q_fork → BitString m)
    (j : Fin Q_fork) {idx1 idx2 : Option ℕ} {f1 f2 : WordLSAGForkOut} {q1 q2 : List (List Bool)}
    (hon : Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
        (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv))
      s ans1 ans2 = some (j, ((idx1, f1), q1), ((idx2, f2), q2))) :
    ∃ i₀ : Fin ringSize,
      (ofBits (F.lsagForkOutput s.desc f1 f2) : ZMod (F.order s.desc)) = s.sks i₀ := by
  let ans2' := Probability.Forking.splice j ans1 ans2
  obtain ⟨ho1, ho2, hf1, hf2, hne, htake⟩ :=
    F.lsagForkProg_onTapes_spec isLink M n m ringSize Q_adv Q_fork s ans1 ans2 hon
  have hne' : ans1 j ≠ ans2' j := by simpa [ans2', Probability.Forking.splice] using hne
  have hp1d := (F.lsagTypedForkProg_runWithAnswers isLink M n m ringSize Q_adv Q_adv Q_fork
    s ans1 hadv hq).1 j.val ho1
  have hp2d := (F.lsagTypedForkProg_runWithAnswers isLink M n m ringSize Q_adv Q_adv Q_fork
    s ans2' hadv hq).1 j.val ho2
  obtain ⟨hsel1, hringPos1, hfmt, hc1, hc2, hringEq, hkiEq, hcommitEq⟩ :=
    F.lsag_fork_pt_eq_of_take isLink M n m ringSize Q_adv Q_adv Q_fork s ans1 ans2' j
      hadv hq ho1 ho2 htake
  set ctx := F.lsagTypedSeedCtx n Q_adv s
  set det1 := F.lsagSeedDetRun M n Q_adv s ans1
  set det2 := F.lsagSeedDetRun M n Q_adv s ans2'
  set fg1 := (F.lsagSelectTarget isLink ctx det1.1 det1.2).target
  set fg2 := (F.lsagSelectTarget isLink ctx det2.1 det2.2).target
  have hcm : F.lsagStepCommitWord s.desc ctx.tagBase fg1.sig.keyImage
      (fg1.ring.getD ((s.kStarGuess + 1) % fg1.ring.length) [])
      (fg1.sig.resp.getD ((s.kStarGuess + 1) % fg1.ring.length) []) (List.ofFn (ans1 j)) =
      F.lsagStepCommitWord s.desc ctx.tagBase fg1.sig.keyImage
      (fg1.ring.getD ((s.kStarGuess + 1) % fg1.ring.length) [])
      (fg2.sig.resp.getD ((s.kStarGuess + 1) % fg1.ring.length) []) (List.ofFn (ans2' j)) := by
    dsimp only [ctx] at hcommitEq ⊢
    rw [← hringEq, ← hkiEq] at hcommitEq
    exact hcommitEq
  obtain ⟨i₀, hi₀Eq⟩ := F.lsag_fork_witness_extract isLink s hmOrd det1.1 det1.2 hsel1 hfmt
    hringPos1 (List.ofFn (ans1 j)) (List.ofFn (ans2' j)) (by simp) (by simp)
    (fun h => hne' (List.ofFn_injective h))
    (fg1.sig.resp.getD ((s.kStarGuess + 1) % fg1.ring.length) [])
    (fg2.sig.resp.getD ((s.kStarGuess + 1) % fg1.ring.length) []) hcm
  refine ⟨i₀, ?_⟩
  rw [hf1, hf2, hp1d.out_eq, hp2d.out_eq]
  dsimp only [lsagForkOutput]
  rw [hp1d.kStar_eq, hp2d.kStar_eq, show ctx.kStarGuess = s.kStarGuess from rfl]
  dsimp only [fg1, fg2] at hc1 hc2 hringEq hi₀Eq ⊢
  rw [hc1, hc2, hringEq]
  rw [hringEq] at hi₀Eq
  split_ifs with hif
  · rw [_root_.Turing.MultiTapeTM.ofBits_bits]
    exact hi₀Eq
  · exact absurd ⟨Nat.succ_pos _, rfl, fun h => hne' (List.ofFn_injective h)⟩ hif

/-! ### Ideal-bank replay equivalence and verification correspondence -/

private theorem lsagTypedForkStep_bank_eq_idealRO (ctx : WordLSAGForkContext F)
    {m ringMax : ℕ} (beta : ZMod (F.order ctx.desc)) (hbeta : ctx.beta = beta.val)
    (q : Bool × List Bool) (st : WordLSAGForkState)
    (hq : q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax) :
    (F.lsagIdealSignBankPMF ctx.desc m ringMax).bind (fun y =>
      (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        ((F.lsagTypedForkStepWithBank ctx y m q).run st)).map
          (fun r => (r.1, lsagForkEraseState r.2))) =
    F.lsagIdealROHandler ctx.desc m ctx.tagBase ctx.pkList beta q (lsagForkEraseState st) := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagTypedForkStepWithBank, lsagIdealROHandler, StateT.run]
    simp only [Bool.false_eq_true, ↓reduceIte]
    set req := decoderWordLSAGSignReq.decode word
    split_ifs with hpre hpk
    · have hpos : 0 < req.ring.length := by
        cases hr : req.ring with
        | nil => simp [lsagSignPrecheck, hr] at hpre
        | cons _ _ => exact Nat.succ_pos _
      have hb := F.lsagIdealSignBank_eq_lsagSignIdeal ctx.desc m ringMax ctx.tagBase
        (F.smul (ctx.desc, beta.val, req.ring.getD req.signerIdx [])) req.ring req.msg st.table
        hpos (hq rfl)
      have hb' := congrArg (PMF.map fun r => (r.1, LSAGOracleState.mk r.2
        ((req.ring, req.msg) :: st.signedPairs)
        (req.ring.getD req.signerIdx [] :: st.signedHonestKeys))) hb
      simp_rw [← PMF.bind_pure_comp] at hb'
      simpa only [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map,
        PMF.monad_bind_eq_bind, PMF.map_comp, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def, lsagForkEraseState, hbeta] using hb'
    · simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.bind_const,
        lsagForkEraseState]
    · simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.bind_const,
        lsagForkEraseState]
  · dsimp only [lsagTypedForkStepWithBank, lsagIdealROHandler, StateT.run, lsagHashStep,
      lsagForkEraseState]
    simp only [↓reduceIte]
    rw [lookup_eraseTags]
    cases st.table.find? (fun e => e.point == word) with
    | some e =>
      simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.bind_const]
    | none =>
      rw [PMF.bind_const]
      simp only [Option.map_none, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
        PMF.map_bind, PMF.pure_map]
      rfl

private def lsagMixBanks {Q_adv : ℕ} (u : ℕ)
    (pref v : Fin Q_adv → WordLSAGSignBank) : Fin Q_adv → WordLSAGSignBank :=
  fun i => if i.val < u then pref i else v i

private theorem lsagMixBanks_update {Q_adv u : ℕ} (hu : u < Q_adv)
    (pref v : Fin Q_adv → WordLSAGSignBank) (y : WordLSAGSignBank) :
    lsagMixBanks u pref (Function.update v ⟨u, hu⟩ y) =
      lsagMixBanks (u + 1) (Function.update pref ⟨u, hu⟩ y) v := by
  funext i
  by_cases hlt : i.val < u
  · have hne : i ≠ ⟨u, hu⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
    simp [lsagMixBanks, hlt, Nat.lt_succ_of_lt hlt, Function.update_of_ne hne]
  · by_cases heq : i.val = u
    · have hi : i = ⟨u, hu⟩ := Fin.ext heq; subst hi; simp [lsagMixBanks]
    · have hgt : u + 1 ≤ i.val := by omega
      have hne : i ≠ ⟨u, hu⟩ := fun h => heq (congrArg Fin.val h)
      simp [lsagMixBanks, hlt, Nat.not_lt_of_ge hgt, Function.update_of_ne hne]

private theorem lsagTypedForkStepWithBank_used (ctx : WordLSAGForkContext F) (y : WordLSAGSignBank)
    (m : ℕ) (q : Bool × List Bool) (st : WordLSAGForkState) (ans : List Bool)
    (st' : WordLSAGForkState)
    (hmem : (ans, st') ∈ (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
      ((F.lsagTypedForkStepWithBank ctx y m q).run st)).support) :
    st'.used = st.used + 1 := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagTypedForkStepWithBank, StateT.run] at hmem
    simp only [Bool.false_eq_true, ↓reduceIte] at hmem
    split_ifs at hmem <;>
      simp only [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem <;>
      cases hmem.2 <;> rfl
  · dsimp only [lsagTypedForkStepWithBank, StateT.run] at hmem
    simp only [↓reduceIte] at hmem
    cases hlu : st.table.find? (fun e => e.point == word) with
    | some e =>
      rw [hlu] at hmem
      simp only [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      cases hmem.2
      rfl
    | none =>
      rw [hlu] at hmem
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, _, _, rfl⟩
      rfl

private theorem lsag_idealRO_eq_bankReplay_aux
    (ctx : WordLSAGForkContext F) {m ringMax Q_adv : ℕ} (beta : ZMod (F.order ctx.desc))
    (hbeta : ctx.beta = beta.val)
    {prog : OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)} {N : ℕ}
    (hd : prog.IsQueryBounded N)
    (hq : prog.QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)) :
    ∀ (st : WordLSAGForkState) (pref : Fin Q_adv → WordLSAGSignBank), st.used + N ≤ Q_adv →
      ((PMF.iid (F.lsagIdealSignBankPMF ctx.desc m ringMax) Q_adv).bind fun v =>
        ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          ((OracleComp.interpret
            (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
            (F.lsagTypedForkStep ctx (List.ofFn (lsagMixBanks st.used pref v)) m)
            prog).run st)).map (Prod.map id lsagForkEraseState))) =
      ProbOracleComp.runWith
        (F.lsagIdealROHandler ctx.desc m ctx.tagBase ctx.pkList beta)
        (OracleComp.interpret (fun q => ProbOracleComp.query q) prog)
        (lsagForkEraseState st) := by
  induction hd with
  | pure x N =>
    intro st pref _
    simp [ProbOracleComp.runWith_pure, OracleComp.interpret_pure, StateT.run_pure,
      PMF.pure_map, PMF.bind_const]
  | liftBind req cont N _ ih =>
    intro st pref hle
    obtain ⟨hreq, hcontQ⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
    have hu' : st.used < Q_adv := by omega
    conv_lhs =>
      rw [← PMF.iid_bind_update (F.lsagIdealSignBankPMF ctx.desc m ringMax) ⟨st.used, hu'⟩]
      simp only [PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_comm]
    have hbody : ∀ y : WordLSAGSignBank,
        ((PMF.iid (F.lsagIdealSignBankPMF ctx.desc m ringMax) Q_adv).bind fun v =>
          ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
            ((OracleComp.interpret
              (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
              (F.lsagTypedForkStep ctx (List.ofFn (lsagMixBanks st.used pref
                (Function.update v ⟨st.used, hu'⟩ y))) m)
              (OracleComp.query (spec := fun _ : Bool × List Bool => List Bool) req >>= cont)).run
                st)).map (Prod.map id lsagForkEraseState))) =
        ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          ((F.lsagTypedForkStepWithBank ctx y m req).run st)).map
            (fun r => (r.1, lsagForkEraseState r.2))).bind fun r =>
          ProbOracleComp.runWith (F.lsagIdealROHandler ctx.desc m ctx.tagBase ctx.pkList beta)
            (OracleComp.interpret (fun q => ProbOracleComp.query q) (cont r.1)) r.2 := by
      intro y
      have hstep : ∀ v : Fin Q_adv → WordLSAGSignBank,
          (F.lsagTypedForkStep ctx (List.ofFn (lsagMixBanks st.used pref
            (Function.update v ⟨st.used, hu'⟩ y))) m req).run st =
          (F.lsagTypedForkStepWithBank ctx y m req).run st := fun v => by
        dsimp only [lsagTypedForkStep, StateT.run]
        have hget : (List.ofFn (lsagMixBanks st.used pref
            (Function.update v ⟨st.used, hu'⟩ y))).getD st.used ⟨[], []⟩ = y := by
          simp [List.getD_eq_getElem?_getD, hu', lsagMixBanks]
        rw [hget]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        PMF.monad_bind_eq_bind, PMF.map_bind]
      simp_rw [hstep, lsagMixBanks_update hu' pref _ y]
      rw [PMF.bind_comm, PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      have hsu := F.lsagTypedForkStepWithBank_used ctx y m req st r.1 r.2 hr
      rw [← hsu]
      exact ih r.1 (hcontQ r.1) r.2 (Function.update pref ⟨st.used, hu'⟩ y) (by omega)
    simp_rw [hbody, ← PMF.bind_bind]
    rw [F.lsagTypedForkStep_bank_eq_idealRO ctx beta hbeta req st hreq, OracleComp.interpret_bind,
      OracleComp.interpret_query, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]

/-- Interpreting `prog` under pre-sampled i.i.d. `lsagIdealSignBankPMF` banks and erasing fork
tags equals running `prog` under `lsagIdealROHandler`. -/
theorem lsag_idealRO_eq_bankReplay (ctx : WordLSAGForkContext F) {m ringMax Q_adv : ℕ}
    (beta : ZMod (F.order ctx.desc)) (hbeta : ctx.beta = beta.val)
    {prog : OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)}
    (hd : prog.IsQueryBounded Q_adv)
    (hq : prog.QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)) :
    ((PMF.iid (F.lsagIdealSignBankPMF ctx.desc m ringMax) Q_adv).bind fun v =>
      ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        ((OracleComp.interpret
          (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
          (F.lsagTypedForkStep ctx (List.ofFn v) m) prog).run ⟨[], [], [], 0, 0, 0⟩)).map
            (Prod.map id lsagForkEraseState))) =
      ProbOracleComp.runWith
        (F.lsagIdealROHandler ctx.desc m ctx.tagBase ctx.pkList beta)
        (OracleComp.interpret (fun q => ProbOracleComp.query q) prog) {} := by
  have h := F.lsag_idealRO_eq_bankReplay_aux (m := m) (Q_adv := Q_adv) ctx beta hbeta hd hq
    ⟨[], [], [], 0, 0, 0⟩ (fun _ => ⟨[], []⟩) (by simp)
  have hmix : lsagMixBanks 0 (fun _ : Fin Q_adv => (⟨[], []⟩ : WordLSAGSignBank)) = id :=
    funext fun v => funext fun i => by simp [lsagMixBanks]
  rw [hmix] at h
  simpa [lsagForkEraseState] using h

private theorem lsagTypedVerifyStep_interpret_eq (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (fg : WordLSAGForge) (acc : LSAGVerifyAcc) (t : ℕ) :
    (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
      (F.lsagTypedVerifyStep d m hWord fg acc t)).map
        (fun a => ((t + 1, a.curC), a.tbl.map fun e => (e.point, e.ans))) =
    ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagVerifyStep d m hWord fg.ring fg.msg fg.sig (t, acc.curC))
      (acc.tbl.map fun e => (e.point, e.ans)) := by
  dsimp only [lsagTypedVerifyStep, lsagVerifyStep, lsagHashStep, lsagStepPt]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure]
  rw [lookup_eraseTags]
  cases acc.tbl.find? (fun e => e.point == lsagHashPointWord fg.ring fg.sig.keyImage fg.msg
      (F.lsagStepCommitWord d hWord fg.sig.keyImage (fg.ring.getD t []) (fg.sig.resp.getD t [])
        acc.curC).1
      (F.lsagStepCommitWord d hWord fg.sig.keyImage (fg.ring.getD t []) (fg.sig.resp.getD t [])
        acc.curC).2) with
  | some e =>
    simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.pure_bind]
  | none =>
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map,
      Option.map_none, PMF.bind_map]
    rfl

private theorem lsagTypedVerifyFold_interpret_eq (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (fg : WordLSAGForge) :
    ∀ (k : ℕ) (cur0 : List Bool) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ),
      (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        ((List.range k).foldlM (F.lsagTypedVerifyStep d m hWord fg)
          ⟨cur0, tbl0, cnt0⟩)).map
          (fun a => ((k, a.curC), a.tbl.map fun e => (e.point, e.ans))) =
      ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (OracleComp.iterate k (F.lsagVerifyStep d m hWord fg.ring fg.msg fg.sig) (0, cur0))
        (tbl0.map fun e => (e.point, e.ans)) := by
  intro k
  induction k with
  | zero =>
    intro cur0 tbl0 cnt0
    simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, OracleComp.interpret_pure,
      PMF.pure_map]
  | succ k ih =>
    intro cur0 tbl0 cnt0
    simp only [List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure,
      OracleComp.iterate_succ, OracleComp.interpret_bind, ProbOracleComp.runWith_bind,
      PMF.monad_bind_eq_bind, PMF.map_bind, ← ih cur0 tbl0 cnt0, PMF.bind_map, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun a =>
      F.lsagTypedVerifyStep_interpret_eq d m hWord fg a k)

private theorem lsagTypedVerifyOne_interpret_eq (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (st : LSAGVerifyRes) (fg : WordLSAGForge) :
    (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
      (F.lsagTypedVerifyOne d m hWord st fg)).map
        (fun r => (r.ok, r.table.map fun e => (e.point, e.ans))) =
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
      (st.table.map fun e => (e.point, e.ans))).map (fun r => (st.ok && r.1, r.2)) := by
  dsimp only [lsagTypedVerifyOne, lsagVerifyWord]
  split_ifs
  · have hfold := F.lsagTypedVerifyFold_interpret_eq d m hWord fg fg.ring.length fg.sig.c0
      st.table st.count
    have hmap := congrArg
      (PMF.map fun r : (ℕ × List Bool) × _ => (st.ok && (r.1.2 == fg.sig.c0), r.2)) hfold
    simp only [PMF.map_comp, Function.comp_def] at hmap
    rw [← PMF.bind_pure_comp] at hmap
    simpa only [OracleComp.interpret_bind, OracleComp.interpret_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, ProbOracleComp.runWith_map,
      PMF.map_comp, Function.comp_def, Prod.map, id_eq] using hmap
  · simp [OracleComp.interpret_pure, ProbOracleComp.runWith_pure, PMF.pure_map]

/-- Interpreting `lsagTypedVerifyList` under uniform `Hash` answers and erasing tags equals
running `lsagVerifyWord` over the list under `lsagHashStep`. -/
theorem lsagTypedVerifyList_interpret_eq (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (sigs : List WordLSAGForge) :
    ∀ (st : LSAGVerifyRes),
      (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        (sigs.foldlM (F.lsagTypedVerifyOne d m hWord) st)).map
          (fun r => (r.ok, r.table.map fun e => (e.point, e.ans))) =
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (sigs.mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
        (st.table.map fun e => (e.point, e.ans))).map (fun r => (st.ok && r.1.all id, r.2)) := by
  induction sigs with
  | nil =>
    intro st; simp [ProbOracleComp.runWith_pure, OracleComp.interpret_pure, PMF.pure_map]
  | cons fg rest ih =>
    intro st
    simp only [List.foldlM_cons, List.mapM_cons, bind_pure_comp, OracleComp.interpret_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, PMF.map_bind,
      PMF.monad_bind_eq_bind]
    have hlhs :
        (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          (F.lsagTypedVerifyOne d m hWord st fg)).bind (fun r =>
          (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
            (rest.foldlM (F.lsagTypedVerifyOne d m hWord) r)).map
              (fun r2 => (r2.ok, r2.table.map fun e => (e.point, e.ans)))) =
        ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          (F.lsagTypedVerifyOne d m hWord st fg)).map
            (fun r => (r.ok, r.table.map fun e => (e.point, e.ans)))).bind fun p =>
          (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
            (rest.mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig) p.2).map
              (fun r2 => (p.1 && r2.1.all id, r2.2)) := by
      rw [PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun r => ih r)
    rw [hlhs, F.lsagTypedVerifyOne_interpret_eq d m hWord st fg, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun b1 => ?_)
    simp only [Function.comp_def, PMF.map_comp, Prod.map, id_eq, List.all_cons, Bool.and_assoc]

/-! ### Acceptance-to-target selection and saved-coin replay adapter -/

private theorem lsag_exists_unaccounted_of_allUnlinked (ctx : WordLSAGForkContext F)
    (out : WordLSAGLinkOut) (st : LSAGOracleState)
    (hunl : lsagAllUnlinked (out.sigs.map WordLSAGForge.sig) = true)
    (hlt : out.corruptKeys.length + st.signedHonestKeys.dedup.length < out.sigs.length) :
    let knownKI := (out.corruptKeys.map fun p => F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
      (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk))
    (out.sigs.find? fun fg => !knownKI.contains fg.sig.keyImage).isSome = true := by
  classical
  intro knownKI
  by_contra hnone
  have hfn : out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage) = none := by
    cases h : out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage) with
    | none => rfl
    | some _ => rw [h] at hnone; exact False.elim (hnone rfl)
  have hsub : (out.sigs.map fun fg => fg.sig.keyImage).toFinset ⊆ knownKI.toFinset := by
    intro ki hmem
    rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨fg, hfg, rfl⟩
    simpa [List.mem_toFinset, List.contains_iff_mem] using List.find?_eq_none.mp hfn fg hfg
  have hnodup : (out.sigs.map fun fg => fg.sig.keyImage).Nodup := by
    simpa [List.map_map, Function.comp_def] using lsagAllUnlinked_nodup hunl
  have hcard1 : out.sigs.length ≤ knownKI.toFinset.card := by
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnodup, List.length_map] at this
  have hmap : (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)).toFinset.card ≤
      st.signedHonestKeys.dedup.length := by
    have h1 : (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)).toFinset =
        st.signedHonestKeys.toFinset.image (fun pk => F.smul (ctx.desc, ctx.beta, pk)) := by
      ext x; simp
    have h2 : st.signedHonestKeys.toFinset.card = st.signedHonestKeys.dedup.length := by
      simpa [List.toFinset_dedup] using
        List.toFinset_card_of_nodup (List.nodup_dedup st.signedHonestKeys)
    exact h2 ▸ h1 ▸ Finset.card_image_le
  have hcard2 : knownKI.toFinset.card ≤
      out.corruptKeys.length + st.signedHonestKeys.dedup.length := by
    have hU : knownKI.toFinset =
        (out.corruptKeys.map fun p => F.smul (ctx.desc, ofBits p.2, ctx.tagBase)).toFinset ∪
        (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)).toFinset := by
      ext x; simp [knownKI]
    rw [hU]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add ((List.toFinset_card_le _).trans (by simp)) hmap)
  omega

/-- EUF-CMA acceptance implies `lsagSelectTarget false` succeeds on `[fg]`. -/
theorem lsagSelectTarget_of_eufCmaAccept (ctx : WordLSAGForkContext F) (fg : WordLSAGForge)
    (forkSt : WordLSAGForkState)
    (hver : F.lsagVerifyFormat ctx.desc ctx.chalBits ctx.tagBase fg.ring fg.sig = true)
    (hacc : lsagEufCmaAccept ctx.pkList fg (lsagForkEraseState forkSt) true = true) :
    let sel := F.lsagSelectTarget false ctx (encWordLSAGForge fg) forkSt
    sel.preOk = true ∧ sel.verifySigs = [fg] ∧ 0 < sel.target.ring.length := by
  simp only [lsagEufCmaAccept, Bool.true_and, Bool.and_eq_true, lsagForkEraseState] at hacc
  simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte,
    decoderWordLSAGForge.decode_enc fg, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  exact ⟨hacc, trivial, F.lsagVerifyFormat_ring_pos hver⟩

/-- Linkability acceptance implies `lsagSelectTarget true` selects an unaccounted target forgery. -/
theorem lsagSelectTarget_of_linkAccept (ctx : WordLSAGForkContext F) (out : WordLSAGLinkOut)
    (forkSt : WordLSAGForkState)
    (hfmt : ∀ fg ∈ out.sigs,
      F.lsagVerifyFormat ctx.desc ctx.chalBits ctx.tagBase fg.ring fg.sig = true)
    (hacc : F.lsagLinkabilityAccept ctx.desc ctx.pkList out
      (lsagForkEraseState forkSt) (out.sigs.map fun _ => true) = true) :
    let sel := F.lsagSelectTarget true ctx (encWordLSAGLinkOut out) forkSt
    sel.preOk = true ∧ sel.verifySigs = out.sigs ∧ 0 < sel.target.ring.length := by
  simp only [lsagLinkabilityAccept, Bool.and_eq_true, lsagForkEraseState] at hacc
  rcases hacc with ⟨⟨⟨⟨⟨hcor, _⟩, _⟩, hring⟩, hunl⟩, hlt⟩
  have hopt := F.lsag_exists_unaccounted_of_allUnlinked ctx out (lsagForkEraseState forkSt) hunl
    (of_decide_eq_true hlt)
  simp only [lsagSelectTarget, ↓reduceIte, decoderWordLSAGLinkOut.decode_enc out,
    beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  cases hf : out.sigs.find? (fun fg => !((out.corruptKeys.map fun p =>
      F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
      (forkSt.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk))).contains
        fg.sig.keyImage) with
  | none => rw [lsagForkEraseState] at hopt; dsimp only at hopt; rw [hf] at hopt; contradiction
  | some tfg =>
    exact ⟨⟨⟨hcor, hring⟩, rfl⟩, trivial,
      F.lsagVerifyFormat_ring_pos (hfmt tfg (List.mem_of_find?_eq_some hf))⟩

/-- Public-input length guard wrapping an adversary program so it returns a default value on
oversized inputs. -/
@[expose] noncomputable def lsagReplayGuardProg {Out : Type} {encOut : Out ↪ List Bool}
    (decOut : Decoder encOut)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (pubC pubD : ℕ) (x : ℕ × WordLSAGPublicInput F) : FunctionOracleComp Bool Out :=
  if (encProd encUnary (encWordLSAGPublicInput F) x).length ≤ pubC * (x.1 + 1) ^ pubD then
    program x
  else
    pure (decOut.decode [])

/-- Uniform polynomial query-count and ring-length bounds for `lsagReplayGuardProg` from
`IsOraclePPTOn`. -/
theorem lsagReplayGuardProg_query_bounds {Out : Type} {encOut : Out ↪ List Bool}
    (decOut : Decoder encOut)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (hprog : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encOut program)
    (pubC pubD : ℕ) :
    ∃ (Q_real ringMaxReal : ℕ → ℕ),
      ComputableInPolyTime Q_real encUnary encUnary ∧
      ComputableInPolyTime ringMaxReal encUnary encUnary ∧
      ∀ n (d : F.Desc) (hWord : List Bool) (pkList : List (List Bool)),
        (F.lsagReplayGuardProg decOut program pubC pubD
          (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
        (F.lsagReplayGuardProg decOut program pubC pubD
          (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
          (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤
            ringMaxReal n) := by
  obtain ⟨qc, qd, hqb⟩ := hprog.query_bounds
  obtain ⟨dc, dd, hringB⟩ := length_decoderWordLSAGSignReq_ring_le
  let Q_real : ℕ → ℕ := fun n => qc * (pubC * (n + 1) ^ pubD + 1) ^ qd
  let ringMaxReal : ℕ → ℕ := fun n => dc * (Q_real n + 1) ^ dd
  refine ⟨Q_real, ringMaxReal, by dsimp only [Q_real]; fun_prop,
    by dsimp only [ringMaxReal, Q_real]; fun_prop, fun n d hWord pkList => ?_⟩
  dsimp only [lsagReplayGuardProg]
  split_ifs with hlen
  · obtain ⟨h1, h2⟩ := hqb (n, ⟨d, hWord, pkList⟩)
    have hpow : qc * ((encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, hWord, pkList⟩)).length + 1) ^ qd ≤ Q_real n :=
      Nat.mul_le_mul_left qc (Nat.pow_le_pow_left (by omega) qd)
    refine ⟨h1.mono hpow, h2.mono fun req hreq _ => ?_⟩
    exact (hringB req.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left
      (by omega : req.2.length + 1 ≤ Q_real n + 1) dd))
  · exact ⟨OracleComp.IsCostBounded.pure _ _, OracleComp.QueriesSatisfy.pure _⟩

/-- Transfer explicit bounded-input query bounds of `program` to `lsagReplayGuardProg`. -/
theorem lsagReplayGuardProg_query_bounds_of_bounded {Out : Type} {encOut : Out ↪ List Bool}
    (decOut : Decoder encOut)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (pubC pubD : ℕ) (setup : ℕ → PMF F.Desc) (Q_real ringMaxReal : ℕ → ℕ) (n : ℕ)
    (hqb : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, hWord, pkList⟩)).length ≤ pubC * (n + 1) ^ pubD →
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
      (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun q => q.1 = false →
          (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n)) :
    ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (F.lsagReplayGuardProg decOut program pubC pubD
        (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
      (F.lsagReplayGuardProg decOut program pubC pubD
        (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun q => q.1 = false →
          (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n) := by
  intro d hd hWord pkList
  dsimp only [lsagReplayGuardProg]
  split_ifs with hlen
  · exact hqb d hd hWord pkList hlen
  · exact ⟨OracleComp.IsCostBounded.pure _ _, OracleComp.QueriesSatisfy.pure _⟩

/-- Guarding `program` leaves `lsagGenericGameReal` unchanged when all real public inputs satisfy
the polynomial length bound. -/
theorem lsagGenericGameReal_guard_eq {Out Ver : Type} {encOut : Out ↪ List Bool}
    (decOut : Decoder encOut) (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (pubC pubD : ℕ) (n : ℕ)
    (hlen : ∀ d ∈ (setup n).support,
      ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
      ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
        (encProd encUnary (encWordLSAGPublicInput F)
          (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubC * (n + 1) ^ pubD) :
    F.lsagGenericGameReal setup ringSize chalBits program verifyProg accept n =
      F.lsagGenericGameReal setup ringSize chalBits
        (F.lsagReplayGuardProg decOut program pubC pubD) verifyProg accept n := by
  unfold lsagGenericGameReal
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd =>
    Probability.PMF.bind_congr_on_support _ _ _ fun hWord hh =>
    Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
  simp only [lsagReplayGuardProg, hlen d hd hWord hh kp hkp, ↓reduceIte]

private theorem lsagReplayCore_runWith_eq_encOut {Out : Type} {encOut : Out ↪ List Bool}
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (M : LSAGReplayMachine) (ctx : WordLSAGForkContext F)
    (hrun : M.RunsProgram encOut program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩))
    (hlen : (encProd encUnary (encWordLSAGPublicInput F)
      (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)).length ≤
      M.pubC * (ctx.secParam + 1) ^ M.pubD)
    (oracle : Bool × List Bool → StateT LSAGOracleState PMF (List Bool)) :
    (BitString.uniformList (M.stepBudget ctx.secParam)).bind (fun tape =>
      ProbOracleComp.runWith oracle
        (OracleComp.interpret (fun q => ProbOracleComp.query q)
          (F.lsagReplayCore M ctx tape)) {}) =
      ProbOracleComp.runWith oracle
        (encOut <$> program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)) {} := by
  have hck : M.c * ((encProd encUnary (encWordLSAGPublicInput F)
      (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)).length + 1) ^ M.dm ≤
      M.stepBudget ctx.secParam :=
    Nat.mul_le_mul_left M.c (Nat.pow_le_pow_left (by omega) M.dm)
  rw [hrun LSAGOracleState oracle {}, ← BitString.uniformList_take hck, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun tape => ?_)
  rw [← F.lsagSavedReplay_eq_interpret_lift M ctx tape]
  simp only [lsagSavedReplay, hlen, ↓reduceIte, Function.comp_def]

/-- Running `program` in the ideal RO equals sampling a uniform coin tape and running
`lsagReplayCore`, then decoding the raw output word. -/
theorem lsagReplayCore_guard_eq_program {Out : Type} {encOut : Out ↪ List Bool}
    (decOut : Decoder encOut) {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (M : LSAGReplayMachine) (ctx : WordLSAGForkContext F)
    (hrun : M.RunsProgram encOut program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩))
    (hlen : (encProd encUnary (encWordLSAGPublicInput F)
      (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)).length ≤
      M.pubC * (ctx.secParam + 1) ^ M.pubD) :
    ProbOracleComp.runWith
      (F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
        (ctx.beta : ZMod (F.order ctx.desc)))
      (program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)) {} =
      (BitString.uniformList (M.stepBudget ctx.secParam)).bind fun tape =>
        (ProbOracleComp.runWith
          (F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
            (ctx.beta : ZMod (F.order ctx.desc)))
          (OracleComp.interpret (fun q => ProbOracleComp.query q)
            (F.lsagReplayCore M ctx tape)) {}).map (Prod.map decOut.decode id) := by
  set oracle := F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
    (ctx.beta : ZMod (F.order ctx.desc))
  rw [← PMF.map_bind, F.lsagReplayCore_runWith_eq_encOut M ctx hrun hlen oracle,
    ProbOracleComp.runWith_map, PMF.map_comp]
  have hm : Prod.map decOut.decode (id : LSAGOracleState → LSAGOracleState) ∘
      Prod.map encOut id = id := by ext ⟨o, st⟩ <;> simp [decOut.decode_enc]
  rw [hm, PMF.map_id]

/-- Every output in the ideal-RO support of `lsagReplayCore` is a canonical encoding of length at
most `M.stepBudget ctx.secParam`. -/
theorem lsagReplayCore_ideal_support_enc {Out : Type} {encOut : Out ↪ List Bool}
    (decOut : Decoder encOut) {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (M : LSAGReplayMachine) (ctx : WordLSAGForkContext F)
    (hrun : M.RunsProgram encOut program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩))
    (hlen : (encProd encUnary (encWordLSAGPublicInput F)
      (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)).length ≤
      M.pubC * (ctx.secParam + 1) ^ M.pubD)
    (tape : List Bool) (htape : tape ∈ (BitString.uniformList (M.stepBudget ctx.secParam)).support)
    (rawOut : List Bool) (st : LSAGOracleState)
    (hmem : (rawOut, st) ∈ (ProbOracleComp.runWith
      (F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
        (ctx.beta : ZMod (F.order ctx.desc)))
      (OracleComp.interpret (fun q => ProbOracleComp.query q)
        (F.lsagReplayCore M ctx tape)) {}).support) :
    rawOut = encOut (decOut.decode rawOut) ∧ rawOut.length ≤ M.stepBudget ctx.secParam := by
  set fullIn := encProd encUnary (encWordLSAGPublicInput F)
    (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)
  set oracle := F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
    (ctx.beta : ZMod (F.order ctx.desc))
  have hmemAll : (rawOut, st) ∈ (ProbOracleComp.runWith oracle
      (encOut <$> program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)) {}).support :=
    F.lsagReplayCore_runWith_eq_encOut M ctx hrun hlen oracle ▸
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨tape, htape, hmem⟩
  rw [ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hmemAll
  obtain ⟨⟨out, st'⟩, _, heq⟩ := hmemAll
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  refine ⟨congrArg encOut (decOut.decode_enc out).symm, ?_⟩
  have hrunEq : ProbOracleComp.runWith oracle
      (OracleComp.interpret (fun q => ProbOracleComp.query q) (F.lsagReplayCore M ctx tape)) {} =
      (OracleComp.interpret (m := StateT LSAGOracleState PMF) oracle
        (F.lsagReplayCore M ctx tape)).run {} := by
    rw [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret]
    exact congrArg (fun f => (OracleComp.interpret (m := StateT LSAGOracleState PMF) f
      (F.lsagReplayCore M ctx tape)).run {})
      (funext fun q => ProbOracleComp.interpret_query _ _ (q.1, q.2))
  rw [hrunEq] at hmem
  dsimp only [lsagReplayCore] at hmem
  rw [ite_eq_left hlen] at hmem
  exact (M.machine.length_output_runCoins_le (fun op word => OracleComp.query (op, word))
    oracle (tape.take (M.c * (fullIn.length + 1) ^ M.dm)) fullIn (encOut out) {} st' hmem).trans
    ((List.length_take_le _ _).trans
      (Nat.mul_le_mul_left M.c (Nat.pow_le_pow_left (by omega) M.dm)))

/-! ### Guess-independence, two-pass correspondence, and exponent sampling closeness -/

/-- `lsagDetRun` depends only on `(desc, tagBase, pkList, beta)` of `ctx`. -/
theorem lsagDetRun_congr_guess {ctx1 ctx2 : WordLSAGForkContext F}
    (hd : ctx1.desc = ctx2.desc) (ht : ctx1.tagBase = ctx2.tagBase)
    (hp : ctx1.pkList = ctx2.pkList) (hb : ctx1.beta = ctx2.beta)
    (banks : WordLSAGForkBanks) {α : Type}
    (prog : OracleComp (fun _ : Bool × List Bool => List Bool) α) (st : WordLSAGForkState) :
    F.lsagDetRun ctx1 banks prog st = F.lsagDetRun ctx2 banks prog st := by
  have hstep : ∀ req s, F.lsagForkStep ctx1 banks req s = F.lsagForkStep ctx2 banks req s := by
    intro req s
    cases ctx1
    cases ctx2
    dsimp only at hd ht hp hb
    subst hd ht hp hb
    rfl
  induction prog generalizing st with
  | pure a => rfl
  | liftBind q cont ih =>
    simp only [lsagDetRun, hstep]
    exact ih _ _

/-- `lsagSelectTarget` depends only on `(desc, tagBase, pkList, beta)` of `ctx`. -/
theorem lsagSelectTarget_congr_guess (isLink : Bool) {ctx1 ctx2 : WordLSAGForkContext F}
    (hd : ctx1.desc = ctx2.desc) (ht : ctx1.tagBase = ctx2.tagBase)
    (hp : ctx1.pkList = ctx2.pkList) (hb : ctx1.beta = ctx2.beta)
    (rawOut : List Bool) (st : WordLSAGForkState) :
    F.lsagSelectTarget isLink ctx1 rawOut st = F.lsagSelectTarget isLink ctx2 rawOut st := by
  cases ctx1
  cases ctx2
  dsimp only at hd ht hp hb
  subst hd ht hp hb
  rfl

/-- `F.sampleExp n d` is within `1 / 2 ^ n` of `ZMod.val` of a uniform `ZMod (F.order d)`. -/
theorem lsag_closeTo_sampleExp_val (n : ℕ) (d : F.Desc) :
    CloseTo (ProbComp.eval (F.sampleExp n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val) (1 / 2 ^ n : ℝ≥0) := by
  have hlt : ∀ {b : ℕ}, b ∈ (ProbComp.eval (F.sampleExp n d)).support → b < F.order d := by
    intro b hb
    rw [PrimeOrderGroupFamily.sampleExp, ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hb
    rcases hb with ⟨x, _, rfl⟩
    exact Nat.mod_lt x.val (F.prime_order d).pos
  have hself : (ProbComp.eval (F.sampleExp n d)).map (fun b : ℕ => (b : ZMod (F.order d)).val) =
      ProbComp.eval (F.sampleExp n d) := by
    rw [← PMF.bind_pure_comp]
    conv_rhs => rw [← PMF.bind_pure (ProbComp.eval (F.sampleExp n d))]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun b hb =>
      congrArg PMF.pure (ZMod.val_natCast_of_lt (hlt hb))
  simpa only [PMF.map_comp, Function.comp_def, hself] using
    (F.closeTo_uniform_sampleExp n d).symm.map ZMod.val

private theorem lsagGenericForkFinish_of_forkProg (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv Q_fork : ℕ) (hle : Q_adv + Q_adv ≤ Q_fork)
    (s : LSAGTypedSeed F m ringSize Q_adv)
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n Q_adv s) s.tape).IsQueryBounded Q_adv)
    (ans : Fin Q_fork → BitString m) {j : ℕ}
    (ho : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv s) (List.ofFn ans)).1.1 = some j) :
    F.lsagGenericForkFinish isLink ⟨F.lsagTypedSeedCtx n Q_adv s, s.tape,
      ⟨List.ofFn s.simBanks, List.ofFn fun i => List.ofFn (ans i)⟩⟩
      (F.lsagSeedDetRun M n Q_adv s ans) =
    (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv s) (List.ofFn ans)).1.2 := by
  have hp := (F.lsagTypedForkProg_runWithAnswers isLink M n m ringSize Q_adv Q_adv Q_fork
    s ans hadv hle).1 j ho
  have hmax := hp.maxTag_eq
  have hmaxLe : j + 1 ≤ (List.ofFn fun i : Fin Q_fork => List.ofFn (ans i)).length := by
    have hjlt := hp.j_lt
    have hlenQ := hp.len_le
    simp only [List.length_ofFn]
    omega
  rw [hp.out_eq]
  unfold lsagGenericForkFinish lsagFinWalk
  have hcb : (F.lsagTypedSeedCtx n Q_adv s).chalBits = m := rfl
  have hmv : (F.lsagTypedSeedCtx n Q_adv s).maxVerify = Q_adv := rfl
  dsimp only
  simp only [hcb, hmv]
  split_ifs with hif
  · rw [hmax]
  · exfalso
    apply hif
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hp.preOk, hp.ring_pos⟩, hp.totalVerify_le⟩, hp.ver_ok⟩, hp.kStar_eq⟩,
      by rw [hmax]; exact Nat.succ_pos _⟩, hp.qNext_pos⟩, hp.qNext_eq⟩, by rw [hmax]; exact hmaxLe⟩

/-- On any pair of tapes that forks `lsagTypedForkProg`, `lsagTwoForkPasses` deterministically
outputs `lsagForkOutput s.desc f1 f2`. -/
theorem lsagTwoForkPasses_eq_onTapes_of_fork (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv Q_fork : ℕ) (hle : Q_adv + Q_adv ≤ Q_fork)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ans1 ans2 : Fin Q_fork → BitString m)
    (j : Fin Q_fork) {idx1 idx2 : Option ℕ} {f1 f2 : WordLSAGForkOut} {q1 q2 : List (List Bool)}
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n Q_adv s) s.tape).IsQueryBounded Q_adv)
    (hon : Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
        (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv))
      s ans1 ans2 = some (j, ((idx1, f1), q1), ((idx2, f2), q2))) :
    ProbComp.eval (F.lsagTwoForkPasses isLink M.machine M.c M.dm M.pubC M.pubD
      (F.lsagTypedSeedCtx n Q_adv s) s.tape (List.ofFn s.simBanks)
      (List.ofFn fun i => List.ofFn (ans1 i))
      (List.ofFn fun i => List.ofFn (ans2 i))) =
      PMF.pure (F.lsagForkOutput s.desc f1 f2) := by
  obtain ⟨ho1, ho2, hf1, hf2, _, _⟩ :=
    F.lsagForkProg_onTapes_spec isLink M n m ringSize Q_adv Q_fork s ans1 ans2 hon
  have hp1 := F.lsagGenericForkFinish_of_forkProg isLink M n m ringSize Q_adv Q_fork hle s
    hadv ans1 ho1
  have hp2 := F.lsagGenericForkFinish_of_forkProg isLink M n m ringSize Q_adv Q_fork hle s
    hadv (Probability.Forking.splice j ans1 ans2) ho2
  have hsp : (List.ofFn fun i : Fin Q_fork => List.ofFn (ans1 i)).take (f1.forkCode - 1) ++
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ans2 i)).drop (f1.forkCode - 1) =
      List.ofFn fun i : Fin Q_fork =>
        List.ofFn (Probability.Forking.splice j ans1 ans2 i) := by
    have hfcode : f1.forkCode = j.val + 1 := by
      rw [hf1]
      exact congrArg WordLSAGForkOut.forkCode
        ((F.lsagTypedForkProg_runWithAnswers isLink M n m ringSize Q_adv Q_adv Q_fork
          s ans1 hadv hle).1 j.val ho1).out_eq
    rw [hfcode, Nat.add_sub_cancel]
    simpa only [List.map_append, List.map_take, List.map_drop, List.map_ofFn,
      Function.comp_def] using
      (congrArg (List.map (List.ofFn (n := m)))
        (Probability.Forking.ofFn_splice j ans1 ans2)).symm
  dsimp only [lsagSeedDetRun] at hp1 hp2
  dsimp only [lsagTwoForkPasses, lsagGenericForkPass]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, F.lsagForkRun_eq_pure_lsagDetRun M,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
  rw [hp1, ← hf1, hsp, hp2, ← hf2]
  rfl

/-- Embedding the discrete-log challenge `α • g` at `iTarget` via `lsagBuildForkContext` yields
`lsagTypedSeedCtx` with `Function.update sks0 ⟨iTarget, hi⟩ α`. -/
theorem lsagBuildForkContext_update_eq (n : ℕ) (d : F.Desc) (m : ℕ) (α beta : ZMod (F.order d))
    {ringSize : ℕ} (sks0 : Fin ringSize → ZMod (F.order d)) {iTarget : ℕ} (hi : iTarget < ringSize)
    (maxVer kStarGuess qNextGuess Q_adv : ℕ) (tape : List Bool)
    (simBanks : Fin Q_adv → WordLSAGSignBank) :
    F.lsagBuildForkContext n d m (F.encode d (α • F.generator d)) beta.val iTarget maxVer
      kStarGuess qNextGuess (List.ofFn fun i => (sks0 i).val) =
      F.lsagTypedSeedCtx n maxVer
        (⟨d, beta, Function.update sks0 ⟨iTarget, hi⟩ α, tape, simBanks, kStarGuess, qNextGuess⟩ :
          LSAGTypedSeed F m ringSize Q_adv) := by
  dsimp only [lsagBuildForkContext, lsagTypedSeedCtx]
  have hlt : iTarget < (List.ofFn fun i : Fin ringSize => (sks0 i).val).length := by
    rw [List.length_ofFn]; exact hi
  simp only [hlt, ↓reduceIte]
  have htb : F.smul (d, beta.val, F.encode d (F.generator d)) =
      F.encode d (beta • F.generator d) := by rw [F.smul_encode, ZMod.natCast_zmod_val]
  have hpk : (List.ofFn fun i : Fin ringSize => (sks0 i).val).map
      (fun s => F.smul (d, s, F.encode d (F.generator d))) =
      List.ofFn fun i : Fin ringSize => F.encode d (sks0 i • F.generator d) := by
    rw [List.map_ofFn]; congr 1; funext i; dsimp only [Function.comp_def]
    rw [F.smul_encode, ZMod.natCast_zmod_val]
  rw [htb, hpk]
  simp only [WordLSAGForkContext.mk.injEq, true_and, and_true]
  have hset : (List.ofFn fun i : Fin ringSize => F.encode d (sks0 i • F.generator d)).set iTarget
      (F.encode d (α • F.generator d)) =
      (List.ofFn fun i : Fin ringSize => F.encode d (sks0 i • F.generator d)).take iTarget ++
        F.encode d (α • F.generator d) ::
          (List.ofFn fun i : Fin ringSize => F.encode d (sks0 i • F.generator d)).drop
            (iTarget + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left (by simp [hi])]
  rw [← hset]
  refine List.ext_getElem (by simp) fun i hi' _ => ?_
  by_cases h : i = iTarget <;> simp [h, Fin.ext_iff, Ne.symm]

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
