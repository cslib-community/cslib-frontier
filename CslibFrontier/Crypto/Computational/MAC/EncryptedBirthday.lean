/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.BlockDomain
public import CslibFrontier.Crypto.Game.Forgery
public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Computational.CollisionResistant.GenericAttacks
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Probability.IID.FunctionCollision
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Foundations.Data.BitString.WordsOfLength
import CslibFrontier.Probability.PMF.Event

/-!
# The guarded-word encrypted MAC birthday bound

This bounded-bit-word step toward [#5801](https://github.com/cslib-community/cslib-frontier/issues/5801)
proves finite fresh-message MAC success in the guarded `forgeExperiment`. The sampler queries
two-block words and then queries a three-block extension, so the aligned domain needs a cap
of at least three. Digest injectivity replaces the source's block cipher with equal input and
output spaces. The companion module `CslibFrontier.Crypto.Computational.MAC.EncryptedBirthdayWord`
gives the polynomial-budget MAC consequence with independent uniform keys. The full PRF tightness
comparison in (6.18) remains tracked in #5801.

## Main definitions

* `EncryptedMACBirthdayInput` carries the sample count, block width, and reply limit.
* `encryptedMACBirthdayForger` samples two-block messages and uses a common extension
  of two distinct messages with matching tags.

## Main results

* `isOraclePPTOn_encryptedMACBirthdayForger` certifies strict oracle PPT in the three
  unary input fields. The birthday-scale count can grow exponentially in the security parameter.
* `succProbability_encryptedMACBirthdayForger` gives a lower bound on fresh-message success
  and an upper bound on signing queries when the digest space has at least 16 elements and
  fits in the block alphabet. The outer evaluator needs only injectivity on digest words.
* `choose_div_four_le_succProbability_encryptedMACBirthdayForger` gives a quadratic bound
  in the sample count up to the digest-space pair budget.

## References

* [BonehShoup2023], v0.6, §6.5, printed p. 232, fresh-message MAC argument following Theorem 6.5.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Public input to the encrypted MAC birthday experiment. -/
structure EncryptedMACBirthdayInput where
  /-- Number of two-block samples. -/
  sampleCount : ℕ
  /-- Bit length of one message block. -/
  blockWidth : ℕ
  /-- Maximum number of bits inspected in an oracle reply. -/
  replyLimit : ℕ

/-- Encodes the sample count, block width, and reply limit in that order, each in unary. -/
enc_structure encEncryptedMACBirthdayInput : EncryptedMACBirthdayInput where
  sampleCount : encUnary, blockWidth : encUnary, replyLimit : encUnary

attribute [fun_prop] encEncryptedMACBirthdayInput_sampleCount_polyTime
  encEncryptedMACBirthdayInput_blockWidth_polyTime encEncryptedMACBirthdayInput_replyLimit_polyTime

private abbrev Word := List Bool

private abbrev scanTraceEncoding : List Word × List Word ↪ List Bool :=
  encProd (encList encBits) (encList encBits)

private abbrev scanResultEncoding : Option (Word × Word) ↪ List Bool :=
  encSilentOption (encProd encBits encBits)

-- From the zipped transcript, return two distinct messages that have the same reply.
private def collisionFromTrace (trace : List Word × List Word) : Option (Word × Word) :=
  (collidingPairList? (fun entry : Word × Word => entry.2) (trace.1.zip trace.2)).map
    (fun pair => (pair.1.1, pair.2.1))

private theorem polyTime_collisionFromTrace :
    ComputableInPolyTime collisionFromTrace scanTraceEncoding scanResultEncoding := by
  unfold collisionFromTrace
  simp only [collidingPairList?, SProd.sprod, List.product]
  realize_ppt

private noncomputable def sampleScanWords (p : EncryptedMACBirthdayInput) : ProbComp (List Word) :=
  OracleComp.replicate p.sampleCount (BitString.sampleList (2 * p.blockWidth))

private theorem ppt_sampleScanWords :
    IsPPTOn encEncryptedMACBirthdayInput (encList encBits) sampleScanWords :=
  IsPPTOn.replicate (isPPTOn_sampleList.preprocess (by realize_ppt)) (by realize_ppt)

private def askScanWords (limit : ℕ) (messages : List Word) :
    FunctionOracleComp Unit (List Word) :=
  messages.mapM fun msg => List.take limit <$> ProbOracleComp.query ((), msg)

private theorem oraclePPT_askScanWords :
    IsOraclePPTOn (encProd encUnary (encList encBits)) (encList encBits)
      (fun p : ℕ × List Word => askScanWords p.1 p.2) :=
  IsOraclePPTOn.mapM_query_take () (by realize_ppt) (by realize_ppt)

private noncomputable def clockedBirthdayScan (p : EncryptedMACBirthdayInput) :
    FunctionOracleComp Unit (Option (Word × Word)) := do
  let messages ← ProbOracleComp.sample (sampleScanWords p)
  let batch := messages.take p.sampleCount
  (fun replies => collisionFromTrace (batch, replies)) <$> askScanWords p.replyLimit batch

private theorem oraclePPT_clockedBirthdayScan :
    IsOraclePPTOn encEncryptedMACBirthdayInput scanResultEncoding clockedBirthdayScan := by
  let input := encProd encEncryptedMACBirthdayInput (encList encBits)
  have hPrepare : ComputableInPolyTime (fun p : EncryptedMACBirthdayInput × List Word =>
      (p.1.replyLimit, p.2.take p.1.sampleCount)) input (encProd encUnary (encList encBits)) := by
    realize_ppt [input]
  have hTrace : ComputableInPolyTime
      (fun p : (EncryptedMACBirthdayInput × List Word) × List Word =>
        (p.1.2.take p.1.1.sampleCount, p.2))
      (encProd input (encList encBits)) scanTraceEncoding := by
    realize_ppt [input, scanTraceEncoding]
  exact ppt_sampleScanWords.isOraclePPTOn.bind_with
    ((oraclePPT_askScanWords.preprocess hPrepare).map_with
      (polyTime_collisionFromTrace.comp hTrace))

private theorem askScanWords_queryBound (limit : ℕ) (batch : List Word) :
    (askScanWords limit batch).IsQueryBounded batch.length := by
  simpa only [askScanWords, Nat.mul_one] using
    (OracleComp.IsCostBounded.mapM (inputs := batch) fun word _ =>
      (OracleComp.isCostBounded_map_iff (List.take limit) _ _).mpr
        (ProbOracleComp.IsQueryBounded.query
          (spec := fun _ : Unit × List Bool => List Bool) ((), word)))

private theorem clockedBirthdayScan_queryBound (p : EncryptedMACBirthdayInput) :
    (clockedBirthdayScan p).IsQueryBounded p.sampleCount := by
  simpa only [clockedBirthdayScan, Nat.zero_add] using
    (ProbOracleComp.IsQueryBounded.sample (spec := fun _ : Unit × List Bool => List Bool)
      (sampleScanWords p)).bind (m := p.sampleCount) fun messages =>
        (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((askScanWords_queryBound p.replyLimit (messages.take p.sampleCount)).mono
            (List.length_take_le _ _))

private def finishClocked (p : EncryptedMACBirthdayInput) (hit : Option (Word × Word)) :
    FunctionOracleComp Unit (Word × Word) :=
  if hit.isSome then
    let pair := hit.getD ([], [])
    let suffix := List.replicate p.blockWidth false
    (fun reply => (pair.2 ++ suffix, List.take p.replyLimit reply)) <$>
      ProbOracleComp.query ((), pair.1 ++ suffix)
  else pure ([], [])

private theorem oraclePPT_finishClocked :
    IsOraclePPTOn (encProd encEncryptedMACBirthdayInput scanResultEncoding)
      (encProd encBits encBits)
      (fun p : EncryptedMACBirthdayInput × Option (Word × Word) => finishClocked p.1 p.2) := by
  unfold finishClocked
  simp only [scanResultEncoding]
  refine IsOraclePPTOn.cond (by realize_ppt) ?_ (by realize_ppt)
  exact (IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)).pair' (by realize_ppt)

/-- Query uniformly sampled two-block words. If distinct words receive equal tags, query the
first word extended by a zero block and return that tag with the other extended word. -/
noncomputable def encryptedMACBirthdayForger (p : EncryptedMACBirthdayInput) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  clockedBirthdayScan p >>= finishClocked p

/-- The forger is strict oracle PPT in the unary sample count, block width, and reply limit. -/
theorem isOraclePPTOn_encryptedMACBirthdayForger :
    IsOraclePPTOn encEncryptedMACBirthdayInput (encProd encBits encBits)
      encryptedMACBirthdayForger :=
  oraclePPT_clockedBirthdayScan.bind_with oraclePPT_finishClocked

private theorem finishClocked_queryBound (p : EncryptedMACBirthdayInput)
    (hit : Option (Word × Word)) :
    (finishClocked p hit).IsQueryBounded 1 := by
  unfold finishClocked
  split
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  · exact OracleComp.IsCostBounded.pure _ _

/-- At most one signing query per sampled word, and one more if a collision is found. -/
theorem encryptedMACBirthdayForger_queryBound (p : EncryptedMACBirthdayInput) :
    (encryptedMACBirthdayForger p).IsQueryBounded (p.sampleCount + 1) :=
  (clockedBirthdayScan_queryBound p).bind (finishClocked_queryBound p)

private theorem collisionFromTrace_sound {tag : Word → Word} {batch : List Word}
    {left right : Word} (h : collisionFromTrace (batch, batch.map tag) = some (left, right)) :
    left ∈ batch ∧ right ∈ batch ∧ left ≠ right ∧ tag left = tag right := by
  rw [collisionFromTrace, Option.map_eq_some_iff] at h
  obtain ⟨⟨a, b⟩, hab, hpair⟩ := h
  obtain ⟨ha, hb, hne, heq⟩ := collidingPairList?_eq_some hab
  simp only [List.zip_eq_zipWith, List.zipWith_map_right, List.zipWith_self] at ha hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  cases hpair
  exact ⟨hx, hy, fun hxy => hne (Prod.ext hxy heq), heq⟩

private theorem collisionFromTrace_complete {tag : Word → Word} {batch : List Word}
    (h : ∃ left ∈ batch, ∃ right ∈ batch, left ≠ right ∧ tag left = tag right) :
    (collisionFromTrace (batch, batch.map tag)).isSome := by
  obtain ⟨left, hl, right, hr, hne, heq⟩ := h
  rw [collisionFromTrace, Option.isSome_map, isSome_collidingPairList?_iff]
  simp only [List.zip_eq_zipWith, List.zipWith_map_right, List.zipWith_self]
  exact ⟨(left, tag left), List.mem_map_of_mem hl, (right, tag right), List.mem_map_of_mem hr,
    fun h => hne (congrArg Prod.fst h), heq⟩

private def birthdaySigner (valid : Word → Bool) (tag : Word → Word) :
    Signer Unit (Unit × Word) Word :=
  (Signer.ofSign (fun _ req => pure (tag req.2))).restrict (fun req => valid req.2)

private theorem birthdaySigner_logOracle_run (valid : Word → Bool) (tag : Word → Word)
    (req : Unit × Word) (log : List ((Unit × Word) × Word)) (hValid : valid req.2 = true) :
    (ProbOracleComp.logOracle (birthdaySigner valid tag ()) req).run log =
      pure (tag req.2, log ++ [(req, tag req.2)]) := by
  simp only [birthdaySigner, ProbOracleComp.logOracle_run, Signer.restrict_apply,
    hValid, ↓reduceIte, Signer.ofSign_apply, map_pure]

private theorem runState_askScanWords (limit : ℕ) (batch : List Word)
    (valid : Word → Bool) (tag : Word → Word) (hValid : ∀ m ∈ batch, valid m = true)
    (hLength : ∀ m ∈ batch, (tag m).length ≤ limit) (log : List ((Unit × Word) × Word)) :
    ((askScanWords limit batch).runState
      (ProbOracleComp.logOracle (birthdaySigner valid tag ()))).run log =
      pure (batch.map tag, log ++ batch.map (fun m => (((), m), tag m))) := by
  induction batch generalizing log with
  | nil => simp [askScanWords]
  | cons head tail ih =>
    simp only [List.forall_mem_cons] at hValid hLength
    simp only [askScanWords, List.mapM_cons, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_map, ProbOracleComp.runState_query, StateT.run_bind,
      StateT.run_map, birthdaySigner_logOracle_run valid tag ((), head) log hValid.1,
      map_pure, pure_bind, List.take_of_length_le hLength.1]
    have hNext := ih hValid.2 hLength.2 (log ++ [(((), head), tag head)])
    simp only [askScanWords] at hNext
    simp only [hNext, pure_bind, ProbOracleComp.runState_pure, StateT.run_pure,
      List.map_cons, List.append_assoc, List.singleton_append]

private def finishTranscript (p : EncryptedMACBirthdayInput) (tag : Word → Word)
    (batch : List Word) : (Word × Word) × List ((Unit × Word) × Word) :=
  let log := batch.map (fun m => (((), m), tag m))
  match collisionFromTrace (batch, batch.map tag) with
  | none => (([], []), log)
  | some (left, right) =>
    let suffix := List.replicate p.blockWidth false
    let request := ((), left ++ suffix)
    ((right ++ suffix, tag request.2), log ++ [(request, tag request.2)])

private theorem runState_finishClocked (p : EncryptedMACBirthdayInput)
    (valid : Word → Bool) (tag : Word → Word)
    (hValid : ∀ m, m.length = 3 * p.blockWidth → valid m = true)
    (hLength : ∀ m, m.length = 3 * p.blockWidth → (tag m).length ≤ p.replyLimit)
    (batch : List Word) (hBatch : ∀ m ∈ batch, m.length = 2 * p.blockWidth) :
    let log := batch.map (fun m => (((), m), tag m))
    ((finishClocked p (collisionFromTrace (batch, batch.map tag))).runState
      (ProbOracleComp.logOracle (birthdaySigner valid tag ()))).run log =
      pure (finishTranscript p tag batch) := by
  intro log
  cases h : collisionFromTrace (batch, batch.map tag) with
  | none =>
    simp only [finishClocked, h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.runState_pure, StateT.run_pure, finishTranscript, log]
  | some hit =>
    obtain ⟨left, right⟩ := hit
    let request := ((), left ++ List.replicate p.blockWidth false)
    simp only [finishClocked, finishTranscript, h, Option.isSome_some, ↓reduceIte,
      Option.getD_some, ProbOracleComp.runState_map, ProbOracleComp.runState_query, StateT.run_map]
    change (fun r : Word × List ((Unit × Word) × Word) =>
      ((right ++ List.replicate p.blockWidth false, r.1.take p.replyLimit), r.2)) <$>
        StateT.run (ProbOracleComp.logOracle (birthdaySigner valid tag ()) request) log = _
    have hLeft : left.length = 2 * p.blockWidth := hBatch left (collisionFromTrace_sound h).1
    have hRequest : request.2.length = 3 * p.blockWidth := by
      simp only [request, List.length_append, hLeft, List.length_replicate]
      omega
    rw [birthdaySigner_logOracle_run valid tag request log (hValid _ hRequest),
      map_pure, List.take_of_length_le (hLength _ hRequest)]

private theorem eval_runLogWith_encryptedMACBirthdayForger (p : EncryptedMACBirthdayInput)
    (valid : Word → Bool) (tag : Word → Word)
    (hValid : ∀ m, m.length = 2 * p.blockWidth ∨ m.length = 3 * p.blockWidth → valid m = true)
    (hLength : ∀ m, m.length = 2 * p.blockWidth ∨ m.length = 3 * p.blockWidth →
      (tag m).length ≤ p.replyLimit) :
    ProbComp.eval ((encryptedMACBirthdayForger p).runLogWith (birthdaySigner valid tag ())) =
      (ProbComp.eval (sampleScanWords p)).map (finishTranscript p tag) := by
  simp only [ProbOracleComp.runLogWith, encryptedMACBirthdayForger, clockedBirthdayScan,
    bind_assoc, ProbOracleComp.runState_bind, StateT.run_bind, ProbOracleComp.runState_sample,
    StateT.run_lift, ProbComp.eval_bind]
  rw [← PMF.bind_pure_comp]
  refine PMF.bind_congr_on_support _ _ _ fun batch hb => ?_
  obtain ⟨hsize, hMembers⟩ := (ProbComp.mem_support_replicate_iff p.sampleCount
    (BitString.sampleList (2 * p.blockWidth)) batch).mp hb
  have hBatch m (hm : m ∈ batch) : m.length = 2 * p.blockWidth :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hMembers m hm)
  simp only [ProbComp.eval_pure, PMF.pure_bind,
    List.take_of_length_le hsize.le, ProbOracleComp.runState_map, StateT.run_map]
  rw [runState_askScanWords p.replyLimit batch valid tag
    (fun m hm => hValid m (Or.inl (hBatch m hm))) (fun m hm => hLength m (Or.inl (hBatch m hm)))]
  simp only [map_pure, List.nil_append, ProbComp.eval_pure, PMF.pure_bind,
    Function.comp_apply]
  rw [runState_finishClocked p valid tag (fun m hm => hValid m (Or.inr hm))
    (fun m hm => hLength m (Or.inr hm)) batch hBatch, ProbComp.eval_pure]

private theorem finishTranscript_accepts (p : EncryptedMACBirthdayInput)
    (valid : Word → Bool) (tag : Word → Word)
    (batch : List Word)
    (hWidth : 0 < p.blockWidth) (hBatch : ∀ m ∈ batch, m.length = 2 * p.blockWidth)
    (hValid : ∀ m, m.length = 3 * p.blockWidth → valid m = true)
    (hExtend : ∀ left right, left.length = 2 * p.blockWidth → right.length = 2 * p.blockWidth →
      tag left = tag right → tag (left ++ List.replicate p.blockWidth false) =
        tag (right ++ List.replicate p.blockWidth false))
    (hHit : (collisionFromTrace (batch, batch.map tag)).isSome) :
    let result := finishTranscript p tag batch
    ((valid result.1.1 && decide (tag result.1.1 = result.1.2)) &&
      freshMessage ((), result.1.1) result.1.2 result.2) = true := by
  obtain ⟨⟨left, right⟩, hfound⟩ := Option.isSome_iff_exists.mp hHit
  obtain ⟨hl, hr, hne, heq⟩ := collisionFromTrace_sound hfound
  have hTags := hExtend left right (hBatch left hl) (hBatch right hr) heq
  simp only [finishTranscript, hfound, Bool.and_eq_true, decide_eq_true_eq]
  have hRight : (right ++ List.replicate p.blockWidth false).length = 3 * p.blockWidth := by
    rw [List.length_append, hBatch right hr, List.length_replicate]
    omega
  refine ⟨⟨hValid _ hRight, hTags.symm⟩, ?_⟩
  simp only [freshMessage, decide_eq_true_eq, List.map_append, List.mem_append]
  rintro (h | h)
  · rw [List.map_map] at h
    obtain ⟨word, hm, hword⟩ := List.mem_map.mp h
    have hlen := congrArg (fun p : Unit × Word => p.2.length) hword
    change word.length = (right ++ List.replicate p.blockWidth false).length at hlen
    rw [hBatch word hm, List.length_append, hBatch right hr, List.length_replicate] at hlen
    omega
  · simp only [List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at h
    exact hne (List.append_cancel_right h.2.symm)

open scoped NNReal in
private theorem encryptedMACBirthdayForger_succProbability_of_collision {w q limit : ℕ}
    (digest outer : Word → Word)
    (valid : Word → Bool)
    (hValid : ∀ m, m.length = 2 * w ∨ m.length = 3 * w → valid m = true)
    (hLength : ∀ m, m.length = 2 * w ∨ m.length = 3 * w → (outer (digest m)).length ≤ limit)
    (hWidth : 0 < w) (lower : ℝ≥0)
    (hCollision : (lower : ℝ) ≤ ((Probability.PMF.iid
      (Probability.PMF.uniformOfFintype (BitString (2 * w))) q).toOuterMeasure
        {words | ∃ i j, digest (List.ofFn (words i)) = digest (List.ofFn (words j)) ∧
          words i ≠ words j}).toReal)
    (hExtend : ∀ left right, left.length = 2 * w → right.length = 2 * w →
      outer (digest left) = outer (digest right) →
        outer (digest (left ++ List.replicate w false)) =
          outer (digest (right ++ List.replicate w false))) :
    let tag := outer ∘ digest
    let p : EncryptedMACBirthdayInput := ⟨q, w, limit⟩
    lower ≤ Game.succProbability
      ((ProbComp.eval ((encryptedMACBirthdayForger p).runLogWith
        (birthdaySigner valid tag ()))).map fun result =>
          (valid result.1.1 && decide (tag result.1.1 = result.1.2)) &&
            freshMessage ((), result.1.1) result.1.2 result.2) := by
  intro tag p
  simp only [eval_runLogWith_encryptedMACBirthdayForger p valid tag hValid hLength,
    PMF.map_comp, Function.comp_def, sampleScanWords, ProbComp.eval_replicate_sampleList]
  rw [← Probability.PMF.iid_uniformOfFintype, Game.succProbability_map_eq_toOuterMeasure]
  let accepts (words : Fin p.sampleCount → BitString (2 * w)) :=
    let result := finishTranscript p tag ((List.ofFn words).map List.ofFn)
    ((valid result.1.1 && decide (tag result.1.1 = result.1.2)) &&
      freshMessage ((), result.1.1) result.1.2 result.2) = true
  have hSubset : {words : Fin p.sampleCount → BitString (2 * w) |
      ∃ i j, digest (List.ofFn (words i)) = digest (List.ofFn (words j)) ∧ words i ≠ words j} ⊆
      {words | accepts words} := by
    rintro words ⟨i, j, hij, hne⟩
    let batch := (List.ofFn words).map List.ofFn
    have hmem (i : Fin p.sampleCount) : List.ofFn (words i) ∈ batch :=
      List.mem_map_of_mem ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩)
    have hBatch (m : Word) (hm : m ∈ batch) : m.length = 2 * w := by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
      exact List.length_ofFn
    refine finishTranscript_accepts p valid tag batch hWidth hBatch
      (fun m hm => hValid m (Or.inr hm)) hExtend (collisionFromTrace_complete ?_)
    exact ⟨List.ofFn (words i), hmem i, List.ofFn (words j), hmem j,
      fun h => hne (List.ofFn_injective h), congrArg outer hij⟩
  have h' := hCollision.trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono hSubset))
  change lower ≤ ((Probability.PMF.iid
    (Probability.PMF.uniformOfFintype (BitString (2 * w))) p.sampleCount).toOuterMeasure
      {words | accepts words}).toNNReal
  exact_mod_cast h'

private theorem succProbability_encryptedMACBirthdayForger_of_collision
    {n d q limit : ℕ} {width cap : ℕ → ℕ}
    (PF F : List Bool → List Bool → List Bool) (setup : ProbComp (BitString n × BitString n))
    (hCap : 3 ≤ cap n) (hWidth : 0 < width n) (lower : ℝ≥0)
    (hCollision : ∀ key : BitString n, (lower : ℝ) ≤ ((Probability.PMF.iid
      (Probability.PMF.uniformOfFintype (BitString (2 * width n))) q).toOuterMeasure
        {words | ∃ i j, PF (List.ofFn key) (List.ofFn (words i)) =
          PF (List.ofFn key) (List.ofFn (words j)) ∧ words i ≠ words j}).toReal)
    (hInner : ∀ (key : BitString n) word, word.length = 2 * width n →
      (PF (List.ofFn key) word).length = d)
    (hExtend : ∀ (key : BitString n) left right block,
      left.length = 2 * width n → right.length = 2 * width n → block.length = width n →
      PF (List.ofFn key) left = PF (List.ofFn key) right →
      PF (List.ofFn key) (left ++ block) = PF (List.ofFn key) (right ++ block))
    (hOuter : ∀ key : BitString n, Set.InjOn (F (List.ofFn key)) {word | word.length = d})
    (hReply : ∀ (key : BitString n × BitString n) word,
      word.length = 2 * width n ∨ word.length = 3 * width n →
      (F (List.ofFn key.2) (PF (List.ofFn key.1) word)).length ≤ limit) :
    let p : EncryptedMACBirthdayInput := ⟨q, width n, limit⟩
    let A := encryptedMACBirthdayForger p
    let valid := PRF.boundedBlockWordValid width cap n
    let tag := fun (key : BitString n × BitString n) (word : List Bool) =>
      F (List.ofFn key.2) (PF (List.ofFn key.1) word)
    A.IsQueryBounded (p.sampleCount + 1) ∧
      lower ≤ Experiment.succProbability
        (forgeExperiment ((fun key => ((), key)) <$> setup)
          ((Signer.ofSign (fun key req => pure (tag key req.2))).restrict (fun req => valid req.2))
          (fun _ key req reply => valid req.2 && decide (tag key req.2 = reply)) freshMessage
          (fun _ => (fun result : List Bool × List Bool => (((), result.1), result.2)) <$>
            A)) := by
  intro p A valid tag
  refine ⟨encryptedMACBirthdayForger_queryBound p, ?_⟩
  have hValid (word : List Bool) (hLen : word.length = 2 * width n ∨ word.length = 3 * width n) :
      valid word = true := by
    change PRF.boundedBlockWordValid width cap n word = true
    rw [PRF.boundedBlockWordValid_spec]
    rcases hLen with h | h <;> rw [h] <;>
      exact ⟨dvd_mul_left _ _, Nat.mul_le_mul_right _ (by omega)⟩
  simp only [Experiment.succProbability, eval_forgeExperiment_eq, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  refine Game.le_succProbability_bind_of_support _ _ ?_
  rintro ⟨k, l⟩ _
  have hExt (left right : Word) (hl : left.length = 2 * width n)
      (hr : right.length = 2 * width n) (heq : tag (k, l) left = tag (k, l) right) :
      tag (k, l) (left ++ List.replicate (width n) false) =
        tag (k, l) (right ++ List.replicate (width n) false) := by
    have hInnerEq := hOuter l (hInner k _ hl) (hInner k _ hr) heq
    exact congrArg (F (List.ofFn l)) (hExtend k left right _ hl hr List.length_replicate hInnerEq)
  change _ ≤ Game.succProbability ((ProbComp.eval
    (((fun result : List Bool × List Bool => (((), result.1), result.2)) <$> A).runLogWith
      (birthdaySigner valid (tag (k, l)) ()))).map _)
  simpa only [ProbOracleComp.runLogWith_map, ProbComp.eval_map, PMF.map_comp,
    Function.comp_def, Prod.map, id_eq] using
    encryptedMACBirthdayForger_succProbability_of_collision (PF (List.ofFn k))
      (F (List.ofFn l)) valid hValid (hReply (k, l)) hWidth lower (hCollision k) hExt

/-- A bounded-bit-word step for the fresh-message MAC argument following Theorem 6.5 of
[BonehShoup2023], v0.6, §6.5, printed p. 232. At one key length the guarded `forgeExperiment`
has success at least `1/8` with at most `floor(sqrt(2^d)) + 1` signing queries. The two-block
sampler and common extension require a cap of at least three. The outer evaluator needs only
injectivity on digests, and the key sampler may correlate the keys. The companion word-game
development gives the polynomial-budget consequence for independent uniform keys. -/
theorem succProbability_encryptedMACBirthdayForger {n d limit : ℕ} {width cap : ℕ → ℕ}
    (PF F : List Bool → List Bool → List Bool) (setup : ProbComp (BitString n × BitString n))
    (hCap : 3 ≤ cap n)
    (hDigest : 16 ≤ 2 ^ d) (hAlphabet : 2 ^ d ≤ 2 ^ width n)
    (hInner : ∀ (key : BitString n) word, word.length = 2 * width n →
      (PF (List.ofFn key) word).length = d)
    (hExtend : ∀ (key : BitString n) left right block,
      left.length = 2 * width n → right.length = 2 * width n → block.length = width n →
      PF (List.ofFn key) left = PF (List.ofFn key) right →
      PF (List.ofFn key) (left ++ block) = PF (List.ofFn key) (right ++ block))
    (hOuter : ∀ key : BitString n, Set.InjOn (F (List.ofFn key)) {word | word.length = d})
    (hReply : ∀ (key : BitString n × BitString n) word,
      word.length = 2 * width n ∨ word.length = 3 * width n →
      (F (List.ofFn key.2) (PF (List.ofFn key.1) word)).length ≤ limit) :
    let p : EncryptedMACBirthdayInput := ⟨Nat.sqrt (2 ^ d), width n, limit⟩
    let A := encryptedMACBirthdayForger p
    let valid := PRF.boundedBlockWordValid width cap n
    let tag := fun (key : BitString n × BitString n) (word : List Bool) =>
      F (List.ofFn key.2) (PF (List.ofFn key.1) word)
    A.IsQueryBounded (p.sampleCount + 1) ∧
      (1 / 8 : ℝ≥0) ≤ Experiment.succProbability
        (forgeExperiment ((fun key => ((), key)) <$> setup)
          ((Signer.ofSign (fun key req => pure (tag key req.2))).restrict (fun req => valid req.2))
          (fun _ key req reply => valid req.2 && decide (tag key req.2 = reply)) freshMessage
          (fun _ => (fun result : List Bool × List Bool => (((), result.1), result.2)) <$>
            A)) := by
  have hWidth : 0 < width n := Nat.pos_of_ne_zero (fun hw => by
    simpa [hw] using hDigest.trans hAlphabet)
  refine succProbability_encryptedMACBirthdayForger_of_collision PF F setup hCap hWidth
    (1 / 8) ?_ hInner hExtend hOuter hReply
  intro k
  have hSpace : (BitString.wordsOfLength d).card * (BitString.wordsOfLength d).card ≤
      Fintype.card (BitString (2 * width n)) := by
    simpa only [BitString.card_wordsOfLength, BitString.card, two_mul, pow_add] using
      Nat.mul_le_mul hAlphabet hAlphabet
  have h := Probability.PMF.one_eighth_le_iid_uniformOfFintype_exists_collision
    (fun m : BitString (2 * width n) => PF (List.ofFn k) (List.ofFn m)) (BitString.wordsOfLength d)
    (fun _ => BitString.mem_wordsOfLength.mpr (hInner k _ List.length_ofFn))
    (by rwa [BitString.card_wordsOfLength]) hSpace
  rw [BitString.card_wordsOfLength] at h
  exact_mod_cast h

/-- A finite guarded-word step for the fresh-message argument following Theorem 6.5 of
[BonehShoup2023], v0.6, §6.5, printed p. 232. The encrypted MAC has a quadratic success
lower bound from any `s ≤ q` of the two-block samples when
the number of pairs is at most the digest-space
size and the two-block input space has at least four times that size. The certified birthday
program uses at most `q + 1` signing queries. -/
theorem choose_div_four_le_succProbability_encryptedMACBirthdayForger
    {n d q s limit : ℕ} {width cap : ℕ → ℕ}
    (PF F : List Bool → List Bool → List Bool) (setup : ProbComp (BitString n × BitString n))
    (hCap : 3 ≤ cap n)
    (hSpace : 4 * 2 ^ d ≤ 2 ^ (2 * width n))
    (hSamples : s ≤ q) (hQuery : s.choose 2 ≤ 2 ^ d)
    (hInner : ∀ (key : BitString n) word, word.length = 2 * width n →
      (PF (List.ofFn key) word).length = d)
    (hExtend : ∀ (key : BitString n) left right block,
      left.length = 2 * width n → right.length = 2 * width n → block.length = width n →
      PF (List.ofFn key) left = PF (List.ofFn key) right →
      PF (List.ofFn key) (left ++ block) = PF (List.ofFn key) (right ++ block))
    (hOuter : ∀ key : BitString n, Set.InjOn (F (List.ofFn key)) {word | word.length = d})
    (hReply : ∀ (key : BitString n × BitString n) word,
      word.length = 2 * width n ∨ word.length = 3 * width n →
      (F (List.ofFn key.2) (PF (List.ofFn key.1) word)).length ≤ limit) :
    let p : EncryptedMACBirthdayInput := ⟨q, width n, limit⟩
    let A := encryptedMACBirthdayForger p
    let valid := PRF.boundedBlockWordValid width cap n
    let tag := fun (key : BitString n × BitString n) (word : List Bool) =>
      F (List.ofFn key.2) (PF (List.ofFn key.1) word)
    A.IsQueryBounded (p.sampleCount + 1) ∧
      (s.choose 2 : ℝ≥0) / (4 * (2 : ℝ≥0) ^ d) ≤ Experiment.succProbability
        (forgeExperiment ((fun key => ((), key)) <$> setup)
          ((Signer.ofSign (fun key req => pure (tag key req.2))).restrict (fun req => valid req.2))
          (fun _ key req reply => valid req.2 && decide (tag key req.2 = reply)) freshMessage
          (fun _ => (fun result : List Bool × List Bool => (((), result.1), result.2)) <$>
            A)) := by
  have hWidth : 0 < width n := Nat.pos_of_ne_zero (fun hw => by
    have hDigest : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    rw [hw] at hSpace
    norm_num at hSpace
    omega)
  refine succProbability_encryptedMACBirthdayForger_of_collision PF F setup hCap hWidth
    _ ?_ hInner hExtend hOuter hReply
  intro k
  have hIID := Probability.PMF.choose_div_four_le_iid_uniformOfFintype_exists_collision (s := s)
    (fun m : BitString (2 * width n) => PF (List.ofFn k) (List.ofFn m)) (BitString.wordsOfLength d)
    (fun _ => BitString.mem_wordsOfLength.mpr (hInner k _ List.length_ofFn))
    (by simpa only [BitString.card_wordsOfLength, BitString.card] using hSpace)
    (by simpa only [BitString.card_wordsOfLength] using hQuery)
  simpa only [BitString.card_wordsOfLength, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_pow, Nat.cast_pow, Nat.cast_ofNat] using hIID.trans
      (Probability.PMF.monotone_iid_exists_collision_toReal
        (Probability.PMF.uniformOfFintype (BitString (2 * width n)))
        (fun m => PF (List.ofFn k) (List.ofFn m)) hSamples)

/-! The minimum digest width admits an inner evaluator sensitive to the message. -/

private def firstBlockDigest (_ : List Bool) (word : List Bool) : List Bool :=
  (word ++ List.replicate 4 false).take 4

private theorem firstBlockDigest_length (key word : List Bool) :
    (firstBlockDigest key word).length = 4 := by
  simp only [firstBlockDigest, List.length_take, List.length_append, List.length_replicate]
  omega

private theorem firstBlockDigest_extend (key left right block : List Bool)
    (hl : left.length = 2 * 4) (hr : right.length = 2 * 4)
    (h : firstBlockDigest key left = firstBlockDigest key right) :
    firstBlockDigest key (left ++ block) = firstBlockDigest key (right ++ block) := by
  have hl' : 4 ≤ left.length := by omega
  have hr' : 4 ≤ right.length := by omega
  simpa only [firstBlockDigest, List.append_assoc, List.take_append_of_le_length hl',
    List.take_append_of_le_length hr'] using h

private example :
    firstBlockDigest [] (List.replicate 8 false) ≠ firstBlockDigest [] (List.replicate 8 true) := by
  decide

private example :
    let A := encryptedMACBirthdayForger ⟨Nat.sqrt (2 ^ 4), 4, 4⟩
    let valid := PRF.boundedBlockWordValid (fun _ => 4) (fun _ => 3) 1
    IsOraclePPTOn encUnit (encProd encBits encBits) (fun _ => A) ∧
      A.IsQueryBounded (Nat.sqrt (2 ^ 4) + 1) ∧
      (1 / 8 : ℝ≥0) ≤ Experiment.succProbability
        (forgeExperiment ((fun key : BitString 1 × BitString 1 => ((), key)) <$>
          pure (fun _ => false, fun _ => false))
          ((Signer.ofSign (fun key (req : Unit × List Bool) =>
            pure (firstBlockDigest (List.ofFn key.1) req.2))).restrict (fun req => valid req.2))
          (fun _ key req reply =>
            valid req.2 && decide (firstBlockDigest (List.ofFn key.1) req.2 = reply)) freshMessage
          (fun _ => (fun result : List Bool × List Bool => (((), result.1), result.2)) <$> A)) :=
  ⟨isOraclePPTOn_encryptedMACBirthdayForger.preprocess (ComputableInPolyTime.const _),
  succProbability_encryptedMACBirthdayForger (n := 1) (d := 4) (limit := 4)
    (width := fun _ => 4) (cap := fun _ => 3)
    firstBlockDigest (fun _ y => y) (pure (fun _ => false, fun _ => false))
    (Nat.le_refl 3) (Nat.le_refl 16) (Nat.le_refl 16)
    (fun key word _ => firstBlockDigest_length (List.ofFn key) word)
    (fun key left right block hl hr _ he =>
      firstBlockDigest_extend (List.ofFn key) left right block hl hr he)
    (fun _ _ _ _ _ h => h)
    (fun _ _ _ => List.length_take_le _ _)⟩

/-! Two sampled messages give a positive bound with three signing queries. -/

private example (q : ℕ) (hq : q = 2) :
    let A := encryptedMACBirthdayForger ⟨q, 4, 4⟩
    let valid := PRF.boundedBlockWordValid (fun _ => 4) (fun _ => 3) 1
    A.IsQueryBounded 3 ∧
      (1 / 64 : ℝ≥0) ≤ Experiment.succProbability
        (forgeExperiment ((fun key : BitString 1 × BitString 1 => ((), key)) <$>
          pure (fun _ => false, fun _ => false))
          ((Signer.ofSign (fun key (req : Unit × List Bool) =>
            pure (firstBlockDigest (List.ofFn key.1) req.2))).restrict (fun req => valid req.2))
          (fun _ key req reply =>
            valid req.2 && decide (firstBlockDigest (List.ofFn key.1) req.2 = reply)) freshMessage
          (fun _ => (fun result : List Bool × List Bool => (((), result.1), result.2)) <$> A)) := by
  have hChoose : q.choose 2 = 1 := hq ▸ (by decide : Nat.choose 2 2 = 1)
  have hBound := choose_div_four_le_succProbability_encryptedMACBirthdayForger
    (n := 1) (d := 4) (q := q) (limit := 4) (width := fun _ => 4) (cap := fun _ => 3)
    firstBlockDigest (fun _ y => y) (pure (fun _ => false, fun _ => false))
    (Nat.le_refl 3) (by decide) le_rfl (hChoose ▸ (by decide : 1 ≤ 2 ^ 4))
    (fun key word _ => firstBlockDigest_length (List.ofFn key) word)
    (fun key left right block hl hr _ he =>
      firstBlockDigest_extend (List.ofFn key) left right block hl hr he)
    (fun _ _ _ _ _ h => h)
    (fun _ word _ => (firstBlockDigest_length [] word).le)
  have hCount : q + 1 = 3 := by rw [hq]
  have hNumeric : (q.choose 2 : ℝ≥0) / (4 * (2 : ℝ≥0) ^ 4) = 1 / 64 := by
    norm_num [hChoose]
  exact ⟨hCount ▸ hBound.1, (le_of_eq hNumeric.symm).trans hBound.2⟩

end Cslib.Crypto
