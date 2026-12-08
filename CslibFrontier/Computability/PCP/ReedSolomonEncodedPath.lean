/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonEncodedStep
public import CslibFrontier.Computability.Probabilistic.Adaptive
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.PCP.ReedSolomonRandomCheck
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Languages.Probabilistic.Iteration.Add
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind

/-!
# Encoded additive Reed–Solomon path sampling

Iterate the encoded branch sampler down to at most six basis words, recording the frames in
root-to-leaf order for query routing. The iteration ceiling is the same shifted ceiling
logarithm used for the typed path, and iterations after reaching the leaf draw no bits.
The traversal is strict PPT on arbitrary input words and spends at most
`k + 4 * Nat.clog 2 (k - 5)` fair bits for `k` root basis words.

A fixed tape can drive the same traversal in deterministic polynomial time while retaining
its unused suffix.
Averaging replay over a uniform tape of the coin budget recovers the sampler's law.
-/

public section

namespace Cslib.PCP

open Probability Turing.MultiTapeTM

/-- A traversal's frames in root-to-current order and the ordered basis at its current node. -/
structure ReedSolomonEncodedPath where
  /-- Frames of the traversed branches. -/
  frames : List ReedSolomonPathFrame
  /-- Ambient coordinate words of the current basis. -/
  basis : List (List Bool)

namespace ReedSolomonEncodedPath

/-- The framed list of path frames followed by the framed list of current basis words. -/
enc_structure enc : ReedSolomonEncodedPath where
  frames : (encList ReedSolomonPathFrame.enc), basis : (encList encBits)

private def extend (path : ReedSolomonEncodedPath) (step : ReedSolomonPathStep) :
    ReedSolomonEncodedPath :=
  ⟨path.frames ++ [step.frame], step.child⟩

open ComputableInPolyTime in
private theorem computableInPolyTime_extend {γ : Type} {input : γ ↪ List Bool}
    {path : γ → ReedSolomonEncodedPath} {step : γ → ReedSolomonPathStep}
    (hpath : ComputableInPolyTime path input enc)
    (hstep : ComputableInPolyTime step input ReedSolomonPathStep.enc) :
    ComputableInPolyTime (fun x => (path x).extend (step x)) input enc :=
  enc_mk_polyTime (listAppend' (enc_frames_polyTime hpath)
    (cons' (ReedSolomonPathStep.enc_frame_polyTime hstep) (const [])))
    (ReedSolomonPathStep.enc_child_polyTime hstep)

private noncomputable def advance (width : ℕ) (table : List (List (List Bool)))
    (path : ReedSolomonEncodedPath) : ProbComp ReedSolomonEncodedPath :=
  if 6 < path.basis.length then
    path.extend <$> sampleReedSolomonPathStep width table path.basis
  else pure path

open ComputableInPolyTime in
private theorem isPPTOn_advance {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable) :
    IsPPTOn (encProd input enc) enc
      (fun p => p.2.advance (width p.1) (table p.1)) := by
  have hpath := snd input enc
  have hbasis := enc_basis_polyTime hpath
  refine IsPPTOn.ite (unary_lt' (const 6) ((length_list encBits).comp hbasis)) ?_ hpath.isPPTOn
  refine (isPPTOn_sampleReedSolomonPathStep (hwidth.comp (fst input enc))
    (htable.comp (fst input enc)) hbasis).map_with ?_
  let encInput := encProd input enc
  have hstate := hpath.comp (fst encInput ReedSolomonPathStep.enc)
  have hstep := snd encInput ReedSolomonPathStep.enc
  exact computableInPolyTime_extend hstate hstep

end ReedSolomonEncodedPath

open ComputableInPolyTime in
/-- Compute the encoded verifier's tape width from the unary root rank. -/
@[fun_prop]
theorem computableInPolyTime_reedSolomonTapeBudget :
    ComputableInPolyTime reedSolomonTapeBudget encUnary encUnary :=
  unary_add' id' (unary_mul' (const 4) ((unary_clog_const 2).comp (unary_sub' id' (const 5))))

/-- Sample encoded path frames and a terminal basis using a logarithmic number of rounds.
An input basis with at most six words is returned unchanged with no frames or draws. -/
noncomputable def sampleReedSolomonEncodedPath (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) : ProbComp ReedSolomonEncodedPath :=
  OracleComp.iterate (Nat.clog 2 (parent.length - 5))
    (ReedSolomonEncodedPath.advance width table) ⟨[], parent⟩

/-- An already terminal basis is returned with no frames or random draws. -/
theorem sampleReedSolomonEncodedPath_of_small (width : ℕ) (table : List (List (List Bool)))
    {parent : List (List Bool)} (hsmall : parent.length ≤ 6) :
    sampleReedSolomonEncodedPath width table parent = pure ⟨[], parent⟩ := by
  have hclock := Nat.clog_of_right_le_one (b := 2) (show parent.length - 5 ≤ 1 by omega)
  rw [sampleReedSolomonEncodedPath, hclock, OracleComp.iterate_zero]

private theorem encodedBranch_budget_le (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (row : Bool) (mask : List Bool) (h : 6 < parent.length) :
    let k := parent.length
    let d := (reedSolomonPathStep width table parent row mask).child.length
    reedSolomonMaskLength k row + reedSolomonTapeBudget d ≤
      reedSolomonTapeBudget k - 1 := by
  intro k d
  apply AdditiveReedSolomonPath.label_add_child_budget_le h
  · simp only [d, length_reedSolomonPathStep_child]
    split <;> omega
  · simp only [d, k, length_reedSolomonPathStep_child, reedSolomonMaskLength]
    split <;> omega

/-- The encoded traversal spends at most `k + 4 * Nat.clog 2 (k - 5)` binary requests
on any sequence of replies, where `k` is the number of root basis words. The cost
of each request is `cost 1`. No validity assumption on the encoding is needed. -/
theorem isCostBounded_sampleReedSolomonEncodedPath (cost : ℕ → ℕ) (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) :
    OracleComp.IsCostBounded cost (sampleReedSolomonEncodedPath width table parent)
      (reedSolomonTapeBudget parent.length * cost 1) := by
  have loop (rounds : ℕ) (path : ReedSolomonEncodedPath) :
      OracleComp.IsCostBounded cost
        (OracleComp.iterate rounds (ReedSolomonEncodedPath.advance width table) path)
        (reedSolomonTapeBudget path.basis.length * cost 1) := by
    induction rounds generalizing path with
    | zero => exact .pure _ _
    | succ rounds ih =>
      rw [OracleComp.iterate_succ_bind, ReedSolomonEncodedPath.advance]
      split
      · rename_i hactive
        rw [bind_map_left]
        let k := path.basis.length
        have hk : 7 ≤ k := hactive
        let childCount (row : Bool) :=
          (reedSolomonPathStep width table path.basis row []).child.length
        refine (isCostBounded_bind_sampleReedSolomonPathStep cost width table path.basis
          (budget := (reedSolomonTapeBudget k - 1) * cost 1)
          (tailCost := fun row => reedSolomonTapeBudget (childCount row) * cost 1)
          ?_ ?_).mono ?_
        · intro row
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (encodedBranch_budget_le width table path.basis row [] hk)
        · intro row mask
          have hlen :
              (reedSolomonPathStep width table path.basis row mask).child.length = childCount row :=
            (length_reedSolomonPathStep_child _ _ _ _ _).trans
              (length_reedSolomonPathStep_child _ _ _ _ _).symm
          simpa only [ReedSolomonEncodedPath.extend, hlen] using
            ih (path.extend (reedSolomonPathStep width table path.basis row mask))
        · have hbudget : 1 + (reedSolomonTapeBudget k - 1) ≤
              reedSolomonTapeBudget k := by
            dsimp only [reedSolomonTapeBudget]
            omega
          simpa only [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right (cost 1) hbudget
      · rename_i hterminal
        rw [pure_bind, OracleComp.iterate_eq_pure rounds _ path]
        · exact .pure _ _
        · simp only [ReedSolomonEncodedPath.advance, ite_eq_right hterminal]
  exact loop _ ⟨[], parent⟩

private def replayAdvance (width : ℕ) (table : List (List (List Bool)))
    (state : ReedSolomonEncodedPath × List Bool) : ReedSolomonEncodedPath × List Bool :=
  let (path, tape) := state
  if 6 < path.basis.length then
    let row := tape.headD false
    let maskLength := reedSolomonMaskLength path.basis.length row
    let step := reedSolomonPathStep width table path.basis row (tape.tail.take maskLength)
    (path.extend step, tape.tail.drop maskLength)
  else
    state

open ComputableInPolyTime in
private theorem computableInPolyTime_replayAdvance :
    ComputableInPolyTime (fun p : (ℕ × List (List (List Bool))) ×
        (ReedSolomonEncodedPath × List Bool) => replayAdvance p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary BinaryField.encTable)
        (encProd ReedSolomonEncodedPath.enc encBits))
      (encProd ReedSolomonEncodedPath.enc encBits) := by
  let parameters := encProd encUnary BinaryField.encTable
  let state := encProd ReedSolomonEncodedPath.enc encBits
  have hparameters := fst parameters state
  have hstate := snd parameters state
  have hpath := hstate.fst'
  have hbasis := ReedSolomonEncodedPath.enc_basis_polyTime hpath
  have hsize := (length_list encBits).comp hbasis
  have htape := hstate.snd'
  have hrow := bitsHeadDWithInput htape (const false)
  have htail := bitsTail.comp htape
  have hcount := computableInPolyTime_reedSolomonMaskLength hsize hrow
  have hstep := computableInPolyTime_reedSolomonPathStep hparameters.fst' hparameters.snd'
    hbasis hrow (htail.bitsTakeWithInput hcount)
  exact ite_decide (unary_lt' (const 6) hsize)
    ((ReedSolomonEncodedPath.computableInPolyTime_extend hpath hstep).prod
      (htail.bitsDropWithInput hcount)) hstate

/-- Use a saved tape to choose branches and masks, keeping the unused suffix. A terminal
path leaves the tape untouched. At each nonterminal node the first available bit selects
the branch. A missing branch bit defaults to false, and missing mask coefficients are zero. -/
def replayReedSolomonEncodedPath (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) : StateM (List Bool) ReedSolomonEncodedPath :=
  fun tape =>
    (replayAdvance width table)^[Nat.clog 2 (parent.length - 5)] (⟨[], parent⟩, tape)

private theorem eval_iterate_advance_eq_replay (width : ℕ) (table : List (List (List Bool)))
    (rounds : ℕ) (path : ReedSolomonEncodedPath) {tapeLength : ℕ}
    (hbudget : reedSolomonTapeBudget path.basis.length ≤ tapeLength) :
    ProbComp.eval (OracleComp.iterate rounds (ReedSolomonEncodedPath.advance width table) path) =
      (BitString.uniformList tapeLength).map (fun tape =>
        ((replayAdvance width table)^[rounds] (path, tape)).1) := by
  induction rounds generalizing path tapeLength with
  | zero =>
    rw [OracleComp.iterate_zero, ProbComp.eval_pure]
    exact (PMF.map_const _ _).symm
  | succ rounds ih =>
    by_cases hactive : 6 < path.basis.length
    · have hrank : path.basis.length ≤ tapeLength := (Nat.le_add_right _ _).trans hbudget
      obtain ⟨rest, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : tapeLength ≠ 0)
      rw [OracleComp.iterate_succ_bind, ReedSolomonEncodedPath.advance, ite_eq_left hactive,
        bind_map_left, ProbComp.eval_bind, BitString.uniformList_succ, PMF.map_bind]
      simp only [eval_sampleReedSolomonPathStep, PMF.bind_map, PMF.bind_bind, PMF.map_comp]
      congr 1
      funext row
      let maskLength := reedSolomonMaskLength path.basis.length row
      have hmask : maskLength ≤ rest := by
        have h := encodedBranch_budget_le width table path.basis row [] hactive
        omega
      let next (mask tail : List Bool) :=
        ((replayAdvance width table)^[rounds]
          (path.extend (reedSolomonPathStep width table path.basis row mask), tail)).1
      have hreplay : (fun tape => ((replayAdvance width table)^[rounds + 1] (path, tape)).1) ∘
          List.cons row =
          (fun tape => next (tape.take maskLength) (tape.drop maskLength)) := by
        funext tape
        simp only [Function.comp_apply, Function.iterate_succ_apply, replayAdvance,
          ite_eq_left hactive, List.headD_cons, List.tail_cons, maskLength, next]
      rw [hreplay, show rest = maskLength + (rest - maskLength) by omega,
        BitString.uniformList_map_split]
      congr 1
      funext mask
      apply ih
      have h := encodedBranch_budget_le width table path.basis row mask hactive
      dsimp only [ReedSolomonEncodedPath.extend, maskLength] at *
      omega
    · rw [OracleComp.iterate_eq_pure]
      · rw [ProbComp.eval_pure]
        have hfixed (tape : List Bool) :
            replayAdvance width table (path, tape) = (path, tape) := by
          simp only [replayAdvance, ite_eq_right hactive]
        have hconst : (fun tape =>
            ((replayAdvance width table)^[rounds + 1] (path, tape)).1) =
              Function.const _ path := by
          funext tape
          rw [Function.iterate_fixed (hfixed tape)]
          rfl
        rw [hconst, PMF.map_const]
      · simp only [ReedSolomonEncodedPath.advance, ite_eq_right hactive]

/-- Averaging the fixed-tape traversal recovers the sampler with the same coin budget.
Only the path is returned by the sampler, so the law discards the unused suffix. -/
theorem eval_sampleReedSolomonEncodedPath_eq_replay (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) :
    ProbComp.eval (sampleReedSolomonEncodedPath width table parent) =
      (BitString.uniformList (reedSolomonTapeBudget parent.length)).map
        (fun tape => ((replayReedSolomonEncodedPath width table parent).run tape).1) :=
  eval_iterate_advance_eq_replay width table _ ⟨[], parent⟩ le_rfl

private def pathRounds (rank : ℕ) : ℕ := Nat.clog 2 (rank - 5)

private def pathWordBound (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) : ℕ := (encList encBits parent).length + width + table.length

private def basisEncodingBound (rank wordBound : ℕ) : ℕ := rank * (2 * wordBound + 1)

private def frameEncodingBound (rank wordBound : ℕ) : ℕ :=
  2 * basisEncodingBound rank wordBound + 4 + wordBound

private def pathEncodingBound (rank wordBound : ℕ) : ℕ :=
  2 * (pathRounds rank * (2 * frameEncodingBound rank wordBound + 1)) + 1 +
    basisEncodingBound rank wordBound

private def pathInvariant (rank wordBound i : ℕ) (path : ReedSolomonEncodedPath) : Prop :=
  path.basis.length ≤ rank ∧
  (∀ word ∈ path.basis, word.length ≤ wordBound) ∧
  path.frames.length ≤ i ∧
  (∀ frame ∈ path.frames, (ReedSolomonPathFrame.enc frame).length ≤
    frameEncodingBound rank wordBound) ∧
  pathRounds path.basis.length ≤ pathRounds rank - i

private theorem pathInvariant_initial (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) :
    pathInvariant parent.length (pathWordBound width table parent) 0 ⟨[], parent⟩ := by
  refine ⟨le_rfl, ?_, Nat.zero_le _, ?_, by simp⟩
  · intro word hword
    exact (length_le_encList_of_mem encBits hword).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · simp

private theorem pathInvariant_wait {rank wordBound i : ℕ} {path : ReedSolomonEncodedPath}
    (hpath : pathInvariant rank wordBound i path) (hterminal : path.basis.length ≤ 6) :
    pathInvariant rank wordBound (i + 1) path := by
  obtain ⟨hr, hw, hlen, hframes, _⟩ := hpath
  have hzero := Nat.clog_of_right_le_one (b := 2)
    (show path.basis.length - 5 ≤ 1 by omega)
  exact ⟨hr, hw, hlen.trans (Nat.le_succ _), hframes, hzero.le.trans (Nat.zero_le _)⟩

private theorem pathInvariant_extend {rank wordBound i : ℕ} {path : ReedSolomonEncodedPath}
    (hpath : pathInvariant rank wordBound i path) (hactive : 6 < path.basis.length)
    {width : ℕ} {table : List (List (List Bool))} (hwidth : width ≤ wordBound)
    (htable : table.length ≤ wordBound) (row : Bool) (mask : List Bool) :
    pathInvariant rank wordBound (i + 1)
      (path.extend (reedSolomonPathStep width table path.basis row mask)) := by
  rcases hpath with ⟨hr, hw, hlen, hframes, hbudget⟩
  let step := reedSolomonPathStep width table path.basis row mask
  obtain ⟨hparent, hchoice, hchild, hwords⟩ :=
    reedSolomonPathStep_bounds width table path.basis row mask hw hwidth htable
  have hdecrease : pathRounds step.child.length + 1 ≤ pathRounds path.basis.length :=
    AdditiveReedSolomonPath.child_clog_lt hactive hchild
  refine ⟨hchild.trans (by omega), hwords, ?_, ?_, ?_⟩
  · simpa only [ReedSolomonEncodedPath.extend, List.length_append, List.length_singleton] using
      Nat.add_le_add_right hlen 1
  · intro frame hframe
    simp only [ReedSolomonEncodedPath.extend, List.mem_append, List.mem_singleton] at hframe
    rcases hframe with hframe | rfl
    · exact hframes frame hframe
    · have henc : (encList encBits step.frame.parent).length ≤
          basisEncodingBound rank wordBound := by
        rw [hparent]
        exact length_encList_le_mul encBits hr hw
      change (ReedSolomonPathFrame.enc step.frame).length ≤ _
      rw [ReedSolomonPathFrame.enc_apply, length_encProd, length_encProd]
      change 2 * (encList encBits step.frame.parent).length + 1 +
        (2 * 1 + 1 + step.frame.choice.length) ≤ _
      change step.frame.choice.length ≤ width at hchoice
      change _ ≤ 2 * basisEncodingBound rank wordBound + 4 + wordBound
      omega
  · change pathRounds step.child.length ≤ pathRounds rank - (i + 1)
    omega

private theorem length_le_of_pathInvariant {rank wordBound i : ℕ} {path : ReedSolomonEncodedPath}
    (hi : i ≤ pathRounds rank) (hpath : pathInvariant rank wordBound i path) :
    (ReedSolomonEncodedPath.enc path).length ≤ pathEncodingBound rank wordBound := by
  obtain ⟨hr, hw, hlen, hframes, _⟩ := hpath
  have hb := length_encList_le_mul encBits hr hw
  have hf := length_encList_le_mul ReedSolomonPathFrame.enc (hlen.trans hi) hframes
  simp only [ReedSolomonEncodedPath.enc_apply, ReedSolomonEncodedPath.encFields, length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hf) 1) hb

open ComputableInPolyTime in
private theorem computableInPolyTime_pathRounds {γ : Type} {input : γ ↪ List Bool}
    {parent : γ → List (List Bool)}
    (hparent : ComputableInPolyTime parent input (encList encBits)) :
    ComputableInPolyTime (fun x => pathRounds (parent x).length) input encUnary :=
  (unary_clog_const 2).comp (unary_sub' ((length_list encBits).comp hparent) (const 5))

open ComputableInPolyTime in
private theorem polyBounded_pathEncodingBound {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits)) :
    PolyBounded (fun x => (input x).length)
      (fun x => pathEncodingBound (parent x).length
        (pathWordBound (width x) (table x) (parent x))) := by
  have hword := (hparent.polyBounded_length.add hwidth.polyBounded).add
    ((length_list (encList encBits)).comp htable).polyBounded
  have hbasis := ((length_list encBits).comp hparent).polyBounded.mul
    (((PolyBounded.const 2).mul hword).add (.const 1))
  have hframe := (((PolyBounded.const 2).mul hbasis).add (.const 4)).add hword
  exact (((PolyBounded.const 2).mul ((computableInPolyTime_pathRounds hparent).polyBounded.mul
    (((PolyBounded.const 2).mul hframe).add (.const 1)))).add (.const 1)).add hbasis

open ComputableInPolyTime in
private theorem sampleReedSolomonEncodedPath_spec {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits)) :
    IsPPTOn input ReedSolomonEncodedPath.enc
      (fun x => sampleReedSolomonEncodedPath (width x) (table x) (parent x)) ∧
    ∀ x path, path ∈ (ProbComp.eval
      (sampleReedSolomonEncodedPath (width x) (table x) (parent x))).support →
      path.basis.length ≤ 6 := by
  let invariant (x : γ) := pathInvariant (parent x).length
    (pathWordBound (width x) (table x) (parent x))
  have hpreserve (x : γ) (i : ℕ) (path : ReedSolomonEncodedPath)
      (_ : i < pathRounds (parent x).length) (hpath : invariant x i path)
      (next : ReedSolomonEncodedPath)
      (hnext : next ∈ (ProbComp.eval
        (ReedSolomonEncodedPath.advance (width x) (table x) path)).support) :
      invariant x (i + 1) next := by
    unfold ReedSolomonEncodedPath.advance at hnext
    split at hnext
    · rename_i hactive
      rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hnext
      obtain ⟨step, hstep, rfl⟩ := hnext
      obtain ⟨row, mask, rfl⟩ := mem_support_sampleReedSolomonPathStep hstep
      exact pathInvariant_extend hpath hactive
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _) row mask
    · rename_i hterminal
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
      subst next
      exact pathInvariant_wait hpath (Nat.le_of_not_gt hterminal)
  have hloop := IsPPTOn.iterateWith_spec (computableInPolyTime_pathRounds hparent)
    (ReedSolomonEncodedPath.enc_mk_polyTime (const []) hparent)
    (ReedSolomonEncodedPath.isPPTOn_advance hwidth htable) invariant
    (fun x => pathInvariant_initial (width x) (table x) (parent x)) hpreserve
    (polyBounded_pathEncodingBound hwidth htable hparent)
    (fun _ _ _ hi hpath => length_le_of_pathInvariant hi hpath)
  refine ⟨hloop.1, fun x path hpath => ?_⟩
  have hr := (hloop.2 x path hpath).2.2.2.2
  rw [Nat.sub_self] at hr
  have hterminal := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hr
  simp only [pow_zero] at hterminal
  omega

open ComputableInPolyTime in
/-- Replay, including its unused suffix, takes deterministic polynomial time in the unary
width, multiplication table, framed root basis and tape. Arbitrary tape lengths are admitted. -/
theorem computableInPolyTime_replayReedSolomonEncodedPath {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    {tape : γ → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits))
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun x => (replayReedSolomonEncodedPath (width x) (table x)
      (parent x)).run (tape x)) input (encProd ReedSolomonEncodedPath.enc encBits) := by
  let invariant (x : γ) (i : ℕ) (state : ReedSolomonEncodedPath × List Bool) :=
    pathInvariant (parent x).length (pathWordBound (width x) (table x) (parent x)) i state.1 ∧
      state.2.length ≤ (tape x).length
  have hpreserve (x : γ) (i : ℕ) (state : ReedSolomonEncodedPath × List Bool)
      (_ : i < pathRounds (parent x).length) (hstate : invariant x i state) :
      invariant x (i + 1) (replayAdvance (width x) (table x) state) := by
    obtain ⟨path, remaining⟩ := state
    simp only [replayAdvance]
    split
    · rename_i hactive
      refine ⟨pathInvariant_extend hstate.1 hactive
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _) _ _, ?_⟩
      rw [List.length_drop, List.length_tail]
      exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hstate.2)
    · exact ⟨pathInvariant_wait hstate.1 (Nat.le_of_not_gt ‹_›), hstate.2⟩
  have hpathSize := polyBounded_pathEncodingBound hwidth htable hparent
  exact (iterateWith_spec (step := fun p => replayAdvance p.1 p.2)
    (hwidth.prod htable) (computableInPolyTime_pathRounds hparent)
    ((ReedSolomonEncodedPath.enc_mk_polyTime (const []) hparent).prod htape)
    computableInPolyTime_replayAdvance invariant
    (fun x => ⟨pathInvariant_initial (width x) (table x) (parent x), le_rfl⟩) hpreserve
    ((((PolyBounded.const 2).mul hpathSize).add (.const 1)).add htape.polyBounded_length)
    (fun _ _ state hi hstate => by
      rw [length_encProd]
      exact Nat.add_le_add
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (length_le_of_pathInvariant hi hstate.1)) 1)
        hstate.2)).1

/-- Sampling the whole encoded path is strict PPT in the unary width, multiplication table,
and framed root basis. -/
theorem isPPTOn_sampleReedSolomonEncodedPath {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits)) :
    IsPPTOn input ReedSolomonEncodedPath.enc
      (fun x => sampleReedSolomonEncodedPath (width x) (table x) (parent x)) :=
  (sampleReedSolomonEncodedPath_spec hwidth htable hparent).1

/-- Every supported traversal reaches a basis of at most six words. -/
theorem length_basis_le_of_mem_support_sampleReedSolomonEncodedPath
    {width : ℕ} {table : List (List (List Bool))} {parent : List (List Bool)}
    {path : ReedSolomonEncodedPath}
    (h : path ∈ (ProbComp.eval (sampleReedSolomonEncodedPath width table parent)).support) :
    path.basis.length ≤ 6 :=
  (sampleReedSolomonEncodedPath_spec (input := encBool) (.const width) (.const table)
    (.const parent)).2 false path h

private theorem eval_iterate_advance_of_ge (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) {rounds : ℕ} (hrounds : Nat.clog 2 (parent.length - 5) ≤ rounds) :
    ProbComp.eval (OracleComp.iterate rounds (ReedSolomonEncodedPath.advance width table)
      ⟨[], parent⟩) = ProbComp.eval (sampleReedSolomonEncodedPath width table parent) := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hrounds
  rw [OracleComp.iterate_add, ProbComp.eval_bind]
  change (ProbComp.eval (sampleReedSolomonEncodedPath width table parent)).bind _ = _
  refine (Probability.PMF.bind_congr_on_support _ _ _ ?_).trans (PMF.bind_pure _)
  intro path hpath
  have hterminal := length_basis_le_of_mem_support_sampleReedSolomonEncodedPath hpath
  rw [OracleComp.iterate_eq_pure, ProbComp.eval_pure]
  simp only [ReedSolomonEncodedPath.advance, ite_eq_right (Nat.not_lt.mpr hterminal)]

/-- At a nonterminal node, the verifier's clocked traversal has the law of one sampled
descent followed by a fresh traversal from the child. The first frame precedes the
child's frames. The equation holds for arbitrary words and multiplication tables. -/
theorem eval_sampleReedSolomonEncodedPath_of_large (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (hlarge : 6 < parent.length) :
    ProbComp.eval (sampleReedSolomonEncodedPath width table parent) =
      (ProbComp.eval (sampleReedSolomonPathStep width table parent)).bind fun step =>
        (ProbComp.eval (sampleReedSolomonEncodedPath width table step.child)).map
          fun child => ⟨step.frame :: child.frames, child.basis⟩ := by
  let advance := ReedSolomonEncodedPath.advance width table
  let rounds := Nat.clog 2 (parent.length - 5)
  have hpos : 0 < rounds := Nat.clog_pos (by decide) (by omega)
  have hrounds : rounds - 1 + 1 = rounds := by omega
  change ProbComp.eval (OracleComp.iterate rounds advance ⟨[], parent⟩) = _
  rw [← hrounds, OracleComp.iterate_succ_bind]
  have hfirst : advance ⟨[], parent⟩ =
      (fun step : ReedSolomonPathStep => ⟨[step.frame], step.child⟩) <$>
        sampleReedSolomonPathStep width table parent := by
    simp only [advance, ReedSolomonEncodedPath.advance, hlarge, ite_true]
    rfl
  rw [hfirst, bind_map_left, ProbComp.eval_bind]
  apply Probability.PMF.bind_congr_on_support
  intro step hstep
  have hchild : step.child.length ≤ parent.length / 2 + 3 := by
    obtain ⟨row, mask, rfl⟩ := mem_support_sampleReedSolomonPathStep hstep
    rw [length_reedSolomonPathStep_child]
    split <;> omega
  have hremaining : Nat.clog 2 (step.child.length - 5) ≤ rounds - 1 :=
    Nat.le_sub_one_of_lt (AdditiveReedSolomonPath.child_clog_lt hlarge hchild)
  let prepend (path : ReedSolomonEncodedPath) : ReedSolomonEncodedPath :=
    ⟨step.frame :: path.frames, path.basis⟩
  have hprepend (path : ReedSolomonEncodedPath) : advance (prepend path) =
      prepend <$> advance path := by
    simp only [advance, prepend, ReedSolomonEncodedPath.advance]
    split
    · rw [Functor.map_map]
      rfl
    · simp only [map_pure]
  have hiter := OracleComp.iterate_map (rounds - 1) advance advance prepend hprepend
    (⟨[], step.child⟩ : ReedSolomonEncodedPath)
  change ProbComp.eval (OracleComp.iterate (rounds - 1) advance (prepend ⟨[], step.child⟩)) = _
  rw [hiter, ProbComp.eval_map, eval_iterate_advance_of_ge width table step.child hremaining]

end Cslib.PCP
