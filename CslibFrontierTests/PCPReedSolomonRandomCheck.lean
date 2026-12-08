/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module

-- Evaluate reedSolomonColumnBasisWords and reedSolomonRowBasisWords.
import all CslibFrontier.Computability.PCP.ReedSolomonEncodedBasis
-- Evaluate the fixed-tape traversal through its internal transition.
import all CslibFrontier.Computability.PCP.ReedSolomonEncodedPath
-- Replay sampleReedSolomonPathStep and evaluate the deterministic reedSolomonPathStep.
import all CslibFrontier.Computability.PCP.ReedSolomonEncodedStep
-- Replay the assembled reedSolomonEncodedOracleCheck and its leaf continuation.
import all CslibFrontier.Computability.PCP.ReedSolomonEncodedVerifier
import all CslibFrontier.Computability.PCP.ReedSolomonLeafCheck -- Unfold reedSolomonLeafOracleCheck.
-- Evaluate ofSourceRows and ofPathFrames and replay the plan's read and assemble.
import all CslibFrontier.Computability.PCP.ReedSolomonLeafRequests
import CslibFrontier.Computability.PCP.ReedSolomonRandomCheck
-- Evaluate the codec, reedSolomonWordProofOracle and the word-routing functions.
import all CslibFrontier.Computability.PCP.ReedSolomonWordOracle
-- Evaluate subspaceEvalWords through its private subspaceEvalStep.
import all CslibFrontier.Computability.PolyTime.SubspacePolynomial
import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Languages.Probabilistic.Simulation
import Mathlib.Data.Finset.Sort

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPReedSolomonRandomCheck

open Cslib Cslib.PCP
open Module

/-- Replay the fair choices using the same Boolean enumeration as `ProbComp.uniform`. -/
private noncomputable def tapeOracle (q : ℕ) : StateM (List Bool) (unifSpec q) := fun tape =>
  (if h : q = 1 then h.symm ▸ Fintype.equivFin Bool (tape.headD false) else 0, tape.drop 1)

private theorem interpret_uniformBool (tape : List Bool) :
    (OracleComp.interpret tapeOracle (ProbComp.uniform Bool)).run tape =
      (tape.headD false, tape.drop 1) := by
  rw [ProbComp.uniform, PFunctor.FreeM.map_eq_map, OracleComp.interpret_map,
    ProbComp.unifFin, OracleComp.interpret_query]
  rw [StateT.run_map]
  change ((Fintype.equivFin Bool).symm (Fintype.equivFin Bool (tape.headD false)),
    tape.drop 1) = _
  rw [Equiv.symm_apply_apply]

private theorem interpret_sampleList_append (mask suffix : List Bool) :
    (OracleComp.interpret tapeOracle (BitString.sampleList mask.length)).run (mask ++ suffix) =
      (mask, suffix) := by
  induction mask with
  | nil => rfl
  | cons bit mask ih =>
    simp only [List.length_cons, List.cons_append, BitString.sampleList,
      OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
      interpret_uniformBool, List.headD_cons, List.drop_succ_cons, List.drop_zero]
    dsimp only [Bind.bind, Pure.pure, Id.instMonad]
    rw [ih]

private theorem interpret_sampleList (tape : List Bool) :
    (OracleComp.interpret tapeOracle (BitString.sampleList tape.length)).run tape =
      (tape, []) := by
  simpa only [List.append_nil] using interpret_sampleList_append tape []

private theorem interpret_sampleReedSolomonPathStep
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool))
    (row : Bool) (mask suffix : List Bool)
    (hmask : mask.length = reedSolomonMaskLength parent.length row) :
    (OracleComp.interpret tapeOracle (sampleReedSolomonPathStep width table parent)).run
        (row :: (mask ++ suffix)) =
      (reedSolomonPathStep width table parent row mask, suffix) := by
  simp only [sampleReedSolomonPathStep, OracleComp.interpret_bind, OracleComp.interpret_map,
    StateT.run_bind, StateT.run_map, interpret_uniformBool, List.headD_cons, List.drop_succ_cons,
    List.drop_zero]
  change (fun result : List Bool × List Bool =>
    (reedSolomonPathStep width table parent row result.1, result.2))
      ((OracleComp.interpret tapeOracle
        (BitString.sampleList (reedSolomonMaskLength parent.length row))).run (mask ++ suffix)) = _
  rw [← hmask, interpret_sampleList_append]

private def firstRowLabel {F : Type} [Field F] [Algebra (ZMod 2) F]
    {bases : ReedSolomonBases F} {L : Submodule (ZMod 2) F} :
    AdditiveReedSolomonPath bases L → Option F
  | .row _ label _ => some label.val
  | _ => none

-- At the first recursive dimension, the first row-label bit selects parent index 3.
private theorem decode_first_suffix_bit {F : Type} [Field F] [Algebra (ZMod 2) F] {k : ℕ}
    (hk : k = 7) (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) :
    (BinaryField.fieldOfBits (AdditiveReedSolomonPath.basisSpanIndices hv
      (Finset.Ici (⟨k / 2, by omega⟩ : Fin k))) [true, false, false, false]).val =
      v ⟨3, by omega⟩ := by
  subst k
  let indices := Finset.Ici (3 : Fin 7)
  let first : Fin indices.card := ⟨0, by decide⟩
  have hbits (i : Fin indices.card) :
      [true, false, false, false].getD i false = decide (i = first) := by
    revert i
    decide
  rw [BinaryField.fieldOfBits, BinaryField.ofBits]
  erw [Finset.sum_eq_single first]
  · rw [hbits, decide_eq_true rfl, BitString.bitEquiv_symm_true, one_smul,
      AdditiveReedSolomonPath.coe_basisSpanIndices_apply]
    change v (indices.orderEmbOfFin rfl ⟨0, by decide⟩) = v 3
    rw [Finset.orderEmbOfFin_zero]
    congr 1
  · intro i _ hi
    rw [hbits, decide_eq_false hi, BitString.bitEquiv_symm_false, zero_smul]
  · simp

-- The leading true chooses the row branch and the next four bits select its first coefficient.
example {F : Type} [Field F] [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F]
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) (hk : finrank (ZMod 2) L = 7) :
    firstRowLabel ((OracleComp.interpret tapeOracle (AdditiveReedSolomonPath.sampler bases L)).run
      [true, true, false, false, false]).1 = some (bases L ⟨3, by omega⟩).val := by
  rw [AdditiveReedSolomonPath.sampler.eq_def,
    dite_eq_right (by omega : ¬finrank (ZMod 2) L ≤ 6)]
  simp only [PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.map_eq_map,
    OracleComp.interpret_bind, StateT.run_bind,
    interpret_uniformBool, List.headD_cons, List.drop_succ_cons, List.drop_zero,
    AdditiveReedSolomonPath.uniformBasisBits]
  dsimp only [Bind.bind, Id.instMonad]
  erw [ite_eq_left (rfl : true = true)]
  have hlength : (Finset.Ici (⟨finrank (ZMod 2) L / 2, by omega⟩ :
      Fin (finrank (ZMod 2) L))).card = [true, false, false, false].length := by
    rw [Fin.card_Ici]
    simp [hk]
  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_map,
    StateT.run_bind, StateT.run_map, hlength, interpret_sampleList]
  dsimp only [Bind.bind, Functor.map, Id.instMonad, firstRowLabel]
  exact congrArg some (decode_first_suffix_bit hk (Subtype.val ∘ bases L) _)

-- A proof query keeps the two cell coordinates in order after the terminal tag.
example {F : Type} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Basis (Fin n) (ZMod 2) F) (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) (h : 7 ≤ finrank (ZMod 2) L)
    (a : (reedSolomonSplitOfSubmodule bases L h).proofAddresses L) :
    (reedSolomonOracleCodec B bases L).encodeQuery (.inr (.value h a)) =
      (true, false :: false :: (List.ofFn (fun i => BitString.bitEquiv (B.repr a.val.1 i)) ++
        List.ofFn (fun i => BitString.bitEquiv (B.repr a.val.2 i)))) := rfl

-- A legacy row address prefixes the same row tag and field word to its child payload.
example {F : Type} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Basis (Fin n) (ZMod 2) F) (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) (h : 7 ≤ finrank (ZMod 2) L)
    (label : (reedSolomonSplitOfSubmodule bases L h).rowLabels)
    (a : AdditiveReedSolomonProofAddress bases
      ((reedSolomonSplitOfSubmodule bases L h).rowSpace label)) :
    let child := (reedSolomonOracleCodec B bases _).encodeQuery (.inr a)
    (reedSolomonOracleCodec B bases L).encodeQuery (.inr (.row h label a)) =
      (true, [false, true] ++ List.ofFn (BinaryField.basisEquivBits B label.val) ++ child.2) :=
  rfl

-- The four explicit coefficients of X³ + X + 1 select the width-three verifier.
example (basisWords : List (List Bool)) :
    (⟨[true, true, false, true], basisWords⟩ : ReedSolomonModulusInput).verify =
      reedSolomonEncodedOracleCheck 3 (BinaryField.fieldTable 3) basisWords := by
  have hmodulus : BinaryField.modulusBits 3 = [true, true, false, true] := by
    decide +kernel
  rw [← hmodulus]
  exact ReedSolomonModulusInput.verify_modulusBits (by decide) basisWords

-- The proof channel returns a stored row in bit order and the empty reply for a missing address.
example {F : Type} [Field F] [Algebra (ZMod 2) F] (B : Basis (Fin 2) (ZMod 2) F)
    (bases : ReedSolomonBases F) {L : Submodule (ZMod 2) F} (word : L → F) :
    let oracle := reedSolomonWordProofOracle B (bases := bases) word
      (cells := {[]}) (fun _ => ![true, false])
    oracle (true, []) = pure [true, false] ∧ oracle (true, [false]) = pure [] := by
  simp [reedSolomonWordProofOracle, List.ofFn_succ]

open Turing.MultiTapeTM in
-- The named routing row retains the point-then-index layout.
example (point : List Bool) (replyIndex : ℕ) :
    ReedSolomonLeafRoutingRow.enc ⟨point, replyIndex⟩ =
      encProd encBits encUnary (point, replyIndex) := rfl

-- The row order can differ from the request order. A reply can supply multiple points.
example :
    let plan : ReedSolomonLeafRequestPlan :=
      ⟨3, [(false, [true]), (true, [false])],
        [⟨[true, false, false], 2⟩, ⟨[false, true, false], 1⟩, ⟨[false, false, true], 2⟩,
          ⟨[false, true, true], 0⟩, ⟨[true, true, false], 3⟩]⟩
    plan.read.run (fun request =>
      pure (if request.1 then [false, true, true, true] else [true])) =
      pure [([true, false, false], [false, true, true]),
        ([false, true, false], [true, false, false]), ([false, false, true], [false, true, true]),
        ([false, true, true], [false, false, false]),
        ([true, true, false], [false, false, false])] := by
  simp only [ReedSolomonLeafRequestPlan.run_read]
  rfl

-- First occurrence determines the reply index. Equal payloads on opposite channels stay distinct.
example :
    let plan := ReedSolomonLeafRequestPlan.ofSourceRows 2
      [⟨[false, false], some (true, [true])⟩, ⟨[true, false], none⟩,
        ⟨[false, true], some (false, [true])⟩, ⟨[true, true], some (true, [true])⟩]
    plan.requests = [(true, [true]), (false, [true])] ∧
      plan.rows.map (·.replyIndex) = [1, 0, 2, 1] := by
  decide +kernel

-- The low selector bit chooses the first basis vector, and both selected vectors XOR.
example :
    reedSolomonLeafPointWords 3 [[true, false, true], [false, true, true]] =
      [[false, false, false], [true, false, true], [false, true, true], [true, true, false]] := by
  decide +kernel

-- Both parent-span membership and the vertical-coordinate test matter for the channel.
example :
    let pivots : Cslib.Complexity.ZModLinAlg.PivotBasis := [⟨0, [1, 0, 1]⟩]
    let x := [true, false, true]
    let graphY := [false, true, false]
    let outside := [false, false, true]
    reedSolomonTableRequest pivots x graphY graphY = (false, x) ∧
      reedSolomonTableRequest pivots outside graphY graphY =
        (true, [false, false] ++ outside ++ graphY) ∧
      reedSolomonTableRequest pivots x outside graphY =
        (true, [false, false] ++ x ++ outside) := by
  decide +kernel

-- In GF(8), the span of 1 and the basis generator contains those two points
-- but excludes the third basis vector. Evaluation preserves the point order.
example :
    let one := [true, false, false]
    let generator := [false, true, false]
    let outside := [false, false, true]
    let values := BinaryField.subspaceEvalWords (BinaryField.fieldTable 3)
      [one, generator] [one, outside, generator]
    values.length = 3 ∧ values.getD 0 [] = [false, false, false] ∧
      (values.getD 1 []).any id = true ∧ values.getD 2 [] = [false, false, false] := by
  decide +kernel

-- The odd-length parent keeps both suffix vectors in order after the vertical map.
example :
    let table := BinaryField.fieldTable 3
    let parent := [[true, false, false], [false, true, false], [false, false, true]]
    reedSolomonColumnBasisWords table parent = [[false, true, true], [false, true, false]] := by
  decide +kernel

-- A label in the common prefix takes the fallback, while an outside label is kept.
example :
    let word := fun i : Fin 7 => List.ofFn fun j : Fin 7 => decide (j = i)
    let parent := List.ofFn word
    reedSolomonRowBasisWords parent (word 4) = parent.take 5 ++ [word 5] ∧
      reedSolomonRowBasisWords parent (word 6) = parent.take 5 ++ [word 6] := by
  decide +kernel

-- A row mask starts at the split. A column mask starts at the first parent vector.
example :
    let word := fun i : Fin 7 => List.ofFn fun j : Fin 7 => decide (j = i)
    let parent := List.ofFn word
    let row := reedSolomonPathStep 7 [] parent true [false, false, false, true]
    let colParent := [[true, false, false], [false, true, false], [false, false, true]]
    let col := reedSolomonPathStep 3 (BinaryField.fieldTable 3) colParent false [true, false, false]
    row.frame.choice = word 6 ∧ row.child = parent.take 5 ++ [word 6] ∧
      col.frame.choice = [true, false, false] ∧
      col.child = [[false, true, true], [false, true, false]] := by
  decide +kernel

-- At dimension seven the row reads four coefficients and the column reads five.
example :
    let word := fun i : Fin 7 => List.ofFn fun j : Fin 7 => decide (j = i)
    let parent := List.ofFn word
    let suffix := [true, false]
    let step := OracleComp.interpret tapeOracle (sampleReedSolomonPathStep 7 [] parent)
    let row := step.run (true :: ([false, false, false, true] ++ suffix))
    let column := step.run (false :: ([false, false, false, false, true] ++ suffix))
    let shortRow := (replayReedSolomonEncodedPath 7 [] parent).run [true, true]
    row.1.frame.choice = word 6 ∧ row.2 = suffix ∧
      column.1.frame.choice = word 4 ∧ column.2 = suffix ∧
      shortRow.1.frames.map (fun frame => (frame.row, frame.choice)) = [(true, word 3)] ∧
        shortRow.2 = [] := by
  dsimp only
  rw [interpret_sampleReedSolomonPathStep _ _ _ true _ _ (by decide),
    interpret_sampleReedSolomonPathStep _ _ _ false _ _ (by decide)]
  decide +kernel

-- At rank eight the column step reaches a leaf before the two-round clock expires.
-- The spare round must preserve both the path and the unused random tape.
-- Replay uses the same tape consumption. An empty replay tape chooses the zero column label.
example :
    let parent := List.replicate 8 [true]
    let mask := [true, false, false, false, false, false]
    let suffix := [true, false]
    let tape := false :: (mask ++ suffix)
    let expected : ReedSolomonEncodedPath × List Bool :=
      (⟨[⟨parent, false, [true]⟩], List.replicate 4 []⟩, suffix)
    (OracleComp.interpret tapeOracle (sampleReedSolomonEncodedPath 1 [] parent)).run tape =
        expected ∧
      (replayReedSolomonEncodedPath 1 [] parent).run tape = expected ∧
      (replayReedSolomonEncodedPath 1 [] parent).run [] =
        (⟨[⟨parent, false, [false]⟩], List.replicate 4 []⟩, []) := by
  dsimp only
  refine ⟨?_, rfl, rfl⟩
  unfold sampleReedSolomonEncodedPath
  rw [show Nat.clog 2 ((List.replicate 8 [true]).length - 5) = 1 + 1 by decide,
    OracleComp.iterate_succ, OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind,
    ReedSolomonEncodedPath.advance, ite_eq_left (by decide : 6 < (List.replicate 8 [true]).length),
    OracleComp.interpret_bind, StateT.run_bind, OracleComp.interpret_map, StateT.run_map,
    interpret_sampleReedSolomonPathStep _ _ _ false _ _ (by decide)]
  dsimp only [Bind.bind, Id.instMonad, ReedSolomonEncodedPath.extend]
  rw [ReedSolomonEncodedPath.advance, ite_eq_right (by decide), OracleComp.interpret_pure]
  rfl

private def rankSevenWord (i : Fin 7) : List Bool := List.ofFn fun j : Fin 7 => decide (j = i)

private def rankSevenTable : List (List (List Bool)) :=
  BinaryField.powerMulTable [true, true, false, false, false, false, false, true]

private def rankSevenMask : List Bool := [false, true, false, false, false]

private def rankSevenProofAddress : List Bool :=
  [false, false] ++ rankSevenWord 1 ++ [true, true, false, false, true, true, false]

-- At rank seven, choose the column labelled by x over the table for x^7 + x + 1.
-- Both paths read the graph input and an off-graph proof cell, leaving the last bit untouched.
example :
    let logRequest (q : Bool × List Bool) :
        StateT (List (Bool × List Bool)) (StateM (List Bool)) (List Bool) :=
      fun log => pure ([], q :: log)
    let replay := OracleComp.sumHandler (fun n => StateT.lift (tapeOracle n)) logRequest
    let randomized := reedSolomonEncodedOracleCheck 7 rankSevenTable (List.ofFn rankSevenWord)
    let fixed := reedSolomonEncodedOracleCheckOnTape 7 rankSevenTable (List.ofFn rankSevenWord)
      (false :: rankSevenMask)
    let seesRequests (result : (Bool × List (Bool × List Bool)) × List Bool) :=
      (false, rankSevenWord 1) ∈ result.1.2 ∧
        (true, rankSevenProofAddress) ∈ result.1.2 ∧ result.2 = [true]
    seesRequests (((OracleComp.interpret replay randomized).run []).run
        (false :: (rankSevenMask ++ [true]))) ∧
      seesRequests (((OracleComp.interpret replay fixed).run []).run [true]) := by
  dsimp only
  constructor
  · rw [reedSolomonEncodedOracleCheck, OracleComp.run_interpret_bind,
      ProbOracleComp.interpret_sample, OracleComp.run_interpret_lift, StateT.run_bind,
      StateT.run_map]
    unfold sampleReedSolomonEncodedPath
    simp only [List.length_ofFn]
    rw [show Nat.clog 2 (7 - 5) = 0 + 1 by decide,
      OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind, ReedSolomonEncodedPath.advance,
      ite_eq_left (by decide), OracleComp.interpret_map, StateT.run_map,
      interpret_sampleReedSolomonPathStep _ _ _ false rankSevenMask [true]
        (by decide)]
    dsimp only [Bind.bind, Pure.pure, Id.instMonad, ReedSolomonEncodedPath.extend]
    decide +kernel
  · decide +kernel

private noncomputable def pairedRankSevenTrace (corrupt : Bool) :=
  let check := reedSolomonEncodedOracleCheckOnTapePaired (0 : Fin 3) 1 2 7 rankSevenTable
    (List.ofFn rankSevenWord) (false :: rankSevenMask) 1
  let logRequest (q : Fin 3 × List Bool) : StateM (List (Fin 3 × List Bool)) (List Bool) :=
    fun log => pure (if corrupt && q == (1, rankSevenProofAddress) then [true] else [], q :: log)
  let oracle := OracleComp.sumHandler (fun n => pure (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)))
    logRequest
  (OracleComp.interpret oracle check).run []

-- The off-graph address is read on both proof channels for the zero word. Corrupting the
-- original proof's reply at that address causes rejection before any read on the shifted channel.
example :
    (pairedRankSevenTrace false).1 = true ∧
    (1, rankSevenProofAddress) ∈ (pairedRankSevenTrace false).2 ∧
    (2, rankSevenProofAddress) ∈ (pairedRankSevenTrace false).2 ∧
    (pairedRankSevenTrace true).1 = false ∧
    (1, rankSevenProofAddress) ∈ (pairedRankSevenTrace true).2 ∧
    ((pairedRankSevenTrace true).2.any fun q => q.1 == 2) = false := by
  decide +kernel

-- Over GF(8) the terminal code has cutoff one. The data channel gives a constant word with
-- an excess reply bit. The pair accepts at exponent zero and rejects at exponent one because
-- the second check then sees X.
example :
    let table := BinaryField.powerMulTable [true, true, false, true]
    let basis := [[true, false, false], [false, true, false], [false, false, true]]
    let oracle := OracleComp.sumHandler (m := Id) (spec₁ := unifSpec)
      (spec₂ := fun _ : Fin 3 × List Bool => List Bool) (fun n => ⟨0, Nat.zero_lt_succ n⟩)
      (fun q : Fin 3 × List Bool => if q.1 = 0 then [true, false, false, true] else [])
    let run : ℕ → Bool := fun exponent => OracleComp.interpret (m := Id) oracle
      (reedSolomonEncodedOracleCheckOnTapePaired 0 1 2 3 table basis [] exponent)
    run 0 = true ∧ run 1 = false := by
  decide +kernel

-- With a three-vector basis, the router uses only the first vector for the vertical map.
-- At the second basis vector, the vertical coordinate is nonzero.
example :
    let table := BinaryField.fieldTable 3
    let x := [false, true, false]
    let parent := [[true, false, false], x, [false, false, true]]
    let graphY := [false, true, true]
    let otherY := [false, false, false]
    reedSolomonTableRequestOfBasis table parent x graphY = (false, x) ∧
      reedSolomonTableRequestOfBasis table parent x otherY =
        (true, [false, false] ++ x ++ otherY) := by
  decide +kernel

-- Pull back a row input to an off-graph cell, a column input to the graph,
-- and existing proof payloads through both branch tags.
example :
    let table := BinaryField.fieldTable 3
    let one := [true, false, false]
    let choice := [false, true, false]
    let parent := [one, choice, [false, false, true]]
    let height := [false, true, true]
    let proof := [false, false] ++ one ++ height
    reedSolomonPullbackRequest table parent true choice (false, one) = (true, proof) ∧
      reedSolomonPullbackRequest table parent false choice (false, height) = (false, choice) ∧
      reedSolomonPullbackRequest table parent true choice (true, proof) =
        (true, [false, true] ++ choice ++ proof) ∧
      reedSolomonPullbackRequest table parent false choice (true, proof) =
        (true, [true, false] ++ choice ++ proof) := by
  decide +kernel

-- The inner column produces an off-graph proof-cell address. The outer row prefixes it.
example :
    let table := BinaryField.fieldTable 3
    let rootLabel := [true, false, false]
    let childColumn := [false, true, false]
    let parent := [rootLabel, childColumn, [false, false, true]]
    let point := [false, false, false]
    let frames : List ReedSolomonPathFrame :=
      [⟨parent, true, rootLabel⟩, ⟨parent, false, childColumn⟩]
    reedSolomonPathRequest table frames point =
      (true, [false, true] ++ rootLabel ++ [false, false] ++ childColumn ++ point) := by
  decide +kernel

private def gf16Tail : List Bool := [true, true, false, false]

private def gf16OneReply (overlong : Bool) : List Bool :=
  if overlong then [true, false, false, false, true] else [true]

-- Cutoff one over GF(16) tests the nonzero constant one and its shift X. Both an
-- overlong data reply and a one-bit data reply extend to an accepting oracle.
example (overlong : Bool) :
    let B := BinaryField.modulusBasis gf16Tail
    let parent := List.ofFn (BinaryField.fieldBits B ∘ B)
    ∃ reply : Fin 3 × List Bool → List Bool,
      (∀ addr, reply (0, addr) = gf16OneReply overlong) ∧
      ∀ tape : List Bool, tape.length = 4 →
        ProbComp.eval ((reedSolomonEncodedOracleCheckOnTapePaired 0 1 2 4
          (BinaryField.powerMulTable (gf16Tail ++ [true])) parent tape 1).run
          (fun q => pure (reply q))) = PMF.pure true := by
  intro B parent
  let F := AdjoinRoot (polyOfBits (gf16Tail ++ [true]))
  have hcard : Nat.card F = 16 := by
    rw [Nat.card_congr B.equivFun.toEquiv, Nat.card_fun, Nat.card_fin,
      Nat.card_eq_fintype_card, ZMod.card]
    rfl
  have hmod : gf16Tail ++ [true] = BinaryField.modulusBits gf16Tail.length := by decide +kernel
  have hp : (1 : Polynomial F).degree < (1 : WithBot ℕ) := Polynomial.degree_one_le.trans_lt
    (by decide)
  have hdecode (x : F) : BinaryField.fieldOfBits B (gf16OneReply overlong) =
      (1 : Polynomial F).eval x := by
    rw [Polynomial.eval_one, BinaryField.fieldOfBits_modulusBasis]
    cases overlong <;>
      simpa [gf16OneReply, gf16Tail] using map_one (AdjoinRoot.mk (polyOfBits (gf16Tail ++ [true])))
  obtain ⟨reply, hdata, haccept⟩ := exists_proofs_canonicalPairedCheck_of_degree_lt
    (tail := gf16Tail) (by decide) hmod (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
    (cutoff := 1) (by rw [hcard]; decide) 1 hp (fun _ => gf16OneReply overlong) hdecode
  refine ⟨reply, hdata, fun tape htape => ?_⟩
  have h := haccept reply (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) tape htape
  rwa [hcard] at h

-- A row followed by a column keeps the branch tags and labels in root-to-cell order.
example {w : ℕ} (B : Basis (Fin w) (ZMod 2) (BinaryField w))
    (rowLabel columnLabel x y : BinaryField w) :
    let bits := fun v => List.ofFn (BinaryField.basisEquivBits B v)
    reedSolomonProofCellRequest B [.inl rowLabel, .inr columnLabel] x y =
      (true, [false, true] ++ bits rowLabel ++ ([true, false] ++ bits columnLabel ++
        ([false, false] ++ bits x ++ bits y))) := by
  rfl

-- The rank-seven root can read an off-graph cell, while its chosen row needs no proof.
example :
    let basis := (BinaryField.basis (by decide : 7 ≠ 0)).map Submodule.topEquiv.symm
    let v := Subtype.val ∘ basis
    let split := reedSolomonSplitOfBasis v (by decide)
    (0, split.vertical.eval (v 6)) ∈ reedSolomonBasisProofCells basis [] ∧
      reedSolomonBasisProofCells basis [.inl (v 6)] = ∅ := by
  classical
  intro basis v split
  have hv := basis.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hlabel : v 6 ∈ split.rowLabels :=
    Submodule.subset_span ⟨6, Finset.mem_Ici.mpr (by decide), rfl⟩
  have hinj := (reedSolomon_row_column_domains_of_basis v hv (by decide)).1
  constructor
  · rw [reedSolomonBasisProofCells_of_large basis (by decide)]
    refine ⟨⟨v 6, hlabel, zero_mem _, rfl⟩, ?_⟩
    intro hgraph
    exact hv.ne_zero 6 (hinj hlabel (zero_mem _) hgraph.2)
  · rw [reedSolomonBasisProofCells_of_large basis (by decide)]
    change (if v 6 ∈ split.rowLabels then
      reedSolomonBasisProofCells (reedSolomonRowBasis v hv (by decide) (v 6)) []
      else ∅) = ∅
    rw [ite_eq_left hlabel]
    exact reedSolomonBasisProofCells_of_small _ (by decide : 7 / 2 + 3 ≤ 6) []

-- Enumerating the two column points gives an off-graph proof request, then a graph request.
example :
    let table := BinaryField.fieldTable 3
    let column := [false, true, false]
    let parent := [[true, false, false], column, [false, false, true]]
    let zero := [false, false, false]
    let height := [false, true, true]
    let plan := ReedSolomonLeafRequestPlan.ofPathFrames 3 table [⟨parent, false, column⟩] [height]
    plan.requests = [(true, [false, false] ++ column ++ zero), (false, column)] ∧
      plan.rows.map (·.point) = [zero, height] ∧ plan.rows.map (·.replyIndex) = [1, 2] := by
  decide +kernel

end CslibFrontierTests.PCPReedSolomonRandomCheck
