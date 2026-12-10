/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.PRF.Invertible
import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Basic
import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Piano
import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Plinko
import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Relocation
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Tests for Single-Server Preprocessing PIR (Piano, Plinko, and Relocation)

Consolidated concrete witnesses, boundary checks, and choice-free axiom audits:
1. Generic preprocessing PIR non-vacuity (`downloadScheme`) and Piano `2 × 2` execution,
   all-`true` parity regression, primary-hint miss, and `M₂ = 0` backup-exhaustion witnesses.
2. Invertible PRF negative boundary (`emptyInverseIPRF`) and Plinko `c = 4, w = 2` regular-hint,
   backup-promotion, cache-hit, and post-promotion database update execution.
3. Wang–Ren Relocation multi-step chain trace (`1 → 3 → 2`), `history.Nodup` violation
   (`not_valid_s₁_dup`), self-selected empty cell (`idealUpdate`), and `realExperiment` support.
4. Choice-free `[propext]` axiom guards for `Piano.findHint_eq_some` and `Relocation.valid_init`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Protocols.PIR.Preprocessing

open Cslib Cslib.Crypto.PRF Cslib.Crypto.Protocols.PIR.Preprocessing

/-! ### 1. Generic preprocessing PIR and Piano witnesses -/

section Piano

open Cslib.Crypto.Protocols.PIR.Preprocessing.Piano

private def downloadScheme (ι : Type) : Scheme ι (ι → Bool) Bool Unit Unit where
  preprocess x := pure x
  query h i := pure (h i, ())
  answer _ _ := ()
  reconstruct b _ := b
  refresh h _ _ _ := pure h

example (ι : Type) :
    (downloadScheme ι).IsCorrect ∧ (downloadScheme ι).IsPerfectlyPrivateWith (pure ()) := by
  refine ⟨?_, ?_⟩
  · refine Scheme.isCorrect_of_forall_preprocess fun x is h₀ hmem => ?_
    simp only [downloadScheme, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hmem
    subst hmem
    induction is with
    | nil => exact Scheme.isCorrectFrom_nil _ _ _
    | cons i is ih =>
      refine Scheme.isCorrectFrom_cons fun h' β hmem => ?_
      simp only [Scheme.step, downloadScheme, bind_pure_comp, map_pure, ProbComp.eval_pure,
        PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨rfl, ih⟩
  · intro St adv x k st₀
    simp only [Scheme.realAdaptiveView, downloadScheme, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
    induction k generalizing st₀ with
    | zero => simp [Scheme.realAdaptiveFrom, idealAdaptiveView]
    | succ k ih =>
      simp [Scheme.realAdaptiveFrom, idealAdaptiveView, idealAdaptiveStep, Scheme.realAdaptiveStep,
        ih]

private def exampleDB : Fin 2 × Fin 2 → Bool
  | (0, 0) => true
  | (0, 1) => false
  | (1, 0) => true
  | (1, 1) => true

private def examplePrimarySets : Fin 2 → Fin 2 → Fin 2
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 1 => 0

private def exampleReplOffsets : Fin 2 → Fin 2 → Fin 2
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => 1

private def exampleBackupSets : Fin 2 → Fin 2 → Fin 2 → Fin 2
  | _, k, j => examplePrimarySets k j

private def exampleTable : HintTable 2 2 (Fin 2) (Fin 2) :=
  streamPreprocess exampleDB examplePrimarySets exampleReplOffsets exampleBackupSets

private def missPrimarySets : Fin 1 → Fin 2 → Fin 2 := fun _ _ => 1

private def missTable : HintTable 1 2 (Fin 2) (Fin 2) :=
  streamPreprocess exampleDB missPrimarySets exampleReplOffsets exampleBackupSets

/-- Concrete Piano execution: `findHint`, single- and two-query reconstruction, and primary-hint
miss boundary (`used 0` still increments to `1`, returning `false`). -/
example :
    findHint examplePrimarySets (0, 0) = some 0 ∧
      findHint examplePrimarySets (0, 1) = some 1 ∧
      (exampleTable.onlineStep exampleDB (0, 0)).2 = exampleDB (0, 0) ∧
      (exampleTable.onlineStep exampleDB (0, 0)).1.used 0 = 1 ∧
      (exampleTable.runOnlineSteps exampleDB [(0, 0), (0, 1)]).2 =
        [(0, 0), (0, 1)].map exampleDB ∧
      findHint missPrimarySets (0, 0) = none ∧
      (missTable.onlineStep exampleDB (0, 0)).1.used 0 = 1 ∧
      (missTable.onlineStep exampleDB (0, 0)).2 = false := by
  decide

private def allTrueDB : Fin 2 × Fin 2 → Bool := fun _ => true

private def allTrueTable : HintTable 2 2 (Fin 2) (Fin 2) :=
  streamPreprocess allTrueDB examplePrimarySets exampleReplOffsets exampleBackupSets

/-- Regression witness for `allTrueDB` (every set parity is `false`) across hint refresh. -/
example :
    ProbComp.eval
      (Prod.snd <$>
        (pianoIdealScheme 2 2 (Fin 2) (Fin 2)).runQueriesFrom allTrueDB allTrueTable
          [(0, 0), (0, 1)]) =
      PMF.pure [true, true] :=
  (HintTable.isCorrectFrom_pianoIdealScheme_of_canAnswerSeq (xs := [(0, 0), (0, 1)])
    (HintTable.valid_streamPreprocess allTrueDB examplePrimarySets exampleReplOffsets
      exampleBackupSets)
    ⟨⟨⟨0, rfl⟩, by decide⟩, ⟨⟨1, rfl⟩, by decide⟩, trivial⟩).1

/-- Backup-exhaustion boundary (`M₂ = 0`): `step` deterministically returns `(t, false)` without
mutating `t`. -/
private def exhaustedTable : HintTable 2 0 (Fin 2) (Fin 2) :=
  streamPreprocess allTrueDB examplePrimarySets (fun _ k => Fin.elim0 k) (fun _ k => Fin.elim0 k)

example :
    ProbComp.eval
      ((pianoIdealScheme 2 0 (Fin 2) (Fin 2)).step allTrueDB exhaustedTable (0, 0)) =
      PMF.pure (exhaustedTable, false) := by
  rw [HintTable.eval_step_pianoIdealScheme]
  rfl

/--
info: 'Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.findHint_eq_some' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms findHint_eq_some

end Piano

/-! ### 2. Invertible PRF negative boundary and Plinko `c = 4, w = 2` execution -/

section Plinko

open Cslib.Crypto.Protocols.PIR.Preprocessing.Plinko

private def emptyInverseIPRF : InvertiblePRF Unit (Fin 2) (Fin 2) where
  gen := pure ()
  eval _ x := x
  inv _ _ := ∅

example : ¬ emptyInverseIPRF.IsCorrectKey () := fun h => by
  simpa [emptyInverseIPRF] using (h 0 0).mpr rfl

private noncomputable abbrev exampleIPRF4 : InvertiblePRF (Fin 5 → Fin 2) (Fin 5) (Fin 2) :=
  idealInvertiblePRF (Fin 5) (Fin 2)

private theorem getHint_exampleIPRF4 (st : PlinkoState 4 2 3 2 (Fin 5 → Fin 2))
    (x : Fin 4 × Fin 2) :
    getHint exampleIPRF4 st x = getHintScan exampleIPRF4 st x :=
  getHint_eq_getHintScan st x (isCorrectKey_idealInvertiblePRF _)

private def exampleDB4 (x : Fin 4 × Fin 2) : Bool :=
  ![![true, false], ![false, true], ![true, true], ![false, true]] x.1 x.2

private def exampleKeys4 : Fin 4 → Fin 5 → Fin 2 :=
  ![![0, 1, 0, 1, 0], ![1, 0, 1, 0, 1], ![0, 0, 1, 1, 0], ![1, 1, 1, 0, 1]]

private def exampleRegBlocks4 : Fin 5 → Finset (Fin 4) :=
  ![{0, 1, 2}, {1, 2, 3}, {0, 2, 3}, {0, 1, 2}, {0, 1, 2}]

private def exampleBackupBlocks4 : Fin 5 → Finset (Fin 4) :=
  ![{0, 1}, {0, 1}, {0, 1}, {0, 1}, {2, 3}]

private noncomputable abbrev exampleState4 : PlinkoState 4 2 3 2 (Fin 5 → Fin 2) :=
  streamPreprocess exampleIPRF4 exampleDB4 exampleKeys4 exampleRegBlocks4 exampleBackupBlocks4

private theorem exampleState4_valid : exampleState4.Valid exampleIPRF4 exampleDB4 :=
  PlinkoState.valid_streamPreprocess (nReg := 3) (nBackup := 2) exampleIPRF4 exampleDB4
    exampleKeys4 exampleRegBlocks4 exampleBackupBlocks4

private theorem exampleState4_canAnswerSeq :
    exampleState4.CanAnswerSeq exampleIPRF4 exampleDB4 [(0, 0), (3, 0), (0, 0)] := by
  refine ⟨Or.inr ?_, Or.inr ?_, Or.inl ?_, trivial⟩ <;>
    simp only [PlinkoState.nextState, getHint_exampleIPRF4] <;> decide

/-- Concrete Plinko `c = 4, w = 2` trace: regular hint lookup, backup promotion of slot `3`,
promoted-hint lookup with effective block set `{0, 2, 3}`, and post-promotion database update. -/
example :
    let st1 := exampleState4.nextState exampleIPRF4 exampleDB4 (0, 0)
    let upd := updateHint exampleIPRF4 (updateDB exampleDB4 (0, 0) false).1 st1
    (getHintScan exampleIPRF4 exampleState4 (0, 0)).map MatchedHint.slot = some 0 ∧
      st1.cache (0, 0) = some (true, 3) ∧
      (getHintScan exampleIPRF4 st1 (3, 0)).map (fun t => (t.slot, t.blocks)) =
        some (3, {0, 2, 3}) ∧
      upd.cache (0, 0) = some (false, 3) := by
  dsimp only [PlinkoState.nextState, updateDB]
  simp only [getHint_exampleIPRF4]
  decide

example :
    let upd := updateHint exampleIPRF4 (updateDB exampleDB4 (0, 0) false).1
      (exampleState4.nextState exampleIPRF4 exampleDB4 (0, 0))
    (plinkoScheme 4 2 3 2 exampleIPRF4).IsCorrectFrom (updateDB exampleDB4 (0, 0) false).2
      upd [(3, 0), (0, 0)] := by
  have hval := PlinkoState.valid_updateHint (0, 0) false
    (PlinkoState.valid_nextState exampleState4_valid (isCorrectKey_idealInvertiblePRF _)
      exampleState4_canAnswerSeq.1)
    (by simp [isCorrectKey_idealInvertiblePRF])
  have hcan : (updateHint exampleIPRF4 (updateDB exampleDB4 (0, 0) false).1
      (exampleState4.nextState exampleIPRF4 exampleDB4 (0, 0))).CanAnswerSeq exampleIPRF4
      (updateDB exampleDB4 (0, 0) false).2 [(3, 0), (0, 0)] := by
    refine ⟨(PlinkoState.canAnswer_updateHint_iff _ _ _ _).mpr exampleState4_canAnswerSeq.2.1,
      Or.inl ?_, trivial⟩
    dsimp only [PlinkoState.nextState, updateDB]
    simp only [getHint_exampleIPRF4]
    decide
  exact (PlinkoState.isCorrectFrom_plinkoScheme_of_canAnswerSeq hval
    (fun _ => isCorrectKey_idealInvertiblePRF _) hcan).1

end Plinko

/-! ### 3. Wang–Ren Relocation trace, `Nodup` counterexample, and empty-cell boundary -/

section Relocation

open Cslib.Crypto.Protocols.PIR.Preprocessing.Relocation

/--
info: 'Cslib.Crypto.Protocols.PIR.Preprocessing.Relocation.valid_init' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms valid_init

private def testPerm : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3

private def s₀ : RelocationState 2 4 := init testPerm
private def s₁ : RelocationState 2 4 := relocate s₀ 1
private def s₂ : RelocationState 2 4 := relocate s₁ 3
private theorem hm24 : 2 ≤ 4 := by omega

/-- Concrete chain `1 → 3 → 2`, `realRunSteps` on occupied and empty slots, and ideal array
coupling. -/
example :
    locate s₀ 0 hm24 = 1 ∧ locate s₁ 0 hm24 = 3 ∧ locate s₂ 0 hm24 = 2 ∧
      startOfChain s₂ 2 = 1 ∧ endOfChain s₂ 1 = 2 ∧
      access s₂ 2 = some 0 ∧ access s₂ 0 = some 1 ∧
      (realRunSteps s₀ [1, 3] hm24).2 = [some 3, some 2] ∧
      (realRunSteps s₀ [2, 1] hm24).2 = [none, some 3] ∧
      stateToIdealArray s₂ 1 = .consumed ∧ stateToIdealArray s₂ 2 = .elem 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-empty relocation branch lies in the support of `realExperiment`. -/
example :
    (⟨fun e => locate s₀ e hm24, [some 3, some 2]⟩ : RelocationOutput 2 4) ∈
      (Relocation.realExperiment 2 4 2 ![1, 3] hm24).eval.support := by
  simp only [Relocation.realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨testPerm, Cslib.Probability.PMF.mem_support_uniformOfFintype testPerm, rfl⟩

/-- Relocating position `1` twice violates `Valid` and places element `0` at two unconsumed
positions (`2` and `3`), breaking `locate`/`access` invertibility. -/
private def s₁_dup : RelocationState 2 4 := relocate s₁ 1

example :
    ¬ s₁_dup.Valid ∧ (2 : Fin 4) ∉ s₁_dup.history ∧ (3 : Fin 4) ∉ s₁_dup.history ∧
      access s₁_dup 2 = some 0 ∧ access s₁_dup 3 = some 0 ∧
      locate s₁_dup 0 hm24 = 3 ∧ locate s₁_dup 0 hm24 ≠ 2 := by
  refine ⟨?_, by decide, by decide, rfl, rfl, by decide, by decide⟩
  simp [RelocationState.Valid, s₁_dup, s₁, s₀, init, relocate]

/-- Querying empty position `1` when its destination is `1` itself consumes cell `1` and outputs
`none` (matching `realRunSteps`). -/
private def selfA : Fin 2 → IdealCell 1 := ![.elem 0, .empty]

example :
    (idealUpdate selfA 1 1).2 = none ∧ (idealUpdate selfA 1 1).1 1 = .consumed ∧
      (idealUpdate selfA 1 1).1 0 = .elem 0 ∧
      (realRunSteps (init (m := 1) (1 : Equiv.Perm (Fin 2))) [1] (by omega)).2 = [none] :=
  ⟨rfl, rfl, rfl, rfl⟩

end Relocation

end CslibFrontierTests.Crypto.Protocols.PIR.Preprocessing
