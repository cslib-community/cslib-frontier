/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.Approximation.UniqueGames.Complexity
import CslibFrontier.Computability.PCP.Approximation.UniqueGames.DictatorTest
import CslibFrontier.Computability.PCP.Approximation.UniqueGames.PropagationTime
import Mathlib.Tactic.NormNum
meta import CslibFrontier.Computability.PCP.Approximation.UniqueGames.PropagationTime
meta import CslibFrontier.Computability.WordRAM.Structured.FastEval

/-! Worked Unique Games propagation, `GapUniqueGames` complexity, empty-alphabet boundary, and
Word-RAM execution checks (`#guard` and kernel-proved `ExecutesList`/`Executes`). -/

set_option linter.privateModule false

namespace CslibFrontierTests.UniqueGames

open Cslib.Complexity Cslib.Complexity.UniqueGames.Propagation Cslib.PCP Cslib.PCP.Encoded
  Cslib.WordRAM

private def rot : Fin 3 → Fin 3 := fun a => a + 1
private def rot' : Fin 3 → Fin 3 := fun a => a + 2
private def swap01 : Fin 3 → Fin 3 := fun a => if a = 0 then 1 else if a = 1 then 0 else a

private def cyc : Graph (Fin 3 → Fin 3) := ⟨3, [⟨0, 1, rot⟩, ⟨1, 2, rot⟩, ⟨2, 0, rot⟩]⟩
private def cycRev : Graph (Fin 3 → Fin 3) := ⟨3, [⟨1, 0, rot'⟩, ⟨2, 1, rot'⟩, ⟨0, 2, rot'⟩]⟩
private def cycBad : Graph (Fin 3 → Fin 3) := ⟨3, [⟨0, 1, rot⟩, ⟨1, 2, rot⟩, ⟨2, 0, id⟩]⟩
private def oddFlip : Graph (Bool → Bool) := ⟨3, [⟨0, 1, not⟩, ⟨1, 2, not⟩, ⟨2, 0, not⟩]⟩
private def evenFlip : Graph (Bool → Bool) :=
  ⟨4, [⟨0, 1, not⟩, ⟨1, 2, not⟩, ⟨2, 3, not⟩, ⟨3, 0, not⟩]⟩
private def disc : Graph (Fin 3 → Fin 3) :=
  ⟨6, [⟨0, 1, rot⟩, ⟨1, 2, rot⟩, ⟨2, 0, rot⟩, ⟨4, 3, rot⟩, ⟨4, 4, swap01⟩]⟩
private def oneLabel : Graph (Fin 1 → Fin 1) := ⟨2, [⟨0, 1, id⟩, ⟨1, 0, id⟩]⟩
private def parConflict : Graph (Fin 3 → Fin 3) := ⟨2, [⟨0, 1, id⟩, ⟨0, 1, rot⟩]⟩
private def constTables : Graph (Fin 2 → Fin 2) :=
  ⟨3, [⟨0, 1, fun _ => 0⟩, ⟨2, 1, fun _ => 0⟩, ⟨2, 2, fun _ => 1⟩]⟩

example :
    (solve (List.finRange 3) cyc).map (fun σ => (List.range 3).map σ) = some [0, 1, 2] ∧
    (solve (List.finRange 3) cycRev).map (fun σ => (List.range 3).map σ) = some [2, 0, 1] ∧
    (solve [false, true] oddFlip).isSome = false ∧
    (solve [false, true] evenFlip).map (fun σ => (List.range 4).map σ) =
      some [false, true, false, true] ∧
    (solve (List.finRange 3) disc).map (fun σ => (List.range 6).map σ) =
      some [0, 1, 2, 0, 2, 0] ∧
    (solve [false, true] (⟨0, [⟨0, 1, not⟩]⟩ : Graph (Bool → Bool))).map
      (fun σ => (List.range 2).map σ) = some [false, true] ∧
    slots (⟨0, [⟨0, 1, not⟩]⟩ : Graph (Bool → Bool)) = 2 ∧
    (solve [false, true] (⟨0, []⟩ : Graph (Bool → Bool))).isSome = true ∧
    (solve (List.finRange 1) oneLabel).map (fun σ => (List.range 2).map σ) = some [0, 0] ∧
    (solve (List.finRange 3) parConflict).isSome = false ∧
    (solve (List.finRange 2) constTables).isSome = false := by decide

private theorem isUniqueGame_cyc : IsUniqueGame cyc := by
  simp only [IsUniqueGame, cyc, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]; decide

private theorem isUniqueGame_cycBad : IsUniqueGame cycBad := by
  simp only [IsUniqueGame, cycBad, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]; decide

private theorem isUniqueGame_parConflict : IsUniqueGame parConflict := by
  simp only [IsUniqueGame, parConflict, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]; decide

/-- `Fin 0` empty-alphabet boundary (`unsatVal = 1`, not yes-instances), `GapUniqueGames` yes/no
witnesses, and non-unique satisfiable rejection. -/
example {s : ℝ} (hs : 2 / 3 ≤ s) (hs1 : s < 1) :
    let gEmpty : Graph (Fin 0 → Fin 0) := ⟨1, []⟩
    let gLoop : Graph (Fin 0 → Fin 0) := ⟨1, [⟨0, 0, id⟩]⟩
    gEmpty ∉ (GapUniqueGames (Fin 0) 1 s).yes ∧
    gLoop ∉ (GapUniqueGames (Fin 0) 1 s).yes ∧
    gLoop ∈ (GapUniqueGames (Fin 0) 1 s).no ∧
    1 - (gLoop.toGraph permutationEval).unsatVal = 0 ∧
    ¬ (gEmpty.toGraph permutationEval).Satisfiable ∧
    cyc ∈ (GapUniqueGames (Fin 3) 1 s).yes ∧
    cycBad ∈ (GapUniqueGames (Fin 3) 1 s).no ∧
    ¬ (parConflict.toGraph permutationEval).Satisfiable ∧
    (constTables.toGraph permutationEval).Satisfiable ∧ ¬ IsUniqueGame constTables := by
  have hbad : ¬ (cycBad.toGraph permutationEval).Satisfiable := by
    rw [← solve_isSome_iff (fun a => List.mem_finRange a) isUniqueGame_cycBad]; decide
  have hs0 : 0 ≤ s := by linarith
  refine ⟨?_, ?_, ?_, ?_, not_satisfiable_fin_zero _,
    mem_yes_gapUniqueGames_one_iff.2 ⟨isUniqueGame_cyc,
      (solve_isSome_iff (fun a => List.mem_finRange a) isUniqueGame_cyc).1 (by decide)⟩,
    ⟨⟨?_, hs1⟩, isUniqueGame_cycBad⟩, ?_,
    ⟨fun v => if v = 2 then 1 else 0, (check_eq_true_iff _ _).1 (by decide)⟩, ?_⟩
  · simp [gapUniqueGames_zero_yes]
  · simp [gapUniqueGames_zero_yes]
  · simp [gapUniqueGames_zero_no, hs0, hs1]
  · simp [ConstraintGraph.unsatVal_eq_one_of_isEmpty]
  · have h := (cycBad.toGraph permutationEval).inv_card_le_unsatVal hbad
    change ((Fintype.card (Fin 3) : ℕ) : ℝ)⁻¹ ≤ _ at h
    rw [Fintype.card_fin] at h; norm_num at h; linarith
  · rw [← solve_isSome_iff (fun a => List.mem_finRange a) isUniqueGame_parConflict]; decide
  · intro h
    have : (0 : Fin 2) = 1 := (h ⟨0, 1, fun _ => 0⟩ (by simp [constTables])).1 rfl
    contradiction

section GuardChecks

set_option linter.hashCommand false

private meta def evalRAM {L : ℕ} (w : ℕ) (g : Graph (Fin L → Fin L)) :
    Option (List ℕ × ℕ × ℕ) :=
  (solveCode.eval w (timeBound g) (Data.init (encode g))).map fun (y, steps) =>
    (outputList y.mem (y.regs Reg.outBase), y.regs Reg.ok, steps)

#guard match evalRAM 7 cyc with
  | some (out, ok, steps) => out == [1, 0, 1, 2] && ok == 1 && steps ≤ timeBound cyc
  | none => false
#guard match evalRAM 7 cycRev with
  | some (out, ok, steps) => out == [1, 2, 0, 1] && ok == 1 && steps ≤ timeBound cycRev
  | none => false
#guard match evalRAM 7 cycBad with
  | some (out, ok, steps) => out == [0] && ok == 0 && steps ≤ timeBound cycBad
  | none => false
#guard match evalRAM 7 disc with
  | some (out, ok, steps) => out == [1, 0, 1, 2, 0, 2, 0] && ok == 1 && steps ≤ timeBound disc
  | none => false
#guard match evalRAM 6 (⟨0, [⟨0, 1, fun a : Fin 2 => 1 - a⟩]⟩ : Graph (Fin 2 → Fin 2)) with
  | some (out, ok, steps) => out == [1, 0, 1] && ok == 1 && steps ≤ 1000
  | none => false
#guard match evalRAM 5 (⟨0, []⟩ : Graph (Fin 2 → Fin 2)) with
  | some (out, ok, steps) =>
      out == [1] && ok == 1 && steps ≤ timeBound (⟨0, []⟩ : Graph (Fin 2 → Fin 2))
  | none => false
#guard match evalRAM 7 constTables with
  | some (out, ok, steps) => out == [0] && ok == 0 && steps ≤ timeBound constTables
  | none => false
#guard match evalRAM 7 oneLabel with
  | some (out, ok, steps) => out == [1, 0, 0] && ok == 1 && steps ≤ timeBound oneLabel
  | none => false
#guard match evalRAM 7 parConflict with
  | some (out, ok, steps) => out == [0] && ok == 0 && steps ≤ timeBound parConflict
  | none => false

end GuardChecks

example :
    InputFits 7 (encode cyc) ∧
    (∃ n ≤ 2444, ExecutesList 7 program (.init (encode cyc)) [1, 0, 1, 2] n) ∧
    (∃ n ≤ timeBound cycBad, Executes 7 decideProgram (.init (encode cycBad)) 0 n) ∧
    (∃ n ≤ timeBound disc,
      ExecutesList 7 program (.init (encode disc)) [1, 0, 1, 2, 0, 2, 0] n ∧
      (decodeSolution 3 6 [1, 0, 1, 2, 0, 2, 0]).map (Option.map fun σ => (List.range 6).map σ) =
        some (some [0, 1, 2, 0, 2, 0])) ∧
    (∃ y, ExecWithin 7 solveCode (Data.init (encode oneLabel)) y (timeBound oneLabel - 1) ∧
      y.regs Reg.ok = 1 ∧ outputList y.mem (y.regs Reg.outBase) = [1, 0, 0]) := by
  have hw : Fits 7 (wordBound cyc) := by decide
  have hwf : cyc.WellFormed := by
    simp only [Graph.WellFormed, cyc, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]; decide
  obtain ⟨n1, hn1, hex1⟩ := program_spec_of_wellFormed (w := 7) (g := cyc) hwf hw
  have hout1 : encodeSolution cyc.vertices (solve (List.finRange 3) cyc) = [1, 0, 1, 2] := by decide
  obtain ⟨n2, hn2, hex2⟩ := decideProgram_spec (w := 7) cycBad (by decide)
  have h0 : (solve (List.finRange 3) cycBad).isSome.toNat = 0 := by decide
  obtain ⟨n3, hn3, hex3⟩ := program_spec (w := 7) disc (by decide)
  have hout3 : encodeSolution (slots disc) (solve (List.finRange 3) disc) =
      [1, 0, 1, 2, 0, 2, 0] := by decide
  have hslots3 : slots disc = 6 := by decide
  obtain ⟨y, hy, hok, hout, -⟩ := solveCode_spec (w := 7) oneLabel (by decide)
  have hok1 : (solve (List.finRange 1) oneLabel).isSome.toNat = 1 := by decide
  have hout4 : encodeSolution (slots oneLabel) (solve (List.finRange 1) oneLabel) = [1, 0, 0] := by
    decide
  exact ⟨Fits.inputFits_encode hw, ⟨n1, hn1, hout1 ▸ hex1⟩, ⟨n2, hn2, h0 ▸ hex2⟩,
    ⟨n3, hn3, hout3 ▸ hex3, by rw [← hout3, ← hslots3, decodeSolution_encodeSolution]; decide⟩,
    ⟨y, hy, hok.trans hok1, hout.trans hout4⟩⟩

/-- `decodeSolution L n` accepts `[0]` as `some none` and `1 :: vals` only when `vals.length = n`
and every word lies below `L`, rejecting empty lists, trailing words after `0`, tags `≥ 2`,
truncated or trailing-padded buffers, and words `≥ L`. -/
example :
    (decodeSolution 1 0 [1]).map (Option.map fun σ => σ 0) = some (some 0) ∧
      (decodeSolution 1 2 [1, 0, 0]).map (Option.map fun σ => [σ 0, σ 1, σ 2]) =
        some (some [0, 0, 0]) ∧
      (decodeSolution 1 2 [0]).map Option.isNone = some true ∧
      ([[], [0, 0], [2], [2, 0, 0], [1], [1, 0], [1, 0, 0, 0], [1, 1, 0]].map fun ws =>
        (decodeSolution 1 2 ws).isNone) = List.replicate 8 true ∧
      ([[], [0, 0], [2], [2, 0, 0], [1], [1, 0], [1, 0, 2, 0], [1, 3, 0], [1, 0, 3],
        [1, 99, 5]].map fun ws => (decodeSolution 3 2 ws).isNone) = List.replicate 10 true := by
  decide

section DictatorTestClients

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity.CSP Cslib.Complexity.UniqueGames
open Turing.MultiTapeTM

private def dupXorConstraint : Constraint Bool ℕ := ⟨true, [0, 0]⟩

private def distinctXorConstraint : Constraint Bool ℕ := ⟨true, [0, 1]⟩

/-- Exercise 7.31 concrete checks: `tupleList`, `cloneCSP`, `dedupScopes`, mixed-arity well-formed
distinctness, and `exists_optVal_lt_optVal_cloneCSP` plus distinct-scope equality and deletion
bounds. -/
example :
    (tupleList [0, 1] 2).length = 4 ∧
    (cloneCSP 2 2 [dupXorConstraint]).length = 4 ∧
    (dedupScopes (cloneCSP 2 2 [dupXorConstraint])).length = 2 ∧
    (∀ c ∈ dedupScopes (cloneCSP 2 2 [dupXorConstraint]), c.scope.Nodup) ∧
    (∀ c ∈ dedupScopes (cloneCSP 3 3 [⟨true, [0]⟩, dupXorConstraint]), c.scope.Nodup) := by
  decide

example :
    let F : CSP Bool ℕ := [distinctXorConstraint]
    CSP.optVal paritySem (cloneCSP 2 3 F) = CSP.optVal paritySem F ∧
    |CSP.optVal paritySem (dedupScopes (cloneCSP 2 3 F)) -
      CSP.optVal paritySem (cloneCSP 2 3 F)| ≤ (2 : ℝ) * (2 - 1) / (2 * 3) ∧
    |CSP.optVal paritySem (dedupScopes (cloneCSP 2 3 F)) -
      CSP.optVal paritySem (cloneCSP 2 3 F)| ≤ (2 : ℝ) ^ 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · exact optVal_cloneCSP_eq_of_nodup paritySem (r := 2) (M := 3) (by decide)
      (fun _ hc => by rcases List.mem_singleton.1 hc with rfl; decide)
      (fun _ hc => by rcases List.mem_singleton.1 hc with rfl; decide)
  · have h := abs_optVal_dedupScopes_cloneCSP_sub_le_half paritySem (r := 2) (M := 3)
      (by decide) [distinctXorConstraint]
    norm_num at h ⊢
    exact h
  · have h := abs_optVal_dedupScopes_cloneCSP_sub_le paritySem (r := 2) (M := 3)
      (by decide) [distinctXorConstraint]
    norm_num at h ⊢
    exact h

example :
    |CSP.optVal paritySem (dedupScopes (cloneCSP 3 1 [distinctXorConstraint])) -
      CSP.optVal paritySem (cloneCSP 3 1 [distinctXorConstraint])| ≤
      (3 : ℝ) * (3 - 1) / (2 * 1) := by
  have h := abs_optVal_dedupScopes_cloneCSP_sub_le_half paritySem (r := 3) (M := 1)
    (by decide) [distinctXorConstraint]
  norm_num at h ⊢
  exact h

/-- Concrete non-regular 3-vertex path `0 - 1 - 2` (degrees `1, 2, 1`) and all four branches of
`ugReduceWithLoops`, plus `bipartiteCyclicUG` and `e3SatCSPToCNF`. -/
private def pathUG2 : Graph (Fin 2 → Fin 2) :=
  ⟨3, [⟨0, 1, id⟩, ⟨1, 2, fun i => i + 1⟩]⟩

private def toyTest2 : CSP Bool (Fin 2 → Bool) :=
  [⟨true, [fun i => decide (i.val = 0), fun i => decide (i.val = 1)]⟩]

private def sampleLoopedUG : Graph (Fin 3 → Fin 3) :=
  ⟨2, [⟨0, 0, id⟩, ⟨0, 0, fun i => i + 1⟩, ⟨0, 1, id⟩]⟩

private def highSatLoopUG : Graph (Fin 2 → Fin 2) :=
  ⟨2, [⟨0, 0, id⟩, ⟨0, 0, id⟩, ⟨0, 1, id⟩]⟩

private def highUnsatLoopUG : Graph (Fin 2 → Fin 2) :=
  ⟨2, [⟨0, 0, fun i => i + 1⟩, ⟨0, 0, fun i => i + 1⟩, ⟨0, 1, id⟩]⟩

private def dummyNoCSP : CSP Bool ℕ := [⟨false, [99, 100]⟩]

example :
    (halfEdges (by decide : 0 < 2) pathUG2).length = 4 ∧
    (activeVerts (by decide : 0 < 2) pathUG2).length = 3 ∧
    (incEdges (by decide : 0 < 2) pathUG2 0).length = 1 ∧
    (incEdges (by decide : 0 < 2) pathUG2 1).length = 2 ∧
    (incEdges (by decide : 0 < 2) pathUG2 2).length = 1 ∧
    (∀ c ∈ ugReduce toyTest2 2 1 2 (by decide : 0 < 2) pathUG2, c.scope.Nodup) ∧
    ugReduceWithLoops toyTest2 2 1 2 4 4 (by decide : 0 < 2) dummyNoCSP ⟨1, []⟩ = [] ∧
    ugReduceWithLoops toyTest2 2 1 2 4 4 (by decide : 0 < 2) dummyNoCSP highSatLoopUG = [] ∧
    ugReduceWithLoops toyTest2 2 1 2 4 4 (by decide : 0 < 2) dummyNoCSP highUnsatLoopUG =
      dummyNoCSP ∧
    ugReduceWithLoops toyTest2 2 1 2 4 4 (by decide : 0 < 2) dummyNoCSP pathUG2 =
      ugReduce toyTest2 2 1 2 (by decide : 0 < 2) pathUG2 ∧
    (bipartiteCyclicUG 3).edges.length = 3 ∧
    (loopEdges sampleLoopedUG).length = 2 ∧
    (nonLoopEdges sampleLoopedUG).length = 1 ∧
    optLoopCount sampleLoopedUG = 1 := by
  decide

example :
    IsUniqueGame (bipartiteCyclicUG 4) ∧
    (∀ e ∈ (bipartiteCyclicUG 4).edges, e.src ≠ e.dst) ∧
    1 - ((bipartiteCyclicUG 4).toGraph permutationEval).unsatVal ≤ 1 / 4 := by
  refine ⟨isUniqueGame_bipartiteCyclicUG 4, loopless_bipartiteCyclicUG 4, ?_⟩
  simpa using one_sub_unsatVal_bipartiteCyclicUG_le (q₀ := 4) (by norm_num)

private def sampleE3Sat : CSP (Fin 3 → Bool) ℕ :=
  [⟨fun i => decide (i.val = 0), [0, 1, 2]⟩]

example :
    e3SatCSPToCNF sampleE3Sat = [[(0, true), (1, false), (2, false)]] ∧
    (e3SatCSPToCNF sampleE3Sat).IsExactThreeDistinct := by
  decide

/-- Direct API client exercising Theorem 7.40 (`GapCSP_npHard_of_isDictatorVsNoNotables` and
`P_eq_NP_of_isApproxAlg_of_isDictatorVsNoNotables`) on an arbitrary DvNN test. -/
example {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool} {α β : ℝ}
    {T : ∀ n : ℕ, CSP Rel (Fin n → Bool)} (hUGC : UniqueGamesConjecture)
    (hT : IsDictatorVsNoNotables arity sem α β T) (encRel : Rel ↪ List Bool)
    {δ : ℝ} (hδ : 0 < δ) (hgap : α + δ ≤ β - δ) :
    PromiseProblem.NPHard (encCSP encRel encNat)
      (GapCSP sem (fun F => F.WellFormed arity ∧ ∀ c ∈ F, c.scope.Nodup) (β - δ) (α + δ) hgap) :=
  GapCSP_npHard_of_isDictatorVsNoNotables hUGC hT encRel hδ hgap

example {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool} {α β : ℝ}
    {T : ∀ n : ℕ, CSP Rel (Fin n → Bool)} (hUGC : UniqueGamesConjecture)
    (hT : IsDictatorVsNoNotables arity sem α β T) (encRel : Rel ↪ List Bool)
    {δ : ℝ} (hδ : 0 < δ) {A : CSP Rel ℕ → List (ℕ × Bool)}
    (hA : IsApproxAlg sem encRel encBool false
      (fun F => F.WellFormed arity ∧ ∀ c ∈ F, c.scope.Nodup) (α + δ) (β - δ) A) :
    P encCNF = NP encCNF :=
  P_eq_NP_of_isApproxAlg_of_isDictatorVsNoNotables hUGC hT encRel hδ hA encCNF

/-- Clients exercising Corollary 7.43 (`GapMaxExactThreeSAT`) and Corollary 7.44
(`GapExactThreeLin`), including the large-`δ` boundary `α + δ > β - δ`. -/
example (hUGC : UniqueGamesConjecture) :
    PromiseProblem.NPHard encCNF (GapMaxExactThreeSAT (31 / 32) (29 / 32)) ∧
    PromiseProblem.NPHard (encCSP encBool encNat) (GapExactThreeLin (7 / 8) (5 / 8)) := by
  have h1 := GapMaxExactThreeSAT_npHard_of_uniqueGamesConjecture hUGC (δ := 1 / 32)
    (by norm_num) (by norm_num)
  have h2 := GapExactThreeLin_npHard_of_uniqueGamesConjecture hUGC (δ := 1 / 8)
    (by norm_num) (by norm_num)
  norm_num at h1 h2
  exact ⟨h1, h2⟩

example (hUGC : UniqueGamesConjecture) (A : CSP (Fin 3 → Bool) ℕ → List (ℕ × Bool))
    (hA : IsApproxAlg e3SatSem (encPi encBool) encBool false
      (fun F => F.WellFormed e3SatArity ∧ ∀ c ∈ F, c.scope.Nodup) (9 / 8) (3 / 4) A) :
    P encCNF = NP encCNF := by
  have hA' : IsApproxAlg e3SatSem (encPi encBool) encBool false
      (fun F => F.WellFormed e3SatArity ∧ ∀ c ∈ F, c.scope.Nodup)
      (7 / 8 + 1 / 4) (1 - 1 / 4) A := by
    convert hA using 1 <;> norm_num
  exact P_eq_NP_of_isApproxAlg_e3Sat hUGC (by norm_num) hA' encCNF

example (hUGC : UniqueGamesConjecture) (A : CSP Bool ℕ → List (ℕ × Bool))
    (hA : IsApproxAlg paritySem encBool encBool false
      (fun F => F.WellFormed e3LinArity ∧ ∀ c ∈ F, c.scope.Nodup) (3 / 4) (3 / 4) A) :
    P encCNF = NP encCNF := by
  have hA' : IsApproxAlg paritySem encBool encBool false
      (fun F => F.WellFormed e3LinArity ∧ ∀ c ∈ F, c.scope.Nodup)
      (1 / 2 + 1 / 4) (1 - 1 / 4) A := by
    convert hA using 1 <;> norm_num
  exact P_eq_NP_of_isApproxAlg_e3Lin hUGC (by norm_num) hA' encCNF

end DictatorTestClients

end CslibFrontierTests.UniqueGames
