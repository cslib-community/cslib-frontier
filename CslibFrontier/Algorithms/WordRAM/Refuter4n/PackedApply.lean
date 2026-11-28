/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCases
-- `import all` for the private lemma `State.partnersShareChild_of_mem_children` of `Normal`.
import all CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.Normal
-- `import all` for the bodies of `ChoiceSpec` and `NoDeletion`, which are not exposed, and for the
-- private lemmas of `RefuterProofs`, used here as they are: `find?_sort_eq_some`,
-- `findD1_eq_some`, `findD2_eq_some`, `findD3_eq_some`, `findD4_eq_some`, `findMovable_eq_some`,
-- `findDegeneratePair_eq_some`, `findDegeneratePair_eq_none`, `findPartnersShareChild_eq_some`,
-- `findPartnersShareChild_eq_none`, `findPairInSystem_eq_some`, `exists_find_reader_gate`,
-- `exists_getChildren_cons_of_paired`, `exists_args_minGate`.
import all CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.RefuterProofs

/-!
# The packed step of the `4n - 9d` refuter

`pApplyStep` performs a step `StepChoice` of the refuter `applyStep`
(`Cslib.Circuits.Boolean.AffineDisperser4n`) on the packed state `PackedState`, dispatching to the
packed steps of `PackedStep`, `PackedAffineRep` and `PackedCases`. On a valid represented state, at
every step that `chooseStep?` takes, it represents `applyStep` (`Rep.pApplyStep`). This is the
packed version of `applyStep` for issue `#4322` (Milestone 4); the choice of the step is not
packed here, and no program and no running time is claimed.

The side conditions of the packed steps (names below `N`, constraints that are deleted being
constraints, the hypotheses of `Valid.step_pairInSystem_of` in Case 4, a fresh first argument in
pair creation, and the deleted constraints of Case 5a) are discharged from `chooseStep?_spec` and
validity. The fresh equation name of a move is assumed below `E`, as in `Rep.applyStep_moveAffine`.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.pApplyStep`: a refuter step on the packed state.
* `Cslib.Algorithms.WordRAM.Refuter4n.StepArgsOK`: the arguments of a step are within range
  (names below `N`, equation names below `E`, and for a move a fresh equation name below `E`).

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.stepArgsOK`: on a valid represented state, the
  arguments of every step chosen by `chooseStep?` are within range.

* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.pApplyStep`: on a valid represented state, the packed
  step represents `applyStep` at every step chosen by `chooseStep?`.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.AffineDisperserCore Cslib.Circuits.Boolean.SemiCircuit

variable {n : ℕ}

/-- The refuter step `c` on the packed state. -/
@[expose] def pApplyStep (N E : ℕ) (P : PackedState) : StepChoice → PackedState
  | .deleteConstantGate J => pDeleteConstraint N P (.inl J)
  | .deleteDeadGate J => P.deleteGate N J 0 0
  | .deleteShortEqn e => pDeleteConstraint N P (.inr e)
  | .deleteUnitParam x e => pUnitDelete N E x e P
  | .moveAffine J => P.moveAffine N J (pFreshEqn N E P)
  | .degeneratePair p => pDegeneratePair N E p P
  | .partnersShareChild p => pPartnersShareChild N E p P
  | .pairInSystem p => pPairInSystem N E p P
  | .andOnPair G p => pAndOnPair N E G p P
  | .swapAuxIn G => pSwapAuxIn N E G P
  | .pairCreation G => pPairCreation N G P

/-- The arguments of the step `c` are within range: gate names and parameters below `N`,
equation names below `E`, and for a move the fresh equation name `pFreshEqn N E P` below `E`.
A step chosen by `chooseStep?` on a valid represented state satisfies them (`Rep.stepArgsOK`). -/
@[expose] def StepArgsOK (N E : ℕ) (P : PackedState) : StepChoice → Prop
  | .deleteConstantGate J => J < N
  | .deleteDeadGate J => J < N
  | .deleteShortEqn e => e < E
  | .deleteUnitParam x e => x < N ∧ e < E
  | .moveAffine J => J < N ∧ pFreshEqn N E P < E
  | .degeneratePair p => p < N
  | .partnersShareChild p => p < N
  | .pairInSystem p => p < N
  | .andOnPair G p => G < N ∧ p < N
  | .swapAuxIn G => G < N
  | .pairCreation G => G < N

/-! ### Pair creation -/

/-- In pair creation, the first argument of the minimal gate is the first member of no pair. -/
private theorem fresh_pairCreation {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hN : NoDeletion S) (hAOP : findAndOnPair S = none) (hne : S.gates.Nonempty)
    (haux : S.auxIn (S.gates.min' hne) = 0) :
    ∀ t, (S.gate (S.gates.min' hne)).left = .node t → ∀ pr ∈ S.pairs, pr.fst ≠ t := by
  obtain ⟨t₁, t₂, hl, -, -, ht₁, -, -⟩ := exists_args_minGate hS hN hAOP hne haux
  intro t hlt pr hpr hfst
  exact (State.mem_unpaired.1 ht₁).2
    ⟨pr, hpr, Or.inl (hfst.trans (Arg.node.inj (hlt.symm.trans hl)))⟩

namespace Rep

variable {N E : ℕ} {P : PackedState} {S : State n} {f : BooleanFunction n}

/-- **Case 5a.** On a valid represented state, at the step `.andOnPair G p` chosen by
`chooseStep?`, the packed Case 5a represents `applyStep`. -/
private theorem applyStep_andOnPair (h : Rep N E P S) (hS : S.Valid f) {u G p : ℕ}
    (hout : S.out.arg = .node u) (hN : NoDeletion S) (hDP : findDegeneratePair S = none)
    (hPSC : findPartnersShareChild S = none) (hAOP : findAndOnPair S = some (G, p))
    (huG : u ≠ G) :
    Rep N E (pAndOnPair N E G p P) (applyStep S (.andOnPair G p)) := by
  have hndeg := findDegeneratePair_eq_none hS hDP
  have hnsh := findPartnersShareChild_eq_none hS hPSC
  obtain ⟨hG, -, -, w, hpw, -, hwpar, hGp, hGw, hw⟩ := findAndOnPair_eq_some hAOP
  rw [h.pAndOnPair_eq hS hG p]
  simp only [applyStep]
  rw [hw]
  rcases hf : findPair S p with _ | pr
  · exact h
  obtain ⟨hprm, hprp⟩ := findPair_spec hf
  dsimp only
  rcases hl : getChildren S (pr.partner p) with _ | ⟨Hr, l⟩
  · exact h
  dsimp only
  have hHr : Hr ∈ S.children (pr.partner p) := mem_children_of_getChildren_eq_cons hl
  have hrp : pr.partner p ≠ p := pr.partner_ne (hS.pair_mem pr hprm).2.2 hprp
  have hGch : ∀ {x}, (S.gate G).Reads x → (.inl G : ℕ ⊕ ℕ) ∈ S.children x := fun hx =>
    (inl_mem_children _).2 ⟨hG, hx⟩
  -- a child of `p` is a child of no other member of `pr`
  have hns : ∀ {r : ℕ} {H : ℕ ⊕ ℕ}, pr.Contains r → r ≠ p → H ∈ S.children p →
      H ∉ S.children r := fun hr hne h₁ h₂ =>
    hnsh (State.partnersShareChild_of_mem_children hprm hprp hr hne h₁ h₂)
  have hnotw : ¬ pr.Contains w := fun hcw => hns hcw hpw.symm (hGch hGp) (hGch hGw)
  have hHrG : Hr ≠ .inl G := fun he =>
    hns (pr.contains_partner hprp) hrp (hGch hGp) (he ▸ hHr)
  refine h.andOnPairStep hS hG hprm (h.lt_of_mem_params hwpar) (fun q hq => (findPair_spec hq).1)
    _ _ (elim_mem_of_mem_children hHr) hHrG ?_
  intro q hq hb
  obtain ⟨hqm, hqw⟩ := findPair_spec hq
  obtain ⟨K, hfK, hKm, hKr⟩ := exists_find_reader_gate hS hG hout hN.2.1 huG
  have hKG : K ≠ G := (of_decide_eq_true (find?_sort_eq_some hfK).2).1
  rw [hfK, Option.getD_some]
  refine ⟨hKm, hKG, fun hHK => ?_⟩
  rw [hq]
  dsimp only
  have hqp : S.Paired (q.partner w) := ⟨q, hqm, q.contains_partner hqw⟩
  obtain ⟨H', l', hl', hH'⟩ := exists_getChildren_cons_of_paired hndeg hqp
  rw [hl', List.headD_cons]
  have hqpar : q.partner w ∈ S.params := hS.mem_params_of_contains hqm (q.contains_partner hqw)
  -- `q` contains a member of `pr`, so `q = pr` and `pr` contains `w`, which is impossible
  have hq_ne : ∀ x, pr.Contains x → q.partner w = x → False := fun x hx he => by
    have hcx : q.Contains x := he ▸ q.contains_partner hqw
    obtain rfl := hS.pair_unique hprm hqm hx hcx
    exact hnotw hqw
  refine ⟨elim_mem_of_mem_children hH', fun he => ?_, fun he => ?_⟩
  · have hGr : (S.gate G).Reads (q.partner w) := ((inl_mem_children _).1 (he ▸ hH')).2
    have hwq : q.partner w ≠ w := q.partner_ne (hS.pair_mem q hqm).2.2 hqw
    exact (Gate.eq_or_eq_of_reads hpw hGp hGw hGr).elim (hq_ne p hprp) hwq
  · have hKr' : (S.gate K).Reads (pr.partner p) := ((inl_mem_children _).1 (hHK ▸ hHr)).2
    have hKq : (S.gate K).Reads (q.partner w) := ((inl_mem_children _).1 (he ▸ hH')).2
    have hGr : G ≠ pr.partner p := fun he' =>
      hS.wf.notMem_gates_of_mem_params (hS.mem_params_of_contains hprm
        (pr.contains_partner hprp)) (he' ▸ hG)
    rcases Gate.eq_or_eq_of_reads hGr hKr hKr' hKq with he' | he'
    · exact hS.wf.notMem_gates_of_mem_params hqpar (he' ▸ hG)
    · exact hq_ne _ (pr.contains_partner hprp) he'

/-- On a valid represented state, the arguments of every step `c` chosen by `chooseStep?` are
within range, when the fresh equation name of `S` is below `E` (used only by a move). -/
theorem stepArgsOK (h : Rep N E P S) (hS : S.Valid f) {c : StepChoice}
    (hc : chooseStep? S = some c) (hE : S.freshEqn < E) : StepArgsOK N E P c := by
  have heq : ∀ {e}, e ∈ S.eqns → e < E := fun he => Finset.mem_range.1 (h.eqns he)
  obtain ⟨u, -, -, hspec⟩ := chooseStep?_spec hc
  cases c with
  | deleteConstantGate J => exact h.lt_of_mem_gates (findD1_eq_some hspec).1
  | deleteDeadGate J => exact h.lt_of_mem_gates (findD2_eq_some hspec.2).1
  | deleteShortEqn e => exact heq (findD3_eq_some hspec.2.2).1
  | deleteUnitParam x e =>
    obtain ⟨hx, -, he, -⟩ := findD4_eq_some hspec.2.2.2
    exact And.intro (h.lt_of_mem_params (State.mem_unpaired.1 hx).1) (heq he)
  | moveAffine J =>
    exact And.intro (h.lt_of_mem_gates (findMovable_eq_some hspec.2.2.2.2).1)
      (h.pFreshEqn_eq ▸ hE)
  | degeneratePair p =>
    exact h.lt_of_mem_params (hS.mem_params_of_paired (findDegeneratePair_eq_some hspec.2).1)
  | partnersShareChild p =>
    obtain ⟨pr, hpr, rfl, -⟩ := findPartnersShareChild_eq_some hspec.2.2
    exact h.lt_of_mem_params (hS.pair_mem pr hpr).1
  | pairInSystem p =>
    exact h.lt_of_mem_params (hS.mem_params_of_paired (findPairInSystem_eq_some hspec.2.2.2).1)
  | andOnPair G p =>
    obtain ⟨hG, -, hp, -⟩ := findAndOnPair_eq_some hspec.2.2.2.2.1
    exact And.intro (h.lt_of_mem_gates hG) (h.lt_of_mem_params (hS.mem_params_of_paired hp))
  | swapAuxIn G =>
    obtain ⟨-, -, -, -, -, hne, rfl, -⟩ := hspec
    exact h.lt_of_mem_gates (Finset.min'_mem _ hne)
  | pairCreation G =>
    obtain ⟨-, -, -, -, -, hne, rfl, -⟩ := hspec
    exact h.lt_of_mem_gates (Finset.min'_mem _ hne)

/-- **The packed step.** On a valid represented state, at every step `c` chosen by
`chooseStep?`, `pApplyStep` represents `applyStep S c`, when the fresh equation name of `S` is
below `E` (used only by a move). The ranges of the arguments are those of `Rep.stepArgsOK`. -/
theorem pApplyStep (h : Rep N E P S) (hS : S.Valid f) {c : StepChoice}
    (hc : chooseStep? S = some c) (hE : S.freshEqn < E) :
    Rep N E (Refuter4n.pApplyStep N E P c) (applyStep S c) := by
  have hB := h.bounded hS
  have hok := h.stepArgsOK hS hc hE
  obtain ⟨u, hout, hu, hspec⟩ := chooseStep?_spec hc
  cases c with
  | deleteConstantGate J => exact h.applyStep_deleteConstantGate hB (findD1_eq_some hspec).1
  | deleteDeadGate J => exact h.applyStep_deleteDeadGate hB (findD2_eq_some hspec.2).1
  | deleteShortEqn e => exact h.applyStep_deleteShortEqn hB (findD3_eq_some hspec.2.2).1
  | deleteUnitParam x e => exact h.applyStep_deleteUnitParam hS hok.1 e
  | moveAffine J => exact h.applyStep_moveAffine (findMovable_eq_some hspec.2.2.2.2).1 hE
  | degeneratePair p => exact h.applyStep_degeneratePair hS hok
  | partnersShareChild p => exact h.applyStep_partnersShareChild hS hok
  | pairInSystem p =>
    obtain ⟨-, hDP, hPSC, hPIS⟩ := hspec
    have hp := hS.mem_params_of_paired (findPairInSystem_eq_some hPIS).1
    exact h.applyStep_pairInSystem hS (findDegeneratePair_eq_none hS hDP)
      (findPartnersShareChild_eq_none hS hPSC) hok
      fun hr => hu (Arg.node.inj (hout.symm.trans hr) ▸ hp)
  | andOnPair G p =>
    obtain ⟨hN, hDP, hPSC, -, hAOP, huG⟩ := hspec
    exact h.applyStep_andOnPair hS hout hN hDP hPSC hAOP huG
  | swapAuxIn G =>
    obtain ⟨-, -, -, -, -, hne, rfl, -⟩ := hspec
    exact h.applyStep_swapAuxIn hS (Finset.min'_mem _ hne)
  | pairCreation G =>
    obtain ⟨hN, -, -, -, hAOP, hne, rfl, haux, -⟩ := hspec
    exact h.applyStep_pairCreation hB (Finset.min'_mem _ hne)
      (fresh_pairCreation hS hN hAOP hne haux)

end Rep

end Cslib.Algorithms.WordRAM.Refuter4n
