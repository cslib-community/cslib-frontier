/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.EulerTour
import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.Reversibility
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Tactic.Ring

/-!
# Simulation in `FencedCfg` and Iterative-Deepening Halting Theorem

Connects the reversible Euler-tour rounds of `lmtTM M emptyAns` to the simulated deterministic
decider `M` and proves the main space-optimal simulation specification `lmtTM_spec`
[LangeMcKenzieTapp2000]:

1. **Discrete IVT head bound (`head_bounds_of_runsInSpace`)**: if `M` uses at most `s` work-tape
   cells, every work-tape head remains in `[-s, s]` at every step.
2. **Faithful fenced trajectory (`lmtBase_sim_M`)**: `paddedBoundaryTM M` lifts into `fcIterParent`
   inside fence `s` and reaches a `.halt b bd` configuration.
3. **Fence truncation (`fc_trunc_or_match`)**: restricting the halting trajectory to any smaller
   fence `S ≤ s` either hits a non-halting fence-boundary root or tracks the trajectory faithfully.
4. **Iterative deepening (`lmtTM_deepen_to_fence`, `lmtTM_spec`)**: `lmtTM M emptyAns` sweeps
   fences `S = 0, 1, …, S₀ ≤ s`, finds the halting root at the smallest sufficient fence `S₀`,
   halts with `[b]`, and visits at most `2 * (k + 1) * (2 * s + 5)` total work-tape cells.

## Main results

* `Cslib.Complexity.LangeMcKenzieTapp.lmtTM_spec`: exact time/space simulation specification of
  `lmtTM M emptyAns`.

## Implementation notes

* `lmtInpOk_of_paddedBdInv` reads the boundary zone directly through `BoundaryZoneMatches`'s
  named fields (`zero_iff`, `one_iff`, `two_iff`).
* Only `lmtTM_spec` is exported; all tracking, truncation, and iterative-deepening steps remain
  `private`.

## References

* [K.-J. Lange, P. McKenzie, A. Tapp, *Reversible Space Equals Deterministic Space*, JCSS
  60(2):354–367, 2000][LangeMcKenzieTapp2000]
-/

public section

namespace Cslib.Complexity.LangeMcKenzieTapp

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Head-position bounds and fenced trajectory tracking -/

section FencedSimulation

variable {K k : ℕ} {State : Type} {input : List Bool}

/-- Discrete intermediate value theorem on a `MultiTapeTM` run: if tape `i` visits at most `s`
distinct cells during steps `0 .. t`, every head position at steps `0 .. t` lies in `[-s, s]`. -/
private theorem head_bounds_of_runsInSpace {State' : Type*} (M : MultiTapeTM K Bool State')
    {t s : ℕ} (hsp : M.RunsInSpace input s) (i : Fin K) :
    ∀ j ≤ t, -(s : ℤ) ≤ (M.runFrom (M.initCfg input) j).workTapePos i ∧
      (M.runFrom (M.initCfg input) j).workTapePos i ≤ (s : ℤ) := by
  let p := MultiTapeNTM.ComputationPath.ofDeterministic M input t
  let V := MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i
  have hV_le : V.card ≤ s := by
    have hsum : V.card ≤ p.space := by
      have h1 : V.card = MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i := rfl
      rw [h1]
      exact Finset.single_le_sum (f := fun j => MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact hsum.trans (hsp p)
  have hmem_at : ∀ j ≤ t, (M.runFrom (M.initCfg input) j).workTapePos i ∈ V := by
    intro j hj
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
    exact ⟨p.toRunPath ⟨j, Nat.lt_succ_of_le hj⟩, ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩, rfl⟩
  -- Every single step moves the head on tape `i` by at most `±1`.
  have hstep_diff : ∀ j,
      -1 ≤ (M.runFrom (M.initCfg input) (j + 1)).workTapePos i -
        (M.runFrom (M.initCfg input) j).workTapePos i ∧
      (M.runFrom (M.initCfg input) (j + 1)).workTapePos i -
        (M.runFrom (M.initCfg input) j).workTapePos i ≤ 1 := by
    intro j
    have hsucc : M.runFrom (M.initCfg input) (j + 1) = M.step (M.runFrom (M.initCfg input) j) := by
      rw [runFrom, Function.iterate_succ_apply', ← runFrom]
    rw [hsucc]
    set cj := M.runFrom (M.initCfg input) j
    cases hst : cj.state with
    | none =>
      have hself : M.step cj = cj := step_of_halt hst
      rw [hself]
      omega
    | some q =>
      rw [step_of_state hst, Action.apply_workTapePos]
      dsimp only
      have hd : -1 ≤ (((M.tr q cj.inputSymbol cj.workTapeSymbols).workTapes i).2 : ℤ) ∧
          (((M.tr q cj.inputSymbol cj.workTapeSymbols).workTapes i).2 : ℤ) ≤ 1 := by
        cases ((M.tr q cj.inputSymbol cj.workTapeSymbols).workTapes i).2 <;> decide
      omega
  -- By discrete IVT, every integer between `0` and `workTapePos i` at step `j` was visited.
  have hivt : ∀ j ≤ t, ∀ z : ℤ,
      ((0 ≤ z ∧ z ≤ (M.runFrom (M.initCfg input) j).workTapePos i) ∨
        ((M.runFrom (M.initCfg input) j).workTapePos i ≤ z ∧ z ≤ 0)) → z ∈ V := by
    intro j
    induction j with
    | zero =>
      intro _ z hz
      have hz0 : z = 0 := by
        simp only [runFrom, Function.iterate_zero_apply, MultiTapeNTM.initCfg, Cfg.init] at hz
        omega
      subst hz0
      exact hmem_at 0 (Nat.zero_le t)
    | succ j ih =>
      intro hj z hz
      have hdiff := hstep_diff j
      by_cases hcur : z = (M.runFrom (M.initCfg input) (j + 1)).workTapePos i
      · rw [hcur]
        exact hmem_at (j + 1) hj
      · exact ih (by omega) z (by omega)
  intro j hj
  set x := (M.runFrom (M.initCfg input) j).workTapePos i
  constructor
  · by_cases hx : 0 ≤ x
    · omega
    · have hsub : Finset.Icc x 0 ⊆ V := fun z hz => by
        rw [Finset.mem_Icc] at hz
        exact hivt j hj z (Or.inr hz)
      have hcard := Finset.card_le_card hsub
      rw [Int.card_Icc] at hcard
      omega
  · by_cases hx : x ≤ 0
    · omega
    · have hsub : Finset.Icc 0 x ⊆ V := fun z hz => by
        rw [Finset.mem_Icc] at hz
        exact hivt j hj z (Or.inl hz)
      have hcard := Finset.card_le_card hsub
      rw [Int.card_Icc] at hcard
      omega

/-- `PaddedBdInv` at any non-halting state implies local input consistency `lmtInpOk = true`. -/
private theorem lmtInpOk_of_paddedBdInv (hne : 1 ≤ input.length) {q : PaddedBdState State}
    {pos : Fin (input.length + 2)} (hinv : PaddedBdInv q pos) (hnot_halt : ∀ a b', q ≠ .halt a b') :
    lmtInpOk q (inputAt input pos.val) = true := by
  cases q with
  | halt a b' => exact absurd rfl (hnot_halt a b')
  | checkBd _ _ _ => rfl
  | init =>
    dsimp only [PaddedBdInv] at hinv
    simp only [lmtInpOk, hinv, inputAt_succ, Option.isSome_iff_exists]
    exact ⟨input[0]'(by omega),
      by simp [List.getElem?_eq_getElem (by omega : 0 < input.length)]⟩
  | run _ bd' _ =>
    dsimp only [PaddedBdInv] at hinv
    have hlt := pos.isLt
    dsimp only [lmtInpOk]
    by_cases h1 : bd' = 1
    · rw [ite_eq_left h1]
      have hmid := hinv.one_iff.mp h1
      cases hs : inputAt input pos.val with
      | some _ => rfl
      | none =>
        have hbd := (inputAt_eq_none_iff input pos.val).mp hs
        omega
    · rw [ite_eq_right h1, Option.isNone_iff_eq_none, inputAt_eq_none_iff]
      have h02 : bd' = 0 ∨ bd' = 2 := by omega
      rcases h02 with rfl | rfl
      · exact Or.inl (hinv.zero_iff.mp rfl)
      · have h2 := hinv.two_iff.mp rfl
        omega

/-- Single-step lifting of a `paddedBoundaryTM` configuration `cp` (matching `u` inside fence `s`)
to `fcParent? M u = some u'` matching `(paddedBoundaryTM M).step cp`. -/
private theorem lmtBase_track_step (M : MultiTapeTM (k + 1) Bool State) {s : ℕ}
    (hne : 1 ≤ input.length) {cp : Cfg (k + 1) Bool (PaddedBdState State) input}
    {u : FencedCfg (k + 1) State input s}
    (hst : cp.state = some u.q) (hip : u.inPos = cp.inputPos)
    (htp : fcTape u = cp.workTapes) (hhd : fcHeads u = cp.workTapePos)
    (hinv : PaddedBdInv u.q u.inPos) (hnot_halt : ∀ a b', u.q ≠ .halt a b')
    (hwp_next : ∀ i : Fin (k + 1),
      -(s : ℤ) ≤ ((paddedBoundaryTM M).step cp).workTapePos i ∧
      ((paddedBoundaryTM M).step cp).workTapePos i ≤ (s : ℤ))
    (hbl_next : ∀ (i : Fin (k + 1)) (z : ℤ), ¬ (-(s : ℤ) ≤ z ∧ z ≤ (s : ℤ)) →
      ((paddedBoundaryTM M).step cp).workTapes i z = none) :
    ∃ u' : FencedCfg (k + 1) State input s,
      fcParent? M u = some u' ∧
      ((paddedBoundaryTM M).step cp).state = some u'.q ∧
      u'.inPos = ((paddedBoundaryTM M).step cp).inputPos ∧
      fcTape u' = ((paddedBoundaryTM M).step cp).workTapes ∧
      fcHeads u' = ((paddedBoundaryTM M).step cp).workTapePos := by
  let P := paddedBoundaryTM M
  have hok : lmtInpOk u.q u.inputSym = true := lmtInpOk_of_paddedBdInv hne hinv hnot_halt
  have hsym : cp.inputSymbol = u.inputSym := by
    dsimp only [FencedCfg.inputSym]
    rw [Cfg.inputSymbol_eq_inputAt, hip]
  have hw : cp.workTapeSymbols = u.workSyms := funext fun i => by
    dsimp only [FencedCfg.workSyms]
    rw [← fcTape_at_head, htp, hhd]
    rfl
  have hcp_step : P.step cp = (u.action M).apply cp := by
    rw [step_of_state hst, paddedBoundaryTM_tr, hsym, hw]
  set act := u.action M
  have hwp_eq : ∀ i, fcToInt s (u.head i) + ((act.workTapes i).2 : ℤ) =
      (P.step cp).workTapePos i := fun i => by
    have hi := congrFun hhd i
    dsimp only [fcHeads] at hi
    rw [hi, hcp_step, Action.apply_workTapePos]
  have hin : ∀ i : Fin (k + 1),
      -(s : ℤ) ≤ fcToInt s (u.head i) + ((act.workTapes i).2 : ℤ) ∧
      fcToInt s (u.head i) + ((act.workTapes i).2 : ℤ) ≤ (s : ℤ) := fun i => by
    rw [hwp_eq i]
    exact hwp_next i
  let u' : FencedCfg (k + 1) State input s :=
    { q := paddedBoundaryNext M u.q u.inputSym u.workSyms
      inPos := moveInputPos u.inPos act.inputTape
      tape := fun i x => if x = u.head i then (act.workTapes i).1.getD (u.workSyms i)
        else u.tape i x
      head := fun i => fcOfInt s (fcToInt s (u.head i) + ((act.workTapes i).2 : ℤ))
        (hin i).1 (hin i).2 }
  have hu'_par : fcParent? M u = some u' := by
    rw [fcParent?_eq_some_iff]
    exact ⟨hok, hin, rfl⟩
  have hu'_st : (P.step cp).state = some u'.q := by
    rw [hcp_step, Action.apply_state, paddedBoundaryTr_state_eq_some]
  have hu'_ip : u'.inPos = (P.step cp).inputPos := by
    rw [hcp_step, Action.apply_inputPos]
    dsimp only [u']
    rw [hip]
  have hu'_hd : fcHeads u' = (P.step cp).workTapePos := funext fun i => by
    dsimp only [fcHeads, u']
    rw [fcToInt_ofInt, hwp_eq]
  refine ⟨u', hu'_par, hu'_st, hu'_ip, ?_, hu'_hd⟩
  rw [hcp_step]
  funext i z
  rw [Action.apply_workTapes_eq_ite]
  unfold fcTape
  by_cases hz_in : -(s : ℤ) ≤ z ∧ z ≤ (s : ℤ)
  · rw [dite_eq_left hz_in]
    have hhd_i : fcToInt s (u.head i) = cp.workTapePos i := congrFun hhd i
    by_cases hz : z = cp.workTapePos i
    · subst hz
      have hx_eq : fcOfInt s (cp.workTapePos i) hz_in.1 hz_in.2 = u.head i := by
        apply Fin.ext
        unfold fcOfInt
        dsimp only [fcToInt] at hhd_i ⊢
        omega
      simp only [u', hx_eq, ↓reduceIte, ← fcTape_at_head, htp, hhd]
    · have hx_ne : fcOfInt s z hz_in.1 hz_in.2 ≠ u.head i := fun heq => by
        have hval := congrArg (fcToInt s) heq
        rw [fcToInt_ofInt, hhd_i] at hval
        exact hz hval
      simp only [u', hx_ne, hz, ↓reduceIte]
      have htp_i := congrFun (congrFun htp i) z
      unfold fcTape at htp_i
      rw [dite_eq_left hz_in] at htp_i
      exact htp_i
  · rw [dite_eq_right hz_in]
    have hbl := hbl_next i z hz_in
    rw [hcp_step, Action.apply_workTapes_eq_ite] at hbl
    exact hbl.symm

private theorem lmtBase_sim_M (M : MultiTapeTM (k + 1) Bool State) {b : Bool} {t s : ℕ}
    (hne : 1 ≤ input.length) (hM : M.ComputesInTimeAndSpace input [b] t s) :
    ∃ (D : ℕ) (uH : FencedCfg (k + 1) State input s) (bd : Fin 3),
      fcIterParent M D (fcInit hne s) = some uH ∧ uH.q = .halt b bd := by
  classical
  let P := paddedBoundaryTM M
  obtain ⟨hlive, hvis, hhalt⟩ := paddedBoundaryTM_sim_M M hne hM
  obtain ⟨_, _, hM_sp⟩ := hM
  -- Every work-tape head of `P` stays in `[-s, s]`, so cells outside `[-s, s]` stay blank.
  have hwp_bd : ∀ T (i : Fin (k + 1)),
      -(s : ℤ) ≤ (P.runFrom (P.initCfg input) T).workTapePos i ∧
      (P.runFrom (P.initCfg input) T).workTapePos i ≤ (s : ℤ) := fun T i => by
    obtain ⟨j, hj, hpos⟩ := hvis T i
    rw [hpos]
    exact head_bounds_of_runsInSpace M hM_sp i j hj
  have hblank : ∀ T (i : Fin (k + 1)) (z : ℤ), ¬ (-(s : ℤ) ≤ z ∧ z ≤ (s : ℤ)) →
      (P.runFrom (P.initCfg input) T).workTapes i z = none := fun T => by
    induction T with
    | zero =>
      intro _ _ _
      rfl
    | succ T ih =>
      intro i z hout
      obtain ⟨q, hq, _⟩ := hlive T
      rw [runFrom, Function.iterate_succ_apply', ← runFrom, step_of_state hq,
        Action.apply_workTapes_eq_ite]
      rw [ite_eq_right fun heq => hout (by
        rw [heq]
        exact hwp_bd T i)]
      exact ih i z hout
  -- Locate the first halting time `D ≤ 2 * t + 2` and verify its recorded answer is `b`.
  have hex : ∃ d, ∃ ans bd, (P.runFrom (P.initCfg input) d).state = some (.halt ans bd) := by
    obtain ⟨bd, hbd⟩ := hhalt (2 * t + 2) le_rfl
    exact ⟨2 * t + 2, b, bd, hbd⟩
  let D := Nat.find hex
  obtain ⟨ans, bd, hstD⟩ := Nat.find_spec hex
  have hD_le : D ≤ 2 * t + 2 := by
    obtain ⟨bd', hbd'⟩ := hhalt (2 * t + 2) le_rfl
    exact Nat.find_min' hex ⟨b, bd', hbd'⟩
  have hans : ans = b := by
    have hstay := paddedBoundaryTM_halt_stay M hstD (2 * t + 2 - D)
    rw [← runFrom_add, Nat.add_sub_of_le hD_le] at hstay
    obtain ⟨bd', hbd'⟩ := hhalt (2 * t + 2) le_rfl
    have heq : some (PaddedBdState.halt (State := State) ans bd) = some (.halt b bd') := by
      rw [← hstD, ← hstay]
      exact hbd'
    cases heq
    rfl
  subst hans
  -- Lift steps `0 .. D` into `fcIterParent M d (fcInit hne s)`.
  have htrack : ∀ d ≤ D, ∃ u : FencedCfg (k + 1) State input s,
      fcIterParent M d (fcInit hne s) = some u ∧
      (P.runFrom (P.initCfg input) d).state = some u.q ∧
      u.inPos = (P.runFrom (P.initCfg input) d).inputPos ∧
      fcTape u = (P.runFrom (P.initCfg input) d).workTapes ∧
      fcHeads u = (P.runFrom (P.initCfg input) d).workTapePos := fun d => by
    induction d with
    | zero =>
      intro _
      exact ⟨fcInit hne s, rfl, rfl, rfl, fcTape_fcInit hne s, fcHeads_fcInit hne s⟩
    | succ d ih =>
      intro hd
      obtain ⟨u, hiter, hst, hip, htp, hhd⟩ := ih (by omega)
      have hcp_succ :
          P.runFrom (P.initCfg input) (d + 1) = P.step (P.runFrom (P.initCfg input) d) := by
        rw [runFrom, Function.iterate_succ_apply', ← runFrom]
      obtain ⟨q_d, hq_d, hinv_d⟩ := hlive d
      have hqu : q_d = u.q := Option.some.inj (hq_d.symm.trans hst)
      subst hqu
      obtain ⟨u', hpar, hst', hip', htp', hhd'⟩ := lmtBase_track_step M hne hst hip htp hhd
        (by rwa [hip])
        (fun a b' heq => Nat.find_min hex (by omega : d < D) ⟨a, b', by rw [hst, heq]⟩)
        (fun i => hcp_succ ▸ hwp_bd (d + 1) i)
        (fun i z hz => hcp_succ ▸ hblank (d + 1) i z hz)
      refine ⟨u', ?_, hcp_succ ▸ hst', hcp_succ ▸ hip', hcp_succ ▸ htp', hcp_succ ▸ hhd'⟩
      rw [fcIterParent, hiter]
      exact hpar
  obtain ⟨uH, hD, hst, _, _, _⟩ := htrack D le_rfl
  exact ⟨D, uH, bd, hD, Option.some.inj (hst.symm.trans hstD)⟩

/-- Single-step restriction from fence `s` down to `S ≤ s`: either `uS'` hits a non-halting
fence-boundary root in `S`, or `fcParent? M uS'` stays inside `S` and matches `u`. -/
private theorem fc_trunc_or_match_step (M : MultiTapeTM (k + 1) Bool State) {s S : ℕ}
    {u' u : FencedCfg (k + 1) State input s} {uS' : FencedCfg (k + 1) State input S}
    (hu : fcParent? M u' = some u) (hq' : uS'.q = u'.q) (hip' : uS'.inPos = u'.inPos)
    (htp' : fcTape uS' = fcTape u') (hhd' : fcHeads uS' = fcHeads u') :
    (fcParent? M uS' = none ∧ ∀ ans bd, uS'.q ≠ .halt ans bd) ∨
    (∃ uS : FencedCfg (k + 1) State input S,
      fcParent? M uS' = some uS ∧ uS.q = u.q ∧ uS.inPos = u.inPos ∧
        fcTape uS = fcTape u ∧ fcHeads uS = fcHeads u) := by
  obtain ⟨hok, _, hu_eq⟩ := (fcParent?_eq_some_iff M).mp hu
  have hokS : lmtInpOk uS'.q uS'.inputSym = true := by
    dsimp only [FencedCfg.inputSym]
    rw [hq', hip']
    exact hok
  have hw_eq : uS'.workSyms = u'.workSyms := funext fun i => by
    dsimp only [FencedCfg.workSyms]
    rw [← fcTape_at_head, ← fcTape_at_head, htp', hhd']
  let act := u'.action M
  have hactS : uS'.action M = act := by
    dsimp only [FencedCfg.action, FencedCfg.inputSym, act]
    rw [hq', hip', hw_eq]
  by_cases hinS : ∀ i : Fin (k + 1),
      -(S : ℤ) ≤ fcToInt S (uS'.head i) + ((act.workTapes i).2 : ℤ) ∧
      fcToInt S (uS'.head i) + ((act.workTapes i).2 : ℤ) ≤ (S : ℤ)
  · -- Next head stays inside `[-S, S]`: construct the matching `uS` in fence `S`.
    right
    have hinS' : ∀ i : Fin (k + 1),
        -(S : ℤ) ≤ fcToInt S (uS'.head i) + (((uS'.action M).workTapes i).2 : ℤ) ∧
        fcToInt S (uS'.head i) + (((uS'.action M).workTapes i).2 : ℤ) ≤ (S : ℤ) := by
      simpa only [hactS] using hinS
    let uS : FencedCfg (k + 1) State input S :=
      { q := paddedBoundaryNext M uS'.q uS'.inputSym uS'.workSyms
        inPos := moveInputPos uS'.inPos act.inputTape
        tape := fun i x =>
          if x = uS'.head i then (act.workTapes i).1.getD (uS'.workSyms i)
          else uS'.tape i x
        head := fun i => fcOfInt S (fcToInt S (uS'.head i) + ((act.workTapes i).2 : ℤ))
          (hinS i).1 (hinS i).2 }
    have hparS : fcParent? M uS' = some uS := by
      rw [fcParent?_eq_some_iff]
      exact ⟨hokS, hinS', by simp only [uS, hactS]⟩
    have huS_q : uS.q = u.q := by
      rw [hu_eq]
      dsimp only [uS, paddedBoundaryNext]
      exact congrArg (fun a => a.state.getD .init) hactS
    have huS_ip : uS.inPos = u.inPos := by
      rw [hu_eq]
      dsimp only [uS]
      rw [hip']
    refine ⟨uS, hparS, huS_q, huS_ip, ?_, ?_⟩
    · rw [fcTape_of_fcParent? M hparS, fcTape_of_fcParent? M hu]
      funext i z
      dsimp only [fcMidTape]
      rw [congrFun hhd' i, hactS, congrFun (congrFun htp' i) z]
    · funext i
      rw [hu_eq]
      dsimp only [uS, fcHeads]
      have hhi : fcToInt S (uS'.head i) = fcToInt s (u'.head i) := congrFun hhd' i
      rw [fcToInt_ofInt, fcToInt_ofInt, hhi]
  · -- Next head leaves `[-S, S]`: `uS'` is a non-halting fence-boundary root.
    left
    have hnoneS : fcParent? M uS' = none := by
      unfold fcParent?
      rw [dite_eq_left hokS, dite_eq_right (by simpa only [hactS] using hinS)]
    refine ⟨hnoneS, fun ans bd heq => ?_⟩
    rw [heq] at hokS
    simp [lmtInpOk] at hokS

/-- Restricting a halting trajectory in fence `s` down to any fence `S` either hits a non-halting
fence-boundary root in `S`, or tracks the entire trajectory faithfully inside `S`. -/
private theorem fc_trunc_or_match (M : MultiTapeTM (k + 1) Bool State) (hne : 1 ≤ input.length)
    {s S : ℕ} :
    ∀ m : ℕ, ∀ u : FencedCfg (k + 1) State input s,
      fcIterParent M m (fcInit hne s) = some u →
      (∃ (d : ℕ) (r : FencedCfg (k + 1) State input S),
        fcIterParent M d (fcInit hne S) = some r ∧ fcParent? M r = none ∧
          ∀ ans bd, r.q ≠ .halt ans bd) ∨
      (∃ uS : FencedCfg (k + 1) State input S,
        fcIterParent M m (fcInit hne S) = some uS ∧ uS.q = u.q ∧ uS.inPos = u.inPos ∧
          fcTape uS = fcTape u ∧ fcHeads uS = fcHeads u) := by
  intro m
  induction m with
  | zero =>
    intro u hu
    injection hu with h
    subst h
    exact Or.inr ⟨fcInit hne S, rfl, rfl, rfl, by rw [fcTape_fcInit, fcTape_fcInit],
      by rw [fcHeads_fcInit, fcHeads_fcInit]⟩
  | succ m ih =>
    intro u hu
    rw [fcIterParent] at hu
    cases hm : fcIterParent M m (fcInit hne s) with
    | none =>
      rw [hm] at hu
      cases hu
    | some u' =>
      rw [hm] at hu
      dsimp only [Option.bind] at hu
      rcases ih u' hm with hroot | ⟨uS', hS', hq', hip', htp', hhd'⟩
      · exact Or.inl hroot
      · rcases fc_trunc_or_match_step M hu hq' hip' htp' hhd' with
          ⟨hnoneS, hneH⟩ | ⟨uS, hparS, hq, hip, htp, hhd⟩
        · exact Or.inl ⟨m, uS', hS', hnoneS, hneH⟩
        · refine Or.inr ⟨uS, ?_, hq, hip, htp, hhd⟩
          rw [fcIterParent, hS']
          exact hparS

end FencedSimulation

/-! ### Iterative deepening and main simulation theorem -/

section IterativeDeepening

variable {k : ℕ} {State : Type} [Fintype State]

private theorem lmtTM_spec_nil (M : MultiTapeTM (k + 1) Bool State) (b : Bool) (s : ℕ) :
    ∃ T : ℕ, (lmtTM M b).ComputesInTimeAndSpace [] [b] T (2 * (k + 1) * (2 * s + 5)) := by
  let L := lmtTM M b
  obtain ⟨h1, h2⟩ := lmtTM_runFrom_nil M b
  change L.runFrom (L.initCfg []) 1 = _ at h1
  change L.runFrom (L.initCfg []) 2 = _ at h2
  refine ⟨2, ?_⟩
  rw [computesInTimeAndSpace_iff_exists_runPath]
  let p := MultiTapeNTM.RunPath.ofDeterministic L (L.initCfg []) 2
  have hp_halt : p.last.state = none := by
    change (L.runFrom (L.initCfg []) 2).state = none
    rw [h2]
  have hp_out : p.last.output = [b] := by
    change (L.runFrom (L.initCfg []) 2).output = [b]
    rw [h2]
  refine ⟨p, rfl, hp_halt, hp_out, le_rfl, ?_⟩
  have hmem : ∀ c ∈ p, ∀ j : Fin ((k + 1) + (k + 1)), c.workTapePos j ∈ ({0} : Finset ℤ) := by
    rintro _ ⟨idx, rfl⟩ j
    have hidx : p idx = L.runFrom (L.initCfg []) idx.val := rfl
    rw [hidx, Finset.mem_singleton]
    rcases idx.val with _ | _ | m
    · rfl
    · rw [h1]
    · rw [runFrom_eq_of_halt L _ (by omega : 2 ≤ m + 2) (by rw [h2]), h2]
  have hsp := MultiTapeNTM.RunPath.space_le_sum_card p hmem
  simp only [Finset.card_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsp
  have hbound : (k + 1) + (k + 1) ≤ 2 * (k + 1) * (2 * s + 5) :=
    (two_mul (k + 1)).symm ▸ Nat.le_mul_of_pos_right _ (by omega)
  exact hsp.trans hbound

/-- Iterative-deepening loop from fence `0` up to any fence `S ≤ S₀` (where no smaller fence
reaches a halting configuration). -/
private theorem lmtTM_deepen_to_fence (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool} (hne : 1 ≤ input.length) {b : Bool} {D s S₀ : ℕ}
    {uH : FencedCfg (k + 1) State input s} {bdH : Fin 3}
    (hD : fcIterParent M D (fcInit hne s) = some uH) (huH_q : uH.q = .halt b bdH)
    (hS₀_le : S₀ ≤ s)
    (hmin : ∀ S < S₀, ¬ ∃ (d : ℕ) (cH : FencedCfg (k + 1) State input S) (bd : Fin 3),
      fcIterParent M d (fcInit hne S) = some cH ∧ cH.q = .halt b bd) :
    ∀ S ≤ S₀,
      ReachesWithin M emptyAns (s + 2)
        (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) none))) (initInputPos hne)
          (fun _ _ => none) (fun _ => fenceTape 0) (originHeads (k + 1)) [])
        (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) none))) (initInputPos hne)
          (fun _ _ => none) (fun _ => fenceTape S) (originHeads (k + 1)) []) := by
  let p1 : Fin (input.length + 2) := initInputPos hne
  let h0 : Fin (k + 1) → ℤ := originHeads (k + 1)
  intro S
  induction S with
  | zero =>
    intro _
    exact ReachesWithin.refl (inRange_lmtCfg fun _ => by
      dsimp only [h0, originHeads]
      omega)
  | succ S ih =>
    intro hle
    have hroot_S : ∃ (dS : ℕ) (rS : FencedCfg (k + 1) State input S),
        fcIterParent M dS (fcInit hne S) = some rS ∧ fcParent? M rS = none ∧
          ∀ ans bd, rS.q ≠ .halt ans bd := by
      rcases fc_trunc_or_match M hne D uH hD with
        hfound | ⟨uS, hDS, hqS, _, _, _⟩
      · exact hfound
      · exact (hmin S (by omega) ⟨D, uS, bdH, hDS, hqS.trans huH_q⟩).elim
    obtain ⟨dS, rS, hdS, hparS, hneH⟩ := hroot_S
    have htog_none : toggleIfHalt rS.q none = none := by
      cases hq : rS.q with
      | halt ans bd => exact absurd hq (hneH ans bd)
      | init | run _ _ _ | checkBd _ _ _ => rfl
    have henter := (lmt_enterTour_from_inv M emptyAns hne S (fun _ _ => none) none
      (fun _ _ _ _ => rfl)).mono (by omega : S + 1 ≤ s + 2)
    have hround := (lmt_euler_round M emptyAns hne hdS hparS).mono (by omega : S + 1 ≤ s + 2)
    rw [htog_none] at hround
    have hround' : ReachesWithin M emptyAns (s + 2)
        (lmtCfg M (some (.atChild .init (initZeroIdx M) none)) p1
          (fun _ _ => none) (fun _ => fenceTape S) h0 [])
        (lmtCfg M (some (.atCInit none)) p1 (fun _ _ => none) (fun _ => fenceTape S) h0 []) := by
      unfold fcLift at hround
      rw [fcTape_fcInit, fcHeads_fcInit] at hround
      exact hround
    have hext :=
      (lmt_extFence_run M emptyAns S p1 (fun _ _ => none)).mono (by omega : S + 2 ≤ s + 2)
    exact (((ih (by omega)).trans henter).trans hround').trans hext

/-- Final three-step exit `atCInit (some b) → tourDone b → haltFinal b → none [b]` on non-empty
input. -/
private theorem lmt_finish_tour (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool} (hne : 1 ≤ input.length) (S₀ s : ℕ) (b : Bool) :
    ReachesWithin M emptyAns (s + 2)
      (lmtCfg M (some (.atCInit (some b))) (initInputPos hne) (fun _ _ => none)
        (fun _ => fenceTape S₀) (originHeads (k + 1)) [])
      (lmtCfg M none (initInputPos hne) (fun _ _ => none)
        (fun _ => fenceTape S₀) (originHeads (k + 1)) [b]) := by
  let p1 : Fin (input.length + 2) := initInputPos hne
  let h0 : Fin (k + 1) → ℤ := originHeads (k + 1)
  have hir0 : ∀ (st : Option (LmtState (k + 1) State M)) (out : List Bool),
      InRange (s + 2) (lmtCfg M st p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 out) :=
    fun _ _ => inRange_lmtCfg fun _ => by
      dsimp only [h0, originHeads]
      omega
  have hfin1 : ReachesWithin M emptyAns (s + 2)
      (lmtCfg M (some (.atCInit (some b))) p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 [])
      (lmtCfg M (some (.tourDone b)) p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 []) :=
    lmt_reaches_noop M emptyAns (hir0 _ _) rfl
  have hfin2 : ReachesWithin M emptyAns (s + 2)
      (lmtCfg M (some (.tourDone b)) p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 [])
      (lmtCfg M (some (.haltFinal b)) p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 []) :=
    lmt_reaches_noop M emptyAns (hir0 _ _) (by
      have hin : (lmtCfg M (some (.tourDone b)) p1 (fun _ _ => none)
          (fun _ => fenceTape S₀) h0 []).inputSymbol = some (input[0]'(by omega)) :=
        inputSymbolInner (cfg := lmtCfg M (some (.tourDone b)) p1 (fun _ _ => none)
          (fun _ => fenceTape S₀) h0 []) 0 rfl (by omega)
      dsimp only [lmtTr]
      rw [hin])
  have hfin3 : ReachesWithin M emptyAns (s + 2)
      (lmtCfg M (some (.haltFinal b)) p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 [])
      (lmtCfg M none p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 [b]) := by
    refine ReachesWithin.step ?_ (hir0 _ _) (hir0 _ _)
    rw [step_of_state (q := .haltFinal b) rfl, lmtTM_tr]
    dsimp only [lmtTr]
    apply Cfg.ext
    · rfl
    · simp [Action.apply_inputPos, lmtCfg]
    · funext j z
      rw [Action.apply_workTapes_eq_ite]
      simp only [Option.getD_none, ite_self]
      rfl
    · funext j
      simp only [Action.apply_workTapePos, SignType.coe_zero, add_zero]
      rfl
    · simp [Action.apply_output, lmtCfg]
  exact (hfin1.trans hfin2).trans hfin3

/-- **Lange–McKenzie–Tapp (2000) simulation specification**: on any `input` where `M` computes `[b]`
in time `t` and space `s`, `lmtTM M emptyAns` halts with output `[b]` while visiting at most
`2 * (k + 1) * (2 * s + 5)` total work-tape cells. -/
theorem lmtTM_spec (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    {b : Bool} {t s : ℕ} (hM : M.ComputesInTimeAndSpace input [b] t s)
    (hempty : input = [] → emptyAns = b) :
    ∃ T : ℕ, (lmtTM M emptyAns).ComputesInTimeAndSpace input [b] T (2 * (k + 1) * (2 * s + 5)) := by
  classical
  let L := lmtTM M emptyAns
  rcases Nat.eq_zero_or_pos input.length with hlen0 | hne
  · obtain rfl : input = [] := List.eq_nil_of_length_eq_zero hlen0
    obtain rfl : b = emptyAns := (hempty rfl).symm
    exact lmtTM_spec_nil M b s
  · -- Find the smallest fence radius `S₀ ≤ s` whose trajectory from `fcInit` reaches `.halt b`.
    obtain ⟨D, uH, bdH, hD, huH_q⟩ := lmtBase_sim_M M hne hM
    have hexS : ∃ S : ℕ, ∃ (d : ℕ) (cH : FencedCfg (k + 1) State input S) (bd : Fin 3),
        fcIterParent M d (fcInit hne S) = some cH ∧ cH.q = .halt b bd :=
      ⟨s, D, uH, bdH, hD, huH_q⟩
    set S₀ := Nat.find hexS with hS₀_def
    have hS₀_le : S₀ ≤ s := Nat.find_min' hexS ⟨D, uH, bdH, hD, huH_q⟩
    obtain ⟨d₀, cH₀, bd₀, hd₀, hcH₀_q⟩ := Nat.find_spec hexS
    have hroot₀ : fcParent? M cH₀ = none := by
      unfold fcParent?
      have hnot : lmtInpOk cH₀.q cH₀.inputSym ≠ true := by
        rw [hcH₀_q]
        simp [lmtInpOk]
      rw [dite_eq_right hnot]
    -- Chain boot, iterative deepening `0 → S₀`, final Euler round at `S₀`, and 3-step exit.
    let p1 : Fin (input.length + 2) := ⟨1, by omega⟩
    let h0 : Fin (k + 1) → ℤ := originHeads (k + 1)
    have hboot := (lmt_boot_run M emptyAns hne).mono (by omega : 1 ≤ s + 2)
    have hdeep := lmtTM_deepen_to_fence M emptyAns hne hD huH_q hS₀_le
      (fun S hS => Nat.find_min hexS hS) S₀ le_rfl
    have hfinal_enter := (lmt_enterTour_from_inv M emptyAns hne S₀ (fun _ _ => none) none
      (fun _ _ _ _ => rfl)).mono (by omega : S₀ + 1 ≤ s + 2)
    have hfinal_round := (lmt_euler_round M emptyAns hne hd₀ hroot₀).mono
      (by omega : S₀ + 1 ≤ s + 2)
    have htog_b : toggleIfHalt cH₀.q none = some b := by
      rw [hcH₀_q]
      rfl
    rw [htog_b] at hfinal_round
    have hfinal_round' : ReachesWithin M emptyAns (s + 2)
        (lmtCfg M (some (.atChild .init (initZeroIdx M) none)) p1
          (fun _ _ => none) (fun _ => fenceTape S₀) h0 [])
        (lmtCfg M (some (.atCInit (some b))) p1
          (fun _ _ => none) (fun _ => fenceTape S₀) h0 []) := by
      rw [← hS₀_def] at hfinal_round
      unfold fcLift at hfinal_round
      rw [fcTape_fcInit, fcHeads_fcInit] at hfinal_round
      exact hfinal_round
    have hfin := lmt_finish_tour M emptyAns hne S₀ s b
    obtain ⟨T, hT_end, hT_range⟩ :=
      (((hboot.trans hdeep).trans hfinal_enter).trans hfinal_round').trans hfin
    -- Convert `InRange (s + 2)` across all `2 * (k + 1)` tapes into the total visited-cell bound.
    refine ⟨T, ?_⟩
    rw [computesInTimeAndSpace_iff_exists_runPath]
    let p := MultiTapeNTM.RunPath.ofDeterministic L (L.initCfg input) T
    have hst_none : p.last.state = none := by
      change (L.runFrom (L.initCfg input) T).state = none
      rw [hT_end]
      rfl
    have hout_b : p.last.output = [b] := by
      change (L.runFrom (L.initCfg input) T).output = [b]
      rw [hT_end]
      rfl
    refine ⟨p, rfl, hst_none, hout_b, le_rfl, ?_⟩
    have hmem : ∀ c ∈ p, ∀ j : Fin ((k + 1) + (k + 1)),
        c.workTapePos j ∈ Finset.Icc (-((s + 2 : ℕ) : ℤ)) ((s + 2 : ℕ) : ℤ) := by
      rintro _ ⟨idx, rfl⟩ j
      have hidx : p idx = L.runFrom (L.initCfg input) idx.val := rfl
      rw [hidx, Finset.mem_Icc]
      exact hT_range idx.val (Nat.lt_succ_iff.mp idx.isLt) j
    have hsp := MultiTapeNTM.RunPath.space_le_sum_card p hmem
    simp only [Int.card_Icc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsp
    have hcard : (((s + 2 : ℕ) : ℤ) + 1 - -((s + 2 : ℕ) : ℤ)).toNat = 2 * s + 5 := by omega
    rw [hcard] at hsp
    have hmul : ((k + 1) + (k + 1)) * (2 * s + 5) = 2 * (k + 1) * (2 * s + 5) := by ring
    omega

end IterativeDeepening

end Cslib.Complexity.LangeMcKenzieTapp
