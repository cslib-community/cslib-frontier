/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Alternative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ExtendTapes
import Mathlib.Tactic.Linarith

/-!
# Constant and additive closure of `#L`

Proves that `Cslib.Complexity.SharpL` contains the constant functions `0` and `1` and is closed
under pointwise addition on native logarithmic-space counting machines (`Turing.MultiTapeCTM`).

## Main results

* `Cslib.Complexity.SharpL.zero_mem`: the constant zero function lies in `SharpL`.
* `Cslib.Complexity.SharpL.one_mem`: the constant one function lies in `SharpL`.
* `Cslib.Complexity.SharpL.add_mem`: `SharpL` is closed under pointwise addition.

## Implementation notes

* `SharpL.zero_mem` and `SharpL.one_mem` use a zero-work-tape, one-step machine (`constCTM`).
* `SharpL.add_mem` pads both component machines to `max k₁ k₂` work tapes via
  `Turing.MultiTapeCTM.extendTapes` and combines them with `Turing.MultiTapeCTM.alternative`.
* Because `SharpL` does not assume global `MultiTapeCTM.Nonblocking`, halting clocks
  (`HaltsWithin`) and space bounds (`RunsInSpace`) are transported directly through `extendTapes`
  and `alternative` without invoking the `Nonblocking`-guarded lemmas.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeCTM Finset

variable {α : Type}

/-! ### Constant `#L` machines -/

/-- Zero-tape counting machine halting in 1 step with optional output `out`. -/
private def constCTM (out : Option Bool) : MultiTapeCTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ :=
    [MultiTapeMachine.Action.emptyOracleEquiv.symm
      { inputTape := 0, workTapes := Fin.elim0, output := out, state := none }]

private theorem constCTM_spec (out : Option Bool) (w : List Bool) :
    (constCTM out).toNTM.RunsInSpace w (0 * (Nat.log2 w.length + 1)) ∧
      (constCTM out).HaltsWithin 1 (Cfg.init (constCTM out).initial w) ∧
      (constCTM out).acceptCount 1 (Cfg.init (constCTM out).initial w) =
        if out = some true then 1 else 0 := by
  have hact : (constCTM out).actions (Cfg.init (constCTM out).initial w) =
      [{ inputTape := 0, workTapes := Fin.elim0, output := out, state := none }] := by
    simp [constCTM, actions, Cfg.init]
  refine ⟨MultiTapeNTM.runsInSpace_zero_tapes _ _ _, ?_, ?_⟩
  · have hne : (constCTM out).actions (Cfg.init (constCTM out).initial w) ≠ [] := by
      rw [hact]
      simp
    refine HaltsWithin.step hne fun idx => ?_
    have h0 : idx.val = 0 := by
      have hlt := idx.isLt
      simp only [hact, List.length_singleton] at hlt
      omega
    change (constCTM out).HaltsWithin 0
      ((((constCTM out).actions (Cfg.init (constCTM out).initial w))[idx.val]).apply _)
    simp only [hact, h0, List.getElem_cons_zero]
    exact HaltsWithin.halt rfl
  · rw [MultiTapeCTM.acceptCount, ← countP_runList, runList_succ _ _ 0 () rfl, hact,
      List.flatMap_singleton, runList_zero]
    cases out with
    | none => simp [Turing.Action.apply, Cfg.init]
    | some b => cases b <;> simp [Turing.Action.apply, Cfg.init]

/-- The constant zero function belongs to `SharpL`. -/
theorem SharpL.zero_mem {enc : α ↪ List Bool} : (0 : α → ℕ) ∈ SharpL enc :=
  ⟨0, Unit, inferInstance, constCTM none, 0, fun a =>
    let ⟨hs, hh, hc⟩ := constCTM_spec none (enc a)
    ⟨hs, 1, hh, by simpa using hc.symm⟩⟩

/-- The constant one function belongs to `SharpL`. -/
theorem SharpL.one_mem {enc : α ↪ List Bool} : (1 : α → ℕ) ∈ SharpL enc :=
  ⟨0, Unit, inferInstance, constCTM (some true), 0, fun a =>
    let ⟨hs, hh, hc⟩ := constCTM_spec (some true) (enc a)
    ⟨hs, 1, hh, by simpa using hc.symm⟩⟩

/-! ### Tape extension halting and space transfer -/

section TapeExtension

variable {k k' : ℕ} {State : Type} {input : List Bool}

private theorem runPath_zero {M : MultiTapeNTM k Bool State}
    (p : M.ComputationPath input) :
    p.toRunPath 0 = M.initCfg input :=
  p.head_eq

/-- A work tape whose head remains at `0` throughout a run visits at most `1` cell. -/
private theorem visitedByTapeHead_card_le_one_of_eq_zero {M : MultiTapeNTM k Bool State}
    (p : M.RunPath input) (i : Fin k)
    (h0 : ∀ m : Fin (p.length + 1), (p m).workTapePos i = 0) :
    (MultiTapeNTM.RunPath.visitedByTapeHead p i).card ≤ 1 := by
  refine (Finset.card_le_card (t := ({0} : Finset ℤ)) fun z hz => ?_).trans (by simp)
  simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
    true_and] at hz
  obtain ⟨m, rfl⟩ := hz
  rw [h0 m, Finset.mem_singleton]

/-- Extending work tapes preserves `HaltsWithin` without requiring a global `Nonblocking`
hypothesis. -/
private theorem haltsWithin_extendTapes_of_haltsWithin {M : MultiTapeCTM k Bool State}
    (e : Fin k ↪ Fin k') {t : ℕ} {cfg : Cfg k Bool State input}
    (extraTapes : Fin k' → ℤ → Option Bool) (extraPos : Fin k' → ℤ)
    (h : M.HaltsWithin t cfg) :
    MultiTapeCTM.HaltsWithin (M.extendTapes e) t
      ((MultiTapeMachine.Config.emptyOracleEquiv.symm cfg).embed e extraTapes extraPos).tapes := by
  induction h with
  | halt hh =>
    exact HaltsWithin.halt hh
  | @step fuel cfg hne hnext ih =>
    cases hs : cfg.state with
    | none => exact HaltsWithin.halt hs
    | some q =>
      -- Relate the action list of `M.extendTapes e` to the mapped action list of `M`.
      let cfgE := (MultiTapeMachine.Config.emptyOracleEquiv.symm cfg).embed e extraTapes extraPos
      have hact : MultiTapeCTM.actions (M.extendTapes e) cfgE.tapes =
          (M.actions cfg).map (fun a => MultiTapeMachine.extendAction a e) := by
        have hws : (fun i : Fin k => cfgE.tapes.workTapeSymbols (e i)) = cfg.workTapeSymbols :=
          funext fun i => MultiTapeMachine.Config.embed_workTapeSymbols _ e extraTapes extraPos i
        have hin : cfgE.tapes.inputSymbol = cfg.inputSymbol :=
          MultiTapeMachine.Config.embed_inputSymbol _ e extraTapes extraPos
        have hst : cfgE.tapes.state = some q := by
          rw [MultiTapeMachine.Config.embed_state]
          exact hs
        rw [actions, hst, actions, hs]
        dsimp only [MultiTapeMachine.extendTapes, MultiTapeMachine.adapt]
        rw [hin, hws]
        change (List.map
            (MultiTapeMachine.Action.mapStep (fun a => MultiTapeMachine.extendAction a e))
            (M.tr q cfg.inputSymbol cfg.workTapeSymbols Empty.elim)).map
              MultiTapeMachine.Action.emptyOracleEquiv =
            ((M.tr q cfg.inputSymbol cfg.workTapeSymbols Empty.elim).map
              MultiTapeMachine.Action.emptyOracleEquiv).map
              (fun a => MultiTapeMachine.extendAction a e)
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun a _ => ?_
        cases a with
        | step act _ _ => rfl
        | query o _ => exact o.elim
      -- Lift the single step and apply the induction hypothesis to each successor index.
      have hne' : MultiTapeCTM.actions (M.extendTapes e) cfgE.tapes ≠ [] := by
        rw [hact]
        exact mt List.map_eq_nil_iff.1 hne
      refine HaltsWithin.step hne' fun idx => ?_
      have hidx_lt : idx.val < (M.actions cfg).length := by
        have hlt : idx.val < (MultiTapeCTM.actions (M.extendTapes e) cfgE.tapes).length := idx.isLt
        simp only [hact, List.length_map] at hlt
        exact hlt
      have hget : (MultiTapeCTM.actions (M.extendTapes e) cfgE.tapes)[idx] =
          MultiTapeMachine.extendAction ((M.actions cfg)[idx.val]'hidx_lt) e := by
        change (MultiTapeCTM.actions (M.extendTapes e) cfgE.tapes)[idx.val] = _
        simp only [hact, List.getElem_map]
      rw [hget]
      have happly : (MultiTapeMachine.extendAction ((M.actions cfg)[idx.val]'hidx_lt) e).apply
          cfgE.tapes =
          ((MultiTapeMachine.Config.emptyOracleEquiv.symm
            (((M.actions cfg)[idx.val]'hidx_lt).apply cfg)).embed e extraTapes extraPos).tapes :=
        congrArg MultiTapeMachine.Config.tapes
          (MultiTapeMachine.Config.step_embed (MultiTapeMachine.Config.emptyOracleEquiv.symm cfg)
            e extraTapes extraPos ((M.actions cfg)[idx.val]'hidx_lt) Empty.elim Empty.elim)
      rw [happly]
      exact ih ⟨idx.val, hidx_lt⟩

private theorem haltsWithin_extendTapes_init {M : MultiTapeCTM k Bool State}
    (e : Fin k ↪ Fin k') {t : ℕ}
    (h : M.HaltsWithin t (Cfg.init M.initial input)) :
    MultiTapeCTM.HaltsWithin (M.extendTapes e) t (Cfg.init (M.extendTapes e).initial input) := by
  have h' := haltsWithin_extendTapes_of_haltsWithin e (fun _ _ => none) (fun _ => 0) h
  have hcfg : ((MultiTapeMachine.Config.emptyOracleEquiv.symm
      (Cfg.init M.initial input)).embed e (fun _ _ => none) (fun _ => 0)).tapes =
      Cfg.init (M.extendTapes e).initial input :=
    (congrArg MultiTapeMachine.Config.tapes
      (MultiTapeMachine.initialConfig_extendTapes M e input)).symm
  exact hcfg ▸ h'

/-- Extending work tapes of a `MultiTapeCTM` adds at most `k'` visited cells (each unused tape
stays at position `0`). -/
private theorem runsInSpace_extendTapes {M : MultiTapeCTM k Bool State}
    (e : Fin k ↪ Fin k') {s : ℕ} (hs : M.toNTM.RunsInSpace input s) :
    (MultiTapeCTM.toNTM (M.extendTapes e)).RunsInSpace input (s + k') := by
  classical
  let proj (c : Cfg k' Bool State input) : Cfg k Bool State input :=
    { state := c.state, inputPos := c.inputPos,
      workTapes := fun j => c.workTapes (e j), workTapePos := fun j => c.workTapePos (e j),
      output := c.output }
  -- Every step of the extended machine projects to a step of `M` and leaves extra tapes fixed.
  have hstep : ∀ {c c' : Cfg k' Bool State input},
      (MultiTapeCTM.toNTM (M.extendTapes e)).Step c c' →
      M.toNTM.Step (proj c) (proj c') ∧
        ∀ i, i ∉ Set.range e → c'.workTapePos i = c.workTapePos i := by
    intro c c' hst
    cases hcs : c.state with
    | none =>
      rw [(MultiTapeNTM.step_of_halt hcs).mp hst]
      exact ⟨(MultiTapeNTM.step_of_halt (by exact hcs : (proj c).state = none)).mpr rfl,
        fun _ _ => rfl⟩
    | some q =>
      simp only [MultiTapeNTM.Step, hcs] at hst
      obtain ⟨act, htr, rfl⟩ := hst
      change MultiTapeMachine.Action.emptyOracleEquiv.symm act ∈
        List.map (MultiTapeMachine.Action.mapStep (fun a => MultiTapeMachine.extendAction a e))
          (M.tr q c.inputSymbol (fun i => c.workTapeSymbols (e i)) Empty.elim) at htr
      obtain ⟨a0, ha0_mem, ha0_eq⟩ := List.mem_map.1 htr
      have hact_eq : act =
          MultiTapeMachine.extendAction (MultiTapeMachine.Action.emptyOracleEquiv a0) e := by
        cases a0 with
        | step a _ _ =>
          have h := congrArg MultiTapeMachine.Action.emptyOracleEquiv ha0_eq
          simp only [Equiv.apply_symm_apply] at h
          exact h.symm
        | query o _ => exact o.elim
      subst hact_eq
      refine ⟨?_, fun i hi => by
        simp only [Turing.Action.apply_workTapePos, MultiTapeMachine.extendAction,
          MultiTapeTM.partialInv_eq_none e hi, SignType.coe_zero, add_zero]⟩
      simp only [MultiTapeNTM.Step, proj, hcs]
      have ha0_tr : MultiTapeMachine.Action.emptyOracleEquiv.symm
          (MultiTapeMachine.Action.emptyOracleEquiv a0) ∈
          M.tr q c.inputSymbol (fun i => c.workTapeSymbols (e i)) Empty.elim := by
        simpa only [Equiv.symm_apply_apply] using ha0_mem
      refine ⟨MultiTapeMachine.Action.emptyOracleEquiv a0, ha0_tr, Cfg.ext rfl rfl ?_ ?_ rfl⟩
      · funext j z
        simp only [Turing.Action.apply_workTapes, MultiTapeMachine.extendAction,
          MultiTapeTM.partialInv_embed]
      · funext j
        simp only [Turing.Action.apply_workTapePos, MultiTapeMachine.extendAction,
          MultiTapeTM.partialInv_embed]
  -- Split the visited-cell sum between embedded tapes (`≤ s`) and unused tapes (`≤ k'`).
  intro p
  let fHom : ((MultiTapeCTM.toNTM (M.extendTapes e)).stepRel input).Hom (M.toNTM.stepRel input) :=
    ⟨proj, fun h => (hstep h).1⟩
  have hq_head : (p.toRunPath.map fHom).head = M.toNTM.initCfg input := by
    change proj p.toRunPath.head = _
    rw [p.head_eq]
    rfl
  let q : M.toNTM.ComputationPath input := ⟨p.toRunPath.map fHom, hq_head⟩
  have hpos_extra : ∀ (n : Fin (p.toRunPath.length + 1)) (i : Fin k'),
      i ∉ Set.range e → (p.toRunPath n).workTapePos i = 0 := by
    intro n i hi
    induction n using Fin.induction with
    | zero =>
      rw [runPath_zero]
      rfl
    | succ m ih => exact ((hstep (p.toRunPath.step m)).2 i hi).trans ih
  have hq_space : q.space ≤ s := hs q
  change ∑ i : Fin k', (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i).card ≤ s + k'
  rw [← Finset.sum_add_sum_compl (Finset.univ.map e), Finset.sum_map]
  have h1 : ∑ j : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath (e j)).card =
      q.space :=
    Finset.sum_congr rfl fun j _ => congrArg Finset.card
      (MultiTapeNTM.RunPath.visitedByTapeHead_map p.toRunPath fHom
        (i := e j) (i' := j) (fun _ _ => rfl)).symm
  have h2 : ∑ i ∈ (Finset.univ.map e)ᶜ,
      (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i).card ≤ k' := by
    calc ∑ i ∈ (Finset.univ.map e)ᶜ,
            (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i).card
        ≤ ∑ _ ∈ (Finset.univ.map e)ᶜ, 1 := Finset.sum_le_sum fun i hi =>
          visitedByTapeHead_card_le_one_of_eq_zero p.toRunPath i fun m =>
            hpos_extra m i (by simpa [Finset.mem_compl, Finset.mem_map, Set.mem_range] using hi)
      _ = ((Finset.univ.map e)ᶜ : Finset (Fin k')).card := by simp
      _ ≤ Fintype.card (Fin k') := Finset.card_le_univ _
      _ = k' := Fintype.card_fin k'
  omega

end TapeExtension

/-! ### Alternative combinator halting and space transfer -/

section AlternativeTransfer

variable {k : ℕ} {State₀ State₁ S : Type} {input : List Bool}

private theorem apply_jump_alternative_init
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁}
    (inj : S → State₀ ⊕ State₁) (q₀ : S) :
    (Alternative.jump (k := k) (some (inj q₀))).apply
        (Cfg.init (M₀.alternative M₁).initial input) =
      Alternative.config (some ∘ inj) (Cfg.init q₀ input) := by
  simp [Alternative.jump, Alternative.config, Cfg.mapState, Turing.Action.apply, Cfg.init,
    moveInputPos, alternative]

/-- `HaltsWithin` transfers through `MultiTapeCTM.alternative` (adding 1 step for the selector). -/
private theorem haltsWithin_alternative_of_haltsWithin
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁} {t : ℕ}
    (h₀ : M₀.HaltsWithin t (Cfg.init M₀.initial input))
    (h₁ : M₁.HaltsWithin t (Cfg.init M₁.initial input)) :
    (M₀.alternative M₁).HaltsWithin (t + 1) (Cfg.init (M₀.alternative M₁).initial input) := by
  -- Generic lift of `HaltsWithin` along a mapped transition table.
  have hlift : ∀ {S₁ S₂ : Type} (src : MultiTapeCTM k Bool S₁) (tgt : MultiTapeCTM k Bool S₂)
      (f : S₁ → S₂)
      (hstep : ∀ cfg : Cfg k Bool S₁ input,
        tgt.actions (Alternative.config f cfg) = (src.actions cfg).map (Alternative.mapAction f))
      {fuel : ℕ} {cfg : Cfg k Bool S₁ input},
      src.HaltsWithin fuel cfg → tgt.HaltsWithin fuel (Alternative.config f cfg) := by
    intro S₁ S₂ src tgt f hstep fuel cfg h
    induction h with
    | halt hh =>
      exact HaltsWithin.halt (by simp [Alternative.config, Cfg.mapState, Cfg.Halted, hh])
    | @step fuel cfg hne _ ih =>
      have hne' : tgt.actions (Alternative.config f cfg) ≠ [] := by
        rw [hstep cfg]
        exact mt List.map_eq_nil_iff.1 hne
      refine HaltsWithin.step hne' fun idx => ?_
      have hlt : idx.val < (src.actions cfg).length := by
        simpa only [hstep cfg, List.length_map] using idx.isLt
      have hget : (tgt.actions (Alternative.config f cfg))[idx] =
          Alternative.mapAction f ((src.actions cfg)[idx.val]'hlt) := by
        change (tgt.actions (Alternative.config f cfg))[idx.val] = _
        simp only [hstep cfg, List.getElem_map]
      rw [hget, Alternative.apply_mapAction]
      exact ih ⟨idx.val, hlt⟩
  have hstep_branch : ∀ {S' : Type} (M : MultiTapeCTM k Bool S') (inj : S' → State₀ ⊕ State₁),
      (∀ q sym work, (M₀.alternative M₁).tr (some (inj q)) sym work Empty.elim =
        (M.tr q sym work Empty.elim).map fun a =>
          MultiTapeMachine.Action.emptyOracleEquiv.symm
            (Alternative.mapAction (some ∘ inj) (MultiTapeMachine.Action.emptyOracleEquiv a))) →
      ∀ cfg : Cfg k Bool S' input,
        (M₀.alternative M₁).actions (Alternative.config (some ∘ inj) cfg) =
          (M.actions cfg).map (Alternative.mapAction (some ∘ inj)) := by
    intro S' M inj htr cfg
    cases hs : cfg.state with
    | none => simp [actions, Alternative.config, Cfg.mapState, hs]
    | some q =>
      simp only [actions, Alternative.config, Cfg.mapState, hs, Option.map_some,
        Function.comp_apply, htr, List.map_map]
      rfl
  -- Dispatch on the two initial selector branches.
  have hact0 : (M₀.alternative M₁).actions (Cfg.init (M₀.alternative M₁).initial input) =
      [Alternative.jump (some (.inl M₀.initial)), Alternative.jump (some (.inr M₁.initial))] := by
    simp [actions, Cfg.init, alternative]
  have hne0 : (M₀.alternative M₁).actions (Cfg.init (M₀.alternative M₁).initial input) ≠ [] := by
    rw [hact0]
    simp
  refine HaltsWithin.step hne0 fun idx => ?_
  have hlt : idx.val < 2 := by simpa only [hact0, List.length_cons, List.length_nil] using idx.isLt
  change (M₀.alternative M₁).HaltsWithin t
    ((((M₀.alternative M₁).actions (Cfg.init (M₀.alternative M₁).initial input))[idx.val]).apply _)
  rcases (by omega : idx.val = 0 ∨ idx.val = 1) with h0 | h1
  · simp only [hact0, h0, List.getElem_cons_zero, apply_jump_alternative_init Sum.inl]
    exact hlift M₀ _ (some ∘ Sum.inl) (hstep_branch M₀ Sum.inl fun _ _ _ => rfl) h₀
  · simp only [hact0, h1, List.getElem_cons_succ, List.getElem_cons_zero,
      apply_jump_alternative_init Sum.inr]
    exact hlift M₁ _ (some ∘ Sum.inr) (hstep_branch M₁ Sum.inr fun _ _ _ => rfl) h₁

/-- Step-projection helper for one branch (`Sum.inl` or `Sum.inr`) of `M₀.alternative M₁`. -/
private theorem alternative_step_branch
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁}
    {M : MultiTapeCTM k Bool S} (inj : S → State₀ ⊕ State₁)
    (htr : ∀ q sym work, (M₀.alternative M₁).tr (some (inj q)) sym work Empty.elim =
      (M.tr q sym work Empty.elim).map fun a =>
        MultiTapeMachine.Action.emptyOracleEquiv.symm
          (Alternative.mapAction (some ∘ inj) (MultiTapeMachine.Action.emptyOracleEquiv a)))
    {c : Cfg k Bool S input} {next : Cfg k Bool (Option (State₀ ⊕ State₁)) input}
    (hst : (M₀.alternative M₁).toNTM.Step (Alternative.config (some ∘ inj) c) next) :
    ∃ c' : Cfg k Bool S input, next = Alternative.config (some ∘ inj) c' ∧ M.toNTM.Step c c' := by
  cases hs : c.state with
  | none =>
    have hh : (Alternative.config (some ∘ inj) c).state = none := by
      simp [Alternative.config, Cfg.mapState, hs]
    exact ⟨c, (MultiTapeNTM.step_of_halt hh).mp hst, (MultiTapeNTM.step_of_halt hs).mpr rfl⟩
  | some q =>
    have hst_c : (Alternative.config (some ∘ inj) c).state = some (some (inj q)) := by
      simp [Alternative.config, Cfg.mapState, hs]
    simp only [MultiTapeNTM.Step, hst_c] at hst
    obtain ⟨act', htr', hnext⟩ := hst
    have hsym : (Alternative.config (some ∘ inj) c).inputSymbol = c.inputSymbol := rfl
    have hws : (Alternative.config (some ∘ inj) c).workTapeSymbols = c.workTapeSymbols := rfl
    rw [hsym, hws] at htr'
    have htr'' : MultiTapeMachine.Action.emptyOracleEquiv.symm act' ∈
        (M.tr q c.inputSymbol c.workTapeSymbols Empty.elim).map fun a =>
          MultiTapeMachine.Action.emptyOracleEquiv.symm
            (Alternative.mapAction (some ∘ inj) (MultiTapeMachine.Action.emptyOracleEquiv a)) := by
      simpa only [MultiTapeCTM.toNTM, htr] using htr'
    obtain ⟨a', ha'_mem, ha'_eq⟩ := List.mem_map.1 htr''
    have hact' : act' = Alternative.mapAction (some ∘ inj)
        (MultiTapeMachine.Action.emptyOracleEquiv a') :=
      (MultiTapeMachine.Action.emptyOracleEquiv.symm.injective ha'_eq).symm
    subst hact'
    refine ⟨(MultiTapeMachine.Action.emptyOracleEquiv a').apply c,
      hnext.trans (Alternative.apply_mapAction _ _ _), ?_⟩
    simp only [MultiTapeNTM.Step, hs]
    exact ⟨MultiTapeMachine.Action.emptyOracleEquiv a',
      by simpa [MultiTapeCTM.toNTM] using ha'_mem, rfl⟩

/-- Space bound for a path of `M₀.alternative M₁` whose first transition enters one branch. -/
private theorem runsInSpace_alternative_branch
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁}
    {M : MultiTapeCTM k Bool S} (inj : S → State₀ ⊕ State₁)
    (un : Option (Option (State₀ ⊕ State₁)) → Option S)
    (hun_none : un none = none) (hun_some : ∀ q, un (some (some (inj q))) = some q)
    (htr : ∀ q sym work, (M₀.alternative M₁).tr (some (inj q)) sym work Empty.elim =
      (M.tr q sym work Empty.elim).map fun a =>
        MultiTapeMachine.Action.emptyOracleEquiv.symm
          (Alternative.mapAction (some ∘ inj) (MultiTapeMachine.Action.emptyOracleEquiv a)))
    {s : ℕ} (hM : M.toNTM.RunsInSpace input s)
    (p : (M₀.alternative M₁).toNTM.ComputationPath input) {m : ℕ}
    (hlen : p.toRunPath.length = m + 1)
    (h1_eq : p.toRunPath ⟨1, by omega⟩ =
      Alternative.config (some ∘ inj) (M.toNTM.initCfg input)) :
    p.space ≤ s := by
  let proj (c : Cfg k Bool (Option (State₀ ⊕ State₁)) input) : Cfg k Bool S input :=
    c.mapState un
  have hproj_cfg (c : Cfg k Bool S input) : proj (Alternative.config (some ∘ inj) c) = c := by
    apply Cfg.ext <;> try rfl
    cases hs : c.state with
    | none => simp [proj, Alternative.config, Cfg.mapState, hs, hun_none]
    | some q => simp [proj, Alternative.config, Cfg.mapState, hs, hun_some]
  -- Every configuration after step `0` remains inside the chosen branch.
  have hstay : ∀ i (hi : i < m + 1),
      ∃ c : Cfg k Bool S input,
        p.toRunPath ⟨i + 1, by omega⟩ = Alternative.config (some ∘ inj) c := by
    intro i hi
    induction i with
    | zero => exact ⟨M.toNTM.initCfg input, h1_eq⟩
    | succ i ih =>
      obtain ⟨c, hc⟩ := ih (by omega)
      have hst := p.toRunPath.step ⟨i + 1, by omega⟩
      rw [Fin.castSucc_mk, hc] at hst
      obtain ⟨c', hc', _⟩ := alternative_step_branch inj htr hst
      exact ⟨c', hc'⟩
  -- Project the suffix `1 .. m + 1` to a computation path of `M`.
  let qRun : M.toNTM.RunPath input :=
    ⟨m, fun j => proj (p.toRunPath ⟨j.val + 1, by omega⟩), fun j => by
      obtain ⟨c, hc⟩ := hstay j.val (Nat.lt_succ_of_lt j.isLt)
      have hst := p.toRunPath.step ⟨j.val + 1, by omega⟩
      rw [Fin.castSucc_mk, hc] at hst
      obtain ⟨c', hc', hstep⟩ := alternative_step_branch inj htr hst
      change M.toNTM.Step (proj (p.toRunPath ⟨j.val + 1, by omega⟩))
        (proj (p.toRunPath ⟨j.val + 1 + 1, by omega⟩))
      rw [Fin.succ_mk] at hc'
      rwa [hc, hc', hproj_cfg, hproj_cfg]⟩
  have hq_head : qRun.head = M.toNTM.initCfg input := by
    change proj (p.toRunPath ⟨1, by omega⟩) = _
    rw [h1_eq, hproj_cfg]
  let qComp : M.toNTM.ComputationPath input := ⟨qRun, hq_head⟩
  -- Step `0` shares initial head positions (`0`) with step `1`, so `p.space ≤ qComp.space`.
  have hle : p.space ≤ qComp.space := by
    change ∑ i : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i).card ≤
      ∑ i : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead qComp.toRunPath i).card
    refine Finset.sum_le_sum fun i _ => Finset.card_le_card fun z hz => ?_
    simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
      true_and] at hz ⊢
    obtain ⟨idx, rfl⟩ := hz
    have hidx_lt : idx.val < p.toRunPath.length + 1 := idx.isLt
    cases hidx : idx.val with
    | zero =>
      have hidx0 : idx = 0 := Fin.ext hidx
      rw [hidx0, runPath_zero]
      refine ⟨⟨0, by omega⟩, ?_⟩
      change (proj (p.toRunPath ⟨1, by omega⟩)).workTapePos i = _
      rw [h1_eq]
      rfl
    | succ r =>
      have hr_lt : r < qComp.toRunPath.length + 1 := by
        change r < m + 1
        omega
      refine ⟨⟨r, hr_lt⟩, ?_⟩
      have hidx_eq : (⟨r + 1, by omega⟩ : Fin (p.toRunPath.length + 1)) = idx :=
        Fin.ext hidx.symm
      change (p.toRunPath ⟨r + 1, by omega⟩).workTapePos i = _
      rw [hidx_eq]
  exact hle.trans (hM qComp)

/-- `RunsInSpace` transfers through `MultiTapeCTM.alternative` (the selector does not move any work
tape, and each branch stays inside its component). -/
private theorem runsInSpace_alternative
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁} {s₀ s₁ : ℕ}
    (h₀ : M₀.toNTM.RunsInSpace input s₀) (h₁ : M₁.toNTM.RunsInSpace input s₁) :
    (M₀.alternative M₁).toNTM.RunsInSpace input (max s₀ s₁) := by
  intro p
  cases hlen : p.toRunPath.length with
  | zero =>
    have hsp : p.space ≤ k := by
      calc p.space = ∑ i : Fin k,
            (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i).card := rfl
        _ ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun i _ =>
            visitedByTapeHead_card_le_one_of_eq_zero p.toRunPath i fun idx => by
              have hidx0 : idx = 0 := Fin.ext (by
                have hlt := idx.isLt
                omega)
              rw [hidx0, runPath_zero]
              rfl
        _ = k := by simp
    exact hsp.trans (h₀.numTapes_le.trans (le_max_left _ _))
  | succ m =>
    have hst0 : (M₀.alternative M₁).toNTM.Step (p.toRunPath 0) (p.toRunPath ⟨1, by omega⟩) :=
      p.toRunPath.step ⟨0, by omega⟩
    rw [runPath_zero] at hst0
    simp only [MultiTapeNTM.Step, MultiTapeNTM.initCfg, Cfg.init, MultiTapeCTM.toNTM, alternative,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hst0
    obtain ⟨act, ⟨a0, rfl | rfl, haeq⟩, hcfg1⟩ := hst0
    · have h1_eq : p.toRunPath ⟨1, by omega⟩ =
          Alternative.config (some ∘ Sum.inl) (M₀.toNTM.initCfg input) := by
        rw [hcfg1, (MultiTapeMachine.Action.emptyOracleEquiv.symm.injective haeq).symm]
        exact apply_jump_alternative_init (M₀ := M₀) (M₁ := M₁) Sum.inl M₀.initial
      exact (runsInSpace_alternative_branch Sum.inl
        (fun | some (some (.inl q)) => some q | _ => none) rfl (fun _ => rfl)
        (fun _ _ _ => rfl) h₀ p hlen h1_eq).trans (le_max_left _ _)
    · have h1_eq : p.toRunPath ⟨1, by omega⟩ =
          Alternative.config (some ∘ Sum.inr) (M₁.toNTM.initCfg input) := by
        rw [hcfg1, (MultiTapeMachine.Action.emptyOracleEquiv.symm.injective haeq).symm]
        exact apply_jump_alternative_init (M₀ := M₀) (M₁ := M₁) Sum.inr M₁.initial
      exact (runsInSpace_alternative_branch Sum.inr
        (fun | some (some (.inr q)) => some q | _ => none) rfl (fun _ => rfl)
        (fun _ _ _ => rfl) h₁ p hlen h1_eq).trans (le_max_right _ _)

end AlternativeTransfer

/-- **`SharpL` is closed under addition**: pad work tapes to `max k₁ k₂` and run
`MultiTapeCTM.alternative`. -/
theorem SharpL.add_mem {enc : α ↪ List Bool} {f₁ f₂ : α → ℕ}
    (hf₁ : f₁ ∈ SharpL enc) (hf₂ : f₂ ∈ SharpL enc) : (f₁ + f₂) ∈ SharpL enc := by
  obtain ⟨k₁, S₁, hfin₁, M₁, c₁, hM₁⟩ := hf₁
  obtain ⟨k₂, S₂, hfin₂, M₂, c₂, hM₂⟩ := hf₂
  let k := max k₁ k₂
  let e₁ : Fin k₁ ↪ Fin k := Fin.castLEEmb (le_max_left k₁ k₂)
  let e₂ : Fin k₂ ↪ Fin k := Fin.castLEEmb (le_max_right k₁ k₂)
  let M₁' : MultiTapeCTM k Bool S₁ := M₁.extendTapes e₁
  let M₂' : MultiTapeCTM k Bool S₂ := M₂.extendTapes e₂
  let M := M₁'.alternative M₂'
  refine ⟨k, Option (S₁ ⊕ S₂), inferInstance, M, c₁ + c₂ + k, fun a => ?_⟩
  obtain ⟨hs₁, t₁, hhalt₁, hf₁a⟩ := hM₁ a
  obtain ⟨hs₂, t₂, hhalt₂, hf₂a⟩ := hM₂ a
  have hsp₁ : M₁'.toNTM.RunsInSpace (enc a) ((c₁ + c₂ + k) * (Nat.log2 (enc a).length + 1)) :=
    (runsInSpace_extendTapes e₁ hs₁).mono (by nlinarith)
  have hsp₂ : M₂'.toNTM.RunsInSpace (enc a) ((c₁ + c₂ + k) * (Nat.log2 (enc a).length + 1)) :=
    (runsInSpace_extendTapes e₂ hs₂).mono (by nlinarith)
  have hsp : M.toNTM.RunsInSpace (enc a) ((c₁ + c₂ + k) * (Nat.log2 (enc a).length + 1)) := by
    simpa only [max_self] using runsInSpace_alternative hsp₁ hsp₂
  let t := max t₁ t₂
  refine ⟨hsp, t + 1, haltsWithin_alternative_of_haltsWithin
    (haltsWithin_extendTapes_init e₁ (hhalt₁.mono (le_max_left t₁ t₂)))
    (haltsWithin_extendTapes_init e₂ (hhalt₂.mono (le_max_right t₁ t₂))), ?_⟩
  calc f₁ a + f₂ a
      = M₁.acceptCount t₁ (Cfg.init M₁.initial (enc a)) +
          M₂.acceptCount t₂ (Cfg.init M₂.initial (enc a)) := by
        rw [hf₁a, hf₂a]
    _ = M₁.branchCount (· == [true]) t (M₁.initialConfig (enc a)).tapes +
          M₂.branchCount (· == [true]) t (M₂.initialConfig (enc a)).tapes := by
        rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount,
          ← hhalt₁.branchCount_eq (le_max_left t₁ t₂),
          ← hhalt₂.branchCount_eq (le_max_right t₁ t₂)]
        rfl
    _ = M₁'.branchCount (· == [true]) t (M₁'.initialConfig (enc a)).tapes +
          M₂'.branchCount (· == [true]) t (M₂'.initialConfig (enc a)).tapes := by
        rw [branchCount_extendTapes, branchCount_extendTapes]
    _ = M.acceptCount (t + 1) (Cfg.init M.initial (enc a)) := by
        rw [MultiTapeCTM.acceptCount, branchCount_alternative]
        rfl

end Cslib.Complexity
