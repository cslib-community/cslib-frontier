/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Counting
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Ring.Subring.Defs
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Hoza
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.CoinReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FindCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.BranchReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Alternative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Foundations.Data.Nat.FindCode
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# GapL, exact logspace counting (`C=L`), and probabilistic logspace (`PL`)

This module introduces the logarithmic-space gap, exact-counting, and unbounded-error
probabilistic classes built on native counting machines (`Cslib.Complexity.SharpL` /
`Turing.MultiTapeCTM.CountsInLogSpace`) and native fair-coin logspace machines
(`Turing.MultiTapePTM`, matching `Cslib.Complexity.BPL` with strict-majority acceptance as in
`Cslib.Complexity.PP`) [AllenderOgihara1996, Propositions 2–3],
[FennerFortnowKurtz1994], [Gill1977]:

* **`Cslib.Complexity.GapL`**: differences `f₁ - f₂ : α → ℤ` of two `#L` functions.
* **`Cslib.Complexity.CeqL`** (`C_=L`) and **`Cslib.Complexity.coCeqL`**: zero sets and nonzero
  sets of `GapL` functions (equivalently equality / inequality of two `#L` functions).
* **`Cslib.Complexity.PL`**: unbounded-error probabilistic logarithmic space, defined natively on
  halting fair-coin logspace machines (`MultiTapePTM`) accepting by strict majority
  (`2 ^ t < 2 * M.acceptCoins (enc a) t`).

We prove full semiring closure of `SharpL` (`Cslib.Complexity.SharpL.subsemiring`) on native
`MultiTapeCTM`s without inflating work space beyond `O(log n)`:

* Addition (`SharpL.add_mem`) uses `Turing.MultiTapeCTM.extendTapes` and
  `Turing.MultiTapeCTM.alternative`.
* Multiplication (`SharpL.mul_mem`) runs the first machine on `0 .. k₁ - 1` while monitoring its
  `[true]` output verdict in `Fin 3` finite control, rewinds the input head to position `1` in
  `O(n)` steps and `0` extra work-tape cells, and executes the second machine on fresh blank work
  tapes `k₁ .. k₁ + k₂ - 1`.

From these closure laws we bundle `Cslib.Complexity.GapL.subring`, prove union and intersection
closure of `CeqL`, prove `BPL ⊆ PL`, and establish the Allender–Ogihara exact gap characterization
**`A ∈ PL enc ↔ ∃ g ∈ GapL enc, ∀ a, a ∈ A ↔ 0 < g a`**
[AllenderOgihara1996, Proposition 3] on native machines
by compiling clocked compact-configuration query machines via
`Turing.NondeterministicQueryMachine.exists_routines`. This yields complement closure of `PL` and
the canonical inclusion chains `L ⊆ RL ⊆ BPL ⊆ PL` and `L ⊆ NL = UL ⊆ CeqL ⊆ PL`.

## Main definitions

* `Cslib.Complexity.SharpL.subsemiring`: `#L` as a subsemiring of `α → ℕ`.
* `Cslib.Complexity.GapL`: differences of two `SharpL` functions.
* `Cslib.Complexity.GapL.subring`: `GapL` as a subring of `α → ℤ`.
* `Cslib.Complexity.CeqL`, `Cslib.Complexity.coCeqL`: exact logspace counting `C_=L` and its
  complement class `coC_=L`.
* `Cslib.Complexity.PL`: unbounded-error probabilistic logarithmic space on `MultiTapePTM`.

## Main results

* `Cslib.Complexity.SharpL.zero_mem`, `SharpL.one_mem`, `SharpL.add_mem`, `SharpL.mul_mem`,
  `SharpL.natCast_mem`, `SharpL.pow_mem`, `SharpL.sum_mem`, `SharpL.prod_mem`,
  `SharpL.indicator_mem_of_mem_NL`.
* `Cslib.Complexity.GapL.zero_mem`, `GapL.one_mem`, `GapL.natCast_mem`, `GapL.intCast_mem`,
  `GapL.neg_mem`, `GapL.add_mem`, `GapL.sub_mem`, `GapL.mul_mem`, `GapL.pow_mem`,
  `GapL.sum_mem`, `GapL.prod_mem`.
* `Cslib.Complexity.mem_CeqL_iff_exists_SharpL`, `mem_coCeqL_iff_exists_GapL`, `union_mem_CeqL`,
  `inter_mem_CeqL`, `NL_subset_CeqL`.
* `Cslib.Complexity.BPL_subset_PL`, `exists_polyClock_of_mem_PL`,
  `mem_PL_iff_exists_GapL`, `mem_PL_iff_exists_SharpL`, `CeqL_subset_PL`, `compl_mem_PL`.

## References

* [E. Allender, M. Ogihara, *Relationships among PL, #L, and the determinant*, RAIRO Theoretical
  Informatics and Applications 30(1):1–21, 1996][AllenderOgihara1996]
* [S. Fenner, L. Fortnow, S. Kurtz, *Gap-definable counting classes*, JCSS 48(1):116–148,
  1994][FennerFortnowKurtz1994]
* [J. Gill, *Computational complexity of probabilistic Turing machines*, SIAM J. Comput.
  6(4):675–695, 1977][Gill1977]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeCTM Finset

variable {α : Type}

/-! ### 1. Native `SharpL` machine combinators and closure properties -/

section SharpLClosure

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
  · refine HaltsWithin.step (by rw [hact]; simp) fun idx => ?_
    have h0 : idx.val = 0 := by
      have := idx.isLt; simp only [hact, List.length_singleton] at this; omega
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

/-- Extending work tapes preserves `HaltsWithin` without requiring a global `Nonblocking`
hypothesis. -/
private theorem haltsWithin_extendTapes_of_haltsWithin {k k' : ℕ} {State : Type}
    {M : MultiTapeCTM k Bool State} (e : Fin k ↪ Fin k') {input : List Bool}
    {t : ℕ} {cfg : Cfg k Bool State input}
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
      let cfgE := (MultiTapeMachine.Config.emptyOracleEquiv.symm cfg).embed e extraTapes extraPos
      have hact : MultiTapeCTM.actions (M.extendTapes e) cfgE.tapes =
          (M.actions cfg).map (fun a => MultiTapeMachine.extendAction a e) := by
        have hws : (fun i : Fin k => cfgE.tapes.workTapeSymbols (e i)) = cfg.workTapeSymbols :=
          funext fun i => MultiTapeMachine.Config.embed_workTapeSymbols _ e extraTapes extraPos i
        have hin : cfgE.tapes.inputSymbol = cfg.inputSymbol :=
          MultiTapeMachine.Config.embed_inputSymbol _ e extraTapes extraPos
        have hst : cfgE.tapes.state = some q := by
          rw [MultiTapeMachine.Config.embed_state]; exact hs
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

/-- A work tape whose head remains at `0` throughout a run visits at most `1` cell. -/
private theorem visitedByTapeHead_card_le_one_of_eq_zero {k : ℕ} {State : Type}
    {M : MultiTapeNTM k Bool State} {input : List Bool} (p : M.RunPath input) (i : Fin k)
    (h0 : ∀ m : Fin (p.length + 1), (p m).workTapePos i = 0) :
    (MultiTapeNTM.RunPath.visitedByTapeHead p i).card ≤ 1 := by
  refine (Finset.card_le_card (t := ({0} : Finset ℤ)) fun z hz => ?_).trans (by simp)
  simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
    true_and] at hz
  obtain ⟨m, rfl⟩ := hz
  rw [h0 m, Finset.mem_singleton]

private theorem haltsWithin_extendTapes_init {k k' : ℕ} {State : Type}
    {M : MultiTapeCTM k Bool State} (e : Fin k ↪ Fin k') {input : List Bool} {t : ℕ}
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
private theorem runsInSpace_extendTapes {k k' : ℕ} {State : Type}
    {M : MultiTapeCTM k Bool State} (e : Fin k ↪ Fin k') {input : List Bool} {s : ℕ}
    (hs : M.toNTM.RunsInSpace input s) :
    (MultiTapeCTM.toNTM (M.extendTapes e)).RunsInSpace input (s + k') := by
  classical
  let proj (c : Cfg k' Bool State input) : Cfg k Bool State input :=
    { state := c.state, inputPos := c.inputPos,
      workTapes := fun j => c.workTapes (e j), workTapePos := fun j => c.workTapePos (e j),
      output := c.output }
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
      refine ⟨MultiTapeMachine.Action.emptyOracleEquiv a0,
        by simp only [MultiTapeCTM.toNTM, Equiv.symm_apply_apply]; exact ha0_mem,
        Cfg.ext rfl rfl ?_ ?_ rfl⟩
      · funext j z
        simp only [Turing.Action.apply_workTapes, MultiTapeMachine.extendAction,
          MultiTapeTM.partialInv_embed]
      · funext j
        simp only [Turing.Action.apply_workTapePos, MultiTapeMachine.extendAction,
          MultiTapeTM.partialInv_embed]
  intro p
  let fHom : ((MultiTapeCTM.toNTM (M.extendTapes e)).stepRel input).Hom (M.toNTM.stepRel input) :=
    ⟨proj, fun h => (hstep h).1⟩
  let q : M.toNTM.ComputationPath input :=
    ⟨p.toRunPath.map fHom, by change proj p.toRunPath.head = _; rw [p.head_eq]; rfl⟩
  have hpos_extra : ∀ (n : Fin (p.toRunPath.length + 1)) (i : Fin k'),
      i ∉ Set.range e → (p.toRunPath n).workTapePos i = 0 := by
    intro n i hi
    induction n using Fin.induction with
    | zero => rw [show p.toRunPath 0 = _ from p.head_eq]; rfl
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

private theorem apply_jump_alternative_init {k : ℕ} {State₀ State₁ S : Type}
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁}
    {input : List Bool} (inj : S → State₀ ⊕ State₁) (q₀ : S) :
    (Alternative.jump (k := k) (some (inj q₀))).apply
        (Cfg.init (M₀.alternative M₁).initial input) =
      Alternative.config (some ∘ inj) (Cfg.init q₀ input) := by
  simp [Alternative.jump, Alternative.config, Cfg.mapState, Turing.Action.apply, Cfg.init,
    moveInputPos, alternative]

/-- `HaltsWithin` transfers through `MultiTapeCTM.alternative` (adding 1 step for the selector). -/
private theorem haltsWithin_alternative_of_haltsWithin {k : ℕ} {State₀ State₁ : Type}
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁}
    {input : List Bool} {t : ℕ}
    (h₀ : M₀.HaltsWithin t (Cfg.init M₀.initial input))
    (h₁ : M₁.HaltsWithin t (Cfg.init M₁.initial input)) :
    (M₀.alternative M₁).HaltsWithin (t + 1) (Cfg.init (M₀.alternative M₁).initial input) := by
  have hlift : ∀ {S S' : Type} (src : MultiTapeCTM k Bool S) (tgt : MultiTapeCTM k Bool S')
      (f : S → S')
      (hstep : ∀ cfg : Cfg k Bool S input,
        tgt.actions (Alternative.config f cfg) = (src.actions cfg).map (Alternative.mapAction f))
      {fuel : ℕ} {cfg : Cfg k Bool S input},
      src.HaltsWithin fuel cfg → tgt.HaltsWithin fuel (Alternative.config f cfg) := by
    intro S S' src tgt f hstep fuel cfg h
    induction h with
    | halt hh =>
      exact HaltsWithin.halt (by simp [Alternative.config, Cfg.mapState, Cfg.Halted, hh])
    | @step fuel cfg hne _ ih =>
      refine HaltsWithin.step (by rw [hstep cfg]; exact mt List.map_eq_nil_iff.1 hne) fun idx => ?_
      have hlt : idx.val < (src.actions cfg).length := by
        simpa only [hstep cfg, List.length_map] using idx.isLt
      have hget : (tgt.actions (Alternative.config f cfg))[idx] =
          Alternative.mapAction f ((src.actions cfg)[idx.val]'hlt) := by
        change (tgt.actions (Alternative.config f cfg))[idx.val] = _
        simp only [hstep cfg, List.getElem_map]
      rw [hget, Alternative.apply_mapAction]
      exact ih ⟨idx.val, hlt⟩
  have hstep_branch : ∀ {S : Type} (M : MultiTapeCTM k Bool S) (inj : S → State₀ ⊕ State₁),
      (∀ q sym work, (M₀.alternative M₁).tr (some (inj q)) sym work Empty.elim =
        (M.tr q sym work Empty.elim).map fun a =>
          MultiTapeMachine.Action.emptyOracleEquiv.symm
            (Alternative.mapAction (some ∘ inj) (MultiTapeMachine.Action.emptyOracleEquiv a))) →
      ∀ cfg : Cfg k Bool S input,
        (M₀.alternative M₁).actions (Alternative.config (some ∘ inj) cfg) =
          (M.actions cfg).map (Alternative.mapAction (some ∘ inj)) := by
    intro S M inj htr cfg
    cases hs : cfg.state with
    | none => simp [actions, Alternative.config, Cfg.mapState, hs]
    | some q =>
      simp only [actions, Alternative.config, Cfg.mapState, hs, Option.map_some,
        Function.comp_apply, htr, List.map_map]
      rfl
  have hact0 : (M₀.alternative M₁).actions (Cfg.init (M₀.alternative M₁).initial input) =
      [Alternative.jump (some (.inl M₀.initial)), Alternative.jump (some (.inr M₁.initial))] := by
    simp [actions, Cfg.init, alternative]
  refine HaltsWithin.step (by rw [hact0]; simp) fun idx => ?_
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
private theorem alternative_step_branch {k : ℕ} {State₀ State₁ S : Type}
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁}
    {M : MultiTapeCTM k Bool S} (inj : S → State₀ ⊕ State₁)
    (htr : ∀ q sym work, (M₀.alternative M₁).tr (some (inj q)) sym work Empty.elim =
      (M.tr q sym work Empty.elim).map fun a =>
        MultiTapeMachine.Action.emptyOracleEquiv.symm
          (Alternative.mapAction (some ∘ inj) (MultiTapeMachine.Action.emptyOracleEquiv a)))
    {input : List Bool} {c : Cfg k Bool S input}
    {next : Cfg k Bool (Option (State₀ ⊕ State₁)) input}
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
private theorem runsInSpace_alternative_branch {k : ℕ} {State₀ State₁ S : Type}
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁}
    {M : MultiTapeCTM k Bool S} (inj : S → State₀ ⊕ State₁)
    (un : Option (Option (State₀ ⊕ State₁)) → Option S)
    (hun_none : un none = none) (hun_some : ∀ q, un (some (some (inj q))) = some q)
    (htr : ∀ q sym work, (M₀.alternative M₁).tr (some (inj q)) sym work Empty.elim =
      (M.tr q sym work Empty.elim).map fun a =>
        MultiTapeMachine.Action.emptyOracleEquiv.symm
          (Alternative.mapAction (some ∘ inj) (MultiTapeMachine.Action.emptyOracleEquiv a)))
    {input : List Bool} {s : ℕ} (hM : M.toNTM.RunsInSpace input s)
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
  have hstay : ∀ i (hi : i < m + 1),
      ∃ c : Cfg k Bool S input,
        p.toRunPath ⟨i + 1, by omega⟩ = Alternative.config (some ∘ inj) c := by
    intro i hi
    induction i with
    | zero => exact ⟨M.toNTM.initCfg input, h1_eq⟩
    | succ i ih =>
      obtain ⟨c, hc⟩ := ih (by omega)
      have hst := p.toRunPath.step ⟨i + 1, by omega⟩
      rw [show (⟨i + 1, by omega⟩ : Fin p.toRunPath.length).castSucc = ⟨i + 1, by omega⟩
        from rfl, hc] at hst
      obtain ⟨c', hc', _⟩ := alternative_step_branch inj htr hst
      exact ⟨c', hc'⟩
  let qRun : M.toNTM.RunPath input :=
    ⟨m, fun j => proj (p.toRunPath ⟨j.val + 1, by omega⟩), fun j => by
      obtain ⟨c, hc⟩ := hstay j.val (Nat.lt_succ_of_lt j.isLt)
      have hst := p.toRunPath.step ⟨j.val + 1, by omega⟩
      rw [show (⟨j.val + 1, by omega⟩ : Fin p.toRunPath.length).castSucc =
        ⟨j.val + 1, by omega⟩ from rfl, hc] at hst
      obtain ⟨c', hc', hstep⟩ := alternative_step_branch inj htr hst
      change M.toNTM.Step (proj (p.toRunPath ⟨j.val + 1, by omega⟩))
        (proj (p.toRunPath ⟨j.val + 1 + 1, by omega⟩))
      have hsucc : (⟨j.val + 1, by omega⟩ : Fin p.toRunPath.length).succ =
          ⟨j.val + 1 + 1, by omega⟩ := rfl
      rw [hsucc] at hc'
      rwa [hc, hc', hproj_cfg, hproj_cfg]⟩
  let qComp : M.toNTM.ComputationPath input :=
    ⟨qRun, by change proj (p.toRunPath ⟨1, by omega⟩) = _; rw [h1_eq, hproj_cfg]⟩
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
      rw [congrArg p.toRunPath (show idx = 0 from Fin.ext hidx),
        show p.toRunPath 0 = _ from p.head_eq]
      refine ⟨⟨0, by omega⟩, ?_⟩
      change (proj (p.toRunPath ⟨1, by omega⟩)).workTapePos i = _
      rw [h1_eq]; rfl
    | succ r =>
      refine ⟨⟨r, by change r < m + 1; omega⟩, ?_⟩
      change (p.toRunPath ⟨r + 1, by omega⟩).workTapePos i = _
      rw [show (⟨r + 1, by omega⟩ : Fin (p.toRunPath.length + 1)) = idx from Fin.ext hidx.symm]
  exact hle.trans (hM qComp)

/-- `RunsInSpace` transfers through `MultiTapeCTM.alternative` (the selector does not move any work
tape, and each branch stays inside its component). -/
private theorem runsInSpace_alternative {k : ℕ} {State₀ State₁ : Type}
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁}
    {input : List Bool} {s₀ s₁ : ℕ}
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
              have hidx0 : idx = 0 := Fin.ext (by have := idx.isLt; omega)
              rw [hidx0, show p.toRunPath 0 = _ from p.head_eq]
              rfl
        _ = k := by simp
    exact hsp.trans (h₀.numTapes_le.trans (le_max_left _ _))
  | succ m =>
    have hst0 : (M₀.alternative M₁).toNTM.Step (p.toRunPath 0) (p.toRunPath ⟨1, by omega⟩) :=
      p.toRunPath.step ⟨0, by omega⟩
    rw [show p.toRunPath 0 = _ from p.head_eq] at hst0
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
  change f₁ a + f₂ a = M.acceptCount (t + 1) (Cfg.init M.initial (enc a))
  rw [MultiTapeCTM.acceptCount, branchCount_alternative,
    show Cfg.init M₁'.initial (enc a) = (M₁'.initialConfig (enc a)).tapes from rfl,
    show Cfg.init M₂'.initial (enc a) = (M₂'.initialConfig (enc a)).tapes from rfl,
    branchCount_extendTapes, branchCount_extendTapes]
  change f₁ a + f₂ a = M₁.acceptCount t (Cfg.init M₁.initial (enc a)) +
    M₂.acceptCount t (Cfg.init M₂.initial (enc a))
  rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, hhalt₁.branchCount_eq (le_max_left t₁ t₂),
    hhalt₂.branchCount_eq (le_max_right t₁ t₂),
    ← MultiTapeCTM.acceptCount, ← MultiTapeCTM.acceptCount, ← hf₁a, ← hf₂a]

/-- Finite-control summary of an output word for checking `output = [true]`:
`0` = `[]`, `1` = `[true]`, `2` = any other word. -/
private def outTag : List Bool → Fin 3
  | [] => 0
  | [true] => 1
  | _ => 2

private def stepOutTag (tag : Fin 3) (b : Option Bool) : Fin 3 :=
  match b with
  | none => tag
  | some true => if tag = 0 then 1 else 2
  | some false => 2

private theorem outTag_append (w : List Bool) (b : Option Bool) :
    outTag (w ++ b.toList) = stepOutTag (outTag w) b := by
  cases b with
  | none => simp only [Option.toList_none, List.append_nil, stepOutTag]
  | some b =>
    cases w with
    | nil => cases b <;> rfl
    | cons x xs => cases x <;> cases xs <;> cases b <;> rfl

private theorem outTag_eq_one_iff (w : List Bool) : outTag w = 1 ↔ w = [true] := by
  cases w with
  | nil => decide
  | cons x xs => cases x <;> cases xs <;> simp [outTag]

/-- Control state for logspace multiplication of two counting machines:
run `M₁` on tapes `0 .. k₁ - 1` monitoring `[true]` in `Fin 3`, rewind the input head in `0` extra
work space, then run `M₂` on blank tapes `k₁ .. k₁ + k₂ - 1`. -/
private inductive MulState (S₁ S₂ : Type) where
  | first (q : S₁) (tag : Fin 3)
  | rewindStart
  | rewindScan
  | second (q : S₂)

private instance instFiniteMulState {S₁ S₂ : Type} [Finite S₁] [Finite S₂] :
    Finite (MulState S₁ S₂) := by
  refine Finite.of_injective (f := fun s : MulState S₁ S₂ =>
    match s with
    | .first q t => Sum.inl (q, t)
    | .rewindStart => Sum.inr (Sum.inl false)
    | .rewindScan => Sum.inr (Sum.inl true)
    | .second q => Sum.inr (Sum.inr q)) ?_
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Native counting machine multiplying the accepting branch counts of `M₁` and `M₂` in additive
work space `s₁ + s₂`. -/
private def mulCTM {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) :
    MultiTapeCTM (k₁ + k₂) Bool (MulState S₁ S₂) where
  initial := .first M₁.initial 0
  tr state sym work _ :=
    match state with
    | .first q tag =>
      (M₁.tr q sym (fun i => work (Fin.castAdd k₂ i)) Empty.elim).map fun a0 =>
        let act := MultiTapeMachine.Action.emptyOracleEquiv a0
        let tag' := stepOutTag tag act.output
        let nextSt : Option (MulState S₁ S₂) :=
          match act.state with
          | some q' => some (.first q' tag')
          | none => if tag' = 1 then some .rewindStart else none
        MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := act.inputTape
            workTapes := Fin.addCases act.workTapes fun _ => (none, 0)
            output := none
            state := nextSt }
    | .rewindStart =>
      [MultiTapeMachine.Action.emptyOracleEquiv.symm
        { inputTape := -1
          workTapes := fun _ => (none, 0)
          output := none
          state := some .rewindScan }]
    | .rewindScan =>
      match sym with
      | some _ =>
        [MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := -1
            workTapes := fun _ => (none, 0)
            output := none
            state := some .rewindScan }]
      | none =>
        [MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := 1
            workTapes := fun _ => (none, 0)
            output := none
            state := some (.second M₂.initial) }]
    | .second q =>
      (M₂.tr q sym (fun j => work (Fin.natAdd k₁ j)) Empty.elim).map fun a0 =>
        let act := MultiTapeMachine.Action.emptyOracleEquiv a0
        MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := act.inputTape
            workTapes := Fin.addCases (fun _ => (none, 0)) act.workTapes
            output := act.output
            state := act.state.map .second }

/-- Combine `M₁`-tapes and `M₂`-tapes into a single `(k₁ + k₂)`-tape configuration of `mulCTM`. -/
private def mulCfg {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}
    (st : Option (MulState S₁ S₂)) (inPos : Fin (input.length + 2))
    (wt₁ : Fin k₁ → ℤ → Option Bool) (wp₁ : Fin k₁ → ℤ)
    (wt₂ : Fin k₂ → ℤ → Option Bool) (wp₂ : Fin k₂ → ℤ)
    (out : List Bool) : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input where
  state := st
  inputPos := inPos
  workTapes := Fin.addCases wt₁ wt₂
  workTapePos := Fin.addCases wp₁ wp₂
  output := out

/-- A single deterministic counting step preserves `HaltsWithin` and `acceptCount`. -/
private theorem haltsWithin_acceptCount_singleton {k : ℕ} {State : Type}
    {M : MultiTapeCTM k Bool State} {input : List Bool} {cfg : Cfg k Bool State input}
    {q : State} (hq : cfg.state = some q) {act : Turing.Action k Bool State}
    (hact : M.actions cfg = [act]) {t : ℕ} {cfg' : Cfg k Bool State input}
    (hnext : act.apply cfg = cfg') (hh : M.HaltsWithin t cfg') :
    M.HaltsWithin (t + 1) cfg ∧ M.acceptCount (t + 1) cfg = M.acceptCount t cfg' := by
  refine ⟨HaltsWithin.step (by rw [hact]; simp) fun idx => ?_, ?_⟩
  · have h0 : idx.val = 0 :=
      Nat.lt_one_iff.mp (by simpa only [hact, List.length_singleton] using idx.isLt)
    change M.HaltsWithin t ((M.actions cfg)[idx.val].apply cfg)
    simpa only [hact, h0, List.getElem_cons_zero, hnext] using hh
  · rw [MultiTapeCTM.acceptCount, ← countP_runList, runList_succ _ cfg t q hq, hact,
      List.flatMap_singleton, hnext]
    exact countP_runList M (· == [true]) t cfg'

/-- Mapped actions transfer `HaltsWithin` one step. -/
private theorem haltsWithin_of_actions_map {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂} {input : List Bool}
    {c₁ : Cfg k₁ Bool S₁ input} {c₂ : Cfg k₂ Bool S₂ input}
    {lift : Turing.Action k₁ Bool S₁ → Turing.Action k₂ Bool S₂}
    (hne : M₁.actions c₁ ≠ []) (hact : M₂.actions c₂ = (M₁.actions c₁).map lift) {fuel : ℕ}
    (ih : ∀ idx : Fin (M₁.actions c₁).length,
      M₂.HaltsWithin fuel ((lift (M₁.actions c₁)[idx]).apply c₂)) :
    M₂.HaltsWithin (fuel + 1) c₂ := by
  refine HaltsWithin.step (by rw [hact]; exact mt List.map_eq_nil_iff.1 hne) fun idx => ?_
  have hlt : idx.val < (M₁.actions c₁).length := by
    simpa only [hact, List.length_map] using idx.isLt
  have hget : (M₂.actions c₂)[idx] = lift ((M₁.actions c₁)[idx.val]'hlt) := by
    change (M₂.actions c₂)[idx.val] = _
    simp only [hact, List.getElem_map]
  rw [hget]
  exact ih ⟨idx.val, hlt⟩

/-- Phase 3 of `mulCTM`: running `M₂` on the upper `k₂` tapes preserves `HaltsWithin` and exact
`acceptCount`. -/
private theorem mulCTM_phase3 {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    {input : List Bool} (wt₁ : Fin k₁ → ℤ → Option Bool) (wp₁ : Fin k₁ → ℤ)
    {t₂ : ℕ} {c₂ : Cfg k₂ Bool S₂ input} (h₂ : M₂.HaltsWithin t₂ c₂) :
    let cfg : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
      mulCfg (c₂.state.map .second) c₂.inputPos wt₁ wp₁ c₂.workTapes c₂.workTapePos c₂.output
    (mulCTM M₁ M₂).HaltsWithin t₂ cfg ∧
      (mulCTM M₁ M₂).acceptCount t₂ cfg = M₂.acceptCount t₂ c₂ := by
  induction h₂ with
  | @halt fuel c₂ hh =>
    have hst : (c₂.state.map MulState.second : Option (MulState S₁ S₂)) = none := by
      simp [hh]
    refine ⟨HaltsWithin.halt hst, ?_⟩
    rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, ← countP_runList, ← countP_runList,
      runList_halted _ hst, runList_halted _ hh]
    simp [mulCfg, hh]
  | @step fuel c₂ hne hnext ih =>
    cases hs : c₂.state with
    | none => exact absurd (M₂.actions_of_halted hs) hne
    | some q =>
      let lift2 (act : Turing.Action k₂ Bool S₂) : Turing.Action (k₁ + k₂) Bool (MulState S₁ S₂) :=
        { inputTape := act.inputTape, workTapes := Fin.addCases (fun _ => (none, 0)) act.workTapes,
          output := act.output, state := act.state.map .second }
      let cfg : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
        mulCfg (some (.second q)) c₂.inputPos wt₁ wp₁ c₂.workTapes c₂.workTapePos c₂.output
      have hact : (mulCTM M₁ M₂).actions cfg = (M₂.actions c₂).map lift2 := by
        have hws : (fun j : Fin k₂ => cfg.workTapeSymbols (Fin.natAdd k₁ j)) =
            c₂.workTapeSymbols := funext fun j => by simp [Cfg.workTapeSymbols, cfg, mulCfg]
        have hin : cfg.inputSymbol = c₂.inputSymbol := by
          rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt]; rfl
        rw [actions, actions, hs]
        change ((mulCTM M₁ M₂).tr (.second q) cfg.inputSymbol cfg.workTapeSymbols Empty.elim).map
            MultiTapeMachine.Action.emptyOracleEquiv = _
        dsimp only [mulCTM]
        rw [hin, hws, List.map_map, List.map_map]
        exact List.map_congr_left fun a0 _ => by simp [lift2]
      have happly (act : Turing.Action k₂ Bool S₂) :
          (lift2 act).apply cfg =
            mulCfg ((act.apply c₂).state.map .second) (act.apply c₂).inputPos wt₁ wp₁
              (act.apply c₂).workTapes (act.apply c₂).workTapePos (act.apply c₂).output := by
        apply Cfg.ext
        · rfl
        · rfl
        · funext i z
          induction i using Fin.addCases <;>
            simp [Turing.Action.apply_workTapes, lift2, cfg, mulCfg]
        · funext i
          induction i using Fin.addCases <;>
            simp [Turing.Action.apply_workTapePos, lift2, cfg, mulCfg]
        · rfl
      refine ⟨by
        simpa only [hs, Option.map_some] using
          haltsWithin_of_actions_map hne hact fun idx => by rw [happly]; exact (ih idx).1, ?_⟩
      change (mulCTM M₁ M₂).acceptCount (fuel + 1) cfg = M₂.acceptCount (fuel + 1) c₂
      rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, ← countP_runList, ← countP_runList,
        runList_succ _ cfg fuel (.second q) rfl, runList_succ _ c₂ fuel q hs,
        hact, List.flatMap_map, List.countP_flatMap, List.countP_flatMap]
      congr 1
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_map] at hi
      simp only [List.getElem_map, happly]
      have hi_eq := (ih ⟨i, hi⟩).2
      rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, ← countP_runList,
        ← countP_runList] at hi_eq
      exact hi_eq

/-- Phase 2 of `mulCTM`: deterministic input-head rewind from any position in `Fin (n + 2)` to `1`,
taking at most `n + 3` steps and `0` work-tape moves, then handing off to Phase 3. -/
private theorem mulCTM_phase2 {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    {input : List Bool} (wt₁ : Fin k₁ → ℤ → Option Bool) (wp₁ : Fin k₁ → ℤ)
    (inPos : Fin (input.length + 2))
    {t₂ : ℕ} (h₂ : M₂.HaltsWithin t₂ (Cfg.init M₂.initial input)) :
    let cfg : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
      mulCfg (some .rewindStart) inPos wt₁ wp₁ (fun _ _ => none) (fun _ => 0) []
    (mulCTM M₁ M₂).HaltsWithin (input.length + 2 + t₂) cfg ∧
      (mulCTM M₁ M₂).acceptCount (input.length + 2 + t₂) cfg =
        M₂.acceptCount t₂ (Cfg.init M₂.initial input) := by
  let stepRight : Turing.Action (k₁ + k₂) Bool (MulState S₁ S₂) :=
    { inputTape := 1, workTapes := fun _ => (none, 0), output := none,
      state := some (.second M₂.initial) }
  let stepLeft : Turing.Action (k₁ + k₂) Bool (MulState S₁ S₂) :=
    { inputTape := -1, workTapes := fun _ => (none, 0), output := none, state := some .rewindScan }
  have happly_left (st : MulState S₁ S₂) (p : Fin (input.length + 2)) :
      stepLeft.apply (mulCfg (some st) p wt₁ wp₁ (fun _ _ => none) (fun _ => 0) []) =
        mulCfg (some .rewindScan) (moveInputPos p (-1)) wt₁ wp₁ (fun _ _ => none) (fun _ => 0) [] :=
    Cfg.ext rfl rfl (funext fun _ => funext fun _ => rfl)
      (funext fun _ => by simp [Turing.Action.apply_workTapePos, stepLeft, mulCfg])
      (by simp [Turing.Action.apply_output, stepLeft, mulCfg])
  have hscan : ∀ (m : ℕ) (p : Fin (input.length + 2)), p.val = m → p.val ≤ input.length →
      let sc := mulCfg (some .rewindScan) p wt₁ wp₁ (fun _ _ => none) (fun _ => 0) []
      (mulCTM M₁ M₂).HaltsWithin (p.val + 1 + t₂) sc ∧
        (mulCTM M₁ M₂).acceptCount (p.val + 1 + t₂) sc =
          M₂.acceptCount t₂ (Cfg.init M₂.initial input) := by
    intro m
    induction m with
    | zero =>
      intro p hm _
      let sc : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
        mulCfg (some .rewindScan) p wt₁ wp₁ (fun _ _ => none) (fun _ => 0) []
      have hsym : sc.inputSymbol = none := by
        rw [Cfg.inputSymbol_eq_inputAt]
        simp [sc, mulCfg, inputAt, hm]
      have hact : (mulCTM M₁ M₂).actions sc = [stepRight] := by
        simp only [actions, show sc.state = some .rewindScan from rfl, mulCTM, hsym]
        rfl
      let c₂0 : Cfg k₂ Bool S₂ input := Cfg.init M₂.initial input
      have hnext : stepRight.apply sc =
          mulCfg (c₂0.state.map .second) c₂0.inputPos wt₁ wp₁ c₂0.workTapes c₂0.workTapePos
            c₂0.output := by
        apply Cfg.ext
        · rfl
        · apply Fin.ext
          change (moveInputPos p 1).val = 1
          rw [val_moveInputPos_eq_moveInputPosNat, hm]
          simp only [moveInputPosNat, SignType.coe_one]
          omega
        · funext i z
          simp only [Turing.Action.apply_workTapes, stepRight, sc, mulCfg, c₂0, Cfg.init]
        · funext i
          simp only [Turing.Action.apply_workTapePos, stepRight, sc, mulCfg, c₂0, Cfg.init,
            SignType.coe_zero, add_zero]
        · simp [Turing.Action.apply_output, stepRight, sc, mulCfg, c₂0, Cfg.init]
      have h3 := mulCTM_phase3 M₁ M₂ wt₁ wp₁ h₂
      have hstep := haltsWithin_acceptCount_singleton (q := .rewindScan) rfl hact hnext h3.1
      rw [show p.val + 1 + t₂ = t₂ + 1 by omega]
      exact ⟨hstep.1, hstep.2.trans h3.2⟩
    | succ m ih =>
      intro p hm hp
      let sc : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
        mulCfg (some .rewindScan) p wt₁ wp₁ (fun _ _ => none) (fun _ => 0) []
      have hsym : sc.inputSymbol = some (input[m]'(by omega)) := by
        rw [Cfg.inputSymbol_eq_inputAt]
        simp [sc, mulCfg, inputAt, hm, List.getElem?_eq_getElem (by omega : m < input.length)]
      have hact : (mulCTM M₁ M₂).actions sc = [stepLeft] := by
        simp only [actions, show sc.state = some .rewindScan from rfl, mulCTM, hsym]
        rfl
      let p' : Fin (input.length + 2) := moveInputPos p (-1)
      have hp'_val : p'.val = m := by
        rw [val_moveInputPos_eq_moveInputPosNat, hm]
        simp only [moveInputPosNat, SignType.coe_neg_one]
        omega
      have hrec := ih p' hp'_val (by omega)
      have hstep := haltsWithin_acceptCount_singleton (q := .rewindScan) rfl hact
        (happly_left .rewindScan p) hrec.1
      rw [show p.val + 1 + t₂ = (p'.val + 1 + t₂) + 1 by omega]
      exact ⟨hstep.1, hstep.2.trans hrec.2⟩
  let cfg : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
    mulCfg (some .rewindStart) inPos wt₁ wp₁ (fun _ _ => none) (fun _ => 0) []
  let p₁ : Fin (input.length + 2) := moveInputPos inPos (-1)
  have hp₁_le : p₁.val ≤ input.length := by
    have hin := inPos.isLt
    rw [val_moveInputPos_eq_moveInputPosNat]
    simp only [moveInputPosNat, SignType.coe_neg_one]
    omega
  have hact0 : (mulCTM M₁ M₂).actions cfg = [stepLeft] := by
    simp [actions, mulCTM, cfg, mulCfg, stepLeft]
  have hsc := hscan p₁.val p₁ rfl hp₁_le
  have hstep0 := haltsWithin_acceptCount_singleton (q := .rewindStart) rfl hact0
    (happly_left .rewindStart inPos)
    (hsc.1.mono (by omega : p₁.val + 1 + t₂ ≤ input.length + 1 + t₂))
  rw [show input.length + 2 + t₂ = (input.length + 1 + t₂) + 1 by omega]
  exact ⟨hstep0.1, hstep0.2.trans ((hsc.1.branchCount_eq (by omega) _).trans hsc.2)⟩

/-- Phase 1 of `mulCTM`: running `M₁` on the lower `k₁` tapes multiplies accepting counts by
`M₂.acceptCount t₂ (init input)`. -/
private theorem mulCTM_phase1 {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    {input : List Bool} {t₁ t₂ : ℕ}
    (h₂ : M₂.HaltsWithin t₂ (Cfg.init M₂.initial input))
    {c₁ : Cfg k₁ Bool S₁ input} (h₁ : M₁.HaltsWithin t₁ c₁) :
    let st : Option (MulState S₁ S₂) :=
      match c₁.state with
      | some q => some (.first q (outTag c₁.output))
      | none => if outTag c₁.output = 1 then some .rewindStart else none
    let cfg := mulCfg st c₁.inputPos c₁.workTapes c₁.workTapePos (fun _ _ => none) (fun _ => 0) []
    (mulCTM M₁ M₂).HaltsWithin (t₁ + (input.length + 2 + t₂)) cfg ∧
      (mulCTM M₁ M₂).acceptCount (t₁ + (input.length + 2 + t₂)) cfg =
        M₁.acceptCount t₁ c₁ * M₂.acceptCount t₂ (Cfg.init M₂.initial input) := by
  induction h₁ with
  | @halt fuel c₁ hh =>
    dsimp only
    have hcnt₁ : M₁.acceptCount fuel c₁ = if c₁.output = [true] then 1 else 0 := by
      rw [MultiTapeCTM.acceptCount, ← countP_runList, runList_halted _ hh]; simp [hh]
    rw [hcnt₁]
    by_cases hout : c₁.output = [true]
    · have hp2 := mulCTM_phase2 M₁ M₂ c₁.workTapes c₁.workTapePos c₁.inputPos h₂
      simp only [hh, hout, ↓reduceIte, one_mul, outTag]
      exact ⟨hp2.1.mono (Nat.le_add_left _ _),
        (hp2.1.branchCount_eq (Nat.le_add_left _ _) _).trans hp2.2⟩
    · have htag : outTag c₁.output ≠ 1 := fun h => hout ((outTag_eq_one_iff _).1 h)
      simp only [hh, htag, hout, ↓reduceIte, zero_mul]
      refine ⟨HaltsWithin.halt rfl, ?_⟩
      rw [MultiTapeCTM.acceptCount, ← countP_runList, runList_halted _ rfl]; simp [mulCfg]
  | @step fuel c₁ hne hnext ih =>
    dsimp only
    cases hs : c₁.state with
    | none => exact absurd (M₁.actions_of_halted hs) hne
    | some q =>
      let lift1 (act : Turing.Action k₁ Bool S₁) : Turing.Action (k₁ + k₂) Bool (MulState S₁ S₂) :=
        let tag' := stepOutTag (outTag c₁.output) act.output
        { inputTape := act.inputTape, workTapes := Fin.addCases act.workTapes fun _ => (none, 0),
          output := none,
          state := match act.state with
            | some q' => some (.first q' tag')
            | none => if tag' = 1 then some .rewindStart else none }
      let cfg : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
        mulCfg (some (.first q (outTag c₁.output))) c₁.inputPos c₁.workTapes
          c₁.workTapePos (fun _ _ => none) (fun _ => 0) []
      have hact : (mulCTM M₁ M₂).actions cfg = (M₁.actions c₁).map lift1 := by
        have hws : (fun i : Fin k₁ => cfg.workTapeSymbols (Fin.castAdd k₂ i)) =
            c₁.workTapeSymbols := funext fun i => by simp [Cfg.workTapeSymbols, cfg, mulCfg]
        rw [actions, actions, hs]
        change ((mulCTM M₁ M₂).tr (.first q (outTag c₁.output)) cfg.inputSymbol
            cfg.workTapeSymbols Empty.elim).map MultiTapeMachine.Action.emptyOracleEquiv = _
        dsimp only [mulCTM]
        rw [show cfg.inputSymbol = c₁.inputSymbol from rfl, hws, List.map_map, List.map_map]
        exact List.map_congr_left fun a0 _ => by simp [lift1]
      have happly (act : Turing.Action k₁ Bool S₁) :
          (lift1 act).apply cfg =
            mulCfg
              (match (act.apply c₁).state with
                | some q' => some (.first q' (outTag (act.apply c₁).output))
                | none => if outTag (act.apply c₁).output = 1 then some .rewindStart else none)
              (act.apply c₁).inputPos (act.apply c₁).workTapes (act.apply c₁).workTapePos
              (fun _ _ => none) (fun _ => 0) [] := by
        apply Cfg.ext
        · change (lift1 act).state = _
          simp only [lift1, Turing.Action.apply_state, Turing.Action.apply_output, outTag_append]
          cases act.state <;> rfl
        · rfl
        · funext i z
          induction i using Fin.addCases <;>
            simp [Turing.Action.apply_workTapes, lift1, cfg, mulCfg]
        · funext i
          induction i using Fin.addCases <;>
            simp [Turing.Action.apply_workTapePos, lift1, cfg, mulCfg]
        · simp [Turing.Action.apply_output, lift1, cfg, mulCfg]
      have htime : fuel + 1 + (input.length + 2 + t₂) = (fuel + (input.length + 2 + t₂)) + 1 := by
        omega
      refine ⟨htime ▸ haltsWithin_of_actions_map hne hact fun idx => happly _ ▸ (ih idx).1, ?_⟩
      change (mulCTM M₁ M₂).acceptCount (fuel + 1 + (input.length + 2 + t₂)) cfg =
        M₁.acceptCount (fuel + 1) c₁ * M₂.acceptCount t₂ (Cfg.init M₂.initial input)
      rw [htime, MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, ← countP_runList,
        ← countP_runList,
        runList_succ _ cfg (fuel + (input.length + 2 + t₂)) (.first q (outTag c₁.output)) rfl,
        runList_succ _ c₁ fuel q hs,
        hact, List.flatMap_map, List.countP_flatMap, List.countP_flatMap]
      have hmap_eq :
          ((M₁.actions c₁).map fun a =>
            ((mulCTM M₁ M₂).runList (fuel + (input.length + 2 + t₂)) ((lift1 a).apply cfg)).countP
              fun final => final.state.isNone && (final.output == [true])) =
          ((M₁.actions c₁).map fun a =>
            ((M₁.runList fuel (a.apply c₁)).countP
              fun final => final.state.isNone && (final.output == [true])) *
              M₂.acceptCount t₂ (Cfg.init M₂.initial input)) := by
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        simp only [List.length_map] at hi
        simp only [List.getElem_map, happly]
        have hi_eq := (ih ⟨i, hi⟩).2
        rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, ← countP_runList,
          ← countP_runList] at hi_eq
        exact hi_eq
      change (((M₁.actions c₁).map fun a =>
          ((mulCTM M₁ M₂).runList (fuel + (input.length + 2 + t₂)) ((lift1 a).apply cfg)).countP
            fun final => final.state.isNone && (final.output == [true])).sum) =
        (((M₁.actions c₁).map fun a =>
          ((M₁.runList fuel (a.apply c₁)).countP
            fun final => final.state.isNone && (final.output == [true]))).sum) *
          M₂.acceptCount t₂ (Cfg.init M₂.initial input)
      rw [hmap_eq, ← List.sum_map_mul_right]

private def mulIsFirst {S₁ S₂ : Type} : Option (MulState S₁ S₂) → Bool
  | some (.first _ _) => true
  | _ => false

private def mulIsSecond {S₁ S₂ : Type} : Option (MulState S₁ S₂) → Bool
  | some (.second _) => true
  | _ => false

private def mulUnFirst {S₁ S₂ : Type} : Option (MulState S₁ S₂) → Option S₁
  | some (.first q _) => some q
  | _ => none

private def mulUnSecond {S₁ S₂ : Type} : Option (MulState S₁ S₂) → Option S₂
  | some (.second q) => some q
  | _ => none

private def mulProj1 {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}
    (c : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input) : Cfg k₁ Bool S₁ input where
  state := mulUnFirst c.state
  inputPos := c.inputPos
  workTapes := fun i => c.workTapes (Fin.castAdd k₂ i)
  workTapePos := fun i => c.workTapePos (Fin.castAdd k₂ i)
  output := []

private def mulProj2 {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}
    (c : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input) : Cfg k₂ Bool S₂ input where
  state := mulUnSecond c.state
  inputPos := c.inputPos
  workTapes := fun j => c.workTapes (Fin.natAdd k₁ j)
  workTapePos := fun j => c.workTapePos (Fin.natAdd k₁ j)
  output := c.output

/-- Step characterization for `mulCTM` while in Phase 1 (`first`). -/
private theorem mulCTM_step_first {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂} {input : List Bool}
    {c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input}
    (hst : (mulCTM M₁ M₂).toNTM.Step c c') {q : S₁} {tag : Fin 3}
    (hcs : c.state = some (.first q tag)) :
    ∃ act : Turing.Action k₁ Bool S₁,
      M₁.toNTM.Tr q c.inputSymbol (mulProj1 c).workTapeSymbols act ∧
      (mulProj1 c').state = act.state ∧ (mulProj1 c').inputPos = (act.apply (mulProj1 c)).inputPos ∧
      (mulProj1 c').workTapes = (act.apply (mulProj1 c)).workTapes ∧
      (mulProj1 c').workTapePos = (act.apply (mulProj1 c)).workTapePos := by
  simp only [MultiTapeNTM.Step, hcs] at hst
  obtain ⟨act, htr, rfl⟩ := hst
  simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
  obtain ⟨a0, ha0_mem, ha0_eq⟩ := htr
  have hact := (congrArg MultiTapeMachine.Action.emptyOracleEquiv ha0_eq).symm
  simp only [Equiv.apply_symm_apply] at hact
  subst hact
  refine ⟨MultiTapeMachine.Action.emptyOracleEquiv a0,
    by simp only [MultiTapeCTM.toNTM, Equiv.symm_apply_apply]; exact ha0_mem, ?_, rfl,
    funext fun _ => funext fun _ => by simp [mulProj1, Turing.Action.apply_workTapes],
    funext fun _ => by simp [mulProj1, Turing.Action.apply_workTapePos]⟩
  cases (MultiTapeMachine.Action.emptyOracleEquiv a0).state with
  | some q' => simp [mulProj1, mulUnFirst, Turing.Action.apply_state]
  | none =>
    simp only [mulProj1, Turing.Action.apply_state]
    split_ifs <;> rfl

/-- Outside Phase 1, `mulCTM` freezes lower tapes and never re-enters Phase 1. -/
private theorem mulCTM_step_not_first {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂} {input : List Bool}
    {c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input}
    (hst : (mulCTM M₁ M₂).toNTM.Step c c') (hnot : ¬ mulIsFirst c.state) :
    ¬ mulIsFirst c'.state ∧
      ∀ i : Fin k₁, c'.workTapePos (Fin.castAdd k₂ i) = c.workTapePos (Fin.castAdd k₂ i) := by
  cases hcs : c.state with
  | none =>
    rw [(MultiTapeNTM.step_of_halt hcs).mp hst]
    exact ⟨hnot, fun _ => rfl⟩
  | some st =>
    simp only [MultiTapeNTM.Step, hcs] at hst
    obtain ⟨act, htr, rfl⟩ := hst
    cases st with
    | first _ _ => simp [mulIsFirst, hcs] at hnot
    | rewindStart =>
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_singleton] at htr
      have hact := (Equiv.symm_apply_eq _).1 htr
      subst hact
      exact ⟨by simp [Turing.Action.apply_state, mulIsFirst],
        fun _ => by simp [Turing.Action.apply_workTapePos]⟩
    | rewindScan =>
      cases hsym : c.inputSymbol <;>
        (simp only [MultiTapeCTM.toNTM, mulCTM, hsym, List.mem_singleton] at htr
         have hact := (Equiv.symm_apply_eq _).1 htr
         subst hact
         exact ⟨by simp [Turing.Action.apply_state, mulIsFirst],
           fun _ => by simp [Turing.Action.apply_workTapePos]⟩)
    | second q =>
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
      obtain ⟨a0, -, ha0_eq⟩ := htr
      have hact := (congrArg MultiTapeMachine.Action.emptyOracleEquiv ha0_eq).symm
      simp only [Equiv.apply_symm_apply] at hact
      subst hact
      exact ⟨by cases (MultiTapeMachine.Action.emptyOracleEquiv a0).state <;>
          simp [Turing.Action.apply_state, mulIsFirst],
        fun _ => by simp [Turing.Action.apply_workTapePos]⟩

/-- Step invariants for `mulCTM` before entering Phase 3 (`second`). -/
private theorem mulCTM_step_not_second {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂} {input : List Bool}
    {c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input}
    (hst : (mulCTM M₁ M₂).toNTM.Step c c') (hnot : ¬ mulIsSecond c.state) :
    (∀ j : Fin k₂,
      c'.workTapes (Fin.natAdd k₁ j) = c.workTapes (Fin.natAdd k₁ j) ∧
      c'.workTapePos (Fin.natAdd k₁ j) = c.workTapePos (Fin.natAdd k₁ j)) ∧
    c'.output = c.output ∧
    (mulIsSecond c'.state →
      c.state = some .rewindScan ∧ c.inputSymbol = none ∧
      c'.state = some (.second M₂.initial) ∧ c'.inputPos = moveInputPos c.inputPos 1) := by
  cases hcs : c.state with
  | none =>
    rw [(MultiTapeNTM.step_of_halt hcs).mp hst]
    exact ⟨fun _ => ⟨rfl, rfl⟩, rfl, fun h => absurd h hnot⟩
  | some st =>
    simp only [MultiTapeNTM.Step, hcs] at hst
    obtain ⟨act, htr, rfl⟩ := hst
    cases st with
    | first q tag =>
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
      obtain ⟨a0, -, ha0_eq⟩ := htr
      have hact := (congrArg MultiTapeMachine.Action.emptyOracleEquiv ha0_eq).symm
      simp only [Equiv.apply_symm_apply] at hact
      subst hact
      refine ⟨fun j => ⟨funext fun _ => by simp [Turing.Action.apply_workTapes],
          by simp [Turing.Action.apply_workTapePos]⟩,
        by simp [Turing.Action.apply_output], fun h2 => ?_⟩
      cases hst' : (MultiTapeMachine.Action.emptyOracleEquiv a0).state with
      | some _ => simp [Turing.Action.apply_state, mulIsSecond, hst'] at h2
      | none =>
        simp only [Turing.Action.apply_state, hst'] at h2
        split_ifs at h2 <;> simp [mulIsSecond] at h2
    | rewindStart =>
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_singleton] at htr
      have hact := (Equiv.symm_apply_eq _).1 htr
      subst hact
      exact ⟨fun _ => ⟨funext fun _ => rfl, by simp [Turing.Action.apply_workTapePos]⟩,
        by simp [Turing.Action.apply_output],
        fun h2 => by simp [Turing.Action.apply_state, mulIsSecond] at h2⟩
    | rewindScan =>
      cases hsym : c.inputSymbol with
      | some b =>
        simp only [MultiTapeCTM.toNTM, mulCTM, hsym, List.mem_singleton] at htr
        have hact := (Equiv.symm_apply_eq _).1 htr
        subst hact
        exact ⟨fun _ => ⟨funext fun _ => rfl, by simp [Turing.Action.apply_workTapePos]⟩,
          by simp [Turing.Action.apply_output],
          fun h2 => by simp [Turing.Action.apply_state, mulIsSecond] at h2⟩
      | none =>
        simp only [MultiTapeCTM.toNTM, mulCTM, hsym, List.mem_singleton] at htr
        have hact := (Equiv.symm_apply_eq _).1 htr
        subst hact
        exact ⟨fun _ => ⟨funext fun _ => rfl, by simp [Turing.Action.apply_workTapePos]⟩,
          by simp [Turing.Action.apply_output],
          fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    | second _ => simp [mulIsSecond, hcs] at hnot

/-- Step characterization for `mulCTM` once in Phase 3 (`second`) or halted. -/
private theorem mulCTM_step_second {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂} {input : List Bool}
    {c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input}
    (hst : (mulCTM M₁ M₂).toNTM.Step c c') (h2 : mulIsSecond c.state ∨ c.state = none) :
    (mulIsSecond c'.state ∨ c'.state = none) ∧ M₂.toNTM.Step (mulProj2 c) (mulProj2 c') := by
  cases hcs : c.state with
  | none =>
    rw [(MultiTapeNTM.step_of_halt hcs).mp hst]
    exact ⟨Or.inr hcs,
      (MultiTapeNTM.step_of_halt (by simp [mulProj2, mulUnSecond, hcs])).mpr rfl⟩
  | some st =>
    cases st with
    | second q =>
      simp only [MultiTapeNTM.Step, hcs] at hst
      obtain ⟨act, htr, rfl⟩ := hst
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
      obtain ⟨a0, ha0_mem, ha0_eq⟩ := htr
      have hact := (congrArg MultiTapeMachine.Action.emptyOracleEquiv ha0_eq).symm
      simp only [Equiv.apply_symm_apply] at hact
      subst hact
      refine ⟨?_, ?_⟩
      · cases (MultiTapeMachine.Action.emptyOracleEquiv a0).state <;>
          simp [Turing.Action.apply_state, mulIsSecond]
      · simp only [MultiTapeNTM.Step, mulProj2, mulUnSecond, hcs]
        refine ⟨MultiTapeMachine.Action.emptyOracleEquiv a0,
          by simp only [MultiTapeCTM.toNTM, Equiv.symm_apply_apply]; exact ha0_mem, ?_⟩
        apply Cfg.ext
        · simp only [Turing.Action.apply_state]
          cases (MultiTapeMachine.Action.emptyOracleEquiv a0).state <;> rfl
        · rfl
        · funext j z
          simp only [Turing.Action.apply_workTapes, Fin.addCases_right]
        · funext j
          simp only [Turing.Action.apply_workTapePos, Fin.addCases_right]
        · rfl
    | _ => simp [mulIsSecond, hcs] at h2

/-- Any `rewindScan` configuration reached along a `mulCTM` path has `inputPos ≤ input.length`,
so a blank symbol there implies `inputPos = 0` and the next step moves to `1`. -/
private theorem mulCTM_rewindScan_pos_le {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂} {input : List Bool}
    (p : (mulCTM M₁ M₂).toNTM.ComputationPath input) (m : Fin (p.toRunPath.length + 1))
    (h : (p.toRunPath m).state = some .rewindScan) :
    (p.toRunPath m).inputPos.val ≤ input.length := by
  induction m using Fin.induction with
  | zero =>
    rw [show p.toRunPath 0 = _ from p.head_eq] at h
    cases h
  | succ m ih =>
    have hst := p.toRunPath.step m
    cases hcs : (p.toRunPath m.castSucc).state with
    | none =>
      rw [(MultiTapeNTM.step_of_halt hcs).mp hst, hcs] at h
      cases h
    | some st =>
      change (mulCTM M₁ M₂).toNTM.Step _ _ at hst
      simp only [MultiTapeNTM.Step, hcs] at hst
      obtain ⟨act, htr, hnext⟩ := hst
      cases st with
      | first q tag =>
        simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
        obtain ⟨a0, -, ha0_eq⟩ := htr
        have hact := (congrArg MultiTapeMachine.Action.emptyOracleEquiv ha0_eq).symm
        simp only [Equiv.apply_symm_apply] at hact
        rw [hnext, hact, Turing.Action.apply_state] at h
        cases hst' : (MultiTapeMachine.Action.emptyOracleEquiv a0).state with
        | some _ => simp [hst'] at h
        | none =>
          by_cases h1 : stepOutTag tag (MultiTapeMachine.Action.emptyOracleEquiv a0).output = 1 <;>
            simp [hst', h1] at h
      | rewindStart =>
        simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_singleton] at htr
        have hact := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
        have hin := (p.toRunPath m.castSucc).inputPos.isLt
        rw [hnext, hact, Turing.Action.apply_inputPos, val_moveInputPos_eq_moveInputPosNat]
        simp only [moveInputPosNat, SignType.coe_neg_one]
        omega
      | rewindScan =>
        have hle := ih hcs
        cases hsym : (p.toRunPath m.castSucc).inputSymbol with
        | some b =>
          simp only [MultiTapeCTM.toNTM, mulCTM, hsym, List.mem_singleton] at htr
          have hact := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
          rw [hnext, hact, Turing.Action.apply_inputPos, val_moveInputPos_eq_moveInputPosNat]
          simp only [moveInputPosNat, SignType.coe_neg_one]
          omega
        | none =>
          simp only [MultiTapeCTM.toNTM, mulCTM, hsym, List.mem_singleton] at htr
          have hact := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
          rw [hnext, hact, Turing.Action.apply_state] at h
          cases h
      | second q =>
        simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
        obtain ⟨a0, -, ha0_eq⟩ := htr
        have hact := (congrArg MultiTapeMachine.Action.emptyOracleEquiv ha0_eq).symm
        simp only [Equiv.apply_symm_apply] at hact
        rw [hnext, hact, Turing.Action.apply_state] at h
        cases hst' : (MultiTapeMachine.Action.emptyOracleEquiv a0).state <;> simp [hst'] at h

/-- Prefix simulation of Phase 1 of `mulCTM` on `M₁`. -/
private theorem mulCTM_prefix_sim {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂} {input : List Bool}
    (p : (mulCTM M₁ M₂).toNTM.ComputationPath input) :
    ∀ t (ht : t < p.toRunPath.length + 1),
      (∀ r (hr : r < t), mulIsFirst (p.toRunPath ⟨r, by omega⟩).state) →
      ∃ q₁ : M₁.toNTM.ComputationPath input, ∃ hqlen : q₁.toRunPath.length = t,
        ∀ r (hr : r < t + 1),
          (q₁.toRunPath ⟨r, by omega⟩).state = (mulProj1 (p.toRunPath ⟨r, by omega⟩)).state ∧
          (q₁.toRunPath ⟨r, by omega⟩).inputPos = (mulProj1 (p.toRunPath ⟨r, by omega⟩)).inputPos ∧
          (q₁.toRunPath ⟨r, by omega⟩).workTapes =
            (mulProj1 (p.toRunPath ⟨r, by omega⟩)).workTapes ∧
          (q₁.toRunPath ⟨r, by omega⟩).workTapePos =
            (mulProj1 (p.toRunPath ⟨r, by omega⟩)).workTapePos := by
  intro t
  induction t with
  | zero =>
    intro _ _
    refine ⟨⟨RelSeries.singleton _ (M₁.toNTM.initCfg input), rfl⟩, rfl, fun r hr => ?_⟩
    obtain rfl : r = 0 := by omega
    rw [show (⟨0, _⟩ : Fin (p.toRunPath.length + 1)) = 0 from rfl,
      show p.toRunPath 0 = _ from p.head_eq]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    intro ht hall
    obtain ⟨q₁, hqlen, hqeq⟩ := ih (by omega) fun r hr => hall r (by omega)
    have hst := p.toRunPath.step ⟨t, by omega⟩
    have hcast : (⟨t, by omega⟩ : Fin p.toRunPath.length).castSucc = ⟨t, by omega⟩ := rfl
    rw [hcast] at hst
    have hfirst := hall t (Nat.lt_succ_self t)
    cases hcs : (p.toRunPath ⟨t, by omega⟩).state with
    | none => simp [mulIsFirst, hcs] at hfirst
    | some st =>
      cases st with
      | first q tag =>
        obtain ⟨act, htr, hst_eq, hin_eq, hwt_eq, hwp_eq⟩ := mulCTM_step_first hst hcs
        have hlast : q₁.toRunPath.last = q₁.toRunPath ⟨t, by omega⟩ :=
          congrArg q₁.toRunPath (Fin.ext (by simp [hqlen]))
        have hlast_eq := hqeq t (Nat.lt_succ_self t)
        have hlast_st : q₁.toRunPath.last.state = some q := by
          rw [hlast, hlast_eq.1]
          simp [mulProj1, mulUnFirst, hcs]
        have hlast_sym :
            q₁.toRunPath.last.inputSymbol = (p.toRunPath ⟨t, by omega⟩).inputSymbol := by
          simp only [Cfg.inputSymbol_eq_inputAt, hlast, hlast_eq.2.1, mulProj1]
        have hlast_ws : q₁.toRunPath.last.workTapeSymbols =
            (mulProj1 (p.toRunPath ⟨t, by omega⟩)).workTapeSymbols := by
          funext i
          simp only [Cfg.workTapeSymbols, hlast, hlast_eq.2.2.1, hlast_eq.2.2.2]
        have hstep1 : M₁.toNTM.Step q₁.toRunPath.last (act.apply q₁.toRunPath.last) := by
          simp only [MultiTapeNTM.Step, hlast_st]
          exact ⟨act, by rw [hlast_sym, hlast_ws]; exact htr, rfl⟩
        refine ⟨⟨q₁.toRunPath.snoc _ hstep1, by simpa using q₁.head_eq⟩,
          by simp [hqlen], fun r hr => ?_⟩
        by_cases hrt : r < t + 1
        · have heq : (q₁.toRunPath.snoc _ hstep1) ⟨r, by simp [hqlen]; omega⟩ =
              q₁.toRunPath ⟨r, by omega⟩ := by
            rw [← RelSeries.snoc_cast_castSucc q₁.toRunPath _ hstep1 ⟨r, by omega⟩]
            rfl
          rw [heq]
          exact hqeq r hrt
        · obtain rfl : r = t + 1 := by omega
          have heq : (q₁.toRunPath.snoc _ hstep1) ⟨t + 1, by simp [hqlen]⟩ =
              act.apply q₁.toRunPath.last :=
            (congrArg (q₁.toRunPath.snoc _ hstep1) (Fin.ext (by simp [hqlen]))).trans
              (RelSeries.last_snoc _ _ _)
          have hsucc : (⟨t + 1, by omega⟩ : Fin (p.toRunPath.length + 1)) =
              (⟨t, by omega⟩ : Fin p.toRunPath.length).succ := rfl
          rw [heq, hsucc]
          refine ⟨hst_eq.symm, ?_, ?_, ?_⟩
          · rw [hin_eq, Turing.Action.apply_inputPos, Turing.Action.apply_inputPos, hlast,
              hlast_eq.2.1]
          · rw [hwt_eq]
            exact funext fun i => funext fun z => by
              simp only [Turing.Action.apply_workTapes, hlast, hlast_eq.2.2.1, hlast_eq.2.2.2]
          · rw [hwp_eq]
            exact funext fun i => by
              simp only [Turing.Action.apply_workTapePos, hlast, hlast_eq.2.2.2]
      | _ => simp [mulIsFirst, hcs] at hfirst

/-- Lower `k₁` tapes of `mulCTM M₁ M₂` visit at most `s₁` cells. -/
private theorem mulCTM_lower_space_le {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂} {input : List Bool} {s₁ : ℕ}
    (h₁ : M₁.toNTM.RunsInSpace input s₁) (p : (mulCTM M₁ M₂).toNTM.ComputationPath input) :
    ∑ i : Fin k₁,
      (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath (Fin.castAdd k₂ i)).card ≤ s₁ := by
  classical
  let S_exit := Finset.univ.filter fun r : Fin (p.toRunPath.length + 1) =>
    ¬ mulIsFirst (p.toRunPath r).state
  let r₀ : Fin (p.toRunPath.length + 1) :=
    if hne : S_exit.Nonempty then S_exit.min' hne else ⟨p.toRunPath.length, Nat.lt_succ_self _⟩
  have hbefore : ∀ r (hr : r < r₀.val), mulIsFirst (p.toRunPath ⟨r, by omega⟩).state := by
    intro r hr
    by_contra hnot
    have hmem : (⟨r, by omega⟩ : Fin (p.toRunPath.length + 1)) ∈ S_exit :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩
    have hne : S_exit.Nonempty := ⟨_, hmem⟩
    have hr₀_eq : r₀ = S_exit.min' hne := dite_eq_left hne
    have hle := Finset.min'_le S_exit _ hmem
    rw [← hr₀_eq] at hle
    exact Nat.not_lt_of_ge hle hr
  have hafter : ∀ m (hm : m < p.toRunPath.length + 1), r₀.val ≤ m →
      ∀ i : Fin k₁, (p.toRunPath ⟨m, hm⟩).workTapePos (Fin.castAdd k₂ i) =
        (p.toRunPath r₀).workTapePos (Fin.castAdd k₂ i) := by
    intro m hm hge
    by_cases hne : S_exit.Nonempty
    · have hr₀_not : ¬ mulIsFirst (p.toRunPath r₀).state := by
        simpa only [r₀, dite_eq_left hne] using (Finset.mem_filter.1 (Finset.min'_mem S_exit hne)).2
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
      clear hge
      suffices h : ¬ mulIsFirst (p.toRunPath ⟨r₀.val + d, hm⟩).state ∧
          ∀ i : Fin k₁, (p.toRunPath ⟨r₀.val + d, hm⟩).workTapePos (Fin.castAdd k₂ i) =
            (p.toRunPath r₀).workTapePos (Fin.castAdd k₂ i) from h.2
      induction d with
      | zero => exact ⟨by simpa only [add_zero, Fin.eta] using hr₀_not, fun _ => by simp⟩
      | succ d ih =>
        obtain ⟨hnot, hpos⟩ := ih (by omega)
        have hstep := mulCTM_step_not_first (p.toRunPath.step ⟨r₀.val + d, by omega⟩) hnot
        exact ⟨hstep.1, fun i => (hstep.2 i).trans (hpos i)⟩
    · have hr₀_val : r₀.val = p.toRunPath.length := by simp [r₀, hne]
      have hm_eq : m = p.toRunPath.length :=
        le_antisymm (Nat.lt_succ_iff.mp hm) (hr₀_val ▸ hge)
      have hmeq : (⟨m, hm⟩ : Fin (p.toRunPath.length + 1)) = r₀ :=
        Fin.ext (hm_eq.trans hr₀_val.symm)
      rw [hmeq]
      exact fun _ => rfl
  obtain ⟨q₁, hqlen, hqeq⟩ := mulCTM_prefix_sim p r₀.val r₀.isLt hbefore
  refine (Finset.sum_le_sum fun i _ => Finset.card_le_card fun z hz => ?_).trans (h₁ q₁)
  simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
    true_and] at hz ⊢
  obtain ⟨idx, rfl⟩ := hz
  by_cases hlt : idx.val < r₀.val + 1
  · exact ⟨⟨idx.val, by omega⟩, congrFun (hqeq idx.val hlt).2.2.2 i⟩
  · exact ⟨⟨r₀.val, by omega⟩,
      (congrFun (hqeq r₀.val (Nat.lt_succ_self _)).2.2.2 i).trans
        (hafter idx.val idx.isLt (by omega) i).symm⟩

/-- Before the first `second` state `r₀`, upper tapes are blank at `0`, output is empty, and `r₀`
projects to `M₂.toNTM.initCfg input`. -/
private theorem mulCTM_before_second_init {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂} {input : List Bool}
    (p : (mulCTM M₁ M₂).toNTM.ComputationPath input) (r₀ : Fin (p.toRunPath.length + 1))
    (hr₀_sec : mulIsSecond (p.toRunPath r₀).state)
    (hr₀_min : ∀ r : Fin (p.toRunPath.length + 1), mulIsSecond (p.toRunPath r).state → r₀ ≤ r) :
    (∀ m (hm : m < r₀.val + 1) (j : Fin k₂),
      (p.toRunPath ⟨m, by omega⟩).workTapes (Fin.natAdd k₁ j) = (fun _ => none) ∧
      (p.toRunPath ⟨m, by omega⟩).workTapePos (Fin.natAdd k₁ j) = 0) ∧
    mulProj2 (p.toRunPath r₀) = M₂.toNTM.initCfg input := by
  have hr₀_pos : 0 < r₀.val := by
    by_contra hz
    have h0 : p.toRunPath r₀ = (mulCTM M₁ M₂).toNTM.initCfg input := by
      have : r₀ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [this]
      exact p.head_eq
    rw [h0] at hr₀_sec
    simp [mulIsSecond, MultiTapeNTM.initCfg, MultiTapeCTM.toNTM, Cfg.init, mulCTM] at hr₀_sec
  have hbefore : ∀ m (hm : m < r₀.val + 1),
      (m < r₀.val → ¬ mulIsSecond (p.toRunPath ⟨m, by omega⟩).state) ∧
      (p.toRunPath ⟨m, by omega⟩).output = [] ∧
      ∀ j : Fin k₂,
        (p.toRunPath ⟨m, by omega⟩).workTapes (Fin.natAdd k₁ j) = (fun _ => none) ∧
        (p.toRunPath ⟨m, by omega⟩).workTapePos (Fin.natAdd k₁ j) = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : p.toRunPath ⟨0, by omega⟩ = (mulCTM M₁ M₂).toNTM.initCfg input := p.head_eq
      refine ⟨fun _ => by
        rw [h0]
        simp [mulIsSecond, MultiTapeNTM.initCfg, MultiTapeCTM.toNTM, Cfg.init, mulCTM],
        by rw [h0]; rfl, fun j => by rw [h0]; exact ⟨rfl, rfl⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨hnot, hout, hblank⟩ := ih (by omega)
      have hstep := mulCTM_step_not_second (p.toRunPath.step ⟨m, by omega⟩) (hnot (by omega))
      refine ⟨fun hlt h2 => Nat.not_lt_of_ge (hr₀_min ⟨m + 1, by omega⟩ h2) hlt,
        hstep.2.1.trans hout, fun j =>
          ⟨(hstep.1 j).1.trans (hblank j).1, (hstep.1 j).2.trans (hblank j).2⟩⟩
  refine ⟨fun m hm => (hbefore m hm).2.2, ?_⟩
  have hst := p.toRunPath.step ⟨r₀.val - 1, by omega⟩
  have hcast : (⟨r₀.val - 1, by omega⟩ : Fin p.toRunPath.length).castSucc =
      ⟨r₀.val - 1, by omega⟩ := rfl
  have hsucc : (⟨r₀.val - 1, by omega⟩ : Fin p.toRunPath.length).succ = r₀ :=
    Fin.ext (by simp only [Fin.val_succ]; omega)
  rw [hcast, hsucc] at hst
  obtain ⟨_, _, htr_sec⟩ :=
    mulCTM_step_not_second hst ((hbefore (r₀.val - 1) (by omega)).1 (by omega))
  obtain ⟨hscan_st, hsym_none, hst_sec, hin_move⟩ := htr_sec hr₀_sec
  have hle_n := mulCTM_rewindScan_pos_le p ⟨r₀.val - 1, by omega⟩ hscan_st
  have hzero : (p.toRunPath ⟨r₀.val - 1, by omega⟩).inputPos.val = 0 := by
    rw [Cfg.inputSymbol_eq_inputAt] at hsym_none
    by_contra hne0
    simp only [inputAt, hne0, ↓reduceIte] at hsym_none
    rw [List.getElem?_eq_getElem (by omega)] at hsym_none
    cases hsym_none
  have hin1 : (p.toRunPath r₀).inputPos.val = 1 := by
    rw [hin_move, val_moveInputPos_eq_moveInputPosNat, hzero]
    simp only [moveInputPosNat, SignType.coe_one]
    omega
  obtain ⟨-, hout_r₀, hblank_r₀⟩ := hbefore r₀.val (Nat.lt_succ_self _)
  apply Cfg.ext
  · simp [mulProj2, mulUnSecond, hst_sec, MultiTapeNTM.initCfg, MultiTapeCTM.toNTM, Cfg.init]
  · exact Fin.ext hin1
  · exact funext fun j => (hblank_r₀ j).1
  · exact funext fun j => (hblank_r₀ j).2
  · change (p.toRunPath r₀).output = []
    simpa only [Fin.eta] using hout_r₀

/-- Upper `k₂` tapes of `mulCTM M₁ M₂` visit at most `s₂` cells. -/
private theorem mulCTM_upper_space_le {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂} {input : List Bool} {s₂ : ℕ}
    (h₂ : M₂.toNTM.RunsInSpace input s₂) (p : (mulCTM M₁ M₂).toNTM.ComputationPath input) :
    ∑ j : Fin k₂,
      (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath (Fin.natAdd k₁ j)).card ≤ s₂ := by
  classical
  by_cases hex2 : ∃ r : Fin (p.toRunPath.length + 1), mulIsSecond (p.toRunPath r).state
  · let S_enter := Finset.univ.filter fun r : Fin (p.toRunPath.length + 1) =>
      mulIsSecond (p.toRunPath r).state
    have hne : S_enter.Nonempty :=
      let ⟨r, hr⟩ := hex2
      ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩⟩
    let r₀ := S_enter.min' hne
    have hr₀_sec : mulIsSecond (p.toRunPath r₀).state :=
      (Finset.mem_filter.1 (Finset.min'_mem S_enter hne)).2
    obtain ⟨hblank, hr₀_init⟩ := mulCTM_before_second_init p r₀ hr₀_sec fun r hr =>
      Finset.min'_le S_enter r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩)
    have hstay2 : ∀ m (hm : r₀.val + m < p.toRunPath.length + 1),
        mulIsSecond (p.toRunPath ⟨r₀.val + m, hm⟩).state ∨
        (p.toRunPath ⟨r₀.val + m, hm⟩).state = none := by
      intro m
      induction m with
      | zero =>
        intro _
        exact Or.inl hr₀_sec
      | succ m ih =>
        intro hm
        exact (mulCTM_step_second (p.toRunPath.step ⟨r₀.val + m, by omega⟩) (ih (by omega))).1
    let q₂ : M₂.toNTM.ComputationPath input :=
      ⟨⟨p.toRunPath.length - r₀.val, fun j => mulProj2 (p.toRunPath ⟨r₀.val + j.val, by omega⟩),
          fun j => (mulCTM_step_second (p.toRunPath.step ⟨r₀.val + j.val, by omega⟩)
            (hstay2 j.val (by omega))).2⟩,
        by
          change mulProj2 (p.toRunPath ⟨r₀.val + 0, by omega⟩) = _
          simpa only [add_zero] using hr₀_init⟩
    refine (Finset.sum_le_sum fun j _ => Finset.card_le_card fun z hz => ?_).trans (h₂ q₂)
    simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
      true_and] at hz ⊢
    obtain ⟨idx, rfl⟩ := hz
    have hidx_lt : idx.val < p.toRunPath.length + 1 := idx.isLt
    have hr₀_lt : r₀.val < p.toRunPath.length + 1 := r₀.isLt
    by_cases hlt : idx.val < r₀.val
    · refine ⟨⟨0, by omega⟩, ?_⟩
      change (mulProj2 (p.toRunPath ⟨r₀.val + 0, by omega⟩)).workTapePos j = _
      rw [show (⟨r₀.val + 0, by omega⟩ : Fin _) = r₀ from Fin.ext (add_zero _), hr₀_init]
      exact (hblank idx.val (by omega) j).2.symm
    · refine ⟨⟨idx.val - r₀.val, by
        change idx.val - r₀.val < p.toRunPath.length - r₀.val + 1
        omega⟩, ?_⟩
      change (p.toRunPath ⟨r₀.val + (idx.val - r₀.val), by omega⟩).workTapePos (Fin.natAdd k₁ j) = _
      rw [show (⟨r₀.val + (idx.val - r₀.val), by omega⟩ : Fin _) = idx from
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hlt))]
  · push Not at hex2
    have hpos0 : ∀ (m : Fin (p.toRunPath.length + 1)) (j : Fin k₂),
        (p.toRunPath m).workTapePos (Fin.natAdd k₁ j) = 0 := by
      intro m j
      induction m using Fin.induction with
      | zero =>
        rw [show p.toRunPath 0 = _ from p.head_eq]
        rfl
      | succ m ih =>
        exact ((mulCTM_step_not_second (p.toRunPath.step m) (hex2 m.castSucc)).1 j).2.trans ih
    calc ∑ j : Fin k₂,
            (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath (Fin.natAdd k₁ j)).card
        ≤ ∑ _ : Fin k₂, 1 := Finset.sum_le_sum fun j _ =>
          visitedByTapeHead_card_le_one_of_eq_zero p.toRunPath (Fin.natAdd k₁ j)
            (fun m => hpos0 m j)
      _ = k₂ := by simp
      _ ≤ s₂ := h₂.numTapes_le

/-- `RunsInSpace` for `mulCTM M₁ M₂`: lower `k₁` tapes visit at most `s₁` cells (only active in
Phase 1) and upper `k₂` tapes visit at most `s₂` cells (only active in Phase 3 after rewind). -/
private theorem runsInSpace_mulCTM {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    {input : List Bool} {s₁ s₂ : ℕ}
    (h₁ : M₁.toNTM.RunsInSpace input s₁) (h₂ : M₂.toNTM.RunsInSpace input s₂) :
    (mulCTM M₁ M₂).toNTM.RunsInSpace input (s₁ + s₂) := fun p => by
  change ∑ i : Fin (k₁ + k₂),
    (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i).card ≤ s₁ + s₂
  rw [Fin.sum_univ_add]
  exact Nat.add_le_add (mulCTM_lower_space_le h₁ p) (mulCTM_upper_space_le h₂ p)

/-- **`SharpL` is closed under multiplication**: monitor `M₁`'s `[true]` output in `Fin 3`, rewind
the input head in `0` extra work space, and run `M₂` on fresh blank work tapes. -/
theorem SharpL.mul_mem {enc : α ↪ List Bool} {f₁ f₂ : α → ℕ}
    (hf₁ : f₁ ∈ SharpL enc) (hf₂ : f₂ ∈ SharpL enc) : (f₁ * f₂) ∈ SharpL enc := by
  obtain ⟨k₁, S₁, hfin₁, M₁, c₁, hM₁⟩ := hf₁
  obtain ⟨k₂, S₂, hfin₂, M₂, c₂, hM₂⟩ := hf₂
  refine ⟨k₁ + k₂, MulState S₁ S₂, inferInstance, mulCTM M₁ M₂, c₁ + c₂, fun a => ?_⟩
  obtain ⟨hs₁, t₁, hhalt₁, hf₁a⟩ := hM₁ a
  obtain ⟨hs₂, t₂, hhalt₂, hf₂a⟩ := hM₂ a
  have hsp : (mulCTM M₁ M₂).toNTM.RunsInSpace (enc a)
      ((c₁ + c₂) * (Nat.log2 (enc a).length + 1)) := by
    have h := runsInSpace_mulCTM M₁ M₂ hs₁ hs₂
    exact h.mono (by rw [Nat.add_mul])
  have hp1 := mulCTM_phase1 M₁ M₂ hhalt₂ hhalt₁
  let c₁0 : Cfg k₁ Bool S₁ (enc a) := Cfg.init M₁.initial (enc a)
  have hinit : Cfg.init (k := k₁ + k₂) (mulCTM M₁ M₂).initial (enc a) =
      mulCfg
        (match c₁0.state with
          | some q => some (.first q (outTag c₁0.output))
          | none => if outTag c₁0.output = 1 then some .rewindStart else none)
        c₁0.inputPos c₁0.workTapes c₁0.workTapePos
        (fun _ _ => none) (fun _ => 0) [] := by
    apply Cfg.ext <;> try rfl
    · funext i z
      induction i using Fin.addCases <;> simp [mulCfg, c₁0, Cfg.init]
    · funext i
      induction i using Fin.addCases <;> simp [mulCfg, c₁0, Cfg.init]
  refine ⟨hsp, t₁ + ((enc a).length + 2 + t₂), hinit ▸ hp1.1, ?_⟩
  change f₁ a * f₂ a = _
  rw [hinit, hp1.2, ← hf₁a, ← hf₂a]

/-- `#L` as a subsemiring of the functions to `ℕ`. -/
@[expose] def SharpL.subsemiring (enc : α ↪ List Bool) : Subsemiring (α → ℕ) where
  carrier := SharpL enc
  mul_mem' := SharpL.mul_mem
  one_mem' := SharpL.one_mem
  add_mem' := SharpL.add_mem
  zero_mem' := SharpL.zero_mem

@[simp]
theorem SharpL.coe_subsemiring {enc : α ↪ List Bool} :
    (SharpL.subsemiring enc : Set (α → ℕ)) = SharpL enc :=
  rfl

@[simp]
theorem SharpL.mem_subsemiring {enc : α ↪ List Bool} {f : α → ℕ} :
    f ∈ SharpL.subsemiring enc ↔ f ∈ SharpL enc :=
  Iff.rfl

/-- Every constant natural-number function belongs to `SharpL`. -/
theorem SharpL.natCast_mem {enc : α ↪ List Bool} (m : ℕ) : (m : α → ℕ) ∈ SharpL enc :=
  _root_.natCast_mem (SharpL.subsemiring enc) m

/-- `SharpL` is closed under natural-number powers. -/
theorem SharpL.pow_mem {enc : α ↪ List Bool} {f : α → ℕ} (hf : f ∈ SharpL enc) (m : ℕ) :
    f ^ m ∈ SharpL enc :=
  (SharpL.subsemiring enc).pow_mem hf m

/-- `SharpL` is closed under finite sums. -/
theorem SharpL.sum_mem {enc : α ↪ List Bool} {ι : Type*} (s : Finset ι) {f : ι → α → ℕ}
    (h : ∀ i ∈ s, f i ∈ SharpL enc) : ∑ i ∈ s, f i ∈ SharpL enc :=
  (SharpL.subsemiring enc).sum_mem h

/-- `SharpL` is closed under finite products. -/
theorem SharpL.prod_mem {enc : α ↪ List Bool} {ι : Type*} (s : Finset ι) {f : ι → α → ℕ}
    (h : ∀ i ∈ s, f i ∈ SharpL enc) : ∏ i ∈ s, f i ∈ SharpL enc :=
  (SharpL.subsemiring enc).prod_mem h

open Classical in
/-- Every `NL` language has its `{0, 1}` indicator function in `SharpL` (via Hoza's `NL = UL`). -/
theorem SharpL.indicator_mem_of_mem_NL {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ NL enc) :
    (fun a => if a ∈ A then 1 else 0) ∈ SharpL enc := by
  obtain ⟨f, hf, hle, hiff⟩ := NL_subset_UL hA
  have heq : (fun a => if a ∈ A then 1 else 0) = f := funext fun a => by
    by_cases ha : a ∈ A
    · have h1 := (hiff a).1 ha
      have h2 := hle a
      simp only [ha, ↓reduceIte]
      omega
    · have h1 : ¬ 0 < f a := mt (hiff a).2 ha
      simp only [ha, ↓reduceIte]
      omega
  rwa [heq]

end SharpLClosure

/-! ### 2. `GapL = #L - #L` and ring closure -/

/-- **`GapL`**: integer-valued functions expressible as the difference `f₁ - f₂` of two `#L`
functions [AllenderOgihara1996, Proposition 2], [FennerFortnowKurtz1994]. -/
@[expose] def GapL (enc : α ↪ List Bool) : Set (α → ℤ) :=
  {g | ∃ f₁ ∈ SharpL enc, ∃ f₂ ∈ SharpL enc, ∀ a, g a = (f₁ a : ℤ) - (f₂ a : ℤ)}

theorem mem_GapL {enc : α ↪ List Bool} {g : α → ℤ} :
    g ∈ GapL enc ↔ ∃ f₁ ∈ SharpL enc, ∃ f₂ ∈ SharpL enc, ∀ a, g a = (f₁ a : ℤ) - (f₂ a : ℤ) :=
  Iff.rfl

namespace GapL

variable {enc : α ↪ List Bool}

/-- The difference of two `#L` functions lies in `GapL`. -/
theorem natCast_sub_natCast_mem {f₁ f₂ : α → ℕ} (hf₁ : f₁ ∈ SharpL enc) (hf₂ : f₂ ∈ SharpL enc) :
    (fun a => (f₁ a : ℤ) - (f₂ a : ℤ)) ∈ GapL enc :=
  ⟨f₁, hf₁, f₂, hf₂, fun _ => rfl⟩

/-- Every `#L` function cast to `ℤ` lies in `GapL`. -/
theorem natCast_mem {f : α → ℕ} (hf : f ∈ SharpL enc) : (fun a => (f a : ℤ)) ∈ GapL enc :=
  ⟨f, hf, 0, SharpL.zero_mem, fun a => by simp only [Pi.zero_apply, Nat.cast_zero, sub_zero]⟩

/-- `0 ∈ GapL`. -/
theorem zero_mem : (0 : α → ℤ) ∈ GapL enc :=
  ⟨0, SharpL.zero_mem, 0, SharpL.zero_mem, fun _ => by simp only [Pi.zero_apply, Nat.cast_zero,
    sub_self]⟩

/-- `1 ∈ GapL`. -/
theorem one_mem : (1 : α → ℤ) ∈ GapL enc :=
  ⟨1, SharpL.one_mem, 0, SharpL.zero_mem, fun _ => by simp only [Pi.one_apply, Pi.zero_apply,
    Nat.cast_one, Nat.cast_zero, sub_zero]⟩

/-- `GapL` is closed under negation. -/
theorem neg_mem {g : α → ℤ} (hg : g ∈ GapL enc) : (-g) ∈ GapL enc :=
  let ⟨f₁, hf₁, f₂, hf₂, h⟩ := hg
  ⟨f₂, hf₂, f₁, hf₁, fun a => by rw [Pi.neg_apply, h a, neg_sub]⟩

/-- `GapL` is closed under addition. -/
theorem add_mem {g₁ g₂ : α → ℤ} (hg₁ : g₁ ∈ GapL enc) (hg₂ : g₂ ∈ GapL enc) :
    (g₁ + g₂) ∈ GapL enc := by
  obtain ⟨a₁, ha₁, b₁, hb₁, h₁⟩ := hg₁
  obtain ⟨a₂, ha₂, b₂, hb₂, h₂⟩ := hg₂
  refine ⟨a₁ + a₂, SharpL.add_mem ha₁ ha₂, b₁ + b₂, SharpL.add_mem hb₁ hb₂, fun a => ?_⟩
  simp only [Pi.add_apply, h₁ a, h₂ a, Nat.cast_add]
  ring

/-- `GapL` is closed under multiplication. -/
theorem mul_mem {g₁ g₂ : α → ℤ} (hg₁ : g₁ ∈ GapL enc) (hg₂ : g₂ ∈ GapL enc) :
    (g₁ * g₂) ∈ GapL enc := by
  obtain ⟨a₁, ha₁, b₁, hb₁, h₁⟩ := hg₁
  obtain ⟨a₂, ha₂, b₂, hb₂, h₂⟩ := hg₂
  refine ⟨a₁ * a₂ + b₁ * b₂, SharpL.add_mem (SharpL.mul_mem ha₁ ha₂) (SharpL.mul_mem hb₁ hb₂),
    a₁ * b₂ + b₁ * a₂, SharpL.add_mem (SharpL.mul_mem ha₁ hb₂) (SharpL.mul_mem hb₁ ha₂),
    fun a => ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply, h₁ a, h₂ a, Nat.cast_add, Nat.cast_mul]
  ring

/-- `GapL` as a subring of the functions to `ℤ`. -/
@[expose] def subring (enc : α ↪ List Bool) : Subring (α → ℤ) where
  carrier := GapL enc
  mul_mem' := mul_mem
  one_mem' := one_mem
  add_mem' := add_mem
  zero_mem' := zero_mem
  neg_mem' := neg_mem

@[simp]
theorem coe_subring : (subring enc : Set (α → ℤ)) = GapL enc :=
  rfl

@[simp]
theorem mem_subring {g : α → ℤ} : g ∈ subring enc ↔ g ∈ GapL enc :=
  Iff.rfl

/-- `GapL` is closed under subtraction. -/
theorem sub_mem {g₁ g₂ : α → ℤ} (hg₁ : g₁ ∈ GapL enc) (hg₂ : g₂ ∈ GapL enc) :
    (g₁ - g₂) ∈ GapL enc :=
  (subring enc).sub_mem hg₁ hg₂

/-- Every constant integer function belongs to `GapL`. -/
theorem intCast_mem (m : ℤ) : (m : α → ℤ) ∈ GapL enc :=
  _root_.intCast_mem (subring enc) m

/-- `GapL` is closed under natural-number powers. -/
theorem pow_mem {g : α → ℤ} (hg : g ∈ GapL enc) (m : ℕ) : (g ^ m) ∈ GapL enc :=
  (subring enc).pow_mem hg m

/-- `GapL` is closed under finite sums. -/
theorem sum_mem {ι : Type*} (s : Finset ι) {g : ι → α → ℤ} (h : ∀ i ∈ s, g i ∈ GapL enc) :
    ∑ i ∈ s, g i ∈ GapL enc :=
  (subring enc).sum_mem h

/-- `GapL` is closed under finite products. -/
theorem prod_mem {ι : Type*} (s : Finset ι) {g : ι → α → ℤ} (h : ∀ i ∈ s, g i ∈ GapL enc) :
    ∏ i ∈ s, g i ∈ GapL enc :=
  (subring enc).prod_mem h

end GapL

/-! ### 3. `C=L` (`CeqL`) and `coC=L` -/

section CeqLSection

variable {enc : α ↪ List Bool} {A B : Set α}

/-- **`C=L`** (`CeqL`): languages that are zero sets of `GapL` functions
[AllenderOgihara1996, Section 2], [FennerFortnowKurtz1994]. -/
@[expose] def CeqL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ g ∈ GapL enc, ∀ a, a ∈ A ↔ g a = 0}

theorem mem_CeqL : A ∈ CeqL enc ↔ ∃ g ∈ GapL enc, ∀ a, a ∈ A ↔ g a = 0 :=
  Iff.rfl

/-- A language is in `C=L` iff membership is equality of two `#L` counts. -/
theorem mem_CeqL_iff_exists_SharpL :
    A ∈ CeqL enc ↔ ∃ f₁ ∈ SharpL enc, ∃ f₂ ∈ SharpL enc, ∀ a, a ∈ A ↔ f₁ a = f₂ a :=
  ⟨fun ⟨_, ⟨f₁, hf₁, f₂, hf₂, hg⟩, hA⟩ =>
    ⟨f₁, hf₁, f₂, hf₂, fun a => by simpa [hg a, sub_eq_zero] using hA a⟩,
   fun ⟨f₁, hf₁, f₂, hf₂, hA⟩ =>
    ⟨_, GapL.natCast_sub_natCast_mem hf₁ hf₂, fun a => by simpa [sub_eq_zero] using hA a⟩⟩

/-- The complement class **`coC=L`**. -/
@[expose] def coCeqL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | Aᶜ ∈ CeqL enc}

theorem mem_coCeqL : A ∈ coCeqL enc ↔ Aᶜ ∈ CeqL enc :=
  Iff.rfl

/-- `coC=L` consists of the nonzero sets of `GapL` functions. -/
theorem mem_coCeqL_iff_exists_GapL :
    A ∈ coCeqL enc ↔ ∃ g ∈ GapL enc, ∀ a, a ∈ A ↔ g a ≠ 0 := by
  constructor
  · rintro ⟨g, hg, hA⟩
    refine ⟨g, hg, fun a => ?_⟩
    have h := hA a
    simp only [Set.mem_compl_iff] at h
    tauto
  · rintro ⟨g, hg, hA⟩
    refine ⟨g, hg, fun a => ?_⟩
    have h := hA a
    simp only [Set.mem_compl_iff, ne_eq] at h ⊢
    tauto

/-- `C=L` is closed under union (product of `GapL` witnesses). -/
theorem union_mem_CeqL (hA : A ∈ CeqL enc) (hB : B ∈ CeqL enc) : A ∪ B ∈ CeqL enc := by
  obtain ⟨f, hf, hA⟩ := hA
  obtain ⟨g, hg, hB⟩ := hB
  exact ⟨f * g, GapL.mul_mem hf hg, fun a => by simp [hA a, hB a]⟩

/-- `C=L` is closed under intersection (sum of squares of `GapL` witnesses). -/
theorem inter_mem_CeqL (hA : A ∈ CeqL enc) (hB : B ∈ CeqL enc) : A ∩ B ∈ CeqL enc := by
  obtain ⟨f, hf, hA⟩ := hA
  obtain ⟨g, hg, hB⟩ := hB
  refine ⟨f * f + g * g, GapL.add_mem (GapL.mul_mem hf hf) (GapL.mul_mem hg hg), fun a => ?_⟩
  simp only [Set.mem_inter_iff, hA a, hB a, Pi.add_apply, Pi.mul_apply,
    mul_self_add_mul_self_eq_zero]

/-- **`NL ⊆ C=L`**: by Immerman–Szelepcsényi (`NL = coNL`) and Hoza (`NL = UL`), `Aᶜ` has a
`{0, 1}` indicator in `#L`, which vanishes precisely on `A`. -/
theorem NL_subset_CeqL : NL enc ⊆ CeqL enc := by
  intro A hA
  obtain ⟨f, hf, -, hiff⟩ := NL_subset_UL (compl_mem_NL hA)
  refine ⟨fun a => (f a : ℤ), GapL.natCast_mem hf, fun a => ?_⟩
  have h := hiff a
  simp only [Set.mem_compl_iff] at h
  have hzero : a ∈ A ↔ f a = 0 := by
    constructor
    · intro ha; by_contra hne; exact (h.2 (Nat.pos_of_ne_zero hne)) ha
    · intro hz; by_contra hna; exact absurd hz (Nat.ne_of_gt (h.1 hna))
  simpa only [Int.natCast_eq_zero] using hzero

end CeqLSection

/-! ### 4. Native unbounded-error probabilistic logspace (`PL`) and `PL = (GapL > 0)` -/

section PLMachine

variable {enc : α ↪ List Bool} {A : Set α}

/-- **Unbounded-error probabilistic logarithmic space (`PL`)** [Gill1977],
[AllenderOgihara1996, Proposition 3]: languages decided by a fair-coin logarithmic-space machine
(`Turing.MultiTapePTM`, the same machine and halting model as `Cslib.Complexity.BPL`) with
strict-majority acceptance (`2 ^ t < 2 * M.acceptCoins (enc a) t`, ties reject, matching
`Cslib.Complexity.PP`). -/
@[expose] def PL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
    ∀ a, M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1)) ∧
      ∃ t, M.toNTM.RunsInTime (enc a) t ∧
        (a ∈ A ↔ 2 ^ t < 2 * M.acceptCoins (enc a) t)}

theorem mem_PL : A ∈ PL enc ↔
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
      ∀ a, M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1)) ∧
        ∃ t, M.toNTM.RunsInTime (enc a) t ∧
          (a ∈ A ↔ 2 ^ t < 2 * M.acceptCoins (enc a) t) :=
  Iff.rfl

/-- **`BPL ⊆ PL`**: every bounded-error probabilistic logspace machine decides its language by
strict majority on the same machine and clock. -/
theorem BPL_subset_PL : BPL enc ⊆ PL enc := by
  rintro A ⟨k, State, hfin, M, c, hM⟩
  refine ⟨k, State, hfin, M, c, fun a => ⟨(hM a).1, ?_⟩⟩
  obtain ⟨t, ht, hmem, hnot⟩ := (hM a).2
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  refine ⟨t, ht, fun ha => ?_, fun hgt => ?_⟩
  · have := hmem ha; omega
  · by_contra hna
    have := hnot hna; omega

/-- **`PL` has a polynomial clock**: a `PL` machine satisfies `MultiTapePTM.RunsInLogSpace` and
decides by strict majority at `polyClock d (enc a).length`. -/
theorem exists_polyClock_of_mem_PL (h : A ∈ PL enc) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c d : ℕ),
      M.RunsInLogSpace enc c d ∧ ∀ a,
        a ∈ A ↔ 2 ^ polyClock d (enc a).length <
          2 * M.acceptCoins (enc a) (polyClock d (enc a).length) := by
  obtain ⟨k, State, hfin, M, c, hM⟩ := h
  obtain ⟨d, hd⟩ := M.exists_runsInLogSpace (fun a => (hM a).1) fun a =>
    (hM a).2.imp fun _ ht => ht.1
  refine ⟨k, State, hfin, M, c, d, hd, fun a => ?_⟩
  obtain ⟨-, t, ht, hiff⟩ := hM a
  have hT := hd.runsInTime a
  have hscale : 2 ^ t < 2 * M.acceptCoins (enc a) t ↔
      2 ^ polyClock d (enc a).length <
        2 * M.acceptCoins (enc a) (polyClock d (enc a).length) := by
    have hmul := M.acceptCoins_mul_two_pow ht hT
    have hpos1 : 0 < 2 ^ t := Nat.two_pow_pos t
    have hpos2 : 0 < 2 ^ polyClock d (enc a).length := Nat.two_pow_pos _
    constructor <;> intro h <;> nlinarith
  exact hiff.trans hscale

end PLMachine

/-! #### 4a. Direction 1: `PL` machine counts belong to `#L` (hence `PL ⊆ (GapL > 0)`) -/

section PLToGapL

open MultiTapeTM MultiTapeTM.ComputableInSpace MultiTapeNTM.ConfigurationGraph
  MultiTapePTM.ConfigurationGraph NondeterministicQueryMachine

/-- Registers of the clocked fair-coin compact-configuration replay query machine. -/
private structure PLClockState where
  /-- Compact configuration radix `(n + 2) ^ D`. -/
  radix : ℕ
  /-- Input length `n`. -/
  len : ℕ
  /-- Current compact configuration ID. -/
  id : ℕ
  /-- Remaining coin steps before halting. -/
  rem : ℕ

private enc_structure encPLClockState : PLClockState where
  radix : encNat, len : encNat, id : encNat, rem : encNat

/-- Binary-choice query machine that replays a fair-coin machine `M` on its compact configuration
graph for `rem` steps and accepts either on accepting halted IDs (`acceptAll = false`) or on all
halted branches (`acceptAll = true`). -/
private noncomputable def plClockNQM {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (acceptAll : Bool) :
    NondeterministicQueryMachine PLClockState where
  init := ⟨0, 0, 0, 0⟩
  query s := queryIndex (k := k) s.radix s.id
  next p :=
    ⟨p.1.radix, p.1.len, coinSuccID M p.1.radix p.1.len p.1.id p.2.1 p.2.2, p.1.rem - 1⟩
  halted s := decide (s.rem = 0)
  accept s := if acceptAll then true else bad (k := k) (State := State) s.radix s.len s.id

private theorem plClockNQM_replay_inv {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (acceptAll : Bool) (w : List Bool)
    (s : PLClockState) (hB : 0 < s.radix) (hid : s.id < vertexBound (k := k) s.radix)
    (bits : List Bool) :
    let t := (plClockNQM M acceptAll).replay w bits s
    t.radix = s.radix ∧ t.len = s.len ∧ t.id < vertexBound (k := k) s.radix ∧
      t.rem = s.rem - bits.length := by
  induction bits generalizing s with
  | nil => exact ⟨rfl, rfl, hid, by simp⟩
  | cons bit bits ih =>
    rw [NondeterministicQueryMachine.replay_cons]
    by_cases h0 : s.rem = 0
    · have hst : (plClockNQM M acceptAll).step w s bit = s := by
        simp [NondeterministicQueryMachine.step, plClockNQM, h0]
      rw [hst]
      obtain ⟨h1, h2, h3, h4⟩ := ih s hB hid
      exact ⟨h1, h2, h3, by rw [h4, h0]; simp⟩
    · have hst : (plClockNQM M acceptAll).step w s bit =
          ⟨s.radix, s.len, coinSuccID M s.radix s.len s.id w[queryIndex (k := k) s.radix s.id]? bit,
            s.rem - 1⟩ := by
        simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, plClockNQM, h0]
      rw [hst]
      have hsucc : coinSuccID M s.radix s.len s.id w[queryIndex (k := k) s.radix s.id]? bit <
          vertexBound (k := k) s.radix := coinSuccID_lt M hB _ _ _ _
      obtain ⟨h1, h2, h3, h4⟩ :=
        ih ⟨s.radix, s.len,
          coinSuccID M s.radix s.len s.id w[queryIndex (k := k) s.radix s.id]? bit, s.rem - 1⟩
          hB hsucc
      exact ⟨h1, h2, h3, by simp only [List.length_cons] at h4 ⊢; omega⟩

private theorem plClockNQM_replay_view {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (acceptAll : Bool) {c : ℕ} {w : List Bool}
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    (v : FiniteCfg k Bool State)
    (hv : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v)
    (rem : ℕ) (bits : List Bool) (hlen : bits.length ≤ rem) :
    let B := radix (radixExponent State c) w.length
    (plClockNQM M acceptAll).replay w bits ⟨B, w.length, vertexID B v, rem⟩ =
      ⟨B, w.length, vertexID B (bits.foldl M.viewCoinStep v), rem - bits.length⟩ := by
  induction bits generalizing v rem with
  | nil => simp [NondeterministicQueryMachine.replay]
  | cons bit bits ih =>
    simp only [List.length_cons] at hlen
    have hne : rem ≠ 0 := by omega
    have hv' : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) (M.viewCoinStep v bit) :=
      hv.tail (MultiTapePTM.viewStep_toNTM_iff.mpr ⟨bit, rfl⟩)
    have hfit := fits_of_runsInSpace c hs hv
    have hfit' := fits_of_runsInSpace c hs hv'
    have hinput := input_of_reachable hv
    have hsucc : coinSuccID M (radix (radixExponent State c) w.length) w.length
        (vertexID (radix (radixExponent State c) w.length) v)
        w[queryIndex (k := k) (radix (radixExponent State c) w.length)
          (vertexID (radix (radixExponent State c) w.length) v)]? bit =
        vertexID (radix (radixExponent State c) w.length) (M.viewCoinStep v bit) := by
      have h := coinSuccID_vertexID M bit hfit hfit'
      rwa [hinput] at h
    have hst : (plClockNQM M acceptAll).step w
        ⟨radix (radixExponent State c) w.length, w.length,
          vertexID (radix (radixExponent State c) w.length) v, rem⟩ bit =
        ⟨radix (radixExponent State c) w.length, w.length,
          vertexID (radix (radixExponent State c) w.length) (M.viewCoinStep v bit), rem - 1⟩ := by
      simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, plClockNQM,
        hne, hsucc]
    dsimp only
    rw [NondeterministicQueryMachine.replay_cons, hst, List.foldl_cons]
    have hrec := ih (M.viewCoinStep v bit) hv' (rem - 1) (by omega)
    simpa only [List.length_cons,
      show rem - 1 - bits.length = rem - (bits.length + 1) by omega] using hrec

private theorem polyClock_le_pow_add_two (d n : ℕ) :
    polyClock d n ≤ (n + 2) ^ (2 * d + 1) := by
  have h2 : 2 ≤ n + 2 := by omega
  have h2n1 : 2 * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
  calc polyClock d n = 2 * (2 * (n + 1)) ^ d := rfl
    _ ≤ (n + 2) * ((n + 2) ^ 2) ^ d := Nat.mul_le_mul h2 (Nat.pow_le_pow_left h2n1 d)
    _ = (n + 2) ^ (2 * d + 1) := by rw [← pow_mul, ← pow_succ']

private theorem length_encNat_polyClock_le (d n : ℕ) :
    (encNat (polyClock d n)).length ≤ (2 * d + 2) * (Nat.log2 n + 2) :=
  length_encNat_le_of_le_pow_add_two (polyClock_le_pow_add_two d n)

/-- Logspace routines for `plClockNQM M acceptAll`. -/
private theorem plClockNQM_exists_routines {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (enc : α ↪ List Bool) (c d : ℕ) (acceptAll : Bool) :
    Nonempty (Routines (plClockNQM M acceptAll)
      (fun a =>
        let n := (enc a).length
        let B := radix (radixExponent State c) n
        ⟨B, n, startID M.toNTM B, polyClock d n⟩)
      enc (fun a => Nat.log2 (enc a).length + 1)) := by
  let Q := plClockNQM M acceptAll
  let start : α → PLClockState := fun a =>
    let n := (enc a).length
    let B := radix (radixExponent State c) n
    ⟨B, n, startID M.toNTM B, polyClock d n⟩
  have hidS := budget_id (enc := encPLClockState) (.refl _)
  have hquery : ComputableInSpace Q.query encPLClockState encNat
      fun s => (encPLClockState s).length :=
    queryIndex_budget (k := k) (encPLClockState_radix_budget hidS) (encPLClockState_id_budget hidS)
  have hnext : ComputableInSpace Q.next (encProd encPLClockState encReadChoice) encPLClockState
      fun p => (encProd encPLClockState encReadChoice p).length := by
    have hp := budget_id (enc := encProd encPLClockState encReadChoice) (.refl _)
    have hs := fst' hp
    have hrc := snd' hp
    have hB := encPLClockState_radix_budget hs
    have hn := encPLClockState_len_budget hs
    exact encPLClockState_mk_budget hB hn
      (coinSuccID_budget M hB hn (encPLClockState_id_budget hs) (fst' hrc) (snd' hrc))
      (budget_natSub (encPLClockState_rem_budget hs) (budget_const 1))
  have hhalted : ComputableInSpace Q.halted encPLClockState encBool
      fun s => (encPLClockState s).length :=
    budget_natEq (encPLClockState_rem_budget hidS) (budget_const 0)
  have haccept : ComputableInSpace Q.accept encPLClockState encBool
      fun s => (encPLClockState s).length := by
    cases acceptAll
    · exact bad_budget (k := k) (State := State) (encPLClockState_radix_budget hidS)
        (encPLClockState_len_budget hidS) (encPLClockState_id_budget hidS)
    · exact budget_const true
  have hstart : ComputableInSpace start enc encPLClockState
      fun a => Nat.log2 (enc a).length + 1 := by
    have hlen := inputLength_inSpace enc
    have hB := radix_budget (radixExponent State c) hlen
    have hrem : ComputableInSpace (fun a => polyClock d (enc a).length) enc encNat
        fun a => Nat.log2 (enc a).length + 1 :=
      budget_natMul (budget_const 2)
        (budget_natPow (budget_natMul (budget_const 2) (budget_natAdd hlen (budget_const 1))) d)
    exact encPLClockState_mk_budget hB hlen (startID_budget M.toNTM hB) hrem
  have hsize : ∃ K, ∀ a choices,
      (encPLClockState ((Q.withInit (start a)).run (enc a) choices)).length ≤
        K * (Nat.log2 (enc a).length + 1) := by
    set D := radixExponent State c
    set E := D * Fintype.card (Register k)
    refine ⟨16 * (D + E + 2 * d + 6), fun a choices => ?_⟩
    set n := (enc a).length
    set B := radix D n
    obtain ⟨h1, h2, h3, h4⟩ := plClockNQM_replay_inv M acceptAll (enc a) (start a)
      (radix_pos D n) (startID_lt (card_succ_lt_radix c n)) choices
    have hBlen : (encNat B).length ≤ (D + 1) * (Nat.log2 n + 2) :=
      length_encNat_le_of_le_pow_add_two le_rfl
    have hnlen : (encNat n).length ≤ 2 * (Nat.log2 n + 2) :=
      length_encNat_le_of_le_pow_add_two (d := 1) (by simp)
    have hidlen : (encNat ((plClockNQM M acceptAll).replay (enc a) choices (start a)).id).length ≤
        (E + 1) * (Nat.log2 n + 2) :=
      length_encNat_le_of_le_pow_add_two (by rw [← vertexBound_eq_pow]; exact le_of_lt h3)
    have hremlen : (encNat ((plClockNQM M acceptAll).replay (enc a) choices (start a)).rem).length ≤
        (2 * d + 2) * (Nat.log2 n + 2) :=
      (length_encNat_mono (h4 ▸ Nat.sub_le _ _)).trans (length_encNat_polyClock_le d n)
    change (encPLClockState ((plClockNQM M acceptAll).replay (enc a) choices (start a))).length ≤ _
    simp only [encPLClockState_apply, encPLClockStateFields, length_encProd, h1, h2]
    have hlog2 : Nat.log2 n + 2 ≤ 2 * (Nat.log2 n + 1) := by omega
    nlinarith
  exact Q.exists_routines hquery hnext hhalted haccept start
    (fun a => Nat.log2 (enc a).length + 1) (fun _ => le_rfl) hstart hsize

/-- First-halting strings of `plClockNQM` are precisely the coin strings of length `s.rem`. -/
private theorem plClockNQM_firstHalting_iff {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (acceptAll : Bool) (w : List Bool) (s : PLClockState)
    (hB : 0 < s.radix) (hid : s.id < vertexBound (k := k) s.radix) (bits : List Bool) :
    (plClockNQM M acceptAll).FirstHalting w bits s ↔ bits.length = s.rem := by
  have hrem : ∀ l : List Bool,
      ((plClockNQM M acceptAll).replay w l s).rem = s.rem - l.length :=
    fun l => (plClockNQM_replay_inv M acceptAll w s hB hid l).2.2.2
  constructor
  · rintro ⟨hh, hprop⟩
    have hge : s.rem ≤ bits.length := by
      have h0 : ((plClockNQM M acceptAll).replay w bits s).rem = 0 := of_decide_eq_true hh
      rw [hrem bits] at h0
      omega
    by_contra hne
    have hfalse :
        decide (((plClockNQM M acceptAll).replay w (bits.take s.rem) s).rem = 0) = false :=
      hprop s.rem (by omega)
    rw [hrem (bits.take s.rem), List.length_take_of_le hge, Nat.sub_self] at hfalse
    simp at hfalse
  · intro hlen
    refine ⟨?_, fun j hj => ?_⟩
    · change decide (((plClockNQM M acceptAll).replay w bits s).rem = 0) = true
      rw [decide_eq_true_eq, hrem bits, hlen, Nat.sub_self]
    · change decide (((plClockNQM M acceptAll).replay w (bits.take j) s).rem = 0) = false
      rw [decide_eq_false_iff_not, hrem (bits.take j), List.length_take_of_le (by omega)]
      omega

/-- Both `a ↦ M.acceptCoins (enc a) (polyClock d |enc a|)` (`acceptAll = false`) and
`a ↦ 2 ^ polyClock d |enc a|` (`acceptAll = true`) lie in `SharpL enc`. -/
private theorem plClock_mem_SharpL {k : ℕ} {State : Type} [Finite State]
    (M : MultiTapePTM k Bool State) {enc : α ↪ List Bool} {c d : ℕ}
    (hlog : M.RunsInLogSpace enc c d) (acceptAll : Bool) :
    (fun a => if acceptAll then 2 ^ polyClock d (enc a).length
      else M.acceptCoins (enc a) (polyClock d (enc a).length)) ∈ SharpL enc := by
  classical
  let := Fintype.ofFinite State
  let Q := plClockNQM M acceptAll
  let start : α → PLClockState := fun a =>
    let n := (enc a).length
    let B := radix (radixExponent State c) n
    ⟨B, n, startID M.toNTM B, polyClock d n⟩
  obtain ⟨R⟩ := plClockNQM_exists_routines M enc c d acceptAll
  have hhalt : ∀ a, (Q.withInit (start a)).HaltsWithin (enc a) (polyClock d (enc a).length) := by
    intro a choices hlen
    have hrem := (plClockNQM_replay_inv M acceptAll (enc a) (start a) (radix_pos _ _)
      (startID_lt (card_succ_lt_radix c (enc a).length)) choices).2.2.2
    change decide ((Q.replay (enc a) choices (start a)).rem = 0) = true
    rw [decide_eq_true_eq, hrem, hlen, Nat.sub_self]
  obtain ⟨L, d', hLd'⟩ := R.exists_logSpace_polyClock hhalt
  let : Finite R.SI := R.finiteI
  let : ∀ b, Finite (R.SP b) := R.finiteP
  let : Finite R.SF := R.finiteF
  refine ⟨R.k, Native.State R.SI R.SP R.SF, inferInstance,
    Native.countingMachine R.I R.P R.F R.C, L, fun a => ?_⟩
  have ⟨hspace, hclock⟩ := hLd' a
  have hntm := Native.toNTM_countingMachine R.I R.P R.F R.C
  have hcfg : Cfg.init (Native.countingMachine R.I R.P R.F R.C).initial (enc a) =
      R.machine.initCfg (enc a) := congrArg (·.initCfg (enc a)) hntm
  refine ⟨hntm.symm ▸ hspace, polyClock d' (enc a).length,
    hcfg ▸ Native.countingMachine_haltsWithin R.I R.P R.F R.C hclock, ?_⟩
  have hcnt := R.acceptCount_eq_encard_firstHalting a hclock
  rw [← hcfg] at hcnt
  set T := polyClock d (enc a).length
  set B := radix (radixExponent State c) (enc a).length
  have hfirst_iff : ∀ bits, Q.FirstHalting (enc a) bits (start a) ↔ bits.length = T :=
    plClockNQM_firstHalting_iff M acceptAll (enc a) (start a) (radix_pos _ _)
      (startID_lt (card_succ_lt_radix c _))
  have hacc_iff : ∀ w : Fin T → Bool,
      Q.accept (Q.replay (enc a) (List.ofFn w) (start a)) = true ↔
        if acceptAll then True
        else ((M.stepCoins (List.ofFn w) (M.toNTM.initCfg (enc a))).Halted ∧
          (M.stepCoins (List.ofFn w) (M.toNTM.initCfg (enc a))).output = [true]) := by
    intro w
    have hrep := plClockNQM_replay_view M acceptAll (hlog.runsInSpace a)
      (M.toNTM.initView (enc a)) .refl T (List.ofFn w) (by simp)
    have hst : start a = ⟨B, (enc a).length, vertexID B (M.toNTM.initView (enc a)), T⟩ := by
      simp [start, B, T, vertexID_init]
    rw [hst, hrep]
    cases acceptAll
    · simp only [Bool.false_eq_true, ↓reduceIte, Q, plClockNQM]
      have hreach : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView (enc a))
          ((List.ofFn w).foldl M.viewCoinStep (M.toNTM.initView (enc a))) :=
        MultiTapePTM.reflTransGen_viewStep_toNTM_iff.mpr ⟨List.ofFn w, rfl⟩
      have hbad := bad_vertexID (k := k) (fits_of_runsInSpace c (hlog.runsInSpace a) hreach)
      rw [input_of_reachable hreach] at hbad
      exact hbad.trans (MultiTapePTM.stepCoins_accepts_iff_foldl_viewCoinStep (enc a)
        (List.ofFn w)).symm
    · simp [Q, plClockNQM]
  have hset : {bits : List Bool | Q.FirstHalting (enc a) bits (start a) ∧
      Q.accept (Q.replay (enc a) bits (start a)) = true} =
      Set.image List.ofFn
        ((Finset.univ.filter fun w : Fin T → Bool =>
          if acceptAll then True
          else ((M.stepCoins (List.ofFn w) (M.toNTM.initCfg (enc a))).Halted ∧
            (M.stepCoins (List.ofFn w) (M.toNTM.initCfg (enc a))).output = [true])) :
          Set (Fin T → Bool)) := by
    ext bits
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, hfirst_iff]
    constructor
    · rintro ⟨hlen, hacc⟩
      let w : Fin T → Bool := fun i => bits[i.val]'(by omega)
      have hw : List.ofFn w = bits := List.ext_getElem (by simp [hlen]) fun i _ _ => by simp [w]
      exact ⟨w, (hacc_iff w).mp (hw.symm ▸ hacc), hw⟩
    · rintro ⟨w, hw_acc, rfl⟩
      exact ⟨List.length_ofFn, (hacc_iff w).mpr hw_acc⟩
  rw [hset, List.ofFn_injective.encard_image, Set.encard_coe_eq_coe_finsetCard,
    Nat.cast_inj] at hcnt
  rw [hcnt]
  cases acceptAll
  · simp only [Bool.false_eq_true, ↓reduceIte, MultiTapePTM.acceptCoins, T]
  · simp [T]

/-- **Direction 1 of Allender–Ogihara (`PL ⊆ (GapL > 0)`)**: every language in native
probabilistic logspace `PL` is the positivity set of a `GapL` function
[AllenderOgihara1996, Proposition 3]. -/
private theorem exists_GapL_of_mem_PL {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ PL enc) :
    ∃ g ∈ GapL enc, ∀ a, a ∈ A ↔ 0 < g a := by
  obtain ⟨k, State, hfin, M, c, d, hlog, hiff⟩ := exists_polyClock_of_mem_PL hA
  have hacc : (fun a => M.acceptCoins (enc a) (polyClock d (enc a).length)) ∈ SharpL enc := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using plClock_mem_SharpL M hlog false
  have hpow : (fun a => 2 ^ polyClock d (enc a).length) ∈ SharpL enc := by
    simpa only [↓reduceIte] using plClock_mem_SharpL M hlog true
  refine ⟨fun a => ((M.acceptCoins (enc a) (polyClock d (enc a).length) +
        M.acceptCoins (enc a) (polyClock d (enc a).length) : ℕ) : ℤ) -
      (2 ^ polyClock d (enc a).length : ℕ),
    GapL.natCast_sub_natCast_mem (SharpL.add_mem hacc hacc) hpow, fun a => ?_⟩
  rw [hiff a]
  simp only [Nat.cast_add, sub_pos]
  omega

end PLToGapL

/-! #### 4b. Direction 2: `(GapL > 0) ⊆ PL` via native fair-coin compilation of query machines -/

section GapLToPL

open MultiTapeTM MultiTapeTM.ComputableInSpace MultiTapeNTM.ConfigurationGraph
  NondeterministicQueryMachine

/-- Acceptance probability of a binary-choice query machine from state `s` within `fuel` steps. -/
private def nqmProb {σ : Type*} (Q : NondeterministicQueryMachine σ) (input : List Bool) :
    σ → ℕ → ℚ
  | s, 0 => if Q.accept s then 1 else 0
  | s, fuel + 1 =>
    if Q.halted s then (if Q.accept s then 1 else 0)
    else (nqmProb Q input (Q.step input s false) fuel +
      nqmProb Q input (Q.step input s true) fuel) / 2

private theorem nqmProb_of_halted {σ : Type*} (Q : NondeterministicQueryMachine σ)
    (input : List Bool) {s : σ} (hh : Q.halted s = true) (fuel : ℕ) :
    nqmProb Q input s fuel = if Q.accept s then 1 else 0 := by
  cases fuel <;> simp [nqmProb, hh]

/-- Coin-string acceptance count starting from an arbitrary configuration `c`. -/
private noncomputable def acceptCoinsFrom {k : ℕ} {State : Type} (P : MultiTapePTM k Bool State)
    {input : List Bool} (c : Cfg k Bool State input) (m : ℕ) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter fun w : Fin m → Bool =>
    (P.stepCoins (List.ofFn w) c).Halted ∧ (P.stepCoins (List.ofFn w) c).output = [true]).card

private def RunsInTimeFrom {k : ℕ} {State : Type} (P : MultiTapePTM k Bool State)
    {input : List Bool} (c : Cfg k Bool State input) (m : ℕ) : Prop :=
  ∀ w : List Bool, w.length = m → (P.stepCoins w c).Halted

private theorem acceptCoinsFrom_of_halted {k : ℕ} {State : Type} (P : MultiTapePTM k Bool State)
    {input : List Bool} {c : Cfg k Bool State input} (hh : c.Halted) (m : ℕ) :
    acceptCoinsFrom P c m = if c.output = [true] then 2 ^ m else 0 := by
  classical
  unfold acceptCoinsFrom
  have hstep (w : Fin m → Bool) : P.stepCoins (List.ofFn w) c = c :=
    MultiTapePTM.stepCoins_of_halted P hh (List.ofFn w)
  simp only [hstep]
  split_ifs with hout
  · rw [Finset.filter_true_of_mem fun _ _ => ⟨hh, hout⟩]; simp
  · rw [Finset.filter_false_of_mem fun _ _ h => hout h.2]; simp

private theorem acceptCoinsFrom_succ {k : ℕ} {State : Type} (P : MultiTapePTM k Bool State)
    {input : List Bool} (c : Cfg k Bool State input) (m : ℕ) :
    acceptCoinsFrom P c (m + 1) =
      acceptCoinsFrom P ((P.withCoin false).toTM.step c) m +
        acceptCoinsFrom P ((P.withCoin true).toTM.step c) m := by
  classical
  unfold acceptCoinsFrom
  let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
    (Fin.consEquiv fun _ => Bool).symm
  rw [← Finset.card_map e.toEmbedding]
  have hset : (Finset.univ.filter fun w : Fin (m + 1) → Bool =>
      (P.stepCoins (List.ofFn w) c).Halted ∧
        (P.stepCoins (List.ofFn w) c).output = [true]).map e.toEmbedding =
      ({false} : Finset Bool) ×ˢ (Finset.univ.filter fun w : Fin m → Bool =>
        (P.stepCoins (List.ofFn w) ((P.withCoin false).toTM.step c)).Halted ∧
          (P.stepCoins (List.ofFn w) ((P.withCoin false).toTM.step c)).output = [true]) ∪
      ({true} : Finset Bool) ×ˢ (Finset.univ.filter fun w : Fin m → Bool =>
        (P.stepCoins (List.ofFn w) ((P.withCoin true).toTM.step c)).Halted ∧
          (P.stepCoins (List.ofFn w) ((P.withCoin true).toTM.step c)).output = [true]) := by
    ext ⟨b, w⟩
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, e]
    have hcons : List.ofFn (Fin.cons b w : Fin (m + 1) → Bool) = b :: List.ofFn w := by
      rw [List.ofFn_succ]; rfl
    rw [show Fin.consEquiv (fun _ : Fin (m + 1) => Bool) (b, w) = Fin.cons b w from rfl,
      hcons, MultiTapePTM.stepCoins_cons]
    cases b <;> simp
  rw [hset, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product]
  · simp
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_product, Finset.mem_singleton] at hx hy
    exact Bool.false_ne_true (hx.1.symm.trans hy.1)

private theorem runsInTimeFrom_step {k : ℕ} {State : Type} (P : MultiTapePTM k Bool State)
    {input : List Bool} {c : Cfg k Bool State input} {m : ℕ}
    (hr : RunsInTimeFrom P c (m + 1)) (b : Bool) :
    RunsInTimeFrom P ((P.withCoin b).toTM.step c) m := by
  intro w hw
  have := hr (b :: w) (by simp [hw])
  rwa [MultiTapePTM.stepCoins_cons] at this

private theorem acceptCoinsFrom_det_step {k : ℕ} {State : Type} (P : MultiTapePTM k Bool State)
    {input : List Bool} {c c' : Cfg k Bool State input} {m : ℕ}
    (hstep : ∀ b, (P.withCoin b).toTM.step c = c') :
    (acceptCoinsFrom P c (m + 1) : ℚ) / 2 ^ (m + 1) = (acceptCoinsFrom P c' m : ℚ) / 2 ^ m := by
  rw [acceptCoinsFrom_succ, hstep false, hstep true, Nat.cast_add, pow_succ']
  have hne : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  field_simp [hne]
  ring

private theorem acceptCoinsFrom_det_path {k : ℕ} {S NS : Type} {input : List Bool}
    (P : MultiTapePTM k Bool NS) (D : MultiTapeTM k Bool S)
    (φ : Option S → Option NS)
    (hφ_some : ∀ s : S, φ (some s) ≠ none)
    (hstep : ∀ (c : Cfg k Bool S input), ¬c.Halted → ∀ b,
      (P.withCoin b).toTM.step (c.mapState φ) = (D.step c).mapState φ)
    (q : RelSeries (D.runningStepRel input)) {m : ℕ}
    (hr : RunsInTimeFrom P (q.head.mapState φ) m) :
    q.length ≤ m ∧ RunsInTimeFrom P (q.last.mapState φ) (m - q.length) ∧
      (acceptCoinsFrom P (q.head.mapState φ) m : ℚ) / 2 ^ m =
        (acceptCoinsFrom P (q.last.mapState φ) (m - q.length) : ℚ) / 2 ^ (m - q.length) := by
  induction hlen : q.length generalizing q m with
  | zero =>
    have hql : q.last = q.head := by
      simp only [RelSeries.last, RelSeries.head]
      exact congrArg q (Fin.ext (by simp [hlen]))
    rw [hql, Nat.sub_zero]
    exact ⟨Nat.zero_le m, hr, rfl⟩
  | succ L ih =>
    have hpos : 0 < q.length := by omega
    have hs0 := q.step ⟨0, hpos⟩
    have hlive : ¬q.head.Halted := hs0.1
    have hlive_map : ¬(q.head.mapState φ).Halted := by
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hlive
      change φ q.head.state ≠ none
      rw [hs]
      exact hφ_some s
    cases m with
    | zero => exact absurd (hr [] rfl) hlive_map
    | succ m' =>
      have hq1 : q ⟨1, by omega⟩ = D.step q.head := (MultiTapeTM.step_iff.mp hs0.2).symm
      have hdet : ∀ b, (P.withCoin b).toTM.step (q.head.mapState φ) =
          (q ⟨1, by omega⟩).mapState φ := fun b => by rw [hstep q.head hlive b, ← hq1]
      have hratio1 := acceptCoinsFrom_det_step P (m := m') hdet
      have hr1 : RunsInTimeFrom P ((q ⟨1, by omega⟩).mapState φ) m' := by
        simpa only [hdet false] using runsInTimeFrom_step P hr false
      let q' := q.drop ⟨1, by omega⟩
      have hq'len : q'.length = L := by simp [q', hlen]
      have hq'head : q'.head = q ⟨1, by omega⟩ := rfl
      have hq'last : q'.last = q.last := by simp [q']
      obtain ⟨hle', hr', hrat'⟩ := ih q' (hq'head ▸ hr1) hq'len
      refine ⟨by omega, ?_, ?_⟩
      · simpa only [hq'last, hq'len, Nat.succ_sub_succ] using hr'
      · rw [hratio1, ← hq'head, hrat', hq'last]
        simp only [Nat.succ_sub_succ]

/-- Deterministic `.check` dispatch step preserves acceptance probability. -/
private theorem table_check_step_ratio {σ : Type} {Q : NondeterministicQueryMachine σ}
    {enc : α ↪ List Bool} {start : α → σ} {S : α → ℕ} (R : Routines Q start enc S)
    (a : α) (s : σ) (flag : Bool) (out : List Bool) {m : ℕ}
    (hr : RunsInTimeFrom (Native.table R.I R.P R.F R.C)
      (wordsCfg (enc a) (some .check) (R.boundary s flag) out) m) :
    1 ≤ m ∧
      RunsInTimeFrom (Native.table R.I R.P R.F R.C) (wordsCfg (enc a)
        (some (if flag then .choose else .finish R.F.q₀)) (R.boundary s flag) out) (m - 1) ∧
      (acceptCoinsFrom (Native.table R.I R.P R.F R.C)
          (wordsCfg (enc a) (some .check) (R.boundary s flag) out) m : ℚ) / 2 ^ m =
        (acceptCoinsFrom (Native.table R.I R.P R.F R.C) (wordsCfg (enc a)
          (some (if flag then .choose else .finish R.F.q₀)) (R.boundary s flag) out)
          (m - 1) : ℚ) / 2 ^ (m - 1) := by
  let P := Native.table R.I R.P R.F R.C
  cases m with
  | zero =>
    have := hr [] rfl
    simp [MultiTapePTM.stepCoins, Cfg.Halted, wordsCfg] at this
  | succ m' =>
    have hdet : ∀ b, (P.withCoin b).toTM.step
        (wordsCfg (enc a) (some .check) (R.boundary s flag) out) =
        wordsCfg (enc a) (some (if flag then .choose else .finish R.F.q₀))
          (R.boundary s flag) out := by
      intro b
      rw [Native.step_check R.I R.P R.F R.C b _ rfl]
      simp only [Cfg.workTapeSymbols, wordsCfg, tapeOfList_zero, R.boundary_flag]
      cases flag <;> simp [flagWord, Cfg.withState]
    refine ⟨Nat.succ_pos _, ?_, ?_⟩
    · simpa only [hdet false, Nat.add_sub_cancel] using runsInTimeFrom_step P hr false
    · simpa only [Nat.add_sub_cancel] using acceptCoinsFrom_det_step P (m := m') hdet

/-- Deterministic `.finish` phase of `Native.table` evaluates to `1` or `0` by `Q.accept`. -/
private theorem table_finish_ratio {σ : Type} {Q : NondeterministicQueryMachine σ}
    {enc : α ↪ List Bool} {start : α → σ} {S : α → ℕ} (R : Routines Q start enc S)
    (a : α) (s : σ) (hs : (Q.withInit (start a)).Reachable (enc a) s) (flag : Bool) (m : ℕ)
    (hr : RunsInTimeFrom (Native.table R.I R.P R.F R.C)
      (wordsCfg (enc a) (some (.finish R.F.q₀)) (R.boundary s flag) []) m) :
    (acceptCoinsFrom (Native.table R.I R.P R.F R.C)
        (wordsCfg (enc a) (some (.finish R.F.q₀)) (R.boundary s flag) []) m : ℚ) / 2 ^ m =
      if Q.accept s then 1 else 0 := by
  let P := Native.table R.I R.P R.F R.C
  obtain ⟨t, ht⟩ := R.final_spec a s hs flag
  obtain ⟨ws', e, he, q₀, hqhead, hqlast, _, _⟩ := ht _ _ [] ⟨rfl, rfl⟩
  obtain ⟨q, hhead', hlast', _, _⟩ := q₀.exists_running (by rw [hqlast]; rfl)
  have hmap : wordsCfg (enc a) (some (.finish R.F.q₀ : Native.State R.SI R.SP R.SF))
      (R.boundary s flag) [] = q.head.mapState Native.finishState := by
    rw [hhead', hqhead, mapState_wordsCfg]
    rfl
  have hlast_eq : q.last.mapState Native.finishState =
      wordsCfg (enc a) (none : Option (Native.State R.SI R.SP R.SF)) ws' [Q.accept s] := by
    simp [hlast', hqlast, Native.finishState, he]
  obtain ⟨_, _, hrat⟩ := acceptCoinsFrom_det_path P R.F Native.finishState
    (fun _ => by simp [Native.finishState])
    (fun c hc b => Native.step_finish R.I R.P R.F R.C b c hc) q (hmap ▸ hr)
  rw [hmap, hrat, hlast_eq, acceptCoinsFrom_of_halted P rfl]
  have hne : (2 : ℚ) ^ (m - q.length) ≠ 0 := pow_ne_zero _ (by norm_num)
  cases hacc : Q.accept s <;> simp [hne]

/-- Boundary-to-boundary acceptance-probability invariance for `Native.table`. -/
private theorem table_boundary_ratio {σ : Type} {Q : NondeterministicQueryMachine σ}
    {enc : α ↪ List Bool} {start : α → σ} {S : α → ℕ} (R : Routines Q start enc S)
    (a : α) :
    ∀ (r : ℕ) (s : σ) (_ : (Q.withInit (start a)).Reachable (enc a) s)
      (_ : ∀ choices : List Bool, choices.length = r →
        Q.halted (Q.replay (enc a) choices s) = true)
      (m : ℕ)
      (_ : RunsInTimeFrom (Native.table R.I R.P R.F R.C)
        (wordsCfg (enc a) (some (if !Q.halted s then .choose else .finish R.F.q₀))
          (R.boundary s (!Q.halted s)) []) m),
      (acceptCoinsFrom (Native.table R.I R.P R.F R.C)
        (wordsCfg (enc a) (some (if !Q.halted s then .choose else .finish R.F.q₀))
          (R.boundary s (!Q.halted s)) []) m : ℚ) / 2 ^ m =
        nqmProb Q (enc a) s r := by
  let P := Native.table R.I R.P R.F R.C
  intro r
  induction r with
  | zero =>
    intro s hs hr_halt m hm
    have hh : Q.halted s = true := hr_halt [] rfl
    simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    rw [table_finish_ratio R a s hs false m hm, nqmProb_of_halted Q (enc a) hh 0]
  | succ r ih =>
    intro s hs hr_halt m hm
    cases hh : Q.halted s with
    | true =>
      simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      rw [table_finish_ratio R a s hs false m hm, nqmProb_of_halted Q (enc a) hh (r + 1)]
    | false =>
      simp only [hh, Bool.not_false, ↓reduceIte] at hm ⊢
      cases m with
      | zero =>
        have := hm [] rfl
        simp [MultiTapePTM.stepCoins, Cfg.Halted, wordsCfg] at this
      | succ m' =>
        rw [acceptCoinsFrom_succ, Nat.cast_add, pow_succ']
        have hchoose (b : Bool) :
            (P.withCoin b).toTM.step
              (wordsCfg (enc a) (some .choose) (R.boundary s true) []) =
            wordsCfg (enc a) (some (.pass b (R.P b).q₀)) (R.boundary s true) [] := by
          rw [Native.step_choose R.I R.P R.F R.C b _ rfl, withState_wordsCfg]
        have hbranch (b : Bool) :
            (acceptCoinsFrom P ((P.withCoin b).toTM.step
              (wordsCfg (enc a) (some .choose) (R.boundary s true) [])) m' : ℚ) / 2 ^ m' =
              nqmProb Q (enc a) (Q.step (enc a) s b) r := by
          rw [hchoose b]
          have hrm' : RunsInTimeFrom P
              (wordsCfg (enc a) (some (.pass b (R.P b).q₀)) (R.boundary s true) []) m' := by
            simpa only [hchoose b] using runsInTimeFrom_step P hm b
          obtain ⟨t, ht⟩ := R.pass_spec a s hs b true
          obtain ⟨ws', e, ⟨hws, he⟩, q₀, hqhead, hqlast, _, _⟩ := ht _ _ [] ⟨rfl, rfl⟩
          obtain ⟨q, hhead', hlast', _, _⟩ := q₀.exists_running (by rw [hqlast]; rfl)
          have hmap : wordsCfg (enc a)
              (some (.pass b (R.P b).q₀ : Native.State R.SI R.SP R.SF)) (R.boundary s true) [] =
              q.head.mapState (Native.passState b) := by
            rw [hhead', hqhead, mapState_wordsCfg]
            rfl
          have hlast_eq : q.last.mapState (Native.passState b) =
              wordsCfg (enc a) (some (.check : Native.State R.SI R.SP R.SF))
                (R.boundary (Q.step (enc a) s b) (!Q.halted (Q.step (enc a) s b))) [] := by
            simp [hlast', hqlast, Native.passState, hws, he]
          obtain ⟨_, hr_chk, hrat_p⟩ := acceptCoinsFrom_det_path P (R.P b) (Native.passState b)
            (fun _ => by simp [Native.passState])
            (fun c hc coin => Native.step_pass R.I R.P R.F R.C coin b c hc) q (hmap ▸ hrm')
          rw [hlast_eq] at hr_chk hrat_p
          obtain ⟨_, hr_next, hrat_chk⟩ := table_check_step_ratio R a (Q.step (enc a) s b)
            (!Q.halted (Q.step (enc a) s b)) [] hr_chk
          rw [hmap, hrat_p, hrat_chk]
          exact ih (Q.step (enc a) s b) (Reachable.step _ (enc a) hs b)
            (fun choices hlen => by
              simpa only [NondeterministicQueryMachine.replay_cons] using
                hr_halt (b :: choices) (by simp [hlen]))
            (m' - q.length - 1) hr_next
        have hne : (2 : ℚ) ^ m' ≠ 0 := pow_ne_zero m' (by norm_num)
        have hsplit (x y : ℚ) : (x + y) / (2 * 2 ^ m') = (x / 2 ^ m' + y / 2 ^ m') / 2 := by
          field_simp [hne]
        rw [hsplit, hbranch false, hbranch true]
        simp [nqmProb, hh]

/-- For a compiled `NondeterministicQueryMachine` whose branches all halt within `T` steps,
the acceptance probability of the native fair-coin machine `Native.table R.I R.P R.F R.C` equals
`nqmProb Q (enc a) (start a) T` exactly. -/
private theorem table_acceptCoins_ratio {σ : Type} {Q : NondeterministicQueryMachine σ}
    {enc : α ↪ List Bool} {start : α → σ} {S : α → ℕ} (R : Routines Q start enc S)
    (a : α) {fuel T : ℕ}
    (hclock : R.machine.RunsInTime (enc a) fuel)
    (hhalt : (Q.withInit (start a)).HaltsWithin (enc a) T) :
    ((Native.table R.I R.P R.F R.C).acceptCoins (enc a) fuel : ℚ) / 2 ^ fuel =
      nqmProb Q (enc a) (start a) T := by
  let P := Native.table R.I R.P R.F R.C
  have hr_init : RunsInTimeFrom P (P.toNTM.initCfg (enc a)) fuel :=
    fun w hw => MultiTapePTM.halted_stepCoins P hclock (le_of_eq hw.symm)
  obtain ⟨tI, hI⟩ := R.initial_spec a
  obtain ⟨wsI, eI, ⟨hwsI, heI⟩, q₀, hqhead, hqlast, _, _⟩ := hI _ _ [] ⟨rfl, rfl⟩
  obtain ⟨q, hhead', hlast', _, _⟩ := q₀.exists_running (by rw [hqlast]; rfl)
  have hmap : P.toNTM.initCfg (enc a) = q.head.mapState Native.initState := by
    rw [hhead', hqhead, mapState_wordsCfg]
    apply Cfg.ext <;> try rfl
    funext i z
    simp [P, Native.table, wordsCfg, Cfg.init]
  have hlast_eq : q.last.mapState Native.initState =
      wordsCfg (enc a) (some (.check : Native.State R.SI R.SP R.SF))
        (R.boundary (start a) (!Q.halted (start a))) [] := by
    simp [hlast', hqlast, Native.initState, hwsI, heI]
  obtain ⟨_, hr_chk, hrat_I⟩ := acceptCoinsFrom_det_path P R.I Native.initState
    (fun _ => by simp [Native.initState])
    (fun c hc b => Native.step_init R.I R.P R.F R.C b c hc) q (hmap ▸ hr_init)
  rw [hlast_eq] at hr_chk hrat_I
  obtain ⟨_, hr_b0, hrat_chk⟩ := table_check_step_ratio R a (start a)
    (!Q.halted (start a)) [] hr_chk
  change (acceptCoinsFrom P (P.toNTM.initCfg (enc a)) fuel : ℚ) / 2 ^ fuel = _
  rw [hmap, hrat_I, hrat_chk]
  exact table_boundary_ratio R a T (start a) ((Q.withInit (start a)).reachable_init _) hhalt
    (fuel - q.length - 1) hr_b0

/-- Deterministic action selecting occurrence `idx` of a `MultiTapeCTM` (or halting rejecting if
`idx` is out of bounds). -/
private def branchAction {k : ℕ} {State : Type} (M : MultiTapeCTM k Bool State) (idx : ℕ)
    (q : State) (sym : Option Bool) (work : Fin k → Option Bool) : Turing.Action k Bool State :=
  match (M.tr q sym work Empty.elim)[idx]? with
  | some a0 => MultiTapeMachine.Action.emptyOracleEquiv a0
  | none => { inputTape := 0, workTapes := fun _ => (none, 0), output := some false, state := none }

private def branchTM {k : ℕ} {State : Type} (M : MultiTapeCTM k Bool State) (idx : ℕ) :
    MultiTapeTM k Bool State :=
  MultiTapeTM.ofTr M.initial (branchAction M idx)

private noncomputable def branchSuccID {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) (B n u : ℕ) (symbol : Option Bool) (idx : ℕ) : ℕ :=
  (Cslib.findCode
    (fun v => edgeWithSymbol (branchTM M idx).toMultiTapeNTM B n u v symbol)
    0 (vertexBound (k := k) B)).getD 0

private noncomputable def branchSuccIDBound {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) : ℕ → ℕ → ℕ → ℕ → Option Bool → ℕ → ℕ
  | 0, _, _, _, _, _ => 0
  | m + 1, B, n, u, sym, idx =>
    if idx = m then branchSuccID M B n u sym m
    else branchSuccIDBound M m B n u sym idx

private theorem branchSuccID_lt {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) {B : ℕ} (hB : 0 < B) (n u : ℕ) (symbol : Option Bool)
    (idx : ℕ) : branchSuccID M B n u symbol idx < vertexBound (k := k) B := by
  have hVpos : 0 < vertexBound (k := k) B := pow_pos hB _
  unfold branchSuccID
  rw [Cslib.findCode_eq]
  cases hf : (List.range' 0 (vertexBound (k := k) B)).find? _ with
  | none => exact hVpos
  | some v =>
    have hmem := List.mem_of_find?_eq_some hf
    rw [List.mem_range'_1] at hmem
    simp only [Option.getD_some]
    omega

private theorem branchSuccIDBound_lt {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) (m : ℕ) {B : ℕ} (hB : 0 < B) (n u : ℕ)
    (symbol : Option Bool) (idx : ℕ) :
    branchSuccIDBound M m B n u symbol idx < vertexBound (k := k) B := by
  induction m with
  | zero => exact pow_pos hB _
  | succ m ih =>
    dsimp only [branchSuccIDBound]
    split_ifs
    · exact branchSuccID_lt M hB n u symbol m
    · exact ih

private theorem branchSuccIDBound_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) {m idx : ℕ} (h : idx < m) (B n u : ℕ)
    (symbol : Option Bool) :
    branchSuccIDBound M m B n u symbol idx = branchSuccID M B n u symbol idx := by
  induction m with
  | zero => omega
  | succ m ih =>
    dsimp only [branchSuccIDBound]
    by_cases heq : idx = m
    · simp only [heq, ↓reduceIte]
    · simp only [heq, ↓reduceIte]
      exact ih (by omega)

private theorem branchSuccID_vertexID {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) {B : ℕ} {v v' : FiniteCfg k Bool State} (idx : ℕ)
    (hfit : Fits B (registers v)) (hfit' : Fits B (registers v'))
    (hstep : (branchTM M idx).toMultiTapeNTM.ViewStep v v') :
    branchSuccID M B v.input.length (vertexID B v)
        v.input[queryIndex (k := k) B (vertexID B v)]? idx = vertexID B v' := by
  have hedge : edgeWithSymbol (branchTM M idx).toMultiTapeNTM B v.input.length
      (vertexID B v) (vertexID B v')
      v.input[queryIndex (k := k) B (vertexID B v)]? = true :=
    edge_complete hfit hfit' hstep
  have hmem : vertexID B v' ∈ List.range' 0 (vertexBound (k := k) B) :=
    List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using vertexID_lt hfit'⟩
  rw [branchSuccID, Cslib.findCode_eq]
  cases hx : (List.range' 0 (vertexBound (k := k) B)).find? fun z =>
      edgeWithSymbol (branchTM M idx).toMultiTapeNTM B v.input.length (vertexID B v) z
        v.input[queryIndex (k := k) B (vertexID B v)]? with
  | none => exact absurd hedge (List.find?_eq_none.mp hx _ hmem)
  | some x =>
    have hpx := List.find?_some hx
    exact edgeWithSymbol_target_unique (branchTM M idx) hpx hedge

private structure BranchQuery where
  radix : ℕ
  len : ℕ
  id : ℕ
  symbol : Option Bool

private enc_structure encBranchQuery : BranchQuery where
  radix : encNat, len : encNat, id : encNat, symbol : (encSilentOption encBool)

private theorem branchEdge_inSpace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) (idx : ℕ) :
    ComputableInSpace
      (fun p : BranchQuery × ℕ =>
        edgeWithSymbol (branchTM M idx).toMultiTapeNTM p.1.radix p.1.len p.1.id p.2 p.1.symbol)
      (encProd encBranchQuery encNat) encBool
      fun p => (encProd encBranchQuery encNat p).length := by
  have hq := fst encBranchQuery encNat
  have hv := snd encBranchQuery encNat
  exact edgeWithSymbol_budget (branchTM M idx).toMultiTapeNTM
    (encBranchQuery_radix_budget hq) (encBranchQuery_len_budget hq)
    (encBranchQuery_id_budget hq) hv (encBranchQuery_symbol_budget hq)

private theorem branchSuccID_fixed_budget {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) (idx : ℕ)
    {β : Type} {encB : β ↪ List Bool} {SB : β → ℕ}
    {B n u : β → ℕ} {symbol : β → Option Bool}
    (hB : ComputableInSpace B encB encNat SB) (hn : ComputableInSpace n encB encNat SB)
    (hu : ComputableInSpace u encB encNat SB)
    (hs : ComputableInSpace symbol encB (encSilentOption encBool) SB) :
    ComputableInSpace (fun a => branchSuccID M (B a) (n a) (u a) (symbol a) idx)
      encB encNat SB :=
  (budget_optionGetD 0
    (budget_comp_linear (ComputableInSpace.findCode (branchEdge_inSpace M idx))
      (budget_prod (encBranchQuery_mk_budget hB hn hu hs)
        (budget_prod (budget_const 0) (vertexBound_budget (k := k) hB))))).of_enc_eq fun _ => rfl

private theorem branchSuccIDBound_budget {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) (m : ℕ)
    {β : Type} {encB : β ↪ List Bool} {SB : β → ℕ}
    {B n u idx : β → ℕ} {symbol : β → Option Bool}
    (hB : ComputableInSpace B encB encNat SB) (hn : ComputableInSpace n encB encNat SB)
    (hu : ComputableInSpace u encB encNat SB)
    (hs : ComputableInSpace symbol encB (encSilentOption encBool) SB)
    (hidx : ComputableInSpace idx encB encNat SB) :
    ComputableInSpace (fun a => branchSuccIDBound M m (B a) (n a) (u a) (symbol a) (idx a))
      encB encNat SB := by
  induction m with
  | zero => exact budget_const 0
  | succ m ih =>
    simpa only [branchSuccIDBound, decide_eq_true_eq] using
      budget_ite (budget_natEq hidx (budget_const m))
        (branchSuccID_fixed_budget M m hB hn hu hs) ih

/-- Registers of the `GapL`-positivity fair-coin query machine comparing two `#L` machines. -/
private structure GapPosState where
  /-- Mode: `0` start, `1` simulate `M₁`, `2` simulate `M₂`, `3` coin, `4` accept, `5` reject. -/
  mode : ℕ
  /-- Radix for `M₁`. -/
  radix1 : ℕ
  /-- Radix for `M₂`. -/
  radix2 : ℕ
  /-- Input length `n`. -/
  len : ℕ
  /-- Current compact configuration ID (in `M₁` for mode `1`, `M₂` for mode `2`). -/
  id : ℕ
  /-- Remaining binary choices in the `b * T₀` simulation budget. -/
  rem : ℕ
  /-- Current bit index `0 .. b - 1` within the current macro-step. -/
  sub : ℕ
  /-- Accumulated branch index `0 .. 2 ^ b - 1` within the current macro-step. -/
  acc : ℕ

private enc_structure encGapPosState : GapPosState where
  mode : encNat, radix1 : encNat, radix2 : encNat, len : encNat,
  id : encNat, rem : encNat, sub : encNat, acc : encNat

/-- Single-machine step helper shared by modes `1` (`doneMode = 4`, positive bias) and `2`
(`doneMode = 5`, negative bias). -/
private noncomputable def gapSimStep {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) (b doneMode : ℕ) (B : ℕ)
    (s : GapPosState) (sym : Option Bool) (bit : Bool) : GapPosState :=
  if s.rem = 0 then
    if bad (k := k) (State := State) B s.len s.id then { s with mode := doneMode }
    else { s with mode := 3 }
  else if readRegisters (k := k) B s.id .control = stateCode (none : Option State) then
    if bad (k := k) (State := State) B s.len s.id && !bit then { s with rem := s.rem - 1 }
    else { s with mode := 3 }
  else
    let acc' := 2 * s.acc + bit.toNat
    if s.sub + 1 < b then { s with rem := s.rem - 1, sub := s.sub + 1, acc := acc' }
    else { s with
      id := branchSuccIDBound M (2 ^ b) B s.len s.id sym acc'
      rem := s.rem - 1
      sub := 0
      acc := 0 }

private theorem gapSimStep_budget {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) (b doneMode : ℕ)
    {β : Type} {encB : β ↪ List Bool} {SB : β → ℕ}
    {B : β → ℕ} {s : β → GapPosState} {sym : β → Option Bool} {bit : β → Bool}
    (hB : ComputableInSpace B encB encNat SB)
    (hs : ComputableInSpace s encB encGapPosState SB)
    (hsym : ComputableInSpace sym encB (encSilentOption encBool) SB)
    (hbit : ComputableInSpace bit encB encBool SB) :
    ComputableInSpace (fun x => gapSimStep M b doneMode (B x) (s x) (sym x) (bit x))
      encB encGapPosState SB := by
  have hm := encGapPosState_mode_budget hs
  have hr1 := encGapPosState_radix1_budget hs
  have hr2 := encGapPosState_radix2_budget hs
  have hlen := encGapPosState_len_budget hs
  have hid := encGapPosState_id_budget hs
  have hrem := encGapPosState_rem_budget hs
  have hsub := encGapPosState_sub_budget hs
  have hacc := encGapPosState_acc_budget hs
  have hbad := bad_budget (k := k) (State := State) hB hlen hid
  have hctrl := budget_natEq (readRegisters_budget (k := k) hB hid .control)
    (budget_const (stateCode (none : Option State)))
  have hcoin := encGapPosState_mk_budget (budget_const 3) hr1 hr2 hlen hid hrem hsub hacc
  have hdone := encGapPosState_mk_budget (budget_const doneMode) hr1 hr2 hlen hid hrem hsub hacc
  have hrem1 := budget_natSub hrem (budget_const 1)
  have hhaltStay := encGapPosState_mk_budget hm hr1 hr2 hlen hid hrem1 hsub hacc
  have hbitNat : ComputableInSpace (fun x => (bit x).toNat) encB encNat SB :=
    budget_finite (encC := encNat) Bool.toNat hbit
  have hacc' := budget_natAdd (budget_natMul (budget_const 2) hacc) hbitNat
  have hsub1 := budget_natAdd hsub (budget_const 1)
  have hmid := encGapPosState_mk_budget hm hr1 hr2 hlen hid hrem1 hsub1 hacc'
  have hsucc := branchSuccIDBound_budget M (2 ^ b) hB hlen hid hsym hacc'
  have hstepEnd := encGapPosState_mk_budget hm hr1 hr2 hlen hsucc hrem1
    (budget_const 0) (budget_const 0)
  have hbr0 := budget_ite hbad hdone hcoin
  have hbrH := budget_ite (budget_boolAnd hbad (budget_boolNot hbit)) hhaltStay hcoin
  have hbrL := budget_ite (budget_natLt hsub1 (budget_const b)) hmid hstepEnd
  simpa only [gapSimStep, decide_eq_true_eq] using
    budget_ite (budget_natEq hrem (budget_const 0)) hbr0 (budget_ite hctrl hbrH hbrL)

/-- Fair-coin binary-choice query machine comparing `f₁` (`M₁`) against `f₂` (`M₂`) with bias
`(f₁(w) - f₂(w)) / 2 ^ (b * T₀ + 1)`. -/
private noncomputable def gapPosNQM {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) (b : ℕ) :
    NondeterministicQueryMachine GapPosState where
  init := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  query s :=
    if s.mode = 1 then queryIndex (k := k₁) s.radix1 s.id
    else queryIndex (k := k₂) s.radix2 s.id
  next p :=
    let s := p.1
    let sym := p.2.1
    let bit := p.2.2
    if s.mode = 0 then
      if bit then { s with mode := 2, id := startID M₂.toNTM s.radix2, sub := 0, acc := 0 }
      else { s with mode := 1, id := startID M₁.toNTM s.radix1, sub := 0, acc := 0 }
    else if s.mode = 1 then gapSimStep M₁ b 4 s.radix1 s sym bit
    else if s.mode = 2 then gapSimStep M₂ b 5 s.radix2 s sym bit
    else if s.mode = 3 then
      if bit then { s with mode := 4 } else { s with mode := 5 }
    else s
  halted s := decide (4 ≤ s.mode)
  accept s := decide (s.mode = 4)

private theorem gapPosNQM_halts_mode3 {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) (b : ℕ) (w : List Bool)
    (s : GapPosState) (hm : s.mode = 3) (choices : List Bool) (hlen : 1 ≤ choices.length) :
    (gapPosNQM M₁ M₂ b).halted ((gapPosNQM M₁ M₂ b).replay w choices s) = true := by
  cases choices with
  | nil => simp at hlen
  | cons bit rest =>
    rw [NondeterministicQueryMachine.replay_cons]
    have hstep : (gapPosNQM M₁ M₂ b).halted ((gapPosNQM M₁ M₂ b).step w s bit) = true := by
      cases bit <;> simp [NondeterministicQueryMachine.step, gapPosNQM, hm]
    rw [NondeterministicQueryMachine.replay_of_halted _ _ hstep]
    exact hstep

private theorem gapPosNQM_step_mode1 {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) (b : ℕ) (w : List Bool)
    {s : GapPosState} (hm : s.mode = 1) (bit : Bool) :
    (gapPosNQM M₁ M₂ b).step w s bit =
      gapSimStep M₁ b 4 s.radix1 s w[queryIndex (k := k₁) s.radix1 s.id]? bit := by
  simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, gapPosNQM, hm]

private theorem gapPosNQM_step_mode2 {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) (b : ℕ) (w : List Bool)
    {s : GapPosState} (hm : s.mode = 2) (bit : Bool) :
    (gapPosNQM M₁ M₂ b).step w s bit =
      gapSimStep M₂ b 5 s.radix2 s w[queryIndex (k := k₂) s.radix2 s.id]? bit := by
  simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, gapPosNQM, hm]

private theorem gapSimStep_radix {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) (b doneMode B : ℕ) (s : GapPosState) (sym : Option Bool)
    (bit : Bool) :
    (gapSimStep M b doneMode B s sym bit).radix1 = s.radix1 ∧
      (gapSimStep M b doneMode B s sym bit).radix2 = s.radix2 := by
  unfold gapSimStep
  by_cases hr0 : s.rem = 0
  · rw [ite_eq_left hr0]
    by_cases hbad : bad (k := k) (State := State) B s.len s.id = true
    · rw [ite_eq_left hbad]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hbad]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hr0]
    by_cases hctrl : readRegisters (k := k) B s.id .control = stateCode (none : Option State)
    · rw [ite_eq_left hctrl]
      by_cases hkeep : (bad (k := k) (State := State) B s.len s.id && !bit) = true
      · rw [ite_eq_left hkeep]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hkeep]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hctrl]; dsimp only
      by_cases hlt : s.sub + 1 < b
      · rw [ite_eq_left hlt]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hlt]; exact ⟨rfl, rfl⟩

private theorem gapSimStep_cases {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) (b doneMode B : ℕ) (hB : 0 < B)
    (s : GapPosState) (sym : Option Bool) (bit : Bool)
    (hsub : s.sub ≤ b) (hacc : s.acc < 2 ^ s.sub) :
    let u := gapSimStep M b doneMode B s sym bit
    u.radix1 = s.radix1 ∧ u.radix2 = s.radix2 ∧ u.len = s.len ∧ u.rem ≤ s.rem ∧
      (u.mode = doneMode ∨ u.mode = 3 ∨
        (u.mode = s.mode ∧ s.rem ≠ 0 ∧ u.rem = s.rem - 1)) ∧
      (u.id = s.id ∨ u.id < vertexBound (k := k) B) ∧
      u.sub ≤ b ∧ u.acc < 2 ^ u.sub := by
  unfold gapSimStep
  by_cases hr0 : s.rem = 0
  · rw [ite_eq_left hr0]
    by_cases hbad : bad (k := k) (State := State) B s.len s.id = true
    · rw [ite_eq_left hbad]
      exact ⟨rfl, rfl, rfl, le_rfl, Or.inl rfl, Or.inl rfl, hsub, hacc⟩
    · rw [ite_eq_right hbad]
      exact ⟨rfl, rfl, rfl, le_rfl, Or.inr (Or.inl rfl), Or.inl rfl, hsub, hacc⟩
  · rw [ite_eq_right hr0]
    by_cases hctrl : readRegisters (k := k) B s.id .control = stateCode (none : Option State)
    · rw [ite_eq_left hctrl]
      by_cases hkeep : (bad (k := k) (State := State) B s.len s.id && !bit) = true
      · rw [ite_eq_left hkeep]
        exact ⟨rfl, rfl, rfl, Nat.sub_le _ _, Or.inr (Or.inr ⟨rfl, hr0, rfl⟩), Or.inl rfl,
          hsub, hacc⟩
      · rw [ite_eq_right hkeep]
        exact ⟨rfl, rfl, rfl, le_rfl, Or.inr (Or.inl rfl), Or.inl rfl, hsub, hacc⟩
    · rw [ite_eq_right hctrl]
      dsimp only
      by_cases hlt : s.sub + 1 < b
      · rw [ite_eq_left hlt]
        dsimp only
        refine ⟨rfl, rfl, rfl, Nat.sub_le _ _, Or.inr (Or.inr ⟨rfl, hr0, rfl⟩), Or.inl rfl,
          by omega, ?_⟩
        have hbit : bit.toNat ≤ 1 := by cases bit <;> decide
        rw [pow_succ']; omega
      · rw [ite_eq_right hlt]
        dsimp only
        exact ⟨rfl, rfl, rfl, Nat.sub_le _ _, Or.inr (Or.inr ⟨rfl, hr0, rfl⟩),
          Or.inr (branchSuccIDBound_lt M (2 ^ b) hB _ _ _ _), Nat.zero_le b, by simp⟩

private theorem gapSimStep_mode {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) (b doneMode B : ℕ) (s : GapPosState) (sym : Option Bool)
    (bit : Bool) :
    let u := gapSimStep M b doneMode B s sym bit
    u.mode = doneMode ∨ u.mode = 3 ∨ (u.mode = s.mode ∧ s.rem ≠ 0 ∧ u.rem = s.rem - 1) := by
  unfold gapSimStep
  by_cases hr0 : s.rem = 0
  · rw [ite_eq_left hr0]
    by_cases hbad : bad (k := k) (State := State) B s.len s.id = true
    · rw [ite_eq_left hbad]
      exact Or.inl rfl
    · rw [ite_eq_right hbad]
      exact Or.inr (Or.inl rfl)
  · rw [ite_eq_right hr0]
    by_cases hctrl : readRegisters (k := k) B s.id .control = stateCode (none : Option State)
    · rw [ite_eq_left hctrl]
      by_cases hkeep : (bad (k := k) (State := State) B s.len s.id && !bit) = true
      · rw [ite_eq_left hkeep]
        exact Or.inr (Or.inr ⟨rfl, hr0, rfl⟩)
      · rw [ite_eq_right hkeep]
        exact Or.inr (Or.inl rfl)
    · rw [ite_eq_right hctrl]
      dsimp only
      by_cases hlt : s.sub + 1 < b
      · rw [ite_eq_left hlt]
        exact Or.inr (Or.inr ⟨rfl, hr0, rfl⟩)
      · rw [ite_eq_right hlt]
        exact Or.inr (Or.inr ⟨rfl, hr0, rfl⟩)

private theorem gapPosNQM_halts_sim {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) (b : ℕ) (w : List Bool) :
    ∀ (r : ℕ) (s : GapPosState), (s.mode = 1 ∨ s.mode = 2) → s.rem ≤ r →
      ∀ choices : List Bool, r + 2 ≤ choices.length →
        (gapPosNQM M₁ M₂ b).halted ((gapPosNQM M₁ M₂ b).replay w choices s) = true := by
  have hstep_branch : ∀ (s : GapPosState) (bit : Bool), (s.mode = 1 ∨ s.mode = 2) →
      let u := (gapPosNQM M₁ M₂ b).step w s bit
      4 ≤ u.mode ∨ u.mode = 3 ∨ ((u.mode = 1 ∨ u.mode = 2) ∧ s.rem ≠ 0 ∧ u.rem = s.rem - 1) := by
    intro s bit hm
    rcases hm with hm | hm
    · rw [gapPosNQM_step_mode1 M₁ M₂ b w hm]
      rcases gapSimStep_mode M₁ b 4 s.radix1 s _ bit with h | h | ⟨hu, hr, hsub⟩
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨Or.inl (hu.trans hm), hr, hsub⟩)
    · rw [gapPosNQM_step_mode2 M₁ M₂ b w hm]
      rcases gapSimStep_mode M₂ b 5 s.radix2 s _ bit with h | h | ⟨hu, hr, hsub⟩
      · exact Or.inl (by rw [h]; omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨Or.inr (hu.trans hm), hr, hsub⟩)
  intro r
  induction r with
  | zero =>
    intro s hm hr choices hlen
    cases choices with
    | nil => simp at hlen
    | cons bit rest =>
      rw [NondeterministicQueryMachine.replay_cons]
      have h1 : 1 ≤ rest.length := by
        simp only [List.length_cons] at hlen
        omega
      rcases hstep_branch s bit hm with h4 | h3 | ⟨_, hr0, _⟩
      · have hh : (gapPosNQM M₁ M₂ b).halted ((gapPosNQM M₁ M₂ b).step w s bit) = true :=
          decide_eq_true h4
        rw [NondeterministicQueryMachine.replay_of_halted _ _ hh]
        exact hh
      · exact gapPosNQM_halts_mode3 M₁ M₂ b w _ h3 rest h1
      · omega
  | succ r ih =>
    intro s hm hr choices hlen
    cases choices with
    | nil => simp at hlen
    | cons bit rest =>
      rw [NondeterministicQueryMachine.replay_cons]
      have hrest : r + 2 ≤ rest.length := by
        simp only [List.length_cons] at hlen
        omega
      rcases hstep_branch s bit hm with h4 | h3 | ⟨hm', _, hrem'⟩
      · have hh : (gapPosNQM M₁ M₂ b).halted ((gapPosNQM M₁ M₂ b).step w s bit) = true :=
          decide_eq_true h4
        rw [NondeterministicQueryMachine.replay_of_halted _ _ hh]
        exact hh
      · exact gapPosNQM_halts_mode3 M₁ M₂ b w _ h3 rest (by omega)
      · exact ih _ hm' (by omega) rest hrest

private def GapPosInv (k₁ k₂ b : ℕ) (s t : GapPosState) : Prop :=
  t.radix1 = s.radix1 ∧ t.radix2 = s.radix2 ∧ t.len = s.len ∧ t.mode ≤ 5 ∧
    t.id < max (vertexBound (k := k₁) s.radix1) (vertexBound (k := k₂) s.radix2) ∧
    t.rem ≤ s.rem ∧ t.sub ≤ b ∧ t.acc < 2 ^ t.sub

private theorem gapPosNQM_step_inv {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) (b : ℕ) (w : List Bool)
    (s : GapPosState) (hB1 : 0 < s.radix1) (hB2 : 0 < s.radix2)
    (hs1 : startID M₁.toNTM s.radix1 < vertexBound (k := k₁) s.radix1)
    (hs2 : startID M₂.toNTM s.radix2 < vertexBound (k := k₂) s.radix2)
    {t : GapPosState} (ht : GapPosInv k₁ k₂ b s t) (bit : Bool) :
    GapPosInv k₁ k₂ b s ((gapPosNQM M₁ M₂ b).step w t bit) := by
  obtain ⟨hr1, hr2, hlen, hmt, hidt, hremt, hsubt, hacct⟩ := ht
  by_cases h4 : 4 ≤ t.mode
  · rw [NondeterministicQueryMachine.step_of_halted _ _ (decide_eq_true h4)]
    exact ⟨hr1, hr2, hlen, hmt, hidt, hremt, hsubt, hacct⟩
  · by_cases hm0 : t.mode = 0
    · have hst : (gapPosNQM M₁ M₂ b).step w t bit =
          if bit then { t with mode := 2, id := startID M₂.toNTM t.radix2, sub := 0, acc := 0 }
          else { t with mode := 1, id := startID M₁.toNTM t.radix1, sub := 0, acc := 0 } := by
        simp [NondeterministicQueryMachine.step, gapPosNQM, hm0]
      rw [hst]
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hr1, hr2, hlen, by simp,
          lt_of_lt_of_le (hr1 ▸ hs1) (le_max_left _ _), hremt, Nat.zero_le b, by simp⟩
      · simp only [↓reduceIte]
        exact ⟨hr1, hr2, hlen, by simp,
          lt_of_lt_of_le (hr2 ▸ hs2) (le_max_right _ _), hremt, Nat.zero_le b, by simp⟩
    · have hsim {k : ℕ} {S : Type} [Fintype S] (M : MultiTapeCTM k Bool S)
          (doneMode : ℕ) (hdone : doneMode ≤ 5) (rB : ℕ) (hB : 0 < rB)
          (hvb : vertexBound (k := k) rB ≤
            max (vertexBound (k := k₁) s.radix1) (vertexBound (k := k₂) s.radix2)) :
          GapPosInv k₁ k₂ b s
            (gapSimStep M b doneMode rB t w[queryIndex (k := k) rB t.id]? bit) := by
        obtain ⟨u1, u2, u3, urem, umode, uid, usub, uacc⟩ :=
          gapSimStep_cases M b doneMode rB hB t _ bit hsubt hacct
        refine ⟨u1.trans hr1, u2.trans hr2, u3.trans hlen, ?_, ?_, urem.trans hremt, usub, uacc⟩
        · rcases umode with h | h | ⟨h, _, _⟩ <;> omega
        · rcases uid with h | h
          · rw [h]
            exact hidt
          · exact lt_of_lt_of_le h hvb
      by_cases hm1 : t.mode = 1
      · rw [gapPosNQM_step_mode1 M₁ M₂ b w hm1]
        exact hsim M₁ 4 (by decide) t.radix1 (hr1 ▸ hB1) (hr1 ▸ le_max_left _ _)
      · by_cases hm2 : t.mode = 2
        · rw [gapPosNQM_step_mode2 M₁ M₂ b w hm2]
          exact hsim M₂ 5 (by decide) t.radix2 (hr2 ▸ hB2) (hr2 ▸ le_max_right _ _)
        · have hm3 : t.mode = 3 := by omega
          have hst : (gapPosNQM M₁ M₂ b).step w t bit =
              if bit then { t with mode := 4 } else { t with mode := 5 } := by
            simp [NondeterministicQueryMachine.step, gapPosNQM, hm3]
          rw [hst]
          cases bit
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨hr1, hr2, hlen, by simp, hidt, hremt, hsubt, hacct⟩
          · simp only [↓reduceIte]
            exact ⟨hr1, hr2, hlen, by simp, hidt, hremt, hsubt, hacct⟩

private theorem gapPosNQM_inv {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) (b : ℕ) (w : List Bool)
    (s : GapPosState) (hB1 : 0 < s.radix1) (hB2 : 0 < s.radix2)
    (hs1 : startID M₁.toNTM s.radix1 < vertexBound (k := k₁) s.radix1)
    (hs2 : startID M₂.toNTM s.radix2 < vertexBound (k := k₂) s.radix2)
    (hm : s.mode ≤ 5)
    (hid : s.id < max (vertexBound (k := k₁) s.radix1) (vertexBound (k := k₂) s.radix2))
    (hsub : s.sub ≤ b) (hacc : s.acc < 2 ^ s.sub) (choices : List Bool) :
    let t := (gapPosNQM M₁ M₂ b).replay w choices s
    t.mode ≤ 5 ∧ t.radix1 = s.radix1 ∧ t.radix2 = s.radix2 ∧ t.len = s.len ∧
      t.id < max (vertexBound (k := k₁) s.radix1) (vertexBound (k := k₂) s.radix2) ∧
      t.rem ≤ s.rem ∧ t.sub ≤ b ∧ t.acc < 2 ^ b := by
  have hrep : ∀ (l : List Bool) (t : GapPosState), GapPosInv k₁ k₂ b s t →
      GapPosInv k₁ k₂ b s ((gapPosNQM M₁ M₂ b).replay w l t) := by
    intro l
    induction l with
    | nil => exact fun _ ht => ht
    | cons bit rest ih =>
      exact fun t ht => ih _ (gapPosNQM_step_inv M₁ M₂ b w s hB1 hB2 hs1 hs2 ht bit)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    hrep choices s ⟨rfl, rfl, rfl, hm, hid, le_rfl, hsub, hacc⟩
  exact ⟨h4, h1, h2, h3, h5, h6, h7, lt_of_lt_of_le h8 (Nat.pow_le_pow_right two_pos h7)⟩

private theorem nqmProb_mode3 {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) (b : ℕ) (w : List Bool)
    (s : GapPosState) (hm : s.mode = 3) (fuel : ℕ) :
    nqmProb (gapPosNQM M₁ M₂ b) w s (fuel + 1) = 1 / 2 := by
  have hfalse : (gapPosNQM M₁ M₂ b).step w s false = { s with mode := 5 } := by
    simp [NondeterministicQueryMachine.step, gapPosNQM, hm]
  have htrue : (gapPosNQM M₁ M₂ b).step w s true = { s with mode := 4 } := by
    simp [NondeterministicQueryMachine.step, gapPosNQM, hm]
  rw [nqmProb, ite_eq_right (by simp [gapPosNQM, hm]), hfalse, htrue,
    nqmProb_of_halted _ _ (by simp [gapPosNQM]),
    nqmProb_of_halted _ _ (by simp [gapPosNQM])]
  norm_num [gapPosNQM]

/-- Bias for an already-halted configuration `v` over `r` remaining coin flips. -/
private theorem nqmBias_halted {k : ℕ} {State : Type} [Fintype State]
    (Q : NondeterministicQueryMachine GapPosState)
    (M : MultiTapeCTM k Bool State) (b c doneMode mode : ℕ) (sgn : ℚ) (w : List Bool)
    (hreadB : GapPosState → ℕ)
    (hB_const : ∀ s, s.mode = mode → ∀ bit, hreadB (Q.step w s bit) = hreadB s)
    (hstep_mode : ∀ s bit, s.mode = mode →
      Q.halted s = false ∧
      Q.step w s bit = gapSimStep M b doneMode (hreadB s) s
        w[queryIndex (k := k) (hreadB s) s.id]? bit)
    (hmode3 : ∀ s fuel, s.mode = 3 → nqmProb Q w s (fuel + 1) = 1 / 2)
    (hdone : ∀ s fuel, s.mode = doneMode → 2 * nqmProb Q w s fuel - 1 = sgn) :
    ∀ (r : ℕ) (s : GapPosState) (v : FiniteCfg k Bool State),
      Fits (radix (radixExponent State c) w.length) (registers v) → v.input = w → v.state = none →
      s.mode = mode → hreadB s = radix (radixExponent State c) w.length → s.len = w.length →
      s.id = vertexID (radix (radixExponent State c) w.length) v → s.rem = r →
      ∀ fuel, r + 2 ≤ fuel →
        2 * nqmProb Q w s fuel - 1 = if v.output = [true] then sgn / (2 : ℚ) ^ r else 0 := by
  set B := radix (radixExponent State c) w.length
  have hbad_eq : ∀ (s : GapPosState) (v : FiniteCfg k Bool State),
      Fits B (registers v) → v.input = w → v.state = none → s.len = w.length →
      s.id = vertexID B v →
      bad (k := k) (State := State) B s.len s.id = decide (v.output = [true]) := by
    intro s v hfit hvin hvst hlen hid
    rw [hlen, hid, Bool.eq_iff_iff, decide_eq_true_eq]
    have hb := bad_vertexID (k := k) hfit
    rw [hvin] at hb
    simpa only [hvst, true_and] using hb
  intro r
  induction r with
  | zero =>
    intro s v hfit hvin hvst hm hB hlen hid hrem fuel hfuel
    obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
    have h0 := hstep_mode s false hm
    have h1 := hstep_mode s true hm
    rw [show fuel' + 2 = (fuel' + 1) + 1 by omega, nqmProb,
      ite_eq_right (by rw [h0.1]; exact Bool.false_ne_true), h0.2, h1.2, hB]
    unfold gapSimStep
    rw [ite_eq_left hrem, ite_eq_left hrem, hbad_eq s v hfit hvin hvst hlen hid]
    by_cases hout : v.output = [true]
    · simp only [hout, decide_true, ↓reduceIte, pow_zero, div_one]
      have hd := hdone { s with mode := doneMode } (fuel' + 1) rfl
      linarith
    · simp only [hout, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hmode3 _ fuel' rfl]
      norm_num
  | succ r ih =>
    intro s v hfit hvin hvst hm hB hlen hid hrem fuel hfuel
    obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    have h0 := hstep_mode s false hm
    have h1 := hstep_mode s true hm
    have hctrl : readRegisters (k := k) B s.id .control = stateCode (none : Option State) := by
      rw [hid, readRegisters_vertexID hfit]
      simp [registers, hvst]
    have hrem_ne : s.rem ≠ 0 := by omega
    have hrem_sub : s.rem - 1 = r := by omega
    have hbad := hbad_eq s v hfit hvin hvst hlen hid
    rw [nqmProb, ite_eq_right (by rw [h0.1]; exact Bool.false_ne_true), h0.2, h1.2, hB]
    unfold gapSimStep
    rw [ite_eq_right hrem_ne, ite_eq_right hrem_ne, ite_eq_left hctrl, ite_eq_left hctrl, hbad]
    simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, hrem_sub]
    obtain ⟨fuel'', hfeq⟩ : ∃ f'', fuel' = f'' + 1 := ⟨fuel' - 1, by omega⟩
    have hright : nqmProb Q w { s with mode := 3 } fuel' = 1 / 2 := by
      rw [hfeq]
      exact hmode3 _ fuel'' rfl
    by_cases hout : v.output = [true]
    · simp only [hout, decide_true, ↓reduceIte]
      have hB' : hreadB { s with rem := r } = B := by
        have := hB_const s hm false
        rw [h0.2, hB] at this
        unfold gapSimStep at this
        rw [ite_eq_right hrem_ne, ite_eq_left hctrl, hbad] at this
        simpa only [hout, decide_true, Bool.not_false, Bool.and_true, ↓reduceIte, hrem_sub]
          using this
      have hleft := ih { s with rem := r } v hfit hvin hvst hm hB' hlen hid rfl fuel' (by omega)
      simp only [hout, ↓reduceIte] at hleft
      rw [hright, pow_succ']
      have hne : (2 : ℚ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
      field_simp [hne] at hleft ⊢
      linarith
    · simp only [hout, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hright]
      norm_num

/-- Out-of-bounds branch transitions of `branchTM` land in a fitting rejecting halted view. -/
private theorem branchTM_reject_fits {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State}
    (hfit : Fits (radix (radixExponent State c) w.length) (registers v)) (hvin : v.input = w)
    {q : State} (hvst : v.state = some q) {idx : ℕ}
    (hnone : (M.tr q v.inputSymbol v.workTapeSymbols Empty.elim)[idx]? = none) :
    let B := radix (radixExponent State c) w.length
    let rejAct : Turing.Action k Bool State :=
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some false, state := none }
    let v' := (v.step rejAct).summarizeOutput
    Fits B (registers v') ∧ v'.output ≠ [true] ∧
      branchSuccID M B w.length (vertexID B v)
        w[queryIndex (k := k) B (vertexID B v)]? idx = vertexID B v' := by
  set B := radix (radixExponent State c) w.length
  let rejAct : Turing.Action k Bool State :=
    { inputTape := 0, workTapes := fun _ => (none, 0), output := some false, state := none }
  let v' := (v.step rejAct).summarizeOutput
  have hfit' : Fits B (registers v') := by
    rw [registers_step]
    intro reg
    have hD2 : 2 ≤ radixExponent State c := by
      simp only [radixExponent]
      omega
    have h3B : 3 < B := calc
      3 < 2 ^ 2 := by omega
      _ ≤ (w.length + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ B := Nat.pow_le_pow_right (by omega) hD2
    have hcB : Fintype.card (Option State) < B :=
      Nat.lt_of_succ_lt (card_succ_lt_radix c w.length)
    cases reg with
    | inputPos => exact hfit .inputPos
    | control => exact (Fintype.equivFin (Option State) none).isLt.trans hcB
    | output =>
      have ho : outputStep (registers v .output) (some false) < 3 := by
        simp only [outputStep]
        split_ifs <;> omega
      exact ho.trans h3B
    | head i => exact hfit (.head i)
    | left i => exact hfit (.left i)
    | right i => exact hfit (.right i)
  have hbr_step : (branchTM M idx).toMultiTapeNTM.ViewStep v v' := by
    simp only [MultiTapeNTM.ViewStep, hvst]
    refine ⟨rejAct, ?_, rfl⟩
    rw [MultiTapeTM.tr_iff]
    simp only [branchTM, MultiTapeTM.tr_ofTr, branchAction, hnone, rejAct]
  have hsucc : branchSuccID M B w.length (vertexID B v)
      w[queryIndex (k := k) B (vertexID B v)]? idx = vertexID B v' := by
    have h := branchSuccID_vertexID M idx hfit hfit' hbr_step
    rwa [hvin] at h
  have hv'out : v'.output ≠ [true] := by
    have ho := congrArg (· .output) (registers_step v rejAct)
    change outputCode v'.output = outputStep (outputCode v.output) (some false) at ho
    intro heq
    rw [heq] at ho
    simp [outputCode, outputStep] at ho
  exact ⟨hfit', hv'out, hsucc⟩

/-- Leaf of the `b`-bit branch-selection tree inside `nqmBias_sim_eq`. -/
private theorem nqmBias_branch_leaf {k : ℕ} {State : Type} [Fintype State]
    (Q : NondeterministicQueryMachine GapPosState)
    (M : MultiTapeCTM k Bool State) (b c doneMode mode : ℕ) (sgn : ℚ) (w : List Bool)
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    (hreadB : GapPosState → ℕ)
    (hB_const : ∀ s, s.mode = mode → ∀ bit, hreadB (Q.step w s bit) = hreadB s)
    (hstep_mode : ∀ s bit, s.mode = mode →
      Q.halted s = false ∧
      Q.step w s bit = gapSimStep M b doneMode (hreadB s) s
        w[queryIndex (k := k) (hreadB s) s.id]? bit)
    (hmode3 : ∀ s fuel, s.mode = 3 → nqmProb Q w s (fuel + 1) = 1 / 2)
    (hdone : ∀ s fuel, s.mode = doneMode → 2 * nqmProb Q w s fuel - 1 = sgn)
    {steps : ℕ} {cfg : Cfg k Bool State w} {v : FiniteCfg k Bool State}
    (hrep : MultiTapeNTM.ViewRep v cfg)
    (hreach : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v)
    {q : State} (hst : cfg.state = some q)
    (ih : ∀ (cfg' : Cfg k Bool State w) (v' : FiniteCfg k Bool State),
      MultiTapeNTM.ViewRep v' cfg' →
      Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v' →
      ∀ (s : GapPosState),
        s.mode = mode → hreadB s = radix (radixExponent State c) w.length →
        s.len = w.length → s.id = vertexID (radix (radixExponent State c) w.length) v' →
        s.rem = b * steps → s.sub = 0 → s.acc = 0 →
        ∀ fuel, b * steps + 2 ≤ fuel →
          2 * nqmProb Q w s fuel - 1 =
            sgn * (M.acceptCount steps cfg' : ℚ) / (2 : ℚ) ^ (b * steps))
    {acc : ℕ} (hacc_lt : acc < 2 ^ (b - 1)) (hb : 1 ≤ b)
    {s' : GapPosState} (hm' : s'.mode = mode)
    (hB' : hreadB s' = radix (radixExponent State c) w.length)
    (hlen' : s'.len = w.length)
    (hid' : s'.id = vertexID (radix (radixExponent State c) w.length) v)
    (hrem' : s'.rem = 1 + b * steps) (hsub' : s'.sub = b - 1) (hacc' : s'.acc = acc)
    {f' : ℕ} (hf' : b * steps + 2 ≤ f') (bit : Bool) :
    (2 * nqmProb Q w (Q.step w s' bit) f' - 1) * (2 : ℚ) ^ (b * steps) =
      if hr : 2 * acc + bit.toNat < (M.actions cfg).length then
        sgn * (M.acceptCount steps (((M.actions cfg)[2 * acc + bit.toNat]'hr).apply cfg) : ℚ)
      else 0 := by
  set B := radix (radixExponent State c) w.length
  have hfit := fits_of_runsInSpace c hs hreach
  have hvin := input_of_reachable hreach
  have hvst : v.state = some q := hrep.state.trans hst
  have hctrl :
      readRegisters (k := k) B (vertexID B v) .control ≠ stateCode (none : Option State) := by
    rw [readRegisters_vertexID hfit]
    simp only [registers, hvst, ne_eq, stateCode_injective.eq_iff, reduceCtorEq, not_false_eq_true]
  have hstep_b := hstep_mode s' bit hm'
  have hB_next : hreadB (Q.step w s' bit) = B := (hB_const s' hm' bit).trans hB'
  have hidx_lt_pow : 2 * acc + bit.toNat < 2 ^ b := by
    have hbit_le : bit.toNat ≤ 1 := by cases bit <;> decide
    have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
    omega
  set idx := 2 * acc + bit.toNat
  have hstep_eq : Q.step w s' bit =
      { s' with
        id := branchSuccID M B w.length (vertexID B v)
          w[queryIndex (k := k) B (vertexID B v)]? idx
        rem := b * steps, sub := 0, acc := 0 } := by
    rw [hstep_b.2, hB']
    simp only [gapSimStep, show s'.rem ≠ 0 by omega, hlen', hid', ↓reduceIte, hctrl,
      show ¬ s'.sub + 1 < b by omega, hacc', show s'.rem - 1 = b * steps by omega]
    rw [branchSuccIDBound_eq M hidx_lt_pow]
  have hsym_eq := hrep.symbols
  have hlen_act : (M.tr q v.inputSymbol v.workTapeSymbols Empty.elim).length =
      (M.actions cfg).length := by
    simp only [MultiTapeCTM.actions, hst, List.length_map, hsym_eq.1, hsym_eq.2]
  rw [hstep_eq] at hB_next ⊢
  by_cases hlt : idx < (M.actions cfg).length
  · have hlt' : idx < (M.tr q v.inputSymbol v.workTapeSymbols Empty.elim).length := by omega
    let a0 := (M.tr q v.inputSymbol v.workTapeSymbols Empty.elim)[idx]'hlt'
    let act := MultiTapeMachine.Action.emptyOracleEquiv a0
    have hact_eq : (M.actions cfg)[idx]'hlt = act := by
      simp only [MultiTapeCTM.actions, hst, List.getElem_map, act, a0, hsym_eq.1, hsym_eq.2]
    let v' := (v.step act).summarizeOutput
    have hreach' : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v' :=
      hreach.tail (by
        simp only [MultiTapeNTM.ViewStep, hvst]
        refine ⟨act, ?_, rfl⟩
        simp only [MultiTapeCTM.toNTM, act, Equiv.symm_apply_apply]
        exact List.getElem_mem hlt')
    have hbr_step : (branchTM M idx).toMultiTapeNTM.ViewStep v v' := by
      simp only [MultiTapeNTM.ViewStep, hvst]
      refine ⟨act, ?_, rfl⟩
      rw [MultiTapeTM.tr_iff]
      simp only [branchTM, MultiTapeTM.tr_ofTr, branchAction, List.getElem?_eq_getElem hlt',
        act, a0]
    have hsucc_eq : branchSuccID M B w.length (vertexID B v)
        w[queryIndex (k := k) B (vertexID B v)]? idx = vertexID B v' := by
      have h := branchSuccID_vertexID M idx hfit (fits_of_runsInSpace c hs hreach') hbr_step
      rwa [hvin] at h
    have hih := ih (act.apply cfg) v' (hrep.step act) hreach'
      { s' with id := vertexID B v', rem := b * steps, sub := 0, acc := 0 }
      hm' (hsucc_eq ▸ hB_next) hlen' rfl rfl rfl rfl f' hf'
    have hne : (2 : ℚ) ^ (b * steps) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hsucc_eq, hih, dite_eq_left hlt, hact_eq]
    field_simp [hne]
  · obtain ⟨hfit', hv'out, hsucc_eq⟩ := branchTM_reject_fits M hfit hvin hvst (idx := idx)
      (List.getElem?_eq_none (by rw [hlen_act]; omega))
    have hbias := nqmBias_halted Q M b c doneMode mode sgn w hreadB hB_const hstep_mode
      hmode3 hdone (b * steps)
      { s' with id := vertexID B _, rem := b * steps, sub := 0, acc := 0 }
      _ hfit' hvin rfl hm' (hsucc_eq ▸ hB_next) hlen' rfl rfl f' hf'
    rw [hsucc_eq, hbias, ite_eq_right hv'out, dite_eq_right hlt, zero_mul]

/-- Binary-tree aggregation of `d` branch-selection coin flips inside `nqmBias_sim_eq`. -/
private theorem nqmBias_branch_tree {k : ℕ} {State : Type} [Fintype State]
    (Q : NondeterministicQueryMachine GapPosState)
    (M : MultiTapeCTM k Bool State) (b c doneMode mode : ℕ) (sgn : ℚ) (w : List Bool)
    (hb : 1 ≤ b) (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    (hreadB : GapPosState → ℕ)
    (hB_const : ∀ s, s.mode = mode → ∀ bit, hreadB (Q.step w s bit) = hreadB s)
    (hstep_mode : ∀ s bit, s.mode = mode →
      Q.halted s = false ∧
      Q.step w s bit = gapSimStep M b doneMode (hreadB s) s
        w[queryIndex (k := k) (hreadB s) s.id]? bit)
    (hmode3 : ∀ s fuel, s.mode = 3 → nqmProb Q w s (fuel + 1) = 1 / 2)
    (hdone : ∀ s fuel, s.mode = doneMode → 2 * nqmProb Q w s fuel - 1 = sgn)
    {steps : ℕ} {cfg : Cfg k Bool State w} {v : FiniteCfg k Bool State}
    (hrep : MultiTapeNTM.ViewRep v cfg)
    (hreach : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v)
    {q : State} (hst : cfg.state = some q)
    (ih : ∀ (cfg' : Cfg k Bool State w) (v' : FiniteCfg k Bool State),
      MultiTapeNTM.ViewRep v' cfg' →
      Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v' →
      ∀ (s : GapPosState),
        s.mode = mode → hreadB s = radix (radixExponent State c) w.length →
        s.len = w.length → s.id = vertexID (radix (radixExponent State c) w.length) v' →
        s.rem = b * steps → s.sub = 0 → s.acc = 0 →
        ∀ fuel, b * steps + 2 ≤ fuel →
          2 * nqmProb Q w s fuel - 1 =
            sgn * (M.acceptCount steps cfg' : ℚ) / (2 : ℚ) ^ (b * steps)) :
    ∀ (d : ℕ), 1 ≤ d → d ≤ b → ∀ (acc : ℕ), acc < 2 ^ (b - d) →
      ∀ (s' : GapPosState), s'.mode = mode → hreadB s' = radix (radixExponent State c) w.length →
      s'.len = w.length → s'.id = vertexID (radix (radixExponent State c) w.length) v →
      s'.rem = d + b * steps → s'.sub = b - d → s'.acc = acc →
      ∀ f, d + b * steps + 2 ≤ f →
        (2 * nqmProb Q w s' f - 1) * (2 : ℚ) ^ (d + b * steps) =
          ∑ r ∈ Finset.range (2 ^ d),
            if hr : acc * 2 ^ d + r < (M.actions cfg).length then
              sgn * (M.acceptCount steps (((M.actions cfg)[acc * 2 ^ d + r]'hr).apply cfg) : ℚ)
            else 0 := by
  set B := radix (radixExponent State c) w.length
  have hfit := fits_of_runsInSpace c hs hreach
  have hctrl :
      readRegisters (k := k) B (vertexID B v) .control ≠ stateCode (none : Option State) := by
    rw [readRegisters_vertexID hfit]
    simp only [registers, hrep.state.trans hst, ne_eq, stateCode_injective.eq_iff, reduceCtorEq,
      not_false_eq_true]
  intro d
  induction d with
  | zero => intro hd_pos; omega
  | succ d ihd =>
    intro _ hd acc hacc_lt s' hm' hB' hlen' hid' hrem' hsub' hacc' f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have h0 := hstep_mode s' false hm'
    rw [nqmProb, ite_eq_right (by rw [h0.1]; exact Bool.false_ne_true)]
    have hbit_bias (bit : Bool) :
        (2 * nqmProb Q w (Q.step w s' bit) f' - 1) * (2 : ℚ) ^ (d + b * steps) =
          ∑ r ∈ Finset.range (2 ^ d),
            if hr : (2 * acc + bit.toNat) * 2 ^ d + r < (M.actions cfg).length then
              sgn * (M.acceptCount steps
                (((M.actions cfg)[(2 * acc + bit.toNat) * 2 ^ d + r]'hr).apply cfg) : ℚ)
            else 0 := by
      by_cases hd0 : d = 0
      · subst hd0
        simpa only [zero_add, pow_zero, Finset.range_one, Finset.sum_singleton, mul_one,
          add_zero] using
          nqmBias_branch_leaf Q M b c doneMode mode sgn w hs hreadB hB_const hstep_mode hmode3
            hdone hrep hreach hst ih (by simpa only [zero_add] using hacc_lt) hb hm' hB' hlen'
            hid' (by omega) (by omega) hacc' (by omega) bit
      · have hB_next : hreadB (Q.step w s' bit) = B := (hB_const s' hm' bit).trans hB'
        have hstep_eq : Q.step w s' bit =
            { s' with rem := d + b * steps, sub := b - d, acc := 2 * acc + bit.toNat } := by
          rw [(hstep_mode s' bit hm').2, hB']
          unfold gapSimStep
          rw [ite_eq_right (by omega : s'.rem ≠ 0), ite_eq_right (hid' ▸ hctrl)]
          dsimp only
          rw [ite_eq_left (by omega : s'.sub + 1 < b),
            show s'.rem - 1 = d + b * steps by omega,
            show s'.sub + 1 = b - d by omega, hacc']
        have hacc_next : 2 * acc + bit.toNat < 2 ^ (b - d) := by
          have hbit_le : bit.toNat ≤ 1 := by cases bit <;> decide
          have hpow : 2 ^ (b - d) = 2 * 2 ^ (b - (d + 1)) := by
            conv_lhs => rw [show b - d = b - (d + 1) + 1 by omega, pow_succ']
          omega
        rw [hstep_eq] at hB_next ⊢
        exact ihd (by omega) (by omega) (2 * acc + bit.toNat) hacc_next
          { s' with rem := d + b * steps, sub := b - d, acc := 2 * acc + bit.toNat }
          hm' hB_next hlen' hid' rfl rfl rfl f' (by omega)
    have hcomb :
        (2 * ((nqmProb Q w (Q.step w s' false) f' +
          nqmProb Q w (Q.step w s' true) f') / 2) - 1) * (2 : ℚ) ^ (d + 1 + b * steps) =
        (2 * nqmProb Q w (Q.step w s' false) f' - 1) * (2 : ℚ) ^ (d + b * steps) +
          (2 * nqmProb Q w (Q.step w s' true) f' - 1) * (2 : ℚ) ^ (d + b * steps) := by
      rw [show d + 1 + b * steps = (d + b * steps) + 1 by omega, pow_succ']
      ring
    rw [hcomb, hbit_bias false, hbit_bias true, pow_succ', show 2 * 2 ^ d = 2 ^ d + 2 ^ d by ring,
      Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      have heq : (2 * acc + Bool.toNat false) * 2 ^ d + r = acc * (2 ^ d + 2 ^ d) + r := by
        simp; ring
      simp only [heq]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have heq : (2 * acc + Bool.toNat true) * 2 ^ d + r = acc * (2 ^ d + 2 ^ d) + (2 ^ d + r) := by
        simp; ring
      simp only [heq]

/-- Bias `2 * nqmProb - 1` for a single simulated `MultiTapeCTM` inside `gapPosNQM`:
for mode `1` (`sgn = 1`), bias equals `+M.acceptCount steps c / 2 ^ (b * steps)`;
for mode `2` (`sgn = -1`), bias equals `-M.acceptCount steps c / 2 ^ (b * steps)`. -/
private theorem nqmBias_sim_eq {k : ℕ} {State : Type} [Fintype State]
    (Q : NondeterministicQueryMachine GapPosState)
    (M : MultiTapeCTM k Bool State) (b c doneMode mode : ℕ) (sgn : ℚ) (w : List Bool)
    (hb : 1 ≤ b)
    (hbound : ∀ q sym work, (M.tr q sym work Empty.elim).length ≤ 2 ^ b)
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    (hreadB : GapPosState → ℕ)
    (hB_const : ∀ s, s.mode = mode →
      ∀ bit, hreadB (Q.step w s bit) = hreadB s)
    (hstep_mode : ∀ s bit, s.mode = mode →
      Q.halted s = false ∧
      Q.step w s bit = gapSimStep M b doneMode (hreadB s) s
        w[queryIndex (k := k) (hreadB s) s.id]? bit)
    (hmode3 : ∀ s fuel, s.mode = 3 → nqmProb Q w s (fuel + 1) = 1 / 2)
    (hdone : ∀ s fuel, s.mode = doneMode → 2 * nqmProb Q w s fuel - 1 = sgn) :
    ∀ (steps : ℕ) (cfg : Cfg k Bool State w) (v : FiniteCfg k Bool State),
      MultiTapeNTM.ViewRep v cfg →
      Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v →
      ∀ (s : GapPosState),
      s.mode = mode → hreadB s = radix (radixExponent State c) w.length →
      s.len = w.length → s.id = vertexID (radix (radixExponent State c) w.length) v →
      s.rem = b * steps → s.sub = 0 → s.acc = 0 →
      ∀ fuel, b * steps + 2 ≤ fuel →
        2 * nqmProb Q w s fuel - 1 =
          sgn * (M.acceptCount steps cfg : ℚ) / (2 : ℚ) ^ (b * steps) := by
  set B := radix (radixExponent State c) w.length
  intro steps
  induction steps with
  | zero =>
    intro cfg v hrep hreach s hm hB hlen hid hrem _ _ fuel hfuel
    simp only [mul_zero, pow_zero, div_one] at hrem hfuel ⊢
    obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
    have h0 := hstep_mode s false hm
    have h1 := hstep_mode s true hm
    have hbad : bad (k := k) (State := State) B s.len s.id =
        decide (cfg.state = none ∧ cfg.output = [true]) := by
      rw [hlen, hid, Bool.eq_iff_iff, decide_eq_true_eq]
      have hb' := bad_vertexID (k := k) (fits_of_runsInSpace c hs hreach)
      rw [input_of_reachable hreach, hrep.state, hrep.output,
        MultiTapeNTM.outputClass_eq_true_iff] at hb'
      exact hb'
    rw [show fuel' + 2 = (fuel' + 1) + 1 by omega, nqmProb,
      ite_eq_right (by rw [h0.1]; exact Bool.false_ne_true), h0.2, h1.2, hB]
    unfold gapSimStep
    rw [ite_eq_left hrem, ite_eq_left hrem, hbad,
      MultiTapeCTM.acceptCount, ← MultiTapeCTM.countP_runList, MultiTapeCTM.runList_zero]
    by_cases ha : cfg.state = none ∧ cfg.output = [true]
    · simp only [ha, and_self, decide_true, ↓reduceIte, List.countP_singleton,
        Option.isNone_iff_eq_none, beq_iff_eq, Bool.and_eq_true, Nat.cast_one, mul_one]
      have hd := hdone { s with mode := doneMode } (fuel' + 1) rfl
      linarith
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, List.countP_singleton,
        Option.isNone_iff_eq_none, beq_iff_eq, Bool.and_eq_true, Nat.cast_zero, mul_zero]
      rw [hmode3 _ fuel' rfl]
      norm_num
  | succ steps ih =>
    intro cfg v hrep hreach s hm hB hlen hid hrem hsub hacc fuel hfuel
    cases hst : cfg.state with
    | none =>
      have hbias := nqmBias_halted Q M b c doneMode mode sgn w hreadB hB_const hstep_mode hmode3
        hdone (b * (steps + 1)) s v (fits_of_runsInSpace c hs hreach) (input_of_reachable hreach)
        (hrep.state.trans hst) hm hB hlen hid hrem fuel hfuel
      rw [MultiTapeCTM.acceptCount, ← MultiTapeCTM.countP_runList,
        MultiTapeCTM.runList_halted M hst, hbias]
      have hout_iff : v.output = [true] ↔ cfg.output = [true] := by
        rw [hrep.output, MultiTapeNTM.outputClass_eq_true_iff]
      by_cases ho : cfg.output = [true]
      · have hvo : v.output = [true] := hout_iff.mpr ho
        simp [hst, ho, hvo]
      · have hvo : v.output ≠ [true] := fun h => ho (hout_iff.mp h)
        simp [hst, ho, hvo]
    | some q =>
      have hroot := nqmBias_branch_tree Q M b c doneMode mode sgn w hb hs hreadB hB_const
        hstep_mode hmode3 hdone hrep hreach hst ih b hb le_rfl 0 (by simp) s hm hB hlen hid
        (by rw [hrem]; ring) (by rw [hsub, Nat.sub_self]) hacc fuel
        (by rw [show b + b * steps = b * (steps + 1) by ring]; exact hfuel)
      simp only [zero_mul, zero_add] at hroot
      have hlen_le : (M.actions cfg).length ≤ 2 ^ b := by
        simp only [MultiTapeCTM.actions, hst, List.length_map]
        exact hbound q cfg.inputSymbol cfg.workTapeSymbols
      rw [show 2 ^ b = (M.actions cfg).length + (2 ^ b - (M.actions cfg).length) by omega,
        Finset.sum_range_add] at hroot
      have htail : ∑ x ∈ Finset.range (2 ^ b - (M.actions cfg).length),
          (if hr : (M.actions cfg).length + x < (M.actions cfg).length then
            sgn * (M.acceptCount steps
              (((M.actions cfg)[(M.actions cfg).length + x]'hr).apply cfg) : ℚ)
          else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => dite_eq_right (by omega)
      rw [htail, add_zero] at hroot
      have hsum_eq : (∑ r ∈ Finset.range (M.actions cfg).length,
          if hr : r < (M.actions cfg).length then
            sgn * (M.acceptCount steps (((M.actions cfg)[r]'hr).apply cfg) : ℚ)
          else 0) = sgn * (M.acceptCount (steps + 1) cfg : ℚ) := by
        rw [MultiTapeCTM.acceptCount, MultiTapeCTM.branchCount_succ _ _ cfg steps q hst,
          Nat.cast_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [i.isLt, ↓reduceDIte]
        rfl
      rw [hsum_eq, show b + b * steps = b * (steps + 1) by ring] at hroot
      exact (eq_div_iff (pow_ne_zero _ (by norm_num))).mpr hroot

/-- Pointwise transition-list width bound from `MultiTapeCTM.exists_branchWidth`. -/
private theorem tr_length_le_of_branchWidth {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) {b₀ b : ℕ} (hb : b₀ ≤ b)
    (hbw : ∀ w (cfg : Cfg k Bool State w), (M.actions cfg).length ≤ 2 ^ b₀)
    (q : State) (sym : Option Bool) (work : Fin k → Option Bool) :
    (M.tr q sym work Empty.elim).length ≤ 2 ^ b := by
  have hpow := Nat.pow_le_pow_right two_pos hb
  cases sym with
  | none =>
    let cfg : Cfg k Bool State [] :=
      { state := some q, inputPos := 0, workTapes := fun i z => if z = 0 then work i else none,
        workTapePos := fun _ => 0, output := [] }
    have hact := hbw [] cfg
    have hw : cfg.workTapeSymbols = work := funext fun i => by simp [Cfg.workTapeSymbols, cfg]
    simp only [MultiTapeCTM.actions, cfg, List.length_map, show cfg.inputSymbol = none from rfl,
      hw] at hact
    exact hact.trans hpow
  | some x =>
    let cfg : Cfg k Bool State [x] :=
      { state := some q, inputPos := ⟨1, by simp⟩,
        workTapes := fun i z => if z = 0 then work i else none,
        workTapePos := fun _ => 0, output := [] }
    have hact := hbw [x] cfg
    have hw : cfg.workTapeSymbols = work := funext fun i => by simp [Cfg.workTapeSymbols, cfg]
    simp only [MultiTapeCTM.actions, cfg, List.length_map, show cfg.inputSymbol = some x from rfl,
      hw] at hact
    exact hact.trans hpow

/-- A logspace counting machine's `acceptCount` is stabilized by any polynomial clock `d ≥ d₀`. -/
private theorem acceptCount_polyClock_eq {k : ℕ} {State : Type} [Finite State]
    (M : MultiTapeCTM k Bool State) {enc : α ↪ List Bool} {f : α → ℕ} {c : ℕ}
    (hM : M.CountsInSpace enc f fun a => c * (Nat.log2 (enc a).length + 1)) :
    ∃ d₀ : ℕ, ∀ d, d₀ ≤ d → ∀ a,
      M.acceptCount (polyClock d (enc a).length) (Cfg.init M.initial (enc a)) = f a := by
  have hhalts_of_runs : ∀ {w : List Bool} {T : ℕ} {c : Cfg k Bool State w} {t : ℕ},
      M.HaltsWithin t c →
      (∀ p : M.toNTM.RunPath w, p.head = c → T ≤ p.length → p.last.Halted) →
      M.HaltsWithin T c := by
    intro w T
    induction T with
    | zero =>
      intro c _ _ hrun
      exact MultiTapeCTM.HaltsWithin.halt (hrun (RelSeries.singleton _ c) rfl le_rfl)
    | succ T ih =>
      intro c t hh hrun
      cases hh with
      | halt hs => exact MultiTapeCTM.HaltsWithin.halt hs
      | @step t' c hne hnext =>
        cases hcs : c.state with
        | none => exact MultiTapeCTM.HaltsWithin.halt hcs
        | some q =>
          refine MultiTapeCTM.HaltsWithin.step hne fun idx => ih (hnext idx) fun p hp hlen => ?_
          have hstep : M.toNTM.Step c (((M.actions c)[idx]).apply c) := by
            simp only [MultiTapeNTM.Step, hcs]
            refine ⟨(M.actions c)[idx], ?_, rfl⟩
            have hmem : (M.actions c)[idx] ∈ M.actions c := List.getElem_mem idx.isLt
            simp only [MultiTapeCTM.actions, hcs, List.mem_map] at hmem
            obtain ⟨a0, ha0, hact⟩ := hmem
            have hact' : (M.actions c)[idx] = MultiTapeMachine.Action.emptyOracleEquiv a0 := by
              simpa only [MultiTapeCTM.actions, hcs] using hact.symm
            change MultiTapeMachine.Action.emptyOracleEquiv.symm ((M.actions c)[idx]) ∈ _
            rw [hact', Equiv.symm_apply_apply]
            exact ha0
          simpa using hrun (p.cons c (hp ▸ hstep)) rfl (by simp only [RelSeries.cons_length]; omega)
  obtain ⟨d₀, hd₀⟩ := M.toNTM.exists_runsInTime_polynomial_of_runsInSpace_log c
  refine ⟨d₀, fun d hd a => ?_⟩
  obtain ⟨hs, t, hh, hc⟩ := hM a
  have hpoly : M.toNTM.RunsInTime (enc a) (polyClock d (enc a).length) :=
    (hd₀ hs fun p hp => hh.paths_halted p.toRunPath p.head_eq hp).mono
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hd))
  have hhT := hhalts_of_runs hh fun p hp hlen => hpoly ⟨p, hp⟩ hlen
  have heq : M.acceptCount (polyClock d (enc a).length) (Cfg.init M.initial (enc a)) =
      M.acceptCount t (Cfg.init M.initial (enc a)) := by
    rcases le_total t (polyClock d (enc a).length) with hle | hle
    · exact hh.branchCount_eq hle _
    · exact (hhT.branchCount_eq hle _).symm
  exact heq.trans hc.symm

/-- Encoded state length bound for `gapPosNQM`. -/
private theorem gapPosNQM_enc_length_le {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    (enc : α ↪ List Bool) (b c₁ c₂ d : ℕ) :
    ∃ K, ∀ a choices,
      let n := (enc a).length
      let s₀ : GapPosState :=
        ⟨0, radix (radixExponent S₁ c₁) n, radix (radixExponent S₂ c₂) n, n, 0,
          b * polyClock d n, 0, 0⟩
      (encGapPosState (((gapPosNQM M₁ M₂ b).withInit s₀).run (enc a) choices)).length ≤
        K * (Nat.log2 n + 1) := by
  set D₁ := radixExponent S₁ c₁
  set D₂ := radixExponent S₂ c₂
  set E₁ := D₁ * Fintype.card (Register k₁)
  set E₂ := D₂ * Fintype.card (Register k₂)
  set E := max E₁ E₂
  refine ⟨32 * (D₁ + D₂ + E + 2 * d + b + 12), fun a choices => ?_⟩
  set n := (enc a).length
  set B₁ := radix D₁ n
  set B₂ := radix D₂ n
  let s₀ : GapPosState := ⟨0, B₁, B₂, n, 0, b * polyClock d n, 0, 0⟩
  obtain ⟨hm, hr1, hr2, hln, hid, hrem, hsub, hacc⟩ :=
    gapPosNQM_inv M₁ M₂ b (enc a) s₀ (radix_pos D₁ n) (radix_pos D₂ n)
      (startID_lt (card_succ_lt_radix c₁ n)) (startID_lt (card_succ_lt_radix c₂ n))
      (by simp [s₀]) (lt_of_lt_of_le (pow_pos (radix_pos D₁ n) _) (le_max_left _ _))
      (Nat.zero_le b) (by simp [s₀]) choices
  set u := (gapPosNQM M₁ M₂ b).replay (enc a) choices s₀
  change (encGapPosState u).length ≤ _
  have hmlen : (encNat u.mode).length ≤ 4 :=
    length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hm (by decide))
  have hr1len : (encNat B₁).length ≤ (D₁ + 1) * (Nat.log2 n + 2) :=
    length_encNat_le_of_le_pow_add_two le_rfl
  have hr2len : (encNat B₂).length ≤ (D₂ + 1) * (Nat.log2 n + 2) :=
    length_encNat_le_of_le_pow_add_two le_rfl
  have hnlen : (encNat n).length ≤ 2 * (Nat.log2 n + 2) :=
    length_encNat_le_of_le_pow_add_two (d := 1) (by simp)
  have hidlen : (encNat u.id).length ≤ (E + 1) * (Nat.log2 n + 2) := by
    refine length_encNat_le_of_le_pow_add_two ?_
    rcases le_total (vertexBound (k := k₁) B₁) (vertexBound (k := k₂) B₂) with h12 | h21
    · rw [max_eq_right h12, vertexBound_eq_pow] at hid
      exact (le_of_lt hid).trans (Nat.pow_le_pow_right (by omega) (le_max_right E₁ E₂))
    · rw [max_eq_left h21, vertexBound_eq_pow] at hid
      exact (le_of_lt hid).trans (Nat.pow_le_pow_right (by omega) (le_max_left E₁ E₂))
  have hremlen : (encNat u.rem).length ≤ (b + 2 * d + 2) * (Nat.log2 n + 2) := by
    refine length_encNat_le_of_le_pow_add_two ?_
    have hb_le : b ≤ (n + 2) ^ b :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) b)
    calc u.rem ≤ b * polyClock d n := hrem
      _ ≤ (n + 2) ^ b * (n + 2) ^ (2 * d + 1) :=
        Nat.mul_le_mul hb_le (polyClock_le_pow_add_two d n)
      _ = (n + 2) ^ (b + 2 * d + 1) := by rw [← pow_add, Nat.add_assoc]
  have hsublen : (encNat u.sub).length ≤ b :=
    length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hsub Nat.lt_two_pow_self)
  have hacclen : (encNat u.acc).length ≤ b := length_encNat_le_of_lt_two_pow hacc
  have hr1' : u.radix1 = B₁ := hr1
  have hr2' : u.radix2 = B₂ := hr2
  have hln' : u.len = n := hln
  simp only [encGapPosState_apply, encGapPosStateFields, length_encProd, hr1', hr2', hln']
  have hlog2 : Nat.log2 n + 2 ≤ 2 * (Nat.log2 n + 1) := by omega
  nlinarith only [hmlen, hr1len, hr2len, hnlen, hidlen, hremlen, hsublen, hacclen, hlog2]

/-- Logspace routines for `gapPosNQM M₁ M₂ b`. -/
private theorem gapPosNQM_exists_routines {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    (enc : α ↪ List Bool) (b c₁ c₂ d : ℕ) :
    Nonempty (Routines (gapPosNQM M₁ M₂ b)
      (fun a =>
        let n := (enc a).length
        ⟨0, radix (radixExponent S₁ c₁) n, radix (radixExponent S₂ c₂) n, n, 0,
          b * polyClock d n, 0, 0⟩)
      enc (fun a => Nat.log2 (enc a).length + 1)) := by
  let Q := gapPosNQM M₁ M₂ b
  let start : α → GapPosState := fun a =>
    let n := (enc a).length
    ⟨0, radix (radixExponent S₁ c₁) n, radix (radixExponent S₂ c₂) n, n, 0,
      b * polyClock d n, 0, 0⟩
  have hidS := budget_id (enc := encGapPosState) (.refl _)
  have hquery : ComputableInSpace Q.query encGapPosState encNat
      fun s => (encGapPosState s).length := by
    simpa only [Q, gapPosNQM, decide_eq_true_eq] using
      budget_ite (budget_natEq (encGapPosState_mode_budget hidS) (budget_const 1))
        (queryIndex_budget (k := k₁) (encGapPosState_radix1_budget hidS)
          (encGapPosState_id_budget hidS))
        (queryIndex_budget (k := k₂) (encGapPosState_radix2_budget hidS)
          (encGapPosState_id_budget hidS))
  have hnext : ComputableInSpace Q.next (encProd encGapPosState encReadChoice) encGapPosState
      fun p => (encProd encGapPosState encReadChoice p).length := by
    have hp := budget_id (enc := encProd encGapPosState encReadChoice) (.refl _)
    have hs := fst' hp
    have hrc := snd' hp
    have hm := encGapPosState_mode_budget hs
    have hr1 := encGapPosState_radix1_budget hs
    have hr2 := encGapPosState_radix2_budget hs
    have hlen := encGapPosState_len_budget hs
    have hid := encGapPosState_id_budget hs
    have hrem := encGapPosState_rem_budget hs
    have hsub := encGapPosState_sub_budget hs
    have hacc := encGapPosState_acc_budget hs
    have hbr0 := budget_ite (snd' hrc)
      (encGapPosState_mk_budget (budget_const 2) hr1 hr2 hlen
        (startID_budget M₂.toNTM hr2) hrem (budget_const 0) (budget_const 0))
      (encGapPosState_mk_budget (budget_const 1) hr1 hr2 hlen
        (startID_budget M₁.toNTM hr1) hrem (budget_const 0) (budget_const 0))
    have hbr3 := budget_ite (snd' hrc)
      (encGapPosState_mk_budget (budget_const 4) hr1 hr2 hlen hid hrem hsub hacc)
      (encGapPosState_mk_budget (budget_const 5) hr1 hr2 hlen hid hrem hsub hacc)
    have hbr1 := gapSimStep_budget M₁ b 4 hr1 hs (fst' hrc) (snd' hrc)
    have hbr2 := gapSimStep_budget M₂ b 5 hr2 hs (fst' hrc) (snd' hrc)
    simpa only [Q, gapPosNQM, decide_eq_true_eq] using
      budget_ite (budget_natEq hm (budget_const 0)) hbr0
        (budget_ite (budget_natEq hm (budget_const 1)) hbr1
          (budget_ite (budget_natEq hm (budget_const 2)) hbr2
            (budget_ite (budget_natEq hm (budget_const 3)) hbr3 hs)))
  have hstart : ComputableInSpace start enc encGapPosState
      fun a => Nat.log2 (enc a).length + 1 := by
    have hlen := inputLength_inSpace enc
    have hrem := budget_natMul (budget_const b)
      (budget_natMul (budget_const 2)
        (budget_natPow (budget_natMul (budget_const 2) (budget_natAdd hlen (budget_const 1))) d))
    exact encGapPosState_mk_budget (budget_const 0) (radix_budget (radixExponent S₁ c₁) hlen)
      (radix_budget (radixExponent S₂ c₂) hlen) hlen (budget_const 0) hrem
      (budget_const 0) (budget_const 0)
  exact Q.exists_routines hquery hnext
    (budget_natLe (budget_const 4) (encGapPosState_mode_budget hidS))
    (budget_natEq (encGapPosState_mode_budget hidS) (budget_const 4))
    start (fun a => Nat.log2 (enc a).length + 1) (fun _ => le_rfl) hstart
    (gapPosNQM_enc_length_le M₁ M₂ enc b c₁ c₂ d)

/-- Root bias of `gapPosNQM` equals `(count₁ - count₂) / 2 ^ (b * T₀ + 1)`. -/
private theorem gapPosNQM_root_bias {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) (b c₁ c₂ T₀ : ℕ) (w : List Bool)
    (hb : 1 ≤ b)
    (hbound₁ : ∀ q sym work, (M₁.tr q sym work Empty.elim).length ≤ 2 ^ b)
    (hbound₂ : ∀ q sym work, (M₂.tr q sym work Empty.elim).length ≤ 2 ^ b)
    (hs₁ : M₁.toNTM.RunsInSpace w (c₁ * (Nat.log2 w.length + 1)))
    (hs₂ : M₂.toNTM.RunsInSpace w (c₂ * (Nat.log2 w.length + 1))) :
    let s₀ : GapPosState :=
      ⟨0, radix (radixExponent S₁ c₁) w.length, radix (radixExponent S₂ c₂) w.length, w.length,
        0, b * T₀, 0, 0⟩
    2 * nqmProb (gapPosNQM M₁ M₂ b) w s₀ (b * T₀ + 3) - 1 =
      ((M₁.acceptCount T₀ (Cfg.init M₁.initial w) : ℚ) -
        (M₂.acceptCount T₀ (Cfg.init M₂.initial w) : ℚ)) / (2 : ℚ) ^ (b * T₀ + 1) := by
  intro s₀
  let Q := gapPosNQM M₁ M₂ b
  have hstep0_false : Q.step w s₀ false =
      { s₀ with mode := 1, id := startID M₁.toNTM s₀.radix1, sub := 0, acc := 0 } := by
    simp [NondeterministicQueryMachine.step, Q, gapPosNQM, s₀]
  have hstep0_true : Q.step w s₀ true =
      { s₀ with mode := 2, id := startID M₂.toNTM s₀.radix2, sub := 0, acc := 0 } := by
    simp [NondeterministicQueryMachine.step, Q, gapPosNQM, s₀]
  have hbranch {k : ℕ} {S : Type} [Fintype S] (M : MultiTapeCTM k Bool S)
      (c doneMode mode : ℕ) (sgn : ℚ) (hreadB : GapPosState → ℕ)
      (hbound : ∀ q sym work, (M.tr q sym work Empty.elim).length ≤ 2 ^ b)
      (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
      (hB_const : ∀ s, s.mode = mode → ∀ bit, hreadB (Q.step w s bit) = hreadB s)
      (hstep : ∀ s bit, s.mode = mode →
        Q.step w s bit = gapSimStep M b doneMode (hreadB s) s
          w[queryIndex (k := k) (hreadB s) s.id]? bit)
      (hm_lt : mode < 4) (hdone : ∀ s fuel, s.mode = doneMode → 2 * nqmProb Q w s fuel - 1 = sgn)
      (hBs₀ : hreadB s₀ = radix (radixExponent S c) w.length)
      (hB_upd : hreadB
        { s₀ with mode := mode, id := startID M.toNTM (hreadB s₀), sub := 0, acc := 0 } =
        hreadB s₀) :
      2 * nqmProb Q w
        { s₀ with mode := mode, id := startID M.toNTM (hreadB s₀), sub := 0, acc := 0 }
        (b * T₀ + 2) - 1 =
        sgn * (M.acceptCount T₀ (Cfg.init M.initial w) : ℚ) / (2 : ℚ) ^ (b * T₀) :=
    nqmBias_sim_eq Q M b c doneMode mode sgn w hb hbound hs hreadB hB_const
      (fun s bit hm => ⟨by simp [Q, gapPosNQM, hm]; omega, hstep s bit hm⟩)
      (fun s fuel hm3 => nqmProb_mode3 M₁ M₂ b w s hm3 fuel) hdone T₀
      (Cfg.init M.initial w) (M.toNTM.initView w) (MultiTapeNTM.viewRep_init w) .refl
      { s₀ with mode := mode, id := startID M.toNTM (hreadB s₀), sub := 0, acc := 0 }
      rfl (hB_upd.trans hBs₀) rfl (hBs₀ ▸ (vertexID_init M.toNTM (hreadB s₀) w).symm) rfl rfl rfl
      (b * T₀ + 2) le_rfl
  have hbias₁ := hbranch M₁ c₁ 4 1 1 (fun s => s.radix1) hbound₁ hs₁
    (fun s hm bit => by
      rw [gapPosNQM_step_mode1 M₁ M₂ b w hm bit]
      exact (gapSimStep_radix M₁ b 4 s.radix1 s _ bit).1)
    (fun s bit hm => gapPosNQM_step_mode1 M₁ M₂ b w hm bit) (by decide)
    (fun s fuel hm4 => by
      rw [nqmProb_of_halted Q w (by simp [Q, gapPosNQM, hm4])]
      norm_num [Q, gapPosNQM, hm4]) rfl rfl
  have hbias₂ := hbranch M₂ c₂ 5 2 (-1) (fun s => s.radix2) hbound₂ hs₂
    (fun s hm bit => by
      rw [gapPosNQM_step_mode2 M₁ M₂ b w hm bit]
      exact (gapSimStep_radix M₂ b 5 s.radix2 s _ bit).2)
    (fun s bit hm => gapPosNQM_step_mode2 M₁ M₂ b w hm bit) (by decide)
    (fun s fuel hm5 => by
      rw [nqmProb_of_halted Q w (by simp [Q, gapPosNQM, hm5])]
      norm_num [Q, gapPosNQM, hm5]) rfl rfl
  rw [show b * T₀ + 3 = (b * T₀ + 2) + 1 by omega, nqmProb,
    ite_eq_right (by simp [gapPosNQM, s₀]), hstep0_false, hstep0_true, pow_succ']
  have hne : (2 : ℚ) ^ (b * T₀) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hne] at hbias₁ hbias₂ ⊢
  linarith

/-- **Direction 2 of Allender–Ogihara (`(GapL > 0) ⊆ PL`)**: any language defined by strict
inequality `f₂ a < f₁ a` of two `#L` functions belongs to native probabilistic logspace `PL`
[AllenderOgihara1996, Proposition 3]. -/
private theorem mem_PL_of_exists_SharpL_lt {enc : α ↪ List Bool} {A : Set α}
    {f₁ f₂ : α → ℕ} (hf₁ : f₁ ∈ SharpL enc) (hf₂ : f₂ ∈ SharpL enc)
    (hiff : ∀ a, a ∈ A ↔ f₂ a < f₁ a) : A ∈ PL enc := by
  classical
  obtain ⟨k₁, S₁, hfin₁, M₁, c₁, hM₁⟩ := hf₁
  obtain ⟨k₂, S₂, hfin₂, M₂, c₂, hM₂⟩ := hf₂
  let := Fintype.ofFinite S₁
  let := Fintype.ofFinite S₂
  obtain ⟨b₁, hb₁pos, hb₁⟩ := M₁.exists_branchWidth
  obtain ⟨b₂, _, hb₂⟩ := M₂.exists_branchWidth
  let b := max b₁ b₂
  have hb_pos : 1 ≤ b := le_trans hb₁pos (le_max_left b₁ b₂)
  have hbound₁ := tr_length_le_of_branchWidth M₁ (le_max_left b₁ b₂) hb₁
  have hbound₂ := tr_length_le_of_branchWidth M₂ (le_max_right b₁ b₂) hb₂
  obtain ⟨d₁, hd₁⟩ := acceptCount_polyClock_eq M₁ hM₁
  obtain ⟨d₂, hd₂⟩ := acceptCount_polyClock_eq M₂ hM₂
  let d := max d₁ d₂
  have hclock₁ := hd₁ d (le_max_left d₁ d₂)
  have hclock₂ := hd₂ d (le_max_right d₁ d₂)
  let Q := gapPosNQM M₁ M₂ b
  let start : α → GapPosState := fun a =>
    let n := (enc a).length
    ⟨0, radix (radixExponent S₁ c₁) n, radix (radixExponent S₂ c₂) n, n, 0,
      b * polyClock d n, 0, 0⟩
  obtain ⟨R⟩ := gapPosNQM_exists_routines M₁ M₂ enc b c₁ c₂ d
  have hhalt : ∀ a,
      (Q.withInit (start a)).HaltsWithin (enc a) (b * polyClock d (enc a).length + 3) := by
    intro a choices hlen
    cases choices with
    | nil => simp at hlen
    | cons bit rest =>
      rw [NondeterministicQueryMachine.run, NondeterministicQueryMachine.init_withInit,
        NondeterministicQueryMachine.replay_withInit, NondeterministicQueryMachine.replay_cons]
      have hrest : b * polyClock d (enc a).length + 2 ≤ rest.length := by
        simp only [List.length_cons] at hlen
        omega
      cases bit <;>
        exact gapPosNQM_halts_sim M₁ M₂ b (enc a) (b * polyClock d (enc a).length) _
          (by simp [NondeterministicQueryMachine.step, Q, gapPosNQM, start])
          (by simp [NondeterministicQueryMachine.step, Q, gapPosNQM, start]) rest hrest
  obtain ⟨L, d', hLd'⟩ := R.exists_logSpace_polyClock hhalt
  let : Finite R.SI := R.finiteI
  let : ∀ b', Finite (R.SP b') := R.finiteP
  let : Finite R.SF := R.finiteF
  refine ⟨R.k, Native.State R.SI R.SP R.SF, inferInstance,
    Native.table R.I R.P R.F R.C, L, fun a => ?_⟩
  obtain ⟨hspace, htime⟩ := hLd' a
  refine ⟨hspace, polyClock d' (enc a).length, htime, ?_⟩
  have hrat := table_acceptCoins_ratio R a htime (hhalt a)
  set T₀ := polyClock d (enc a).length
  have hprob_root := gapPosNQM_root_bias M₁ M₂ b c₁ c₂ T₀ (enc a) hb_pos hbound₁ hbound₂
    (hM₁ a).1 (hM₂ a).1
  rw [hclock₁ a, hclock₂ a] at hprob_root
  have hgt_iff : 2 ^ polyClock d' (enc a).length <
      2 * (Native.table R.I R.P R.F R.C).acceptCoins (enc a) (polyClock d' (enc a).length) ↔
      0 < 2 * nqmProb Q (enc a) (start a) (b * T₀ + 3) - 1 := by
    rw [← hrat]
    have hpos : (0 : ℚ) < (2 : ℚ) ^ polyClock d' (enc a).length := by positivity
    rw [sub_pos, mul_div_assoc', one_lt_div hpos]
    exact_mod_cast Iff.rfl
  rw [hiff a, hgt_iff, hprob_root]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (b * T₀ + 1) := by positivity
  rw [div_pos_iff_of_pos_right hpos, sub_pos]
  exact_mod_cast Iff.rfl

end GapLToPL

/-! ### 5. Allender–Ogihara characterization of `PL`, `C=L ⊆ PL`, and complement closure -/

section PLCharacterization

variable {enc : α ↪ List Bool} {A : Set α}

/-- **Allender–Ogihara characterization of `PL`**: a language belongs to native probabilistic
logarithmic space `PL` iff it is the strict positivity set `{a | 0 < g a}` of some `GapL` function
[AllenderOgihara1996, Proposition 3]. -/
theorem mem_PL_iff_exists_GapL :
    A ∈ PL enc ↔ ∃ g ∈ GapL enc, ∀ a, a ∈ A ↔ 0 < g a :=
  ⟨exists_GapL_of_mem_PL, fun ⟨_, ⟨f₁, hf₁, f₂, hf₂, hg⟩, hA⟩ =>
    mem_PL_of_exists_SharpL_lt hf₁ hf₂ fun a => by simpa [hg a, sub_pos] using hA a⟩

/-- A language is in `PL` iff membership is strict inequality `f₂ a < f₁ a` of two `#L` counts
[AllenderOgihara1996, Proposition 3]. -/
theorem mem_PL_iff_exists_SharpL :
    A ∈ PL enc ↔ ∃ f₁ ∈ SharpL enc, ∃ f₂ ∈ SharpL enc, ∀ a, a ∈ A ↔ f₂ a < f₁ a :=
  mem_PL_iff_exists_GapL.trans
    ⟨fun ⟨_, ⟨f₁, hf₁, f₂, hf₂, hg⟩, hA⟩ =>
      ⟨f₁, hf₁, f₂, hf₂, fun a => by simpa [hg a, sub_pos] using hA a⟩,
     fun ⟨f₁, hf₁, f₂, hf₂, hA⟩ =>
      ⟨_, GapL.natCast_sub_natCast_mem hf₁ hf₂, fun a => by simpa [sub_pos] using hA a⟩⟩

/-- **`C=L ⊆ PL`**: for integer `g`, `g a = 0 ↔ 0 < 1 - g a ^ 2`
[AllenderOgihara1996, Proposition 3]. -/
theorem CeqL_subset_PL : CeqL enc ⊆ PL enc := by
  rintro A ⟨g, hg, hA⟩
  refine mem_PL_iff_exists_GapL.mpr
    ⟨1 - g * g, GapL.sub_mem GapL.one_mem (GapL.mul_mem hg hg), fun a => ?_⟩
  simp only [hA a, Pi.sub_apply, Pi.one_apply, Pi.mul_apply]
  exact ⟨fun h => by simp [h],
    fun _ => by nlinarith [sq_nonneg (g a - 1), sq_nonneg (g a + 1)]⟩

/-- **`PL` is closed under complement**: for integer `g`, `g a ≤ 0 ↔ 0 < 1 - 2 * g a`
[AllenderOgihara1996, Proposition 3]. -/
theorem compl_mem_PL (hA : A ∈ PL enc) : Aᶜ ∈ PL enc := by
  obtain ⟨g, hg, hA⟩ := mem_PL_iff_exists_GapL.mp hA
  refine mem_PL_iff_exists_GapL.mpr
    ⟨1 - (g + g), GapL.sub_mem GapL.one_mem (GapL.add_mem hg hg), fun a => ?_⟩
  simp only [Set.mem_compl_iff, hA a, Pi.sub_apply, Pi.one_apply, Pi.add_apply]
  omega

end PLCharacterization

end Cslib.Complexity
