/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepModel
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CNL
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Embed

/-!
# Randomized catalytic space (`CBPSPACE`, `CBPL`, `CRSPACE`, `CRL`)

Formalizes bounded-error and one-sided-error randomized catalytic space
(`Cslib.Complexity.CBPSPACE`, `Cslib.Complexity.CBPL`, `Cslib.Complexity.CRSPACE`,
`Cslib.Complexity.CRL`) directly on native `(k + 1)`-tape fair-coin Turing machines
`Turing.MultiTapePTM (k + 1) Bool State` in `CatalyticSpace.StepModel`'s `CleanInWindow` /
`IsBinaryCatalytic` catalytic-step model (corresponding to `Cslib.Complexity.CatalyticStep.CL`,
distinct from `CatalyticSpace.lean`'s `ValidRun`-based `Cslib.Complexity.CL`):

- On every input `a` and every binary initial catalytic tape `τ` of length `c a`, every coin replay
  stays inside `CleanInWindow (s a)` and `IsBinaryCatalytic (c a)`, every coin sequence of length
  `≥ T` halts (absolute halting on all branches, matching `Cslib.Complexity.BPL`), every halted
  branch restores tape `Fin.last k` identically to `catalyticTape τ`, and the fraction of accepting
  coin strings satisfies `≥ 2/3` vs `≤ 1/3` (`CBPSPACE`, `CBPL`, following
  [KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1–4, without the `c ≤ 2^s` side
  condition) or `≥ 1/2` vs `0` (`CRSPACE`, `CRL`, one-sided-error library counterparts matching
  `Cslib.Complexity.RL`).
- Establishes the foundational inclusions `CatalyticStep.CL ⊆ CBPL`, `BPL ⊆ CBPL`, and
  `RL ⊆ CRL`. The reverse collapse `CBPL = CatalyticStep.CL` of [KouckyMertzPyneSami2025] remains
  open (tracked in #2521).

## Main definitions

* `Cslib.Complexity.catalyticAcceptCoins`, `Cslib.Complexity.CatalyticPTMValid`: accepting coin
  count (via `Turing.MultiTapePTM.stepCoins`) and halting/restoration invariants for catalytic
  `MultiTapePTM` runs.
* `Cslib.Complexity.DecidesCatalyticallyBP`, `Cslib.Complexity.DecidesCatalyticallyR`: native
  two-sided and one-sided randomized catalytic decidability.
* `Cslib.Complexity.CBPSPACE`, `Cslib.Complexity.CBPL`, `Cslib.Complexity.CRSPACE`,
  `Cslib.Complexity.CRL`: randomized catalytic space classes.

## Main results

* `Cslib.Complexity.CatalyticStep.CL_subset_CBPL`, `Cslib.Complexity.BPL_subset_CBPL`,
  `Cslib.Complexity.RL_subset_CRL`: **`CatalyticStep.CL ⊆ CBPL`**, **`BPL ⊆ CBPL`**, and
  **`RL ⊆ CRL`**.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §2, Definitions 1–4, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity

open Cslib.Complexity.CatalyticStep

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Canonical randomized catalytic space (`CBPSPACE`, `CBPL`, `CRSPACE`, `CRL`) -/

open scoped Classical in
/-- Number of coin strings of length `t` whose replay from `catalyticInitNTM M.toNTM input τ`
ends halted with output `[true]`. -/
@[expose] noncomputable def catalyticAcceptCoins {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (input τ : List Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin t → Bool =>
    (M.stepCoins (List.ofFn w) (catalyticInitNTM M.toNTM input τ)).Halted ∧
      (M.stepCoins (List.ofFn w) (catalyticInitNTM M.toNTM input τ)).output = [true]).card

/-- Catalytic validity of a `(k + 1)`-tape fair-coin machine on `(input, τ)` with clean window
`s`, catalytic length `c`, and halting time `T` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1,
§2, Definition 1, omitting `c ≤ 2^s`): every coin replay stays inside `CleanInWindow s` and
`IsBinaryCatalytic c`, every replay of length `≥ T` halts, and every halted replay restores tape
`Fin.last k` identically to `catalyticTape τ`. -/
@[expose] def CatalyticPTMValid {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (input τ : List Bool) (s c T : ℕ) : Prop :=
  let c0 := catalyticInitNTM M.toNTM input τ
  (∀ coins : List Bool,
    CleanInWindow s (M.stepCoins coins c0) ∧
    IsBinaryCatalytic c ((M.stepCoins coins c0).workTapes (Fin.last k))
      ((M.stepCoins coins c0).workTapePos (Fin.last k))) ∧
  (∀ coins : List Bool, T ≤ coins.length → (M.stepCoins coins c0).Halted) ∧
  (∀ coins : List Bool, (M.stepCoins coins c0).Halted →
    (M.stepCoins coins c0).workTapes (Fin.last k) = catalyticTape τ)

/-- Bounded two-sided-error (`≥ 2/3` vs `≤ 1/3`) randomized catalytic decidability on native
`MultiTapePTM` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1–2, omitting
`c ≤ 2^s`). -/
@[expose] def DecidesCatalyticallyBP {α : Type} {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (enc : α ↪ List Bool) (A : Set α)
    (s c : α → ℕ) : Prop :=
  ∀ (a : α) (τ : List Bool), τ.length = c a →
    ∃ T : ℕ, CatalyticPTMValid M (enc a) τ (s a) (c a) T ∧
      (a ∈ A → 2 * 2 ^ T ≤ 3 * catalyticAcceptCoins M (enc a) τ T) ∧
      (a ∉ A → 3 * catalyticAcceptCoins M (enc a) τ T ≤ 2 ^ T)

/-- One-sided-error (`≥ 1/2` vs `0`) randomized catalytic decidability on native `MultiTapePTM`. -/
@[expose] def DecidesCatalyticallyR {α : Type} {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (enc : α ↪ List Bool) (A : Set α)
    (s c : α → ℕ) : Prop :=
  ∀ (a : α) (τ : List Bool), τ.length = c a →
    ∃ T : ℕ, CatalyticPTMValid M (enc a) τ (s a) (c a) T ∧
      (a ∈ A → 2 ^ T ≤ 2 * catalyticAcceptCoins M (enc a) τ T) ∧
      (a ∉ A → catalyticAcceptCoins M (enc a) τ T = 0)

/-- Bounded two-sided-error randomized catalytic space `CBPSPACE(s, c)` ([KouckyMertzPyneSami2025],
arXiv:2504.08444v1, §2, Definition 3, omitting `c ≤ 2^s`). -/
@[expose] def CBPSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM (k + 1) Bool State),
    DecidesCatalyticallyBP M enc A (fun a => s (enc a).length) (fun a => c (enc a).length)}

/-- **`CBPL`**: bounded-error randomized catalytic logarithmic space,
`CBPSPACE(O(log n), poly(n))` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definition 4).
Every branch halts within a finite bound `T` (absolute halting, matching `Cslib.Complexity.BPL`). -/
@[expose] def CBPL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ CBPSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

/-- One-sided-error randomized catalytic space `CRSPACE(s, c)`. -/
@[expose] def CRSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM (k + 1) Bool State),
    DecidesCatalyticallyR M enc A (fun a => s (enc a).length) (fun a => c (enc a).length)}

/-- **`CRL`**: one-sided-error randomized catalytic logarithmic space,
`CRSPACE(O(log n), poly(n))`. -/
@[expose] def CRL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ CRSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

/-! ### `CatalyticStep.CL ⊆ CBPL`, `BPL ⊆ CBPL`, and `RL ⊆ CRL` -/

private theorem stepCoins_ofDeterministic_cfg {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) {w : List Bool}
    (c0 : Cfg (k + 1) Bool State w) (coins : List Bool) :
    (MultiTapePTM.ofDeterministic tm : MultiTapePTM (k + 1) Bool State).stepCoins coins c0 =
      tm.runFrom c0 coins.length := by
  have ht : (MultiTapeMachine.Config.emptyOracleEquiv.symm c0).tapes = c0 :=
    MultiTapeMachine.Config.emptyOracleEquiv.apply_symm_apply c0
  have h := congrArg MultiTapeMachine.Config.tapes
    (MultiTapePTM.replay_ofDeterministic tm coins
      (MultiTapeMachine.Config.emptyOracleEquiv.symm c0))
  simpa only [MultiTapePTM.tapes_runClosedConfigFromCoins, ht] using h

namespace CatalyticStep

/-- **`CatalyticStep.CL ⊆ CBPL`**: every deterministic catalytic logspace language
(`Cslib.Complexity.CatalyticStep.CL`) is decided by a randomized catalytic logspace machine that
ignores its coins. -/
theorem CL_subset_CBPL {α : Type} {enc : α ↪ List Bool} : CatalyticStep.CL enc ⊆ CBPL enc := by
  classical
  rintro A ⟨d, p, k, State, hFin, tm, hdec⟩
  refine ⟨d, p, k, State, hFin, MultiTapePTM.ofDeterministic tm, fun a τ hlen => ?_⟩
  obtain ⟨hclean, hcat, T, hhalt, hrest, hout⟩ := hdec a τ hlen
  have hinit :
      catalyticInitNTM (MultiTapePTM.ofDeterministic tm : MultiTapePTM (k + 1) Bool State).toNTM
        (enc a) τ = catalyticInit tm (enc a) τ := rfl
  have hacc : catalyticAcceptCoins (MultiTapePTM.ofDeterministic tm) (enc a) τ T =
      if a ∈ A then 2 ^ T else 0 := by
    unfold catalyticAcceptCoins
    simp only [hinit, stepCoins_ofDeterministic_cfg, List.length_ofFn, MultiTapeTM.runFrom, hout,
      List.cons.injEq, and_true, decide_eq_true_eq]
    by_cases ha : a ∈ A
    · simp only [ha, ↓reduceIte]
      rw [Finset.filter_true_of_mem fun _ _ => ⟨hhalt, trivial⟩]; simp
    · simp only [ha, ↓reduceIte]
      rw [Finset.filter_false_of_mem fun _ _ h => h.2]; simp
  refine ⟨T, ⟨fun coins => ?_, fun coins hle => ?_, fun coins hh => ?_⟩, fun ha => ?_, fun ha => ?_⟩
  · rw [hinit, stepCoins_ofDeterministic_cfg]
    exact ⟨hclean coins.length, hcat coins.length⟩
  · rw [hinit, stepCoins_ofDeterministic_cfg, tm.runFrom_eq_of_halt _ hle hhalt]
    exact hhalt
  · rw [hinit, stepCoins_ofDeterministic_cfg] at hh ⊢
    rcases le_total coins.length T with hle | hge
    · rw [← tm.runFrom_eq_of_halt _ hle hh, MultiTapeTM.runFrom, hrest]
    · rw [tm.runFrom_eq_of_halt _ hge hhalt, MultiTapeTM.runFrom, hrest]
  · simp only [ha, ↓reduceIte] at hacc; rw [hacc]; omega
  · simp only [ha, ↓reduceIte] at hacc; rw [hacc]; exact Nat.zero_le _

end CatalyticStep

/-- Appending an unused dummy catalytic tape to a `k`-tape `MultiTapePTM` preserves coin replays
via `MultiTapeTM.embed Fin.castSuccEmb`. -/
private theorem stepCoins_extendTapes_castSucc {k : ℕ} {State : Type}
    (M : MultiTapePTM k Bool State) {w : List Bool}
    (c0 : Cfg k Bool State w) (coins : List Bool) :
    (M.extendTapes Fin.castSuccEmb).stepCoins coins
      (MultiTapeTM.embed Fin.castSuccEmb c0 (fun _ _ => none) (fun _ => 0)) =
      MultiTapeTM.embed Fin.castSuccEmb (M.stepCoins coins c0)
        (fun _ _ => none) (fun _ => 0) := by
  let cfg := MultiTapeMachine.Config.emptyOracleEquiv.symm c0
  have ht : cfg.tapes = c0 := MultiTapeMachine.Config.emptyOracleEquiv.apply_symm_apply c0
  have h := MultiTapePTM.runConfigFromCoins_embed (spec := (Empty.elim : OracleSpec Empty))
    M Fin.castSuccEmb Empty.elim coins cfg (fun _ _ => none) (fun _ => 0)
  simp only [MultiTapePTM.runConfigFromCoins_closed, map_pure] at h
  have hcfg : (M.extendTapes Fin.castSuccEmb).runClosedConfigFromCoins coins
      (cfg.embed Fin.castSuccEmb (fun _ _ => none) (fun _ => 0)) =
      (M.runClosedConfigFromCoins coins cfg).embed Fin.castSuccEmb
        (fun _ _ => none) (fun _ => 0) := by
    injection h
  simpa only [MultiTapePTM.tapes_runClosedConfigFromCoins, MultiTapeMachine.Config.embed, ht] using
    congrArg MultiTapeMachine.Config.tapes hcfg

private theorem embed_initCfg_castSucc {k : ℕ} {State : Type}
    (M : MultiTapePTM k Bool State) (w : List Bool) :
    catalyticInitNTM (M.extendTapes Fin.castSuccEmb).toNTM w [] =
      MultiTapeTM.embed Fin.castSuccEmb (M.toNTM.initCfg w)
        (fun _ _ => none) (fun _ => 0) := by
  have h := MultiTapeMachine.initialConfig_extendTapes M Fin.castSuccEmb w
  have ht := congrArg MultiTapeMachine.Config.tapes h
  simpa [catalyticInitNTM, MultiTapePTM.toNTM, MultiTapeMachine.toNTM, MultiTapePTM.branches,
    MultiTapePTM.extendTapes, MultiTapeMachine.extendTapes, MultiTapeMachine.initialConfig,
    MultiTapeMachine.Config.embed, MultiTapeTM.embed, catalyticTape_nil] using ht

private theorem catalyticValid_extendTapes_of_runsInSpace {k : ℕ} {State : Type}
    (M : MultiTapePTM k Bool State) {w : List Bool} {s t : ℕ}
    (hs : M.toNTM.RunsInSpace w s) (ht : M.toNTM.RunsInTime w t) :
    CatalyticPTMValid (M.extendTapes Fin.castSuccEmb) w [] s 0 t ∧
      catalyticAcceptCoins (M.extendTapes Fin.castSuccEmb) w [] t = M.acceptCoins w t := by
  have hrep (coins : List Bool) :
      (M.extendTapes Fin.castSuccEmb).stepCoins coins
        (catalyticInitNTM (M.extendTapes Fin.castSuccEmb).toNTM w []) =
      MultiTapeTM.embed Fin.castSuccEmb (M.stepCoins coins (M.toNTM.initCfg w))
        (fun _ _ => none) (fun _ => 0) := by
    rw [embed_initCfg_castSucc, stepCoins_extendTapes_castSucc]
  refine ⟨⟨fun coins => ?_, fun coins hle => ?_, fun coins _ => ?_⟩, ?_⟩
  · rw [hrep]
    refine ⟨fun i => ?_, ?_⟩
    · have hcast : (MultiTapeTM.embed Fin.castSuccEmb (M.stepCoins coins (M.toNTM.initCfg w))
          (fun _ _ => none) (fun _ => 0)).workTapePos i.castSucc =
          (M.stepCoins coins (M.toNTM.initCfg w)).workTapePos i := by
        change (match MultiTapeTM.partialInv Fin.castSuccEmb (Fin.castSuccEmb i) with
          | some j => (M.stepCoins coins (M.toNTM.initCfg w)).workTapePos j | none => 0) = _
        rw [MultiTapeTM.partialInv_embed Fin.castSuccEmb i]
      rw [hcast]
      obtain ⟨p, hhead, _, hlast⟩ :=
        (M.exists_runPath_toNTM_iff (c := M.toNTM.initCfg w)).mpr ⟨coins, rfl, rfl⟩
      have hsp : p.spaceUsedByTape i ≤ s :=
        (Finset.single_le_sum (f := fun j => p.spaceUsedByTape j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hs ⟨p, hhead⟩)
      have hhead_lt := (p.natAbs_lt_spaceUsedByTape
        (fun j z => by rw [hhead]; rfl) (fun j => by rw [hhead]; rfl) i).1
      rw [← hlast]
      exact (Nat.le_of_lt hhead_lt).trans hsp
    · have hpos : (MultiTapeTM.embed Fin.castSuccEmb (M.stepCoins coins (M.toNTM.initCfg w))
          (fun _ _ => none) (fun _ => 0)).workTapePos (Fin.last k) = 0 := by
        simp [MultiTapeTM.embed]
      have htape : (MultiTapeTM.embed Fin.castSuccEmb (M.stepCoins coins (M.toNTM.initCfg w))
          (fun _ _ => none) (fun _ => 0)).workTapes (Fin.last k) = fun _ => none := by
        simp [MultiTapeTM.embed]
      rw [hpos, htape]
      refine ⟨by omega, by omega, fun z => ?_⟩
      simp [show ¬(0 ≤ z ∧ z < (0 : ℤ)) by omega]
  · rw [hrep]
    exact MultiTapePTM.halted_stepCoins M ht hle
  · rw [hrep]
    simp [MultiTapeTM.embed, catalyticTape_nil]
  · classical
    unfold catalyticAcceptCoins MultiTapePTM.acceptCoins
    congr 1; ext coinVec
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrep]
    rfl

private theorem lift_logSpace_ptm_to_catalytic {α : Type} {enc : α ↪ List Bool}
    {k d : ℕ} {State : Type} (M : MultiTapePTM k Bool State)
    (P : α → ℕ → ℕ → Prop)
    (hM : ∀ a, M.toNTM.RunsInSpace (enc a) (d * (Nat.log2 (enc a).length + 1)) ∧
      ∃ t, M.toNTM.RunsInTime (enc a) t ∧ P a t (M.acceptCoins (enc a) t)) :
    ∀ (a : α) (τ : List Bool), τ.length = (0 : Polynomial ℕ).eval (enc a).length →
      ∃ T : ℕ, CatalyticPTMValid (M.extendTapes Fin.castSuccEmb) (enc a) τ
          (d * (Nat.log2 (enc a).length + 1)) ((0 : Polynomial ℕ).eval (enc a).length) T ∧
        P a T (catalyticAcceptCoins (M.extendTapes Fin.castSuccEmb) (enc a) τ T) := by
  intro a τ hτ
  have hnil : τ = [] := List.length_eq_zero_iff.mp (by simpa using hτ)
  subst hnil
  obtain ⟨hs, t, ht, hP⟩ := hM a
  obtain ⟨hval, hacc⟩ := catalyticValid_extendTapes_of_runsInSpace M hs ht
  exact ⟨t, by simpa using hval, by rw [hacc]; exact hP⟩

/-- **`BPL ⊆ CBPL`**: every bounded-error randomized logspace language is decided catalytically
with `0` catalytic bits. -/
theorem BPL_subset_CBPL {α : Type} {enc : α ↪ List Bool} : BPL enc ⊆ CBPL enc := by
  rintro A ⟨k, State, hFin, M, d, hM⟩
  exact ⟨d, 0, k, State, hFin, M.extendTapes Fin.castSuccEmb,
    lift_logSpace_ptm_to_catalytic M
      (fun a t c => (a ∈ A → 2 * 2 ^ t ≤ 3 * c) ∧ (a ∉ A → 3 * c ≤ 2 ^ t)) hM⟩

/-- **`RL ⊆ CRL`**: every one-sided-error randomized logspace language is decided catalytically
with `0` catalytic bits. -/
theorem RL_subset_CRL {α : Type} {enc : α ↪ List Bool} : RL enc ⊆ CRL enc := by
  rintro A ⟨k, State, hFin, M, d, hM⟩
  exact ⟨d, 0, k, State, hFin, M.extendTapes Fin.castSuccEmb,
    lift_logSpace_ptm_to_catalytic M
      (fun a t c => (a ∈ A → 2 ^ t ≤ 2 * c) ∧ (a ∉ A → c = 0)) hM⟩

end Cslib.Complexity
