/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepModel
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.PL

/-!
# Nondeterministic catalytic space (`CNSPACE`, `CNL`, `coCNL`)

Formalizes nondeterministic catalytic space (`Cslib.Complexity.CNSPACE`,
`Cslib.Complexity.coCNSPACE`, `Cslib.Complexity.CNL`, `Cslib.Complexity.coCNL`) directly on native
`(k + 1)`-tape nondeterministic Turing machines `Turing.MultiTapeNTM (k + 1) Bool State` in
`CatalyticSpace.StepModel`'s `CleanInWindow` / `IsBinaryCatalytic` catalytic-step model
(corresponding to `Cslib.Complexity.CatalyticStep.CL`, distinct from `CatalyticSpace.lean`'s
`ValidRun`-based `Cslib.Complexity.CL`), following [KouckyMertzPyneSami2025] (arXiv:2504.08444v1,
§2, Definitions 1–4):

- On every input `a` and every binary initial catalytic tape `τ ∈ {0, 1}^{c |enc a|}`, every
  catalytic run path stays within clean window `s |enc a|` (`CleanInWindow`) and strictly binary
  catalytic invariant `IsBinaryCatalytic (c |enc a|)`, no reachable running configuration is stuck,
  every branch halts within some finite time bound `T`, every halted branch restores tape
  `Fin.last k` identically to `catalyticTape τ`, and `a ∈ A` iff some catalytic run path halts with
  output `[true]`.
- Compared with [KouckyMertzPyneSami2025] (arXiv:2504.08444v1, §2, Definition 1), the
  addressability side condition `c ≤ 2^s` is omitted from `CNSPACE` and `coCNSPACE` (harmless for
  the `O(log n)` / `poly(n)` classes `CNL` and `coCNL`).
- Establishes the foundational inclusions `CatalyticStep.CL ⊆ CNL`, `CatalyticStep.CL ⊆ coCNL`, and
  `NL ⊆ CNL`. The reverse collapse `CNL = coCNL = CatalyticStep.CL` of [KouckyMertzPyneSami2025]
  remains open (tracked in #2521).

## Main definitions

* `Cslib.Complexity.catalyticInitNTM`, `Cslib.Complexity.DecidesCatalyticallyNTM`: native
  nondeterministic catalytic decidability on `MultiTapeNTM`.
* `Cslib.Complexity.CNSPACE`, `Cslib.Complexity.coCNSPACE`, `Cslib.Complexity.CNL`,
  `Cslib.Complexity.coCNL`: nondeterministic catalytic space classes and complements.

## Main results

* `Cslib.Complexity.CatalyticStep.CL_subset_CNL`, `Cslib.Complexity.CatalyticStep.CL_subset_coCNL`,
  `Cslib.Complexity.NL_subset_CNL`: **`CatalyticStep.CL ⊆ CNL`**, **`CatalyticStep.CL ⊆ coCNL`**,
  and **`NL ⊆ CNL`**.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §2, Definitions 1–4, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity

open Cslib.Complexity.CatalyticStep

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Canonical nondeterministic catalytic space (`CNSPACE`, `CNL`, `coCNL`) -/

/-- Initial configuration of a `(k + 1)`-tape nondeterministic machine with `k` blank clean work
tapes and tape `Fin.last k` preloaded with the binary catalytic word `τ`. -/
@[expose] def catalyticInitNTM {k : ℕ} {State : Type*} (ntm : MultiTapeNTM (k + 1) Bool State)
    (input τ : List Bool) : Cfg (k + 1) Bool State input where
  state := some ntm.q₀
  inputPos := 1
  workTapes i := if i = Fin.last k then catalyticTape τ else fun _ => none
  workTapePos _ := 0
  output := []

/-- `ntm` catalytically decides `A` (under `enc`) in clean space `s` and catalytic space `c`
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1–2, without the `c ≤ 2^s` side
condition): for every input `a` and every binary string `τ` of length `c a`, every run path
starting at `catalyticInitNTM ntm (enc a) τ` stays in `CleanInWindow (s a)` and
`IsBinaryCatalytic (c a)`, no reachable non-halted configuration is stuck, every branch halts within
some finite time `T`, every halted branch restores tape `Fin.last k` identically to
`catalyticTape τ`, and `a ∈ A` iff some branch halts with output `[true]`. -/
@[expose] def DecidesCatalyticallyNTM {α : Type} {k : ℕ} {State : Type*}
    (ntm : MultiTapeNTM (k + 1) Bool State) (enc : α ↪ List Bool) (A : Set α)
    (s c : α → ℕ) : Prop :=
  ∀ (a : α) (τ : List Bool), τ.length = c a →
    (∀ p : ntm.RunPath (enc a), p.head = catalyticInitNTM ntm (enc a) τ →
      ∀ cfg ∈ p, CleanInWindow (s a) cfg ∧
        IsBinaryCatalytic (c a) (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))) ∧
    (∀ p : ntm.RunPath (enc a), p.head = catalyticInitNTM ntm (enc a) τ →
      ¬p.last.Halted → ∃ cfg', ntm.Step p.last cfg') ∧
    (∃ T : ℕ, ∀ p : ntm.RunPath (enc a), p.head = catalyticInitNTM ntm (enc a) τ →
      T ≤ p.time → p.last.Halted) ∧
    (∀ p : ntm.RunPath (enc a), p.head = catalyticInitNTM ntm (enc a) τ →
      p.last.Halted → p.last.workTapes (Fin.last k) = catalyticTape τ) ∧
    (a ∈ A ↔ ∃ p : ntm.RunPath (enc a), p.head = catalyticInitNTM ntm (enc a) τ ∧
      p.last.Halted ∧ p.last.output = [true])

/-- Nondeterministic catalytic space class `CNSPACE(s, c)` ([KouckyMertzPyneSami2025],
arXiv:2504.08444v1, §2, Definition 3, omitting `c ≤ 2^s`). -/
@[expose] def CNSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (ntm : MultiTapeNTM (k + 1) Bool State),
    DecidesCatalyticallyNTM ntm enc A (fun a => s (enc a).length) (fun a => c (enc a).length)}

/-- Complement of `CNSPACE(s, c)` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definition 3;
used for catalytic complementation in #2521). -/
@[expose] def coCNSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | Aᶜ ∈ CNSPACE enc s c}

/-- **`CNL`**: nondeterministic catalytic logarithmic space, `CNSPACE(O(log n), poly(n))`
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definition 4). -/
@[expose] def CNL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ CNSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

/-- **`coCNL`**: complements of languages in `CNL` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1,
§2, Definition 4). -/
@[expose] def coCNL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | Aᶜ ∈ CNL enc}

namespace CatalyticStep

/-- **`CatalyticStep.CL ⊆ CNL`**: every deterministic catalytic logspace language
(`Cslib.Complexity.CatalyticStep.CL`) is decided by a nondeterministic catalytic logspace
machine. -/
theorem CL_subset_CNL {α : Type} {enc : α ↪ List Bool} : CatalyticStep.CL enc ⊆ CNL enc := by
  classical
  rintro A ⟨d, p, k, State, hFin, tm, hdec⟩
  refine ⟨d, p, k, State, hFin, tm.toMultiTapeNTM, fun a τ hlen => ?_⟩
  obtain ⟨hclean, hcat, T, hhalt, hrest, hout⟩ := hdec a τ hlen
  have hinit : catalyticInitNTM tm.toMultiTapeNTM (enc a) τ = catalyticInit tm (enc a) τ := rfl
  have hlast_eq : ∀ rp : tm.toMultiTapeNTM.RunPath (enc a),
      rp.head = catalyticInitNTM tm.toMultiTapeNTM (enc a) τ → rp.last.Halted →
      rp.last = tm.step^[T] (catalyticInit tm (enc a) τ) := by
    intro rp hrp hH
    have hlast : rp.last = tm.runFrom (catalyticInit tm (enc a) τ) rp.length := by
      simpa [hrp, hinit] using tm.runPath_last_eq_runFrom rp
    rcases le_total rp.length T with hle | hge
    · rw [hlast, ← tm.runFrom_eq_of_halt _ hle (hlast ▸ hH)]
      rfl
    · rw [hlast, tm.runFrom_eq_of_halt _ hge hhalt]
      rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro rp hrp cfg hcfg
    obtain ⟨i, rfl⟩ := hcfg
    rw [tm.runPath_apply_eq_runFrom rp i, hrp, hinit]
    exact ⟨hclean i.val, hcat i.val⟩
  · intro rp _ _
    refine ⟨tm.step rp.last, ?_⟩
    cases hq : rp.last.state with
    | none => rw [MultiTapeNTM.step_of_halt hq, step_of_halt hq]
    | some q =>
      simp only [MultiTapeNTM.Step, hq]
      exact ⟨tm.tr q rp.last.inputSymbol rp.last.workTapeSymbols,
        MultiTapeTM.tr_iff.mpr rfl, step_of_state hq⟩
  · refine ⟨T, fun rp hrp htime => ?_⟩
    have hlast : rp.last = tm.runFrom (catalyticInit tm (enc a) τ) rp.length := by
      simpa [hrp, hinit] using tm.runPath_last_eq_runFrom rp
    change rp.last.state = none
    rw [hlast, tm.runFrom_eq_of_halt _ (show T ≤ rp.length from htime) hhalt]
    exact hhalt
  · intro rp hrp hlastH
    rw [hlast_eq rp hrp hlastH, hrest]
  · constructor
    · intro ha
      refine ⟨MultiTapeNTM.RunPath.ofDeterministic tm (catalyticInit tm (enc a) τ) T, rfl, ?_, ?_⟩
      · simpa [MultiTapeTM.runFrom] using hhalt
      · simpa [MultiTapeTM.runFrom, ha] using hout
    · rintro ⟨rp, hrp, hlastH, hlastOut⟩
      rw [hlast_eq rp hrp hlastH, hout] at hlastOut
      simp only [List.cons.injEq, and_true, decide_eq_true_eq] at hlastOut
      exact hlastOut

/-- **`CatalyticStep.CL ⊆ coCNL`**: every deterministic catalytic logspace language
(`Cslib.Complexity.CatalyticStep.CL`) lies in `coCNL` (via `coCL = CL` and
`CatalyticStep.CL ⊆ CNL`). -/
theorem CL_subset_coCNL {α : Type} {enc : α ↪ List Bool} : CatalyticStep.CL enc ⊆ coCNL enc :=
  fun _ hA => CL_subset_CNL (compl_mem_CL hA)

end CatalyticStep

/-- **`NL ⊆ CNL`**: every nondeterministic logarithmic-space language belongs to `CNL`
(via `NL ⊆ CatalyticStep.CL ⊆ CNL`). -/
theorem NL_subset_CNL {α : Type} {enc : α ↪ List Bool} : NL enc ⊆ CNL enc :=
  CatalyticStep.NL_subset_CL.trans CatalyticStep.CL_subset_CNL

end Cslib.Complexity
