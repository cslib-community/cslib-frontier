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
# Nondeterministic catalytic space (`CNSPACE`, `coCNSPACE`, `CNL`, `coCNL`)

Formalizes nondeterministic catalytic space (`Cslib.Complexity.CatalyticStep.CNSPACE`,
`Cslib.Complexity.CatalyticStep.coCNSPACE`, `Cslib.Complexity.CatalyticStep.CNL`,
`Cslib.Complexity.CatalyticStep.coCNL`) directly on native `(k + 1)`-tape nondeterministic Turing
machines `Turing.MultiTapeNTM (k + 1) Bool State` in `CatalyticSpace.StepModel`'s `CleanInWindow` /
`IsBinaryCatalytic` catalytic-step model (`namespace Cslib.Complexity.CatalyticStep`, matching
`CatalyticStep.CSPACE` and `CatalyticStep.CL`; model unification with `CatalyticSpace.lean`'s
`ValidRun`-based `Cslib.Complexity.{CSPACE, CL}` is tracked in #12546), following
[KouckyMertzPyneSami2025] (arXiv:2504.08444v1, §2, Definitions 1–4):

- On every input `a` and every binary initial catalytic tape `τ ∈ {0, 1}^{c |enc a|}`, every
  catalytic run path stays within clean window `s |enc a|` (`CleanInWindow`) and strictly binary
  catalytic invariant `IsBinaryCatalytic (c |enc a|)`, no reachable running configuration is stuck,
  every branch halts within some finite time bound `T`, every halted branch restores tape
  `Fin.last k` identically to `catalyticTape τ`, and `a ∈ A` iff some catalytic run path halts with
  output `[true]`.
- `CNSPACE` and `coCNSPACE` enforce the addressability side condition `∀ n, c n ≤ 2 ^ s n` of
  [KouckyMertzPyneSami2025] (arXiv:2504.08444v1, §2, Definition 1). Because `CatalyticStep.CSPACE`
  currently omits `c ≤ 2^s` (tracked in #12546), `CSPACE_subset_CNSPACE` and
  `CSPACE_subset_coCNSPACE` take `∀ n, c n ≤ 2 ^ s n` explicitly, while `exists_addr_of_mem_CL`
  raises the logarithmic clean-space constant so `CatalyticStep.CL ⊆ CNL` and
  `CatalyticStep.CL ⊆ coCNL` hold unconditionally.
- Establishes the foundational inclusions `CatalyticStep.CSPACE ⊆ CNSPACE` and
  `CatalyticStep.CSPACE ⊆ coCNSPACE` (for addressable `(s, c)`), `CatalyticStep.CL ⊆ CNL`,
  `CatalyticStep.CL ⊆ coCNL`, and `NL ⊆ CNL`. The reverse collapse
  `CNL = coCNL = CatalyticStep.CL` of [KouckyMertzPyneSami2025] remains open (tracked in #2521).

## Main definitions

* `Cslib.Complexity.CatalyticStep.catalyticInitNTM`,
  `Cslib.Complexity.CatalyticStep.DecidesCatalyticallyNTM`: native nondeterministic catalytic
  decidability on `MultiTapeNTM`.
* `Cslib.Complexity.CatalyticStep.CNSPACE`, `Cslib.Complexity.CatalyticStep.coCNSPACE`,
  `Cslib.Complexity.CatalyticStep.CNL`, `Cslib.Complexity.CatalyticStep.coCNL`: nondeterministic
  catalytic space classes and complements in `CatalyticStep`.

## Main results

* `Cslib.Complexity.CatalyticStep.CSPACE_subset_CNSPACE`,
  `Cslib.Complexity.CatalyticStep.CSPACE_subset_coCNSPACE`: **`CSPACE(s, c) ⊆ CNSPACE(s, c)`** and
  **`CSPACE(s, c) ⊆ coCNSPACE(s, c)`** whenever `∀ n, c n ≤ 2 ^ s n`.
* `Cslib.Complexity.CatalyticStep.CL_subset_CNL`,
  `Cslib.Complexity.CatalyticStep.CL_subset_coCNL`,
  `Cslib.Complexity.CatalyticStep.NL_subset_CNL`: **`CL ⊆ CNL`**, **`CL ⊆ coCNL`**, and
  **`NL ⊆ CNL`**.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §2, Definitions 1–4, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Nondeterministic catalytic space (`CNSPACE`, `coCNSPACE`, `CNL`, `coCNL`) -/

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
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1–2): for every input `a` and every
binary string `τ` of length `c a`, every run path starting at `catalyticInitNTM ntm (enc a) τ`
stays in `CleanInWindow (s a)` and `IsBinaryCatalytic (c a)`, no reachable non-halted configuration
is stuck, every branch halts within some finite time `T`, every halted branch restores tape
`Fin.last k` identically to `catalyticTape τ`, and `a ∈ A` iff some branch halts with output
`[true]`. -/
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

/-- Nondeterministic catalytic space class `CNSPACE(s, c)` with the `c ≤ 2^s` addressability bound
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1–3). -/
@[expose] def CNSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | (∀ n, c n ≤ 2 ^ s n) ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (ntm : MultiTapeNTM (k + 1) Bool State),
      DecidesCatalyticallyNTM ntm enc A (fun a => s (enc a).length) (fun a => c (enc a).length)}

/-- Complement of `CNSPACE(s, c)` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2,
Definition 3; used for catalytic complementation in #2521). -/
@[expose] def coCNSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | Aᶜ ∈ CNSPACE enc s c}

/-- **`CNL`**: nondeterministic catalytic logarithmic space, `CNSPACE(O(log n), poly(n))`
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definition 4). -/
@[expose] def CNL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ CNSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

/-- **`coCNL`**: complements of languages in `CNL`, `coCNSPACE(O(log n), poly(n))`
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definition 4). -/
@[expose] def coCNL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ coCNSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

-- Addressability boundary check: violating `c ≤ 2 ^ s` leaves `CNSPACE` empty.
private example {α : Type} {enc : α ↪ List Bool} :
    CNSPACE enc (fun _ => 0) (fun _ => 2) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => by
    have : 2 ≤ 2 ^ 0 := h.1 0
    omega

/-! ### Foundational inclusions (`CSPACE ⊆ CNSPACE`, `CSPACE ⊆ coCNSPACE`, `CL ⊆ CNL`) -/

/-- Any `CatalyticStep.CL` witness can raise its logarithmic clean-space constant so that its
polynomial catalyst satisfies the addressability bound `c n ≤ 2 ^ s n` (bridging
`CatalyticStep.CSPACE`'s omitted `c ≤ 2 ^ s` side condition tracked in #12546). -/
theorem exists_addr_of_mem_CL {α : Type} {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ CL enc) :
    ∃ (d : ℕ) (p : Polynomial ℕ),
      (∀ n, p.eval n ≤ 2 ^ (d * (Nat.log2 n + 1))) ∧
      A ∈ CSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n) := by
  obtain ⟨d, p, hmem⟩ := hA
  refine ⟨d + p.eval 1 + p.natDegree, p, fun n => ?_,
    CSPACE_mono_space (fun n => Nat.mul_le_mul_right _ (by omega)) hmem⟩
  have h1 : p.eval n ≤ p.eval 1 * (n + 1) ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [one_pow, mul_one]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ n) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp i hi)))
  have h2 : p.eval 1 ≤ 2 ^ (p.eval 1 * (Nat.log2 n + 1)) :=
    (Nat.le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have h3 : (n + 1) ^ p.natDegree ≤ 2 ^ (p.natDegree * (Nat.log2 n + 1)) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_log2_self p.natDegree
  calc p.eval n ≤ p.eval 1 * (n + 1) ^ p.natDegree := h1
    _ ≤ 2 ^ (p.eval 1 * (Nat.log2 n + 1)) * 2 ^ (p.natDegree * (Nat.log2 n + 1)) :=
      Nat.mul_le_mul h2 h3
    _ = 2 ^ ((p.eval 1 + p.natDegree) * (Nat.log2 n + 1)) := by
      rw [← pow_add, ← Nat.add_mul]
    _ ≤ 2 ^ ((d + p.eval 1 + p.natDegree) * (Nat.log2 n + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))

/-- **`CatalyticStep.CSPACE ⊆ CNSPACE`** for addressable `(s, c)` (`∀ n, c n ≤ 2 ^ s n`, required
explicitly because `CatalyticStep.CSPACE` currently omits `c ≤ 2 ^ s`; tracked in #12546): every
deterministic catalytic decider is a nondeterministic catalytic decider. -/
theorem CSPACE_subset_CNSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (haddr : ∀ n, c n ≤ 2 ^ s n) : CSPACE enc s c ⊆ CNSPACE enc s c := by
  classical
  rintro A ⟨k, State, hFin, tm, hdec⟩
  refine ⟨haddr, k, State, hFin, tm.toMultiTapeNTM, fun a τ hlen => ?_⟩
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
  refine ⟨?_, fun rp _ _ => ⟨tm.step rp.last, MultiTapeTM.step_iff.mpr rfl⟩, ?_, ?_, ?_⟩
  · intro rp hrp cfg hcfg
    obtain ⟨i, rfl⟩ := hcfg
    rw [tm.runPath_apply_eq_runFrom rp i, hrp, hinit]
    exact ⟨hclean i.val, hcat i.val⟩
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

/-- **`CatalyticStep.CSPACE ⊆ coCNSPACE`** for addressable `(s, c)` (`∀ n, c n ≤ 2 ^ s n`,
tracked in #12546), via complement closure of `CatalyticStep.CSPACE`. -/
theorem CSPACE_subset_coCNSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (haddr : ∀ n, c n ≤ 2 ^ s n) : CSPACE enc s c ⊆ coCNSPACE enc s c :=
  fun _ hA => CSPACE_subset_CNSPACE haddr (compl_mem_CSPACE hA)

/-- **`CatalyticStep.CL ⊆ CNL`**: every deterministic catalytic logspace language
(`Cslib.Complexity.CatalyticStep.CL`) is decided by a nondeterministic catalytic logspace
machine. -/
theorem CL_subset_CNL {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ CNL enc := by
  intro A hA
  obtain ⟨d, p, haddr, hmem⟩ := exists_addr_of_mem_CL hA
  exact ⟨d, p, CSPACE_subset_CNSPACE haddr hmem⟩

/-- **`CatalyticStep.CL ⊆ coCNL`**: every deterministic catalytic logspace language
(`Cslib.Complexity.CatalyticStep.CL`) lies in `coCNL` (via `coCL = CL` and `CL ⊆ CNL`). -/
theorem CL_subset_coCNL {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ coCNL enc :=
  fun _ hA => CL_subset_CNL (compl_mem_CL hA)

/-- **`NL ⊆ CatalyticStep.CNL`**: every nondeterministic logarithmic-space language belongs to
`CatalyticStep.CNL` (via `NL ⊆ CatalyticStep.CL ⊆ CatalyticStep.CNL`). -/
theorem NL_subset_CNL {α : Type} {enc : α ↪ List Bool} : NL enc ⊆ CNL enc :=
  NL_subset_CL.trans CL_subset_CNL

end Cslib.Complexity.CatalyticStep
