/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
public import Cslib.Computability.Machines.Turing.MultiTape.Space
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes

/-!
# Deterministic catalytic space

A native machine has ordinary work tapes and a distinguished last tape containing the
catalyst. The catalyst starts as an arbitrary binary word of the prescribed length. It
stays binary throughout the run, with blank read-only boundary cells, and must have
exactly its original contents at halting. The output bit is independent of the catalyst.

The ordinary budget counts the cells visited on the other work tapes. The input and
catalyst heads range over their respective finite tapes with boundary cells. The
addressability condition bounds the catalyst length by two to the power of the
ordinary space bound. The computation must halt for every catalyst with no time bound
beyond halting.

This follows [Koucký, Mertz, Pyne and Sami][KouckyMertzPyneSami2025], arXiv:2504.08444v1,
§2, Definitions 1–4. We use the native blank-initialized ordinary work tapes and encode
the final accept or reject decision by one bit on the write-only output. The logarithmic
specialization shifts the input length at zero.

`Cslib.Catalytic.initialConfig_catalystHead` and `Cslib.Catalytic.initialConfig_catalystCells`
record that `initialConfig` satisfies the catalyst head-range and cell-occupancy invariants of
`ValidRun` for every catalyst word.

## Main definitions

* `Cslib.Catalytic.initialConfig` and `Cslib.Catalytic.ValidRun`: the native configuration
  and restoring-run contract.
* `Cslib.Complexity.CSPACE` and `Cslib.Complexity.CL`: deterministic catalytic space and
  catalytic logspace.

## Main results

* `Cslib.Complexity.CSPACE_mono_space`: monotonicity of `CSPACE` in the ordinary space bound.
* `Cslib.Complexity.mem_CSPACE_of_decidableInTimeAndSpace`: adjoining an untouched catalyst tape
  lifts any deterministic space-bounded decider into `CSPACE` for every admissible catalyst length.
* `Cslib.Complexity.exists_mem_CSPACE_of_mem_DSPACE`: ordinary `DSPACE` embeds into `CSPACE`.
* `Cslib.Complexity.L_subset_CL`: deterministic logarithmic space is contained in `CL`.
* `Cslib.Complexity.compl_mem_CSPACE` and `Cslib.Complexity.compl_mem_CL`: closure under
  complement.
-/

public section

namespace Cslib.Catalytic

open Turing Turing.MultiTapeNTM Turing.MultiTapeTM

variable {k : ℕ} {State : Type} {input : List Bool}

/-- Initialize an ordinary configuration with the supplied word on its last work tape. -/
@[expose] def initialConfig (initial : State) (input catalyst : List Bool) :
    Cfg (k + 1) Bool State input :=
  wordsCfg input (some initial) (Fin.lastCases catalyst (fun _ => [])) []

/-- The total number of visited cells on the ordinary work tapes. -/
@[expose] def freeSpaceUsed {M : MultiTapeNTM (k + 1) Bool State}
    (p : M.RunPath input) : ℕ :=
  ∑ i : Fin k, p.spaceUsedByTape i.castSucc

/-- A halted run that uses the allotted ordinary space and restores its catalyst.
The catalyst uses one bit per cell, and its two blank boundary cells cannot be written. -/
structure ValidRun {M : MultiTapeNTM (k + 1) Bool State}
    (p : M.RunPath input) (catalyst : List Bool) (space : ℕ) (answer : Bool) : Prop where
  /-- The machine starts with this catalyst and empty ordinary work tapes. -/
  starts : p.head = initialConfig M.q₀ input catalyst
  /-- The machine reaches a halting configuration. -/
  halted : p.last.Halted
  /-- The write-only output encodes the decision. -/
  output : p.last.output = [answer]
  /-- Only the ordinary work tapes are charged to this bound. -/
  freeSpace_le : freeSpaceUsed p ≤ space
  /-- The head stays on the catalyst or one of its two boundary cells. -/
  catalystHead : ∀ c ∈ p, -1 ≤ c.workTapePos (Fin.last k) ∧
    c.workTapePos (Fin.last k) ≤ (catalyst.length : ℤ)
  /-- Every cell of the catalyst holds a bit, and all exterior cells remain blank. -/
  catalystCells : ∀ c ∈ p, ∀ i : ℤ, (c.workTapes (Fin.last k) i).isSome ↔
    0 ≤ i ∧ i < (catalyst.length : ℤ)
  /-- Restoration includes every cell of the borrowed tape. -/
  restored : p.last.workTapes (Fin.last k) = p.head.workTapes (Fin.last k)

/-- In the initial catalytic configuration, the catalyst head starts at `0`, inside the boundary
interval `[-1, catalyst.length]`. -/
theorem initialConfig_catalystHead (initial : State) (input catalyst : List Bool) :
    -1 ≤ (initialConfig (k := k) initial input catalyst).workTapePos (Fin.last k) ∧
      (initialConfig (k := k) initial input catalyst).workTapePos (Fin.last k) ≤
        (catalyst.length : ℤ) := by
  simp [initialConfig]

/-- In the initial catalytic configuration, the catalyst tape holds a bit at exactly the cells
`0 ≤ i < catalyst.length` and is blank outside that range. -/
theorem initialConfig_catalystCells (initial : State) (input catalyst : List Bool) (i : ℤ) :
    ((initialConfig (k := k) initial input catalyst).workTapes (Fin.last k) i).isSome ↔
      0 ≤ i ∧ i < (catalyst.length : ℤ) := by
  simp [initialConfig, Option.isSome_iff_ne_none, tapeOfList_eq_none_iff, not_or, not_lt, not_le]

/-- Lifting an ordinary `k`-tape run path into `M.extendTapes Fin.castSuccEmb` preserves the
ordinary space usage and keeps an arbitrary catalyst tape untouched and restored. -/
private theorem validRun_extendTapes {M : MultiTapeTM k Bool State}
    {p : M.RunPath input} {space : ℕ} {answer : Bool}
    (hhead : p.head = M.initCfg input) (hhalt : p.last.Halted) (hout : p.last.output = [answer])
    (hspace : p.space ≤ space) (catalyst : List Bool) :
    ∃ q : (M.extendTapes Fin.castSuccEmb).RunPath input,
      ValidRun q catalyst space answer := by
  let init := initialConfig (k := k) M.q₀ input catalyst
  let f := MultiTapeTM.embedHom (input := input) M Fin.castSuccEmb init.workTapes init.workTapePos
  have hlast : Fin.last k ∉ Set.range (Fin.castSuccEmb (n := k)) := by
    rintro ⟨j, hj⟩
    exact Fin.castSucc_ne_last j hj
  refine ⟨p.map f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change embed Fin.castSuccEmb p.head init.workTapes init.workTapePos = init
    rw [hhead, embed_eq_of_forall_embed]
    · rfl
    · intro j
      simp [init, initialConfig, wordsCfg, MultiTapeNTM.initCfg, Cfg.init]
    · intro j
      rfl
  · exact hhalt
  · exact hout
  · have hfree : freeSpaceUsed (p.map f) = p.space := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg Finset.card (p.visitedByTapeHead_map f fun c _ =>
        embed_workTapePos_embed Fin.castSuccEmb c init.workTapes init.workTapePos i)
    exact hfree.le.trans hspace
  · rintro _ ⟨n, rfl⟩
    change -1 ≤ (embed Fin.castSuccEmb (p n) init.workTapes init.workTapePos).workTapePos
        (Fin.last k) ∧
      (embed Fin.castSuccEmb (p n) init.workTapes init.workTapePos).workTapePos (Fin.last k) ≤
        (catalyst.length : ℤ)
    rw [embed_workTapePos_of_notMem_range _ _ _ _ hlast]
    exact initialConfig_catalystHead (k := k) M.q₀ input catalyst
  · rintro _ ⟨n, rfl⟩ i
    change ((embed Fin.castSuccEmb (p n) init.workTapes init.workTapePos).workTapes
        (Fin.last k) i).isSome ↔ 0 ≤ i ∧ i < (catalyst.length : ℤ)
    rw [embed_workTapes_of_notMem_range _ _ _ _ hlast]
    exact initialConfig_catalystCells (k := k) M.q₀ input catalyst i
  · change (embed Fin.castSuccEmb p.last init.workTapes init.workTapePos).workTapes (Fin.last k) =
      (embed Fin.castSuccEmb p.head init.workTapes init.workTapePos).workTapes (Fin.last k)
    rw [embed_workTapes_of_notMem_range _ _ _ _ hlast,
      embed_workTapes_of_notMem_range _ _ _ _ hlast]

/-- Adapter that negates every bit emitted onto the write-only output tape. -/
private def negateOutputAdapter (k : ℕ) (State : Type) :
    MultiTapeNTM.Adapter k k Bool State State where
  read := id
  action _ a := { a with output := a.output.map (!·) }

/-- Negating every emitted output bit preserves all tape invariants and flips the decision bit. -/
private theorem validRun_negateOutput {M : MultiTapeTM (k + 1) Bool State}
    {p : M.RunPath input} {catalyst : List Bool} {space : ℕ} {answer : Bool}
    (hp : ValidRun p catalyst space answer) :
    ∃ q : (M.adapt (negateOutputAdapter (k + 1) State)).RunPath input,
      ValidRun q catalyst space (!answer) := by
  let negateCfg (c : Cfg (k + 1) Bool State input) : Cfg (k + 1) Bool State input :=
    { c with output := c.output.map (!·) }
  let f : (M.stepRel input).Hom
      ((M.adapt (negateOutputAdapter (k + 1) State)).stepRel input) :=
    follows_adapt.stepHom negateCfg (fun _ => Option.map_id_apply) (fun _ => rfl) fun c a => by
      refine Cfg.ext rfl rfl rfl rfl ?_
      cases ho : a.output <;> simp [Action.apply, negateOutputAdapter, negateCfg, ho]
  refine ⟨p.map f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change negateCfg p.head = initialConfig M.q₀ input catalyst
    rw [hp.starts]
    exact Cfg.ext rfl rfl rfl rfl rfl
  · exact hp.halted
  · change p.last.output.map (!·) = [!answer]
    simp [hp.output]
  · have hfree : freeSpaceUsed (p.map f) = freeSpaceUsed p := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg Finset.card (p.visitedByTapeHead_map f fun _ _ => rfl)
    exact hfree.le.trans hp.freeSpace_le
  · rintro _ ⟨n, rfl⟩
    exact hp.catalystHead (p n) ⟨n, rfl⟩
  · rintro _ ⟨n, rfl⟩ i
    exact hp.catalystCells (p n) ⟨n, rfl⟩ i
  · exact hp.restored

end Cslib.Catalytic

namespace Cslib.Complexity

open Turing

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- Deterministic catalytic space, with separately specified ordinary budget and catalyst length
as functions of encoded input length. One finite-state machine works for every initial catalyst. -/
@[expose] def CSPACE (enc : α ↪ List Bool) (space catalystLength : ℕ → ℕ) : Set (Set α) :=
  {A | (∀ n, catalystLength n ≤ 2 ^ space n) ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapeTM (k + 1) Bool State),
      ∀ (a : α) (catalyst : List Bool), catalyst.length = catalystLength (enc a).length →
        ∃ (p : M.RunPath (enc a)) (answer : Bool),
          Catalytic.ValidRun p catalyst (space (enc a).length) answer ∧
            (answer = true ↔ a ∈ A)}

/-- Catalytic logspace has logarithmic ordinary space and a polynomial-length catalyst. -/
@[expose] def CL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ c d : ℕ, A ∈ CSPACE enc
    (fun n => c * (Nat.log2 n + 1)) (fun n => (n + 1) ^ d)}

/-- Deterministic catalytic space is monotone in the ordinary space bound. -/
theorem CSPACE_mono_space {space₁ space₂ catalystLength : ℕ → ℕ}
    (h : ∀ n, space₁ n ≤ space₂ n) :
    CSPACE enc space₁ catalystLength ⊆ CSPACE enc space₂ catalystLength := by
  rintro A ⟨haddr, k, State, hfin, M, hM⟩
  refine ⟨fun n => (haddr n).trans (Nat.pow_le_pow_right (by omega) (h n)),
    k, State, hfin, M, fun a catalyst hlen => ?_⟩
  obtain ⟨p, answer, hp, hA⟩ := hM a catalyst hlen
  exact ⟨p, answer, { hp with freeSpace_le := hp.freeSpace_le.trans (h _) }, hA⟩

/-- Any problem decidable by an ordinary deterministic machine in space `space` belongs to
`CSPACE enc space catalystLength` for every admissible catalyst length
`catalystLength ≤ 2 ^ space`, by adjoining an untouched catalyst tape. -/
theorem mem_CSPACE_of_decidableInTimeAndSpace {t : α → ℕ} {space catalystLength : ℕ → ℕ}
    (haddr : ∀ n, catalystLength n ≤ 2 ^ space n)
    (hA : MultiTapeTM.DecidableInTimeAndSpace A enc t fun a => space (enc a).length) :
    A ∈ CSPACE enc space catalystLength := by
  obtain ⟨k, State, hfin, M, hM⟩ := hA
  refine ⟨haddr, k, State, hfin, M.extendTapes Fin.castSuccEmb, fun a catalyst _ => ?_⟩
  obtain ⟨p, hhead, hhalt, hout, _, hspace⟩ :=
    MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mp (hM a)
  obtain ⟨q, hq⟩ := Catalytic.validRun_extendTapes hhead hhalt hout hspace catalyst
  exact ⟨q, MultiTapeTM.indicator A a, hq, by simp [MultiTapeTM.indicator]⟩

/-- Every problem in `DSPACE enc s` lies in `CSPACE` for an affine bound `c₁ * s n + c₂` and any
admissible catalyst length. -/
theorem exists_mem_CSPACE_of_mem_DSPACE {s : ℕ → ℕ} (hA : A ∈ DSPACE enc s) :
    ∃ c₁ c₂ : ℕ, ∀ catalystLength : ℕ → ℕ,
      (∀ n, catalystLength n ≤ 2 ^ (c₁ * s n + c₂)) →
      A ∈ CSPACE enc (fun n => c₁ * s n + c₂) catalystLength := by
  obtain ⟨c₁, c₂, t, hdec⟩ := hA
  exact ⟨c₁, c₂, fun _ haddr => mem_CSPACE_of_decidableInTimeAndSpace haddr hdec⟩

/-- **Deterministic logarithmic space is contained in catalytic logspace** (`L ⊆ CL`):
an ordinary logspace decider runs identically alongside an untouched catalyst tape. -/
theorem L_subset_CL : L enc ⊆ CL enc := by
  intro A hA
  obtain ⟨c₁, c₂, t, hdec⟩ := mem_L_iff.mp hA
  refine ⟨c₁ + c₂, 0,
    mem_CSPACE_of_decidableInTimeAndSpace (fun _ => by simpa using Nat.one_le_two_pow)
      (hdec.mono (fun _ => le_rfl) fun a => by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
        omega)⟩

/-- Deterministic catalytic space is closed under complement: negating every emitted output bit
preserves the ordinary space usage and catalyst restoration. -/
theorem compl_mem_CSPACE {space catalystLength : ℕ → ℕ}
    (hA : A ∈ CSPACE enc space catalystLength) :
    Aᶜ ∈ CSPACE enc space catalystLength := by
  obtain ⟨haddr, k, State, hfin, M, hM⟩ := hA
  refine ⟨haddr, k, State, hfin, M.adapt (Catalytic.negateOutputAdapter (k + 1) State),
    fun a catalyst hlen => ?_⟩
  obtain ⟨p, answer, hp, hiff⟩ := hM a catalyst hlen
  obtain ⟨q, hq⟩ := Catalytic.validRun_negateOutput hp
  exact ⟨q, !answer, hq, by cases answer <;> simpa using hiff⟩

/-- **Catalytic logspace is closed under complement.** -/
theorem compl_mem_CL (hA : A ∈ CL enc) : Aᶜ ∈ CL enc := by
  obtain ⟨c, d, h⟩ := hA
  exact ⟨c, d, compl_mem_CSPACE h⟩

end Cslib.Complexity
