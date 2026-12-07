/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepModel
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.NL
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Catalytic.TransparentProgram
public import Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic
public import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nondeterministic catalytic space (`CNSPACE`, `CNL`) and `KMPS'25` `δ₀`-tree Euler-tour compression

Formalizes nondeterministic catalytic space (`Cslib.Complexity.CNSPACE`, `Cslib.Complexity.CNL`,
`Cslib.Complexity.coCNL`) directly on native `(k + 1)`-tape nondeterministic Turing machines
`Turing.MultiTapeNTM (k + 1) Bool State` and develops the zero-PRG backward `δ₀`-tree Euler-tour
compression and two-case reachability framework (Slice 1a toward `CNL = coCNL = CL`
[KouckyMertzPyneSami2025]; the downstream `CatalyticStepMachine` state-machine compiler closing
`CNL = CL` is tracked as Slice 1b so each PR stays concise and auditable):

1. **Canonical `CNSPACE` / `CNL` / `coCNL`:** On every input `a` and every binary initial catalytic
   tape `τ ∈ {0, 1}^{c |enc a|}`, every catalytic run path stays within clean window `s |enc a|`
   and strictly binary catalytic invariant `IsBinaryCatalytic (c |enc a|)`, no reachable running
   configuration is stuck, every branch halts within some finite time bound `T`, every halted
   branch restores the catalytic tape identically to `catalyticTape τ`, and `a ∈ A` iff some
   catalytic run path halts with output `[true]`. Establishes `CL ⊆ CNL`, `CL ⊆ coCNL`, and
   `NL ⊆ CNL`.
2. **Reusable `δ₀`-tree Euler tour & 1-bit-freeing compression (`CatStepSys`):**
   For any deterministic 1-bit-flip transition system on `Fin M` clean codes and `c` binary
   catalytic bits, `CatStepSys.eulerNext` and `CatStepSys.eulerPrev` form an exact bijection on
   every rooted in-tree `Tree(τ)` of configurations halting with catalytic tape `τ`. Whenever
   `|Tree(τ)| ≥ 2 ^ (q₀ + 1)` with `M ≤ 2 ^ q₀`, `CatStepSys.compressBlock` maps `(τ, k)` to
   `(w*, u*, false)` via `≤ 2 * k + 1` `eulerNext` iterations (freeing 1 clean bit) and
   `CatStepSys.uncompressBlock` restores `(τ, k)` bit-for-bit (`CatStepSys.compressBlock_injOn`).
   The functions here are pure Lean definitions on records (designed for pointerless low-space
   lowering in Slice 1b; no machine-level cost model is formalized here).
3. **Native `MultiTapeNTM` reachability characterizations:** Encodes clean configurations of any
   finite-state `MultiTapeNTM (k + 1) Bool State` in mixed radix into `CatStepSys` (`ntmCatSys`,
   `encodeNtmCfg`, `decodeNtmCfg`, with public semantic characterizations `ntmBranchEdge_iff`,
   `isAcceptingCode_iff_decode`, `decodeNtmCfg_initCleanCode`, `ntmCatSys_isHalted_iff`,
   `ntmCatSys_step_some_imp_ntmBranchEdge`, `case1TreeAdj_apply`) and proves two reachability
   equivalences directly from `DecidesCatalyticallyNTM` (adapted from [KouckyMertzPyneSami2025];
   library-specific packagings, not verbatim numbered theorems of the paper, and without a formal
   space-bounded machine simulation):
   - **Case 1 (`cnl_case1_matPow_iff`):** For every `τ`, `1 ≤ |Tree(τ)|` and `a ∈ A` iff `rStart`
     reaches an accepting node in the induced `|Tree(τ)|`-vertex graph via `ZMod (2 ^ m)` matrix
     powering (`Cslib.Catalytic.reflAdjMat`), safe even under unreachable garden-of-Eden nodes
     whose alternative edges leave `Tree(τ)`. Register restoration for `matPowIterStep` is provided
     separately by `Cslib.Catalytic.matPowIterStep_spec` (for any matrix).
   - **Case 2 (`cnl_case2_reach_iff`):** `a ∈ A` iff `(uInit, 0^c)` reaches an accepting halted
     configuration `(uAcc, 0^c)` within `2 ^ (q₀ + c a)` steps of `ntmBranchEdge` (the
     bounded-length reachability specification paired with `uncompressBlock_compressBlock` in
     Slice 1b; not a space-bounded Savitch simulation).

## Main definitions

* `Cslib.Complexity.catalyticInitNTM`, `Cslib.Complexity.DecidesCatalyticallyNTM`: native
  nondeterministic catalytic decidability on `MultiTapeNTM`.
* `Cslib.Complexity.CNSPACE`, `Cslib.Complexity.coCNSPACE`, `Cslib.Complexity.CNL`,
  `Cslib.Complexity.coCNL`: nondeterministic catalytic space classes and complements.
* `Cslib.Complexity.CatStepSys`, `Cslib.Complexity.CatStepSys.eulerNext`,
  `Cslib.Complexity.CatStepSys.eulerPrev`, `Cslib.Complexity.CatStepSys.compressBlock`,
  `Cslib.Complexity.CatStepSys.uncompressBlock`: reusable `δ₀`-tree Euler-tour compression layer.
* `Cslib.Complexity.encodeNtmCfg`, `Cslib.Complexity.decodeNtmCfg`, `Cslib.Complexity.ntmCatSys`,
  `Cslib.Complexity.ntmBranchEdge`, `Cslib.Complexity.case1TreeAdj`: mixed-radix NTM configuration
  encoding and branch-edge transition system.

## Main results

* `Cslib.Complexity.CL_subset_CNL`, `Cslib.Complexity.CL_subset_coCNL`,
  `Cslib.Complexity.NL_subset_CNL`: **`CL ⊆ CNL`**, **`CL ⊆ coCNL`**, and **`NL ⊆ CNL`**.
* `Cslib.Complexity.CatStepSys.eulerPrev_eulerNext`,
  `Cslib.Complexity.CatStepSys.eulerNext_eulerPrev`: exact invertibility of the Euler tour.
* `Cslib.Complexity.CatStepSys.euler_preOrder_bound`: `≤ 2 * k + 1` `eulerNext` iterations to
  reach the `k`-th pre-order node regardless of `|Tree(τ)|`.
* `Cslib.Complexity.CatStepSys.uncompressBlock_compressBlock`,
  `Cslib.Complexity.CatStepSys.compressBlock_injOn`: lossless 1-bit-freeing block compression
  (injective on large `δ₀`-trees with image in `topBit = false`).
* `Cslib.Complexity.CatStepSys.treeSize_eq`, `Cslib.Complexity.CatStepSys.mem_preOrderNodes_iff`,
  `Cslib.Complexity.ntmBranchEdge_iff`: public semantic characterizations of `treeSize`,
  `preOrderNodes`, and `ntmBranchEdge`.
* `Cslib.Complexity.cnl_case1_matPow_iff`: native `MultiTapeNTM` Case 1 `ZMod (2 ^ m)`
  matrix-powering reachability equivalence on `Tree(τ)` (adapted from [KouckyMertzPyneSami2025]).
* `Cslib.Complexity.cnl_case2_reach_iff`: native `MultiTapeNTM` Case 2 `2 ^ (q₀ + c)`-step
  reachability equivalence on `ntmBranchEdge` (adapted from [KouckyMertzPyneSami2025]).

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, FOCS 2025,
  pp. 455–463][KouckyMertzPyneSami2025]
* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Complexity

open Cslib.Complexity.CatalyticStep

open _root_.Turing _root_.Turing.MultiTapeTM
open Finset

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

/-- `ntm` catalytically decides `A` (under `enc`) in clean space `s` and catalytic space `c`: for
every input `a` and every binary string `τ` of length `c a`, every run path starting at
`catalyticInitNTM ntm (enc a) τ` stays in `CleanInWindow (s a)` and `IsBinaryCatalytic (c a)`, no
reachable non-halted configuration is stuck, every branch halts within some finite time `T`, every
halted branch restores tape `Fin.last k` identically to `catalyticTape τ`, and `a ∈ A` iff some
branch halts with output `[true]`. -/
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

/-- Nondeterministic catalytic space class `CNSPACE(s, c)`. -/
@[expose] def CNSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (ntm : MultiTapeNTM (k + 1) Bool State),
    DecidesCatalyticallyNTM ntm enc A (fun a => s (enc a).length) (fun a => c (enc a).length)}

/-- Complement of `CNSPACE(s, c)`. -/
@[expose] def coCNSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | Aᶜ ∈ CNSPACE enc s c}

/-- **`CNL`**: nondeterministic catalytic logarithmic space, `CNSPACE(O(log n), poly(n))`
[KouckyMertzPyneSami2025]. -/
@[expose] def CNL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ CNSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

/-- **`coCNL`**: complements of languages in `CNL`. -/
@[expose] def coCNL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | Aᶜ ∈ CNL enc}

private theorem det_runPath_eq {k : ℕ} {State : Type*} {w : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State) (p : tm.toMultiTapeNTM.RunPath w) :
    ∀ i : Fin (p.length + 1), p i = tm.step^[i.val] p.head := by
  intro ⟨i, hi⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    have hstep : tm.toMultiTapeNTM.Step (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) :=
      p.step ⟨i, by omega⟩
    have hdet : p ⟨i + 1, hi⟩ = tm.step (p ⟨i, by omega⟩) := by
      cases hq : (p ⟨i, by omega⟩).state with
      | none =>
        rw [MultiTapeNTM.step_of_halt hq] at hstep
        rw [step_of_halt hq, hstep]
      | some q =>
        simp only [MultiTapeNTM.Step, hq] at hstep
        obtain ⟨act, htr, hEq⟩ := hstep
        rw [step_of_state hq, hEq, MultiTapeTM.tr_iff.mp htr]
    rw [hdet, ih (by omega), Function.iterate_succ_apply']

/-- **`CL ⊆ CNL`**: every deterministic catalytic logspace language is decided by a
nondeterministic catalytic logspace machine. -/
theorem CL_subset_CNL {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ CNL enc := by
  classical
  rintro A ⟨d, p, k, State, hFin, tm, hdec⟩
  refine ⟨d, p, k, State, hFin, tm.toMultiTapeNTM, fun a τ hlen => ?_⟩
  obtain ⟨hclean, hcat, T, hhalt, hrest, hout⟩ := hdec a τ hlen
  have hinit : catalyticInitNTM tm.toMultiTapeNTM (enc a) τ = catalyticInit tm (enc a) τ := rfl
  have hstay : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
      (tm.step^[t₁] (catalyticInit tm (enc a) τ)).state = none →
      tm.step^[t₂] (catalyticInit tm (enc a) τ) = tm.step^[t₁] (catalyticInit tm (enc a) τ) := by
    intro t₁ t₂ hle hh
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega), step_of_halt hh]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro rp hrp cfg hcfg
    obtain ⟨i, rfl⟩ := hcfg
    rw [det_runPath_eq tm rp i, hrp, hinit]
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
    have hlast : rp.last = tm.step^[rp.length] (catalyticInit tm (enc a) τ) := by
      simpa [RelSeries.last, hrp, hinit] using det_runPath_eq tm rp (Fin.last rp.length)
    change rp.last.state = none
    rw [hlast, hstay (t₂ := rp.length) htime hhalt]
    exact hhalt
  · intro rp hrp hlastH
    have hlast : rp.last = tm.step^[rp.length] (catalyticInit tm (enc a) τ) := by
      simpa [RelSeries.last, hrp, hinit] using det_runPath_eq tm rp (Fin.last rp.length)
    rcases le_total rp.length T with hle | hge
    · rw [hlast, ← hstay hle (by rwa [← hlast]), hrest]
    · rw [hlast, hstay hge hhalt, hrest]
  · have hrun_eq : ∀ n (c0 : Cfg (k + 1) Bool State (enc a)),
        tm.runFrom c0 n = tm.step^[n] c0 := by
      intro n c0
      induction n with
      | zero => rfl
      | succ n ih => rw [runFrom_succ, ih, Function.iterate_succ_apply']
    constructor
    · intro ha
      let rp : tm.toMultiTapeNTM.RunPath (enc a) :=
        MultiTapeNTM.RunPath.ofDeterministic tm (catalyticInit tm (enc a) τ) T
      refine ⟨rp, rfl, ?_, ?_⟩
      · simpa [rp, hrun_eq] using hhalt
      · simpa [rp, hrun_eq, ha] using hout
    · rintro ⟨rp, hrp, hlastH, hlastOut⟩
      have hlast : rp.last = tm.step^[rp.length] (catalyticInit tm (enc a) τ) := by
        simpa [RelSeries.last, hrp, hinit] using det_runPath_eq tm rp (Fin.last rp.length)
      have hEq : rp.last = tm.step^[T] (catalyticInit tm (enc a) τ) := by
        rcases le_total rp.length T with hle | hge
        · rw [hlast, ← hstay hle (by rwa [← hlast])]
        · rw [hlast, hstay hge hhalt]
      rw [hEq, hout] at hlastOut
      simp only [List.cons.injEq, and_true, decide_eq_true_eq] at hlastOut
      exact hlastOut

/-- **`CL ⊆ coCNL`**: every deterministic catalytic logspace language lies in `coCNL`
(via `coCL = CL` and `CL ⊆ CNL`). -/
theorem CL_subset_coCNL {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ coCNL enc :=
  fun _ hA => CL_subset_CNL (compl_mem_CL hA)

/-- **`NL ⊆ CNL`**: every nondeterministic logarithmic-space language belongs to `CNL`
(via `NL ⊆ CL ⊆ CNL`). -/
theorem NL_subset_CNL {α : Type} {enc : α ↪ List Bool} : NL enc ⊆ CNL enc :=
  NL_subset_CL.trans CL_subset_CNL

/-! ### Reusable `δ₀`-tree Euler tour and 1-bit-freeing block compression -/

/-- Flip bit `p` of a binary vector `w : Fin c → Bool`. -/
@[expose] def flipAt {c : ℕ} (w : Fin c → Bool) (p : Fin c) : Fin c → Bool :=
  Function.update w p (!w p)

@[simp] theorem flipAt_self {c : ℕ} (w : Fin c → Bool) (p : Fin c) :
    flipAt w p p = !w p := by
  simp [flipAt]

theorem flipAt_ne {c : ℕ} (w : Fin c → Bool) {p q : Fin c} (h : q ≠ p) :
    flipAt w p q = w q := by
  simp [flipAt, h]

@[simp] theorem flipAt_flipAt {c : ℕ} (w : Fin c → Bool) (p : Fin c) :
    flipAt (flipAt w p) p = w := by
  funext q
  by_cases h : q = p
  · subst h; simp [flipAt]
  · simp [flipAt, h]

/-- Conditionally flip position `pos` of `w : Fin c → Bool` when `flip = true` and `pos < c`. -/
@[expose] def condFlipAt {c : ℕ} (w : Fin c → Bool) (pos : ℕ) (flip : Bool) : Fin c → Bool :=
  if h : flip = true ∧ pos < c then flipAt w ⟨pos, h.2⟩ else w

@[simp] theorem condFlipAt_false {c : ℕ} (w : Fin c → Bool) (pos : ℕ) :
    condFlipAt w pos false = w := by
  simp [condFlipAt]

@[simp] theorem condFlipAt_condFlipAt {c : ℕ} (w : Fin c → Bool) (pos : ℕ) (flip : Bool) :
    condFlipAt (condFlipAt w pos flip) pos flip = w := by
  by_cases h : flip = true ∧ pos < c
  · simp [condFlipAt, h]
  · simp [condFlipAt, h]

theorem condFlipAt_apply_eq {c : ℕ} (w : Fin c → Bool) (pos : ℕ) (flip : Bool) (h : pos < c) :
    condFlipAt w pos flip ⟨pos, h⟩ = xor (w ⟨pos, h⟩) flip := by
  cases flip <;> simp [condFlipAt, h]

/-- Abstract deterministic 1-bit-flip catalytic transition system on `Fin M` clean configurations
and `c` binary catalytic cells. Halted clean states (`isHalted u = true`) transition to the virtual
super-root `(none, w)`; non-halted states inspect at most cell `catPos u` (`none` if `catPos u ≥ c`)
and either step deterministically to `(u', flip)` or leave the valid domain (`none`). -/
structure CatStepSys (M c : ℕ) : Type where
  /-- Whether clean code `u` is halted (direct child of the virtual super-root `(none, w)`). -/
  isHalted : Fin M → Bool
  /-- Catalytic bit position inspected and optionally flipped (`≥ c` means out of bounds). -/
  catPos : Fin M → ℕ
  /-- Deterministic clean transition `(u, catSym) ↦ some (u', flip)` (or `none` if out of
  bounds). -/
  nextClean : Fin M → Option Bool → Option (Fin M × Bool)

namespace CatStepSys

variable {M c : ℕ}

/-- Tree vertex: either the virtual super-root `none` or a clean code `some u`, paired with a
`c`-bit catalytic tape `w`. -/
structure TreeNode (M c : ℕ) : Type where
  /-- Clean configuration code, or `none` for the virtual super-root. -/
  clean : Option (Fin M)
  /-- Catalytic tape contents. -/
  tape : Fin c → Bool
  deriving DecidableEq

/-- Directed cursor in the reversible Euler tour (`entering = true` on pre-order entry,
`entering = false` on post-order exit). -/
structure EulerCursor (M c : ℕ) : Type where
  /-- Current vertex in the forest. -/
  node : TreeNode M c
  /-- `true` when entering `node` (pre-order), `false` when exiting `node` (post-order). -/
  entering : Bool
  deriving DecidableEq

/-- One parent step from a non-root clean configuration `(u, w)` (returns `none` if invalid). -/
@[expose] def step (sys : CatStepSys M c) (u : Fin M) (w : Fin c → Bool) :
    Option (TreeNode M c) :=
  if sys.isHalted u then
    some ⟨none, w⟩
  else
    let sym : Option Bool :=
      if h : sys.catPos u < c then some (w ⟨sys.catPos u, h⟩) else none
    match sys.nextClean u sym with
    | none => none
    | some (u', fl) =>
      let actFlip := fl && decide (sys.catPos u < c)
      some ⟨some u', condFlipAt w (sys.catPos u) actFlip⟩

/-- Effective catalytic flip bit (`false` for halted nodes or out-of-bounds `catPos`). -/
@[expose] def stepFlip (sys : CatStepSys M c) (u : Fin M) (w : Fin c → Bool) : Bool :=
  if sys.isHalted u then
    false
  else
    let sym : Option Bool :=
      if h : sys.catPos u < c then some (w ⟨sys.catPos u, h⟩) else none
    match sys.nextClean u sym with
    | none => false
    | some (_, fl) => fl && decide (sys.catPos u < c)

/-- Child-slot index `2 * u + flip` of `(u, w)` beneath its parent. -/
@[expose] def childIdx (sys : CatStepSys M c) (u : Fin M) (w : Fin c → Bool) : Fin (2 * M) :=
  ⟨2 * u.val + (sys.stepFlip u w).toNat, by
    have hu := u.isLt
    have hfl : (sys.stepFlip u w).toNat ≤ 1 := by cases sys.stepFlip u w <;> decide
    omega⟩

/-- Decode candidate child slot `idx : Fin (2 * M)` into `(u, flip)` without modifying `w'`. -/
@[expose] def slotClean (idx : Fin (2 * M)) : Fin M :=
  ⟨idx.val / 2, by omega⟩

/-- Flip bit encoded in candidate child slot `idx : Fin (2 * M)`. -/
@[expose] def slotFlip (idx : Fin (2 * M)) : Bool :=
  decide (idx.val % 2 = 1)

/-- Pure transition predicate checking whether candidate slot `idx : Fin (2 * M)` yields a valid
child of `parent` (reads the catalytic tape at `catPos` without modifying it; no formal machine
cost model is attached here). -/
@[expose] def isChild (sys : CatStepSys M c) (parent : TreeNode M c) (idx : Fin (2 * M)) : Bool :=
  let u := slotClean idx
  let fl := slotFlip idx
  match parent.clean with
  | none => sys.isHalted u && !fl
  | some u' =>
    if sys.isHalted u then false
    else if fl && decide (c ≤ sys.catPos u) then false
    else
      let sym : Option Bool :=
        if h : sys.catPos u < c then some (xor (parent.tape ⟨sys.catPos u, h⟩) fl) else none
      match sys.nextClean u sym with
      | none => false
      | some (uNext, fl') =>
        decide (uNext = u') && decide ((fl' && decide (sys.catPos u < c)) = fl)

/-- Child vertex obtained from `parent` and slot `idx` (flipping at most 1 catalytic bit). -/
@[expose] def childNode (sys : CatStepSys M c) (parent : TreeNode M c) (idx : Fin (2 * M)) :
    TreeNode M c :=
  let u := slotClean idx
  ⟨some u, condFlipAt parent.tape (sys.catPos u) (slotFlip idx)⟩

private theorem slotClean_childIdx (sys : CatStepSys M c) (u : Fin M) (w : Fin c → Bool) :
    slotClean (sys.childIdx u w) = u := by
  apply Fin.ext
  dsimp only [slotClean, childIdx]
  have hfl : (sys.stepFlip u w).toNat ≤ 1 := by cases sys.stepFlip u w <;> decide
  omega

private theorem slotFlip_childIdx (sys : CatStepSys M c) (u : Fin M) (w : Fin c → Bool) :
    slotFlip (sys.childIdx u w) = sys.stepFlip u w := by
  simp only [slotFlip, childIdx, Nat.mul_add_mod_self_left]
  cases sys.stepFlip u w <;> decide

private theorem childIdx_of_slot (idx : Fin (2 * M)) (fl : Bool) (hfl : slotFlip idx = fl) :
    ⟨2 * (slotClean idx).val + fl.toNat, by
      have := (slotClean idx).isLt
      have hf : fl.toNat ≤ 1 := by cases fl <;> decide
      omega⟩ = idx := by
  apply Fin.ext
  dsimp only [slotClean, slotFlip] at hfl ⊢
  cases fl <;> simp at hfl ⊢ <;> omega

/-- Fundamental parent-child equivalence: `idx` is a valid child slot of `parent` iff
`sys.step` maps `childNode parent idx` back to `parent` with matching child index `idx`. -/
theorem isChild_iff_step (sys : CatStepSys M c) (parent : TreeNode M c) (idx : Fin (2 * M)) :
    sys.isChild parent idx = true ↔
      sys.step (slotClean idx) (sys.childNode parent idx).tape = some parent ∧
      sys.childIdx (slotClean idx) (sys.childNode parent idx).tape = idx := by
  rcases parent with ⟨ou', w'⟩
  have hct : (sys.childNode ⟨ou', w'⟩ idx).tape =
      condFlipAt w' (sys.catPos (slotClean idx)) (slotFlip idx) := rfl
  cases ou' with
  | none =>
    simp only [isChild, step, childIdx, stepFlip, hct]
    constructor
    · intro h
      have hh : sys.isHalted (slotClean idx) = true := ((Bool.and_eq_true _ _).mp h).1
      have hfl : slotFlip idx = false := by
        have h2 := ((Bool.and_eq_true _ _).mp h).2
        simpa using h2
      refine ⟨?_, ?_⟩
      · simp [hh, hfl]
      · simp only [hh, ↓reduceIte]
        exact childIdx_of_slot idx false hfl
    · rintro ⟨hstep, hidx⟩
      by_cases hh : sys.isHalted (slotClean idx) = true
      · simp only [hh, ↓reduceIte] at hidx
        have hfl : slotFlip idx = false := by
          have := congrArg slotFlip hidx
          rw [show slotFlip ⟨2 * (slotClean idx).val + false.toNat, _⟩ = false by
            simp [slotFlip]] at this
          exact this.symm
        simp [hh, hfl]
      · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hnc : sys.nextClean (slotClean idx) _ with
        | none => rw [hnc] at hstep; cases hstep
        | some p => rw [hnc] at hstep; cases hstep
  | some u' =>
    simp only [isChild, step, childIdx, stepFlip, hct]
    constructor
    · intro h
      by_cases hh : sys.isHalted (slotClean idx) = true
      · simp [hh] at h
      · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hbad : (slotFlip idx && decide (c ≤ sys.catPos (slotClean idx))) = true
        · simp [hbad] at h
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
          have hsym : (if hlt : sys.catPos (slotClean idx) < c then
                some (condFlipAt w' (sys.catPos (slotClean idx)) (slotFlip idx)
                  ⟨sys.catPos (slotClean idx), hlt⟩)
              else none) =
              (if hlt : sys.catPos (slotClean idx) < c then
                some (xor (w' ⟨sys.catPos (slotClean idx), hlt⟩) (slotFlip idx))
              else none) := by
            split_ifs with hlt
            · rw [condFlipAt_apply_eq]
            · rfl
          cases hnc : sys.nextClean (slotClean idx) (if hlt : sys.catPos (slotClean idx) < c then
              some (xor (w' ⟨sys.catPos (slotClean idx), hlt⟩) (slotFlip idx)) else none) with
          | none => rw [hnc] at h; cases h
          | some p =>
            rcases p with ⟨uNext, fl'⟩
            rw [hnc] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            rcases h with ⟨rfl, hfl'⟩
            refine ⟨?_, ?_⟩
            · simp only [hh, Bool.false_eq_true, ↓reduceIte, hsym, hnc, hfl', condFlipAt_condFlipAt]
            · apply Fin.ext
              simp only [hh, Bool.false_eq_true, ↓reduceIte, hsym, hnc, hfl']
              exact congrArg Fin.val (childIdx_of_slot idx (slotFlip idx) rfl)
    · rintro ⟨hstep, hidx⟩
      by_cases hh : sys.isHalted (slotClean idx) = true
      · simp [hh] at hstep
      · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hstep hidx
        have hsym : (if hlt : sys.catPos (slotClean idx) < c then
              some (condFlipAt w' (sys.catPos (slotClean idx)) (slotFlip idx)
                ⟨sys.catPos (slotClean idx), hlt⟩)
            else none) =
            (if hlt : sys.catPos (slotClean idx) < c then
              some (xor (w' ⟨sys.catPos (slotClean idx), hlt⟩) (slotFlip idx))
            else none) := by
          split_ifs with hlt
          · rw [condFlipAt_apply_eq]
          · rfl
        rw [hsym] at hstep
        have hidx_val : 2 * (slotClean idx).val +
            (match sys.nextClean (slotClean idx) (if hlt : sys.catPos (slotClean idx) < c then
              some (xor (w' ⟨sys.catPos (slotClean idx), hlt⟩) (slotFlip idx)) else none) with
            | none => false
            | some (_, fl') => fl' && decide (sys.catPos (slotClean idx) < c)).toNat = idx.val := by
          have hv := congrArg Fin.val hidx
          simpa only [hsym] using hv
        cases hnc : sys.nextClean (slotClean idx) (if hlt : sys.catPos (slotClean idx) < c then
            some (xor (w' ⟨sys.catPos (slotClean idx), hlt⟩) (slotFlip idx)) else none) with
        | none => rw [hnc] at hstep; cases hstep
        | some p =>
          rcases p with ⟨uNext, fl'⟩
          rw [hnc] at hstep hidx_val
          simp only [Option.some.injEq, TreeNode.mk.injEq, Option.some.injEq] at hstep
          have hfl_eq : (fl' && decide (sys.catPos (slotClean idx) < c)) = slotFlip idx := by
            have hmod := congrArg (· % 2) hidx_val
            simp only [Nat.mul_add_mod_self_left] at hmod
            dsimp only [slotFlip]
            rw [← hmod]
            cases (fl' && decide (sys.catPos (slotClean idx) < c)) <;> decide
          have hnotbad : (slotFlip idx && decide (c ≤ sys.catPos (slotClean idx))) = false := by
            rw [← hfl_eq]
            by_cases hlt : sys.catPos (slotClean idx) < c
            · have hge : ¬ c ≤ sys.catPos (slotClean idx) := by omega
              simp [hlt, hge]
            · simp [hlt]
          simp [hh, hnotbad, hstep.1, hfl_eq]

/-- Direct consequence: if `sys.step u w = some parent`, then `sys.childIdx u w` is a valid child
slot of `parent` whose `childNode` recovers `⟨some u, w⟩`. -/
theorem step_isChild (sys : CatStepSys M c) {u : Fin M} {w : Fin c → Bool}
    {parent : TreeNode M c} (h : sys.step u w = some parent) :
    sys.isChild parent (sys.childIdx u w) = true ∧
      sys.childNode parent (sys.childIdx u w) = ⟨some u, w⟩ := by
  have hnode : sys.childNode parent (sys.childIdx u w) = ⟨some u, w⟩ := by
    simp only [childNode, slotClean_childIdx, slotFlip_childIdx, TreeNode.mk.injEq, true_and]
    unfold step at h
    unfold stepFlip
    by_cases hh : sys.isHalted u = true
    · simp only [hh, ↓reduceIte, Option.some.injEq] at h
      rw [← h]; simp [hh]
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hnc : sys.nextClean u _ with
      | none => rw [hnc] at h; cases h
      | some p =>
        rw [hnc] at h
        simp only [Option.some.injEq] at h
        rw [← h]; simp
  refine ⟨(sys.isChild_iff_step parent (sys.childIdx u w)).mpr ?_, hnode⟩
  rw [slotClean_childIdx, hnode]
  exact ⟨h, rfl⟩

/-- Least index `≥ start` in `Fin n` satisfying `P`, or `none`. -/
@[expose] def findNext {n : ℕ} (P : Fin n → Bool) (start : ℕ) : Option (Fin n) :=
  ((List.finRange n).filter (fun i => decide (start ≤ i.val) && P i)).head?

/-- Greatest index `< bound` in `Fin n` satisfying `P`, or `none`. -/
@[expose] def findPrev {n : ℕ} (P : Fin n → Bool) (bound : ℕ) : Option (Fin n) :=
  ((List.finRange n).filter (fun i => decide (i.val < bound) && P i)).getLast?

private theorem findNext_eq_some_iff {n : ℕ} (P : Fin n → Bool) (start : ℕ) (j : Fin n) :
    findNext P start = some j ↔
      start ≤ j.val ∧ P j = true ∧ ∀ i : Fin n, start ≤ i.val → P i = true → j ≤ i := by
  unfold findNext
  set L := (List.finRange n).filter (fun i => decide (start ≤ i.val) && P i)
  have hmem : ∀ x, x ∈ L ↔ start ≤ x.val ∧ P x = true := by
    intro x; simp [L]
  have hsorted : L.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter _
  cases hL : L with
  | nil =>
    simp only [List.head?_nil, reduceCtorEq, false_iff, not_and]
    intro hs hp _
    have : j ∈ L := (hmem j).mpr ⟨hs, hp⟩
    rw [hL] at this; cases this
  | cons a tl =>
    simp only [List.head?_cons, Option.some.injEq]
    rw [hL] at hsorted
    have ha_mem : a ∈ L := by rw [hL]; simp
    have ⟨has, hap⟩ := (hmem a).mp ha_mem
    have ha_min : ∀ i : Fin n, start ≤ i.val → P i = true → a ≤ i := by
      intro i his hip
      have hi : i ∈ a :: tl := by rw [← hL]; exact (hmem i).mpr ⟨his, hip⟩
      rcases List.mem_cons.mp hi with rfl | htl
      · exact le_rfl
      · exact (List.rel_of_pairwise_cons hsorted htl).le
    constructor
    · rintro rfl; exact ⟨has, hap, ha_min⟩
    · rintro ⟨hjs, hjp, hj_min⟩
      exact le_antisymm (ha_min j hjs hjp) (hj_min a has hap)

private theorem findNext_eq_none_iff {n : ℕ} (P : Fin n → Bool) (start : ℕ) :
    findNext P start = none ↔ ∀ i : Fin n, start ≤ i.val → P i = false := by
  unfold findNext
  simp only [List.head?_eq_none_iff, List.filter_eq_nil_iff, List.mem_finRange, true_implies,
    Bool.and_eq_true, decide_eq_true_eq, not_and, Bool.not_eq_true]

private theorem findPrev_eq_some_iff {n : ℕ} (P : Fin n → Bool) (bound : ℕ) (j : Fin n) :
    findPrev P bound = some j ↔
      j.val < bound ∧ P j = true ∧ ∀ i : Fin n, i.val < bound → P i = true → i ≤ j := by
  unfold findPrev
  set L := (List.finRange n).filter (fun i => decide (i.val < bound) && P i)
  have hmem : ∀ x, x ∈ L ↔ x.val < bound ∧ P x = true := by
    intro x; simp [L]
  have hsorted : L.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter _
  cases hL : L.reverse with
  | nil =>
    have hLnil : L = [] := List.reverse_eq_nil_iff.mp hL
    simp only [hLnil, List.getLast?_nil, reduceCtorEq, false_iff, not_and]
    intro hb hp _
    have : j ∈ L := (hmem j).mpr ⟨hb, hp⟩
    rw [hLnil] at this; cases this
  | cons a tl =>
    have hlast : L.getLast? = some a := by
      rw [← List.head?_reverse, hL]; rfl
    rw [hlast, Option.some.injEq]
    have ha_mem : a ∈ L := by
      have : a ∈ L.reverse := by rw [hL]; simp
      exact List.mem_reverse.mp this
    have ⟨hab, hap⟩ := (hmem a).mp ha_mem
    have hrev_sorted : L.reverse.Pairwise (· > ·) :=
      List.pairwise_reverse.mpr (hsorted.imp fun h => h)
    rw [hL] at hrev_sorted
    have ha_max : ∀ i : Fin n, i.val < bound → P i = true → i ≤ a := by
      intro i hib hip
      have hi : i ∈ a :: tl := by
        rw [← hL]; exact List.mem_reverse.mpr ((hmem i).mpr ⟨hib, hip⟩)
      rcases List.mem_cons.mp hi with rfl | htl
      · exact le_rfl
      · exact (List.rel_of_pairwise_cons hrev_sorted htl).le
    constructor
    · rintro rfl; exact ⟨hab, hap, ha_max⟩
    · rintro ⟨hjb, hjp, hj_max⟩
      exact le_antisymm (hj_max a hab hap) (ha_max j hjb hjp)

private theorem findPrev_eq_none_iff {n : ℕ} (P : Fin n → Bool) (bound : ℕ) :
    findPrev P bound = none ↔ ∀ i : Fin n, i.val < bound → P i = false := by
  unfold findPrev
  simp only [List.getLast?_eq_none_iff, List.filter_eq_nil_iff, List.mem_finRange, true_implies,
    Bool.and_eq_true, decide_eq_true_eq, not_and, Bool.not_eq_true]

/-- One forward step of the reversible Euler tour on `CatStepSys` (pure function on `EulerCursor`;
each step scans `2 * M` slots via `findNext`, with no formal machine cost model attached). -/
@[expose] def eulerNext (sys : CatStepSys M c) (e : EulerCursor M c) : EulerCursor M c :=
  if e.entering then
    match findNext (sys.isChild e.node) 0 with
    | some idx => ⟨sys.childNode e.node idx, true⟩
    | none => ⟨e.node, false⟩
  else
    match e.node.clean with
    | none => ⟨e.node, true⟩
    | some u =>
      match sys.step u e.node.tape with
      | none => e
      | some parent =>
        let myIdx := sys.childIdx u e.node.tape
        match findNext (sys.isChild parent) (myIdx.val + 1) with
        | some idx => ⟨sys.childNode parent idx, true⟩
        | none => ⟨parent, false⟩

/-- One backward step of the reversible Euler tour (exact inverse of `eulerNext`; pure function on
`EulerCursor`, with no formal machine cost model attached). -/
@[expose] def eulerPrev (sys : CatStepSys M c) (e : EulerCursor M c) : EulerCursor M c :=
  if !e.entering then
    match findPrev (sys.isChild e.node) (2 * M) with
    | some idx => ⟨sys.childNode e.node idx, false⟩
    | none => ⟨e.node, true⟩
  else
    match e.node.clean with
    | none => ⟨e.node, false⟩
    | some u =>
      match sys.step u e.node.tape with
      | none => e
      | some parent =>
        let myIdx := sys.childIdx u e.node.tape
        match findPrev (sys.isChild parent) myIdx.val with
        | some idx => ⟨sys.childNode parent idx, false⟩
        | none => ⟨parent, true⟩

/-- Valid-node predicate: either virtual root or has a valid `sys.step` parent. -/
@[expose] def ValidNode (sys : CatStepSys M c) (v : TreeNode M c) : Prop :=
  match v.clean with
  | none => True
  | some u => (sys.step u v.tape).isSome = true

/-- **Exact left-invertibility of the reversible Euler tour** on every valid node. -/
theorem eulerPrev_eulerNext (sys : CatStepSys M c) (e : EulerCursor M c)
    (hv : sys.ValidNode e.node) :
    sys.eulerPrev (sys.eulerNext e) = e := by
  rcases e with ⟨v, ent⟩
  cases ent with
  | true =>
    simp only [eulerNext, ↓reduceIte]
    cases hf : findNext (sys.isChild v) 0 with
    | none =>
      have hnone := (findNext_eq_none_iff _ _).mp hf
      have hprev : findPrev (sys.isChild v) (2 * M) = none :=
        (findPrev_eq_none_iff _ _).mpr fun i _ => hnone i (Nat.zero_le _)
      simp [eulerPrev, hprev]
    | some idx =>
      obtain ⟨_, hch, hmin⟩ := (findNext_eq_some_iff _ _ _).mp hf
      obtain ⟨hstep, hidx⟩ := (sys.isChild_iff_step v idx).mp hch
      have hprev : findPrev (sys.isChild v) idx.val = none :=
        (findPrev_eq_none_iff _ _).mpr fun i hi => by
          by_contra hne
          have ht : sys.isChild v i = true := by cases hc : sys.isChild v i <;> simp_all
          have hle := hmin i (Nat.zero_le _) ht
          exact absurd hle (not_le_of_gt hi)
      dsimp only [eulerPrev]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change (match sys.step (slotClean idx) (sys.childNode v idx).tape with
        | none => EulerCursor.mk (sys.childNode v idx) true
        | some parent =>
          let myIdx := sys.childIdx (slotClean idx) (sys.childNode v idx).tape
          match findPrev (sys.isChild parent) myIdx.val with
          | some i => EulerCursor.mk (sys.childNode parent i) false
          | none => EulerCursor.mk parent true) = EulerCursor.mk v true
      rw [hstep, hidx]; dsimp only; rw [hprev]
  | false =>
    rcases v with ⟨ou, w⟩
    cases ou with
    | none => simp [eulerNext, eulerPrev]
    | some u =>
      simp only [ValidNode, Option.isSome_iff_exists] at hv
      obtain ⟨parent, hstep⟩ := hv
      obtain ⟨hch_me, hnode_me⟩ := sys.step_isChild hstep
      simp only [eulerNext, Bool.false_eq_true, ↓reduceIte, hstep]
      cases hf : findNext (sys.isChild parent) ((sys.childIdx u w).val + 1) with
      | none =>
        have hnone := (findNext_eq_none_iff _ _).mp hf
        have hprev : findPrev (sys.isChild parent) (2 * M) = some (sys.childIdx u w) := by
          refine (findPrev_eq_some_iff _ _ _).mpr
            ⟨(sys.childIdx u w).isLt, hch_me, fun i _ hi => ?_⟩
          by_contra hgt
          have hlt : (sys.childIdx u w).val + 1 ≤ i.val := by
            have : sys.childIdx u w < i := not_le.mp hgt
            exact this
          have := hnone i hlt
          rw [hi] at this; cases this
        simp only [eulerPrev, Bool.not_false, ↓reduceIte, hprev, hnode_me]
      | some idx =>
        obtain ⟨hgt, hch, hmin⟩ := (findNext_eq_some_iff _ _ _).mp hf
        obtain ⟨hstep2, hidx2⟩ := (sys.isChild_iff_step parent idx).mp hch
        have hprev : findPrev (sys.isChild parent) idx.val = some (sys.childIdx u w) := by
          refine (findPrev_eq_some_iff _ _ _).mpr ⟨by omega, hch_me, fun i hi hci => ?_⟩
          by_contra hlt
          have hge : (sys.childIdx u w).val + 1 ≤ i.val := by
            have : sys.childIdx u w < i := not_le.mp hlt
            exact this
          have hle := hmin i hge hci
          exact absurd hle (not_le_of_gt hi)
        dsimp only [eulerPrev]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        change (match sys.step (slotClean idx) (sys.childNode parent idx).tape with
          | none => EulerCursor.mk (sys.childNode parent idx) true
          | some p =>
            let myIdx := sys.childIdx (slotClean idx) (sys.childNode parent idx).tape
            match findPrev (sys.isChild p) myIdx.val with
            | some i => EulerCursor.mk (sys.childNode p i) false
            | none => EulerCursor.mk p true) = EulerCursor.mk ⟨some u, w⟩ false
        rw [hstep2, hidx2]; dsimp only; rw [hprev]; dsimp only; rw [hnode_me]

/-- **Exact right-invertibility of the reversible Euler tour** on every valid node. -/
theorem eulerNext_eulerPrev (sys : CatStepSys M c) (e : EulerCursor M c)
    (hv : sys.ValidNode e.node) :
    sys.eulerNext (sys.eulerPrev e) = e := by
  rcases e with ⟨v, ent⟩
  cases ent with
  | false =>
    simp only [eulerPrev, Bool.not_false, ↓reduceIte]
    cases hf : findPrev (sys.isChild v) (2 * M) with
    | none =>
      have hnone := (findPrev_eq_none_iff _ _).mp hf
      have hnext : findNext (sys.isChild v) 0 = none :=
        (findNext_eq_none_iff _ _).mpr fun i _ => hnone i i.isLt
      simp [eulerNext, hnext]
    | some idx =>
      obtain ⟨_, hch, hmax⟩ := (findPrev_eq_some_iff _ _ _).mp hf
      obtain ⟨hstep, hidx⟩ := (sys.isChild_iff_step v idx).mp hch
      have hnext : findNext (sys.isChild v) (idx.val + 1) = none :=
        (findNext_eq_none_iff _ _).mpr fun i hi => by
          by_contra hne
          have ht : sys.isChild v i = true := by cases hc : sys.isChild v i <;> simp_all
          have hle := hmax i i.isLt ht
          have : idx.val < i.val := by omega
          exact absurd hle (not_le_of_gt this)
      dsimp only [eulerNext]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (match sys.step (slotClean idx) (sys.childNode v idx).tape with
        | none => EulerCursor.mk (sys.childNode v idx) false
        | some parent =>
          let myIdx := sys.childIdx (slotClean idx) (sys.childNode v idx).tape
          match findNext (sys.isChild parent) (myIdx.val + 1) with
          | some i => EulerCursor.mk (sys.childNode parent i) true
          | none => EulerCursor.mk parent false) = EulerCursor.mk v false
      rw [hstep, hidx]; dsimp only; rw [hnext]
  | true =>
    rcases v with ⟨ou, w⟩
    cases ou with
    | none => simp [eulerPrev, eulerNext]
    | some u =>
      simp only [ValidNode, Option.isSome_iff_exists] at hv
      obtain ⟨parent, hstep⟩ := hv
      obtain ⟨hch_me, hnode_me⟩ := sys.step_isChild hstep
      simp only [eulerPrev, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep]
      cases hf : findPrev (sys.isChild parent) (sys.childIdx u w).val with
      | none =>
        have hnone := (findPrev_eq_none_iff _ _).mp hf
        have hnext : findNext (sys.isChild parent) 0 = some (sys.childIdx u w) := by
          refine (findNext_eq_some_iff _ _ _).mpr ⟨Nat.zero_le _, hch_me, fun i _ hi => ?_⟩
          by_contra hlt
          have hlt' : i.val < (sys.childIdx u w).val := not_le.mp hlt
          have := hnone i hlt'
          rw [hi] at this; cases this
        simp only [eulerNext, ↓reduceIte, hnext, hnode_me]
      | some idx =>
        obtain ⟨hlt, hch, hmax⟩ := (findPrev_eq_some_iff _ _ _).mp hf
        obtain ⟨hstep2, hidx2⟩ := (sys.isChild_iff_step parent idx).mp hch
        have hnext : findNext (sys.isChild parent) (idx.val + 1) = some (sys.childIdx u w) := by
          refine (findNext_eq_some_iff _ _ _).mpr ⟨by omega, hch_me, fun i hi hci => ?_⟩
          by_contra hgt
          have hlt' : i.val < (sys.childIdx u w).val := not_le.mp hgt
          have hle := hmax i hlt' hci
          have : idx.val < i.val := by omega
          exact absurd hle (not_le_of_gt this)
        dsimp only [eulerNext]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change (match sys.step (slotClean idx) (sys.childNode parent idx).tape with
          | none => EulerCursor.mk (sys.childNode parent idx) false
          | some p =>
            let myIdx := sys.childIdx (slotClean idx) (sys.childNode parent idx).tape
            match findNext (sys.isChild p) (myIdx.val + 1) with
            | some i => EulerCursor.mk (sys.childNode p i) true
            | none => EulerCursor.mk p false) = EulerCursor.mk ⟨some u, w⟩ true
        rw [hstep2, hidx2]; dsimp only; rw [hnext]; dsimp only; rw [hnode_me]

/-! ### Finite rooted in-trees `Tree(τ)`, Euler tour traversal, and lossless compression -/

/-- Iterate the parent map `d` times from `v`. -/
@[expose] def parentIter (sys : CatStepSys M c) : ℕ → TreeNode M c → Option (TreeNode M c)
  | 0, v => some v
  | _ + 1, ⟨none, _⟩ => none
  | d + 1, ⟨some u, w⟩ => (sys.step u w).bind (sys.parentIter d)

/-- `v` belongs to the rooted in-tree `Tree(τ)` (including the virtual super-root `⟨none, τ⟩`). -/
@[expose] def inTree (sys : CatStepSys M c) (τ : Fin c → Bool) (v : TreeNode M c) : Prop :=
  ∃ d : ℕ, sys.parentIter d v = some ⟨none, τ⟩

private theorem parentIter_root_eq {sys : CatStepSys M c} {τ : Fin c → Bool} {d : ℕ}
    {v : TreeNode M c} (h : sys.parentIter d ⟨none, τ⟩ = some v) : d = 0 ∧ v = ⟨none, τ⟩ := by
  cases d with
  | zero => exact ⟨rfl, (Option.some.inj h).symm⟩
  | succ d => simp [parentIter] at h

private theorem parentIter_add (sys : CatStepSys M c) (d₁ d₂ : ℕ) (v : TreeNode M c) :
    sys.parentIter (d₁ + d₂) v = (sys.parentIter d₁ v).bind (sys.parentIter d₂) := by
  induction d₁ generalizing v with
  | zero => simp [parentIter]
  | succ d₁ ih =>
    rcases v with ⟨_ | u, w⟩
    · simp [parentIter, Nat.succ_add]
    · rw [Nat.succ_add]
      simp only [parentIter]
      cases h : sys.step u w with
      | none => simp
      | some p => simpa [Option.bind_some] using ih p

private theorem parentIter_unique_root {sys : CatStepSys M c} {v : TreeNode M c}
    {d₁ d₂ : ℕ} {τ₁ τ₂ : Fin c → Bool}
    (h1 : sys.parentIter d₁ v = some ⟨none, τ₁⟩)
    (h2 : sys.parentIter d₂ v = some ⟨none, τ₂⟩) : d₁ = d₂ ∧ τ₁ = τ₂ := by
  wlog hle : d₁ ≤ d₂ generalizing d₁ d₂ τ₁ τ₂
  · obtain ⟨hd, ht⟩ := this h2 h1 (le_of_not_ge hle)
    exact ⟨hd.symm, ht.symm⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [parentIter_add, h1, Option.bind_some] at h2
  obtain ⟨hm, heq⟩ := parentIter_root_eq h2
  exact ⟨by omega, congrArg TreeNode.tape heq.symm⟩

/-- Trees for distinct initial catalytic tapes `τ₁ ≠ τ₂` are disjoint. -/
theorem inTree_disjoint (sys : CatStepSys M c) {τ₁ τ₂ : Fin c → Bool} {v : TreeNode M c}
    (h1 : sys.inTree τ₁ v) (h2 : sys.inTree τ₂ v) : τ₁ = τ₂ := by
  obtain ⟨d₁, hd₁⟩ := h1
  obtain ⟨d₂, hd₂⟩ := h2
  exact (parentIter_unique_root hd₁ hd₂).2

theorem inTree_validNode (sys : CatStepSys M c) {τ : Fin c → Bool} {v : TreeNode M c}
    (hv : sys.inTree τ v) : sys.ValidNode v := by
  rcases v with ⟨_ | u, w⟩
  · trivial
  · obtain ⟨d, hd⟩ := hv
    cases d with
    | zero => simp [parentIter] at hd
    | succ d =>
      simp only [parentIter] at hd
      cases h : sys.step u w with
      | none => rw [h] at hd; simp at hd
      | some _ => simp [ValidNode, h]

private theorem inTree_child (sys : CatStepSys M c) {τ : Fin c → Bool} {v : TreeNode M c}
    (hv : sys.inTree τ v) {idx : Fin (2 * M)} (hch : sys.isChild v idx = true) :
    sys.inTree τ (sys.childNode v idx) := by
  obtain ⟨d, hd⟩ := hv
  obtain ⟨hstep, _⟩ := (sys.isChild_iff_step v idx).mp hch
  refine ⟨d + 1, ?_⟩
  change (sys.step (slotClean idx) (sys.childNode v idx).tape).bind (sys.parentIter d) = _
  rw [hstep, Option.bind_some]
  exact hd

private instance instFintypeTreeNode (M c : ℕ) : Fintype (TreeNode M c) :=
  Fintype.ofEquiv (Option (Fin M) × (Fin c → Bool))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun v => (v.clean, v.tape)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Subtree of descendants of `v` (including `v` itself), as a finite set. -/
private noncomputable def subtreeSet (sys : CatStepSys M c) (v : TreeNode M c) :
    Finset (TreeNode M c) := by
  classical
  exact Finset.univ.filter fun x => ∃ d : ℕ, sys.parentIter d x = some v

private theorem mem_subtreeSet (sys : CatStepSys M c) {v x : TreeNode M c} :
    x ∈ sys.subtreeSet v ↔ ∃ d : ℕ, sys.parentIter d x = some v := by
  classical
  simp [subtreeSet]

private theorem self_mem_subtreeSet (sys : CatStepSys M c) (v : TreeNode M c) :
    v ∈ sys.subtreeSet v :=
  (sys.mem_subtreeSet).mpr ⟨0, rfl⟩

private theorem subtreeSet_child_ssubset (sys : CatStepSys M c) {τ : Fin c → Bool}
    {v : TreeNode M c} (hv : sys.inTree τ v) {idx : Fin (2 * M)}
    (hch : sys.isChild v idx = true) :
    sys.subtreeSet (sys.childNode v idx) ⊂ sys.subtreeSet v := by
  obtain ⟨dv, hdv⟩ := hv
  obtain ⟨hstep, _⟩ := (sys.isChild_iff_step v idx).mp hch
  have hpi1 : sys.parentIter 1 (sys.childNode v idx) = some v := by
    change (sys.step (slotClean idx) (sys.childNode v idx).tape).bind (sys.parentIter 0) = some v
    rw [hstep]; rfl
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩
  · obtain ⟨dx, hdx⟩ := (sys.mem_subtreeSet).mp hx
    refine (sys.mem_subtreeSet).mpr ⟨dx + 1, ?_⟩
    rw [parentIter_add, hdx, Option.bind_some, hpi1]
  · have hv_mem : v ∈ sys.subtreeSet (sys.childNode v idx) := heq ▸ sys.self_mem_subtreeSet v
    obtain ⟨dx, hdx⟩ := (sys.mem_subtreeSet).mp hv_mem
    have h1 : sys.parentIter (dx + 1 + dv) v = some ⟨none, τ⟩ := by
      rw [parentIter_add, parentIter_add, hdx, Option.bind_some, hpi1, Option.bind_some, hdv]
    have h2 := (parentIter_unique_root h1 hdv).1
    omega

/-- Ordered list of valid child slots of `v`. -/
@[expose] def childSlots (sys : CatStepSys M c) (v : TreeNode M c) : List (Fin (2 * M)) :=
  (List.finRange (2 * M)).filter (sys.isChild v)

/-- Ordered list of children of `v`. -/
@[expose] def children (sys : CatStepSys M c) (v : TreeNode M c) : List (TreeNode M c) :=
  (sys.childSlots v).map (sys.childNode v)

/-- Recursive Euler-tour list of the subtree rooted at `v ∈ Tree(τ)` (using well-founded
induction on `(sys.subtreeSet v).card`). -/
private noncomputable def eulerListAux (sys : CatStepSys M c) (τ : Fin c → Bool)
    (v : TreeNode M c) (hv : sys.inTree τ v) : List (EulerCursor M c) :=
  let sub : List (EulerCursor M c) :=
    ((sys.childSlots v).attach.map fun ⟨idx, hidx⟩ =>
      have hch : sys.isChild v idx = true := (List.mem_filter.mp hidx).2
      have _hdec : (sys.subtreeSet (sys.childNode v idx)).card < (sys.subtreeSet v).card :=
        Finset.card_lt_card (sys.subtreeSet_child_ssubset hv hch)
      sys.eulerListAux τ (sys.childNode v idx) (sys.inTree_child hv hch)).flatten
  [⟨v, true⟩] ++ sub ++ [⟨v, false⟩]
termination_by (sys.subtreeSet v).card

private theorem eulerListAux_eq (sys : CatStepSys M c) (τ : Fin c → Bool)
    (v : TreeNode M c) (hv : sys.inTree τ v) :
    sys.eulerListAux τ v hv =
      [⟨v, true⟩] ++
        ((sys.childSlots v).attach.map fun ⟨idx, hidx⟩ =>
          sys.eulerListAux τ (sys.childNode v idx)
            (sys.inTree_child hv (List.mem_filter.mp hidx).2)).flatten ++
      [⟨v, false⟩] := by
  rw [eulerListAux]

/-- Step chain across a sorted list of child tours `b` of `v`. -/
private theorem eulerNext_chain (sys : CatStepSys M c) (v : TreeNode M c) :
    ∀ (s : List (Fin (2 * M))) (b : List (List (EulerCursor M c)))
      (_hlen : b.length = s.length),
      (∀ idx ∈ s, sys.isChild v idx = true) →
      s.Pairwise (· < ·) →
      (∀ (j : ℕ) (hj : j + 1 < s.length) (z : Fin (2 * M)),
        s[j] < z → z < s[j + 1] → sys.isChild v z = false) →
      (∀ (j : ℕ) (hj : j < s.length),
        0 < (b[j]'(by omega)).length ∧
        (b[j]'(by omega)).head? = some ⟨sys.childNode v (s[j]'hj), true⟩ ∧
        (b[j]'(by omega)).getLast? = some ⟨sys.childNode v (s[j]'hj), false⟩ ∧
        ∀ (i : ℕ) (hi : i + 1 < (b[j]'(by omega)).length),
          sys.eulerNext ((b[j]'(by omega))[i]'(by omega)) = (b[j]'(by omega))[i + 1]'hi) →
      ∀ (i : ℕ) (hi : i + 1 < b.flatten.length),
        sys.eulerNext (b.flatten[i]'(by omega)) = b.flatten[i + 1]'hi
  | [], b, hlen, _, _, _, _, i, hi => by
    cases b with
    | nil => simp at hi
    | cons _ _ => simp at hlen
  | a :: rest, b, hlen, hmem, hsort, hg, hb, i, hi => by
    cases b with
    | nil => simp at hlen
    | cons La brest =>
      simp only [List.flatten_cons] at hi ⊢
      have ha := hb 0 (by simp)
      simp only [List.getElem_cons_zero] at ha
      by_cases h1 : i + 1 < La.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact ha.2.2.2 i h1
      · by_cases h2 : i < La.length
        · cases rest with
          | nil =>
            cases brest with
            | nil => simp at hi; omega
            | cons _ _ => simp at hlen
          | cons b0 rest' =>
            cases brest with
            | nil => simp at hlen
            | cons Lb brest' =>
              have hb0 := hb 1 (by simp)
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb0
              have hleft : (La ++ (Lb :: brest').flatten)[i]'(by omega) =
                  ⟨sys.childNode v a, false⟩ := by
                rw [List.getElem_append_left h2]
                have hgl := ha.2.2.1
                rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
                  Option.some.injEq] at hgl
                have hieq : i = La.length - 1 := by omega
                simpa [hieq] using hgl
              have hright : (La ++ (Lb :: brest').flatten)[i + 1]'hi =
                  ⟨sys.childNode v b0, true⟩ := by
                rw [List.getElem_append_right (by omega)]
                have h0 : i + 1 - La.length = 0 := by omega
                simp only [h0, List.flatten_cons]
                rw [List.getElem_append_left hb0.1]
                have hhd := hb0.2.1
                rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hb0.1,
                  Option.some.injEq] at hhd
                exact hhd
              rw [hleft, hright]
              obtain ⟨hstep_a, hidx_a⟩ := (sys.isChild_iff_step v a).mp (hmem a (by simp))
              have hab : a < b0 := List.rel_of_pairwise_cons hsort (by simp)
              have hnext : findNext (sys.isChild v) (a.val + 1) = some b0 := by
                refine (findNext_eq_some_iff _ _ _).mpr ⟨hab, hmem b0 (by simp), fun z hz hcz => ?_⟩
                by_contra hlt_b
                have hgap0 := hg 0 (by simp) z hz (not_le.mp hlt_b)
                rw [hcz] at hgap0; cases hgap0
              dsimp only [eulerNext]
              simp only [Bool.false_eq_true, ↓reduceIte]
              change (match sys.step (slotClean a) (sys.childNode v a).tape with
                | none => EulerCursor.mk (sys.childNode v a) false
                | some parent =>
                  let myIdx := sys.childIdx (slotClean a) (sys.childNode v a).tape
                  match findNext (sys.isChild parent) (myIdx.val + 1) with
                  | some idx => EulerCursor.mk (sys.childNode parent idx) true
                  | none => EulerCursor.mk parent false) = EulerCursor.mk (sys.childNode v b0) true
              rw [hstep_a, hidx_a]; dsimp only; rw [hnext]
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hidx_eq : i + 1 - La.length = (i - La.length) + 1 := by omega
          simp only [hidx_eq]
          exact sys.eulerNext_chain v rest brest (by simp at hlen; omega)
            (fun x hx => hmem x (by simp [hx]))
            (List.pairwise_cons.mp hsort).2
            (fun j hj z hz1 hz2 => hg (j + 1) (by simpa using hj) z hz1 hz2)
            (fun j hj => hb (j + 1) (by simpa using hj))
            (i - La.length) (by rw [List.length_append] at hi; omega)

/-- Generic Euler-tour step chain across `[⟨v, true⟩] ++ bs.flatten ++ [⟨v, false⟩]`. -/
private theorem eulerNext_bracket (sys : CatStepSys M c) (v : TreeNode M c)
    (slots : List (Fin (2 * M))) (bs : List (List (EulerCursor M c)))
    (hsl_mem : ∀ idx : Fin (2 * M), idx ∈ slots ↔ sys.isChild v idx = true)
    (hsl_sort : slots.Pairwise (· < ·))
    (hlen_bs : bs.length = slots.length)
    (hbs : ∀ (j : ℕ) (hj : j < slots.length),
      0 < (bs[j]'(by omega)).length ∧
      (bs[j]'(by omega)).head? = some ⟨sys.childNode v (slots[j]'hj), true⟩ ∧
      (bs[j]'(by omega)).getLast? = some ⟨sys.childNode v (slots[j]'hj), false⟩ ∧
      ∀ (i : ℕ) (hi : i + 1 < (bs[j]'(by omega)).length),
        sys.eulerNext ((bs[j]'(by omega))[i]'(by omega)) = (bs[j]'(by omega))[i + 1]'hi) :
    ∀ (i : ℕ)
      (hi : i + 1 < ([EulerCursor.mk v true] ++ bs.flatten ++ [EulerCursor.mk v false]).length),
      sys.eulerNext
          (([EulerCursor.mk v true] ++ bs.flatten ++ [EulerCursor.mk v false])[i]'(by omega)) =
        ([EulerCursor.mk v true] ++ bs.flatten ++ [EulerCursor.mk v false])[i + 1]'hi := by
  have hgap : ∀ (j : ℕ) (hj : j + 1 < slots.length) (z : Fin (2 * M)),
      slots[j] < z → z < slots[j + 1] → sys.isChild v z = false := by
    intro j hj z hz1 hz2
    by_contra hne
    have hcz : sys.isChild v z = true := by cases h : sys.isChild v z <;> simp_all
    have hz_mem : z ∈ slots := (hsl_mem z).mpr hcz
    obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hz_mem
    have hord : ∀ {p q : ℕ} (hp : p < slots.length) (hq : q < slots.length),
        p < q → slots[p] < slots[q] := fun hp hq hpq =>
      List.pairwise_iff_getElem.mp hsl_sort _ _ hp hq hpq
    have hjlt : j < k := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
      · rw [hkz] at hz1; exact lt_irrefl _ hz1
      · exact lt_asymm (hord hk (by omega) hlt) (hkz ▸ hz1)
    have hklt : k < j + 1 := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
      · rw [hkz] at hz2; exact lt_irrefl _ hz2
      · exact lt_asymm (hord hj hk hlt) (hkz ▸ hz2)
    omega
  intro i hi
  simp only [List.cons_append, List.nil_append] at hi ⊢
  cases slots with
  | nil =>
    cases bs with
    | nil =>
      have hnone : findNext (sys.isChild v) 0 = none :=
        (findNext_eq_none_iff _ _).mpr fun z _ => by
          by_contra hne
          have hcz : sys.isChild v z = true := by cases h : sys.isChild v z <;> simp_all
          exact List.not_mem_nil ((hsl_mem z).mpr hcz)
      simp only [List.flatten_nil, List.nil_append, List.length_cons, List.length_nil] at hi ⊢
      obtain rfl : i = 0 := by omega
      simp [eulerNext, hnone]
    | cons _ _ => simp at hlen_bs
  | cons a rest =>
    cases bs with
    | nil => simp at hlen_bs
    | cons La brest =>
      have ha := hbs 0 (by simp)
      simp only [List.getElem_cons_zero] at ha
      have hsub_pos : 0 < (La :: brest).flatten.length := by
        have h1 : 0 < La.length := ha.1
        rw [List.flatten_cons, List.length_append]; omega
      set fullL := EulerCursor.mk v true :: ((La :: brest).flatten ++ [EulerCursor.mk v false])
      have hfull_len : fullL.length = (La :: brest).flatten.length + 2 := by
        simp [fullL]; omega
      by_cases hi0 : i = 0
      · subst hi0
        have hfirst : findNext (sys.isChild v) 0 = some a := by
          refine (findNext_eq_some_iff _ _ _).mpr
            ⟨Nat.zero_le _, (hsl_mem a).mp (by simp), fun z _ hcz => ?_⟩
          rcases List.mem_cons.mp ((hsl_mem z).mpr hcz) with rfl | hr
          · exact le_rfl
          · exact (List.rel_of_pairwise_cons hsl_sort hr).le
        have hhd := ha.2.1
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem ha.1, Option.some.injEq] at hhd
        have h1 : fullL[0]'(by omega) = EulerCursor.mk v true := rfl
        have h2 : fullL[1]'hi = ⟨sys.childNode v a, true⟩ := by
          simp only [fullL, List.getElem_cons_succ, List.getElem_append_left hsub_pos]
          simp only [List.flatten_cons, List.getElem_append_left ha.1, hhd]
        change sys.eulerNext (fullL[0]'(by omega)) = fullL[1]'hi
        rw [h1, h2]
        simp [eulerNext, hfirst]
      · by_cases hi_in : i < (La :: brest).flatten.length
        · have h1 : fullL[i]'(by omega) = (La :: brest).flatten[i - 1]'(by omega) := by
            have hl1 : fullL[i]'(by omega) = fullL[(i - 1) + 1]'(by omega) := by
              congr 1; omega
            rw [hl1]
            simp only [fullL, List.getElem_cons_succ]
            rw [List.getElem_append_left (by omega)]
          have h2 : fullL[i + 1]'hi = (La :: brest).flatten[(i - 1) + 1]'(by omega) := by
            simp only [fullL, List.getElem_cons_succ, List.getElem_append_left hi_in]
            congr 1; omega
          change sys.eulerNext (fullL[i]'(by omega)) = fullL[i + 1]'hi
          rw [h1, h2]
          exact sys.eulerNext_chain v (a :: rest) (La :: brest) hlen_bs
            (fun idx h => (hsl_mem idx).mp h) hsl_sort hgap hbs (i - 1) (by omega)
        · have hi_eq : i = (La :: brest).flatten.length := by
            change i + 1 < fullL.length at hi; omega
          have hne_s : (a :: rest) ≠ [] := by simp
          let lastIdx := (a :: rest).getLast hne_s
          have hlast_idx : lastIdx = (a :: rest)[(a :: rest).length - 1]'(by simp) :=
            List.getLast_eq_getElem hne_s
          have hlast_spec := hbs ((a :: rest).length - 1) (by simp)
          have hlast_el : (La :: brest).flatten[(La :: brest).flatten.length - 1]'(by omega) =
              ⟨sys.childNode v lastIdx, false⟩ := by
            have hgl : (La :: brest).flatten.getLast? = some ⟨sys.childNode v lastIdx, false⟩ := by
              have hne_b : (La :: brest) ≠ [] := by simp
              have hsplit_b : (La :: brest) =
                  (La :: brest).dropLast ++ [(La :: brest).getLast hne_b] :=
                (List.dropLast_append_getLast hne_b).symm
              have hlen_b : (a :: rest).length - 1 < (La :: brest).length := by
                simp only [List.length_cons] at hlen_bs ⊢; omega
              have hlast_b : (La :: brest).getLast hne_b =
                  (La :: brest)[(a :: rest).length - 1]'hlen_b := by
                rw [List.getLast_eq_getElem hne_b]; congr 1; omega
              rw [hsplit_b, List.flatten_append, List.flatten_singleton, hlast_b,
                List.getLast?_append, hlast_spec.2.2.1, ← hlast_idx]; rfl
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
              Option.some.injEq] at hgl
            exact hgl
          have hno_after : findNext (sys.isChild v) (lastIdx.val + 1) = none := by
            refine (findNext_eq_none_iff _ _).mpr fun z hz => ?_
            by_contra hne
            have hcz : sys.isChild v z = true := by cases h : sys.isChild v z <;> simp_all
            have hz_mem : z ∈ a :: rest := (hsl_mem z).mpr hcz
            have hsplit : a :: rest = (a :: rest).dropLast ++ [lastIdx] :=
              (List.dropLast_append_getLast hne_s).symm
            rw [hsplit] at hz_mem hsl_sort
            rcases List.mem_append.mp hz_mem with hdl | hsing
            · have hlt := (List.pairwise_append.mp hsl_sort).2.2 z hdl lastIdx (by simp)
              exact absurd hlt (not_lt_of_ge (Nat.le_of_succ_le hz))
            · rw [List.mem_singleton.mp hsing] at hz; omega
          obtain ⟨hstep_l, hidx_l⟩ :=
            (sys.isChild_iff_step v lastIdx).mp ((hsl_mem lastIdx).mp (List.getLast_mem hne_s))
          have hlhs : fullL[i]'(by omega) = ⟨sys.childNode v lastIdx, false⟩ := by
            have hl1 : fullL[i]'(by omega) =
                fullL[((La :: brest).flatten.length - 1) + 1]'(by omega) := by
              congr 1; omega
            rw [hl1]
            simp only [fullL, List.getElem_cons_succ]
            rw [List.getElem_append_left (by omega), hlast_el]
          have hrhs : fullL[i + 1]'hi = ⟨v, false⟩ := by
            simp only [fullL, List.getElem_cons_succ]
            rw [List.getElem_append_right (by omega)]
            have h0 : i - (La :: brest).flatten.length = 0 := by omega
            simp only [h0]; rfl
          change sys.eulerNext (fullL[i]'(by omega)) = fullL[i + 1]'hi
          rw [hlhs, hrhs]
          dsimp only [eulerNext]
          simp only [Bool.false_eq_true, ↓reduceIte]
          change (match sys.step (slotClean lastIdx) (sys.childNode v lastIdx).tape with
            | none => EulerCursor.mk (sys.childNode v lastIdx) false
            | some parent =>
              let myIdx := sys.childIdx (slotClean lastIdx) (sys.childNode v lastIdx).tape
              match findNext (sys.isChild parent) (myIdx.val + 1) with
              | some idx => EulerCursor.mk (sys.childNode parent idx) true
              | none => EulerCursor.mk parent false) = EulerCursor.mk v false
          rw [hstep_l, hidx_l]; dsimp only; rw [hno_after]

/-- Core structural properties of `eulerListAux`: head, last, consecutive `eulerNext` steps,
exact node coverage, nodup, and balanced entering/exiting prefix counts. -/
private theorem eulerListAux_spec (sys : CatStepSys M c) (τ : Fin c → Bool) :
    ∀ (n : ℕ) (v : TreeNode M c) (hv : sys.inTree τ v),
      (sys.subtreeSet v).card = n →
      let L := sys.eulerListAux τ v hv
      L.head? = some ⟨v, true⟩ ∧
      L.getLast? = some ⟨v, false⟩ ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length),
        sys.eulerNext (L[i]'(by omega)) = L[i + 1]'hi) ∧
      L.Nodup ∧
      (∀ e ∈ L, e.node ∈ sys.subtreeSet v) ∧
      (∀ x ∈ sys.subtreeSet v, ⟨x, true⟩ ∈ L ∧ ⟨x, false⟩ ∈ L) ∧
      L.length = 2 * (sys.subtreeSet v).card ∧
      (∀ k, 0 < k → k < L.length →
        ((L.take k).filter (fun e => !e.entering)).length <
          ((L.take k).filter (fun e => e.entering)).length) ∧
      (L.filter (fun e => !e.entering)).length = (sys.subtreeSet v).card ∧
      (L.filter (fun e => e.entering)).length = (sys.subtreeSet v).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv hcard
    have hdisj_ch : ∀ {idx₁ idx₂ : Fin (2 * M)},
        sys.isChild v idx₁ = true → sys.isChild v idx₂ = true → idx₁ ≠ idx₂ →
        Disjoint (sys.subtreeSet (sys.childNode v idx₁))
          (sys.subtreeSet (sys.childNode v idx₂)) := by
      intro idx₁ idx₂ h1 h2 hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨dv, hdv⟩ := hv
      obtain ⟨d₁, hd₁⟩ := (sys.mem_subtreeSet).mp hx1
      obtain ⟨d₂, hd₂⟩ := (sys.mem_subtreeSet).mp hx2
      obtain ⟨hs1, hi1⟩ := (sys.isChild_iff_step v idx₁).mp h1
      obtain ⟨hs2, hi2⟩ := (sys.isChild_iff_step v idx₂).mp h2
      have hp1 : sys.parentIter 1 (sys.childNode v idx₁) = some v := by
        change (sys.step (slotClean idx₁) (sys.childNode v idx₁).tape).bind (sys.parentIter 0) = _
        rw [hs1]; rfl
      have hp2 : sys.parentIter 1 (sys.childNode v idx₂) = some v := by
        change (sys.step (slotClean idx₂) (sys.childNode v idx₂).tape).bind (sys.parentIter 0) = _
        rw [hs2]; rfl
      have hr1 : sys.parentIter (d₁ + 1 + dv) x = some ⟨none, τ⟩ := by
        rw [parentIter_add, parentIter_add, hd₁, Option.bind_some, hp1, Option.bind_some, hdv]
      have hr2 : sys.parentIter (d₂ + 1 + dv) x = some ⟨none, τ⟩ := by
        rw [parentIter_add, parentIter_add, hd₂, Option.bind_some, hp2, Option.bind_some, hdv]
      have hd_eq : d₁ = d₂ := by
        have := (parentIter_unique_root hr1 hr2).1
        omega
      subst hd_eq
      rw [hd₁] at hd₂
      have heq := Option.some.inj hd₂
      have hcl : slotClean idx₁ = slotClean idx₂ := by
        have := congrArg TreeNode.clean heq; simpa [childNode] using this
      have ht : (sys.childNode v idx₁).tape = (sys.childNode v idx₂).tape :=
        congrArg TreeNode.tape heq
      exact hne (by rw [← hi1, ← hi2, hcl, ht])
    have hnot_v : ∀ {idx : Fin (2 * M)}, sys.isChild v idx = true →
        v ∉ sys.subtreeSet (sys.childNode v idx) := by
      intro idx hch hmem
      obtain ⟨dv, hdv⟩ := hv
      obtain ⟨dx, hdx⟩ := (sys.mem_subtreeSet).mp hmem
      obtain ⟨hs, _⟩ := (sys.isChild_iff_step v idx).mp hch
      have hp1 : sys.parentIter 1 (sys.childNode v idx) = some v := by
        change (sys.step (slotClean idx) (sys.childNode v idx).tape).bind (sys.parentIter 0) = _
        rw [hs]; rfl
      have h1 : sys.parentIter (dx + 1 + dv) v = some ⟨none, τ⟩ := by
        rw [parentIter_add, parentIter_add, hdx, Option.bind_some, hp1, Option.bind_some, hdv]
      have := (parentIter_unique_root h1 hdv).1
      omega
    -- Partition `subtreeSet v` into `{v}` and the disjoint child subtrees
    have hpart : ∀ x ∈ sys.subtreeSet v,
        x = v ∨ ∃ idx ∈ sys.childSlots v, x ∈ sys.subtreeSet (sys.childNode v idx) := by
      intro x hx
      obtain ⟨dx, hdx⟩ := (sys.mem_subtreeSet).mp hx
      cases dx with
      | zero => left; exact Option.some.inj hdx
      | succ dx =>
        right
        rw [show dx + 1 = dx + 1 from rfl, parentIter_add] at hdx
        cases hmid : sys.parentIter dx x with
        | none => rw [hmid] at hdx; cases hdx
        | some y =>
          rw [hmid, Option.bind_some] at hdx
          rcases y with ⟨_ | uy, wy⟩
          · simp [parentIter] at hdx
          · simp only [parentIter] at hdx
            cases hs : sys.step uy wy with
            | none => rw [hs] at hdx; cases hdx
            | some p =>
              rw [hs, Option.bind_some] at hdx
              have hp : p = v := Option.some.inj hdx
              subst hp
              obtain ⟨hch, hnd⟩ := sys.step_isChild hs
              refine ⟨sys.childIdx uy wy, by simp [childSlots, hch], ?_⟩
              rw [hnd]
              exact (sys.mem_subtreeSet).mpr ⟨dx, hmid⟩
    -- Recursive sublists for each child slot
    let slots := sys.childSlots v
    have hslots_sorted : slots.Pairwise (· < ·) :=
      (List.pairwise_lt_finRange (2 * M)).filter _
    have hslots_nodup : slots.Nodup := hslots_sorted.imp fun h => ne_of_lt h
    let subLists : List (List (EulerCursor M c)) :=
      slots.attach.map fun ⟨idx, hidx⟩ =>
        sys.eulerListAux τ (sys.childNode v idx)
          (sys.inTree_child hv (List.mem_filter.mp hidx).2)
    have hih_slot : ∀ (p : {idx // idx ∈ slots}),
        let idx := p.val
        let hch := (List.mem_filter.mp p.property).2
        let Lc := sys.eulerListAux τ (sys.childNode v idx) (sys.inTree_child hv hch)
        Lc.head? = some ⟨sys.childNode v idx, true⟩ ∧
        Lc.getLast? = some ⟨sys.childNode v idx, false⟩ ∧
        (∀ (i : ℕ) (hi : i + 1 < Lc.length),
          sys.eulerNext (Lc[i]'(by omega)) = Lc[i + 1]'hi) ∧
        Lc.Nodup ∧
        (∀ e ∈ Lc, e.node ∈ sys.subtreeSet (sys.childNode v idx)) ∧
        (∀ x ∈ sys.subtreeSet (sys.childNode v idx), ⟨x, true⟩ ∈ Lc ∧ ⟨x, false⟩ ∈ Lc) ∧
        Lc.length = 2 * (sys.subtreeSet (sys.childNode v idx)).card ∧
        (∀ k, 0 < k → k < Lc.length →
          ((Lc.take k).filter (fun e => !e.entering)).length <
            ((Lc.take k).filter (fun e => e.entering)).length) ∧
        (Lc.filter (fun e => !e.entering)).length = (sys.subtreeSet (sys.childNode v idx)).card ∧
        (Lc.filter (fun e => e.entering)).length = (sys.subtreeSet (sys.childNode v idx)).card := by
      intro ⟨idx, hidx⟩
      have hch := (List.mem_filter.mp hidx).2
      have hlt : (sys.subtreeSet (sys.childNode v idx)).card < n := by
        rw [← hcard]; exact Finset.card_lt_card (sys.subtreeSet_child_ssubset hv hch)
      exact ih _ hlt (sys.childNode v idx) (sys.inTree_child hv hch) rfl
    -- Cardinality sum: `|subtree v| = 1 + ∑_{idx ∈ slots} |subtree (child idx)|`
    have hcard_sum : (sys.subtreeSet v).card =
        1 + (slots.map fun idx => (sys.subtreeSet (sys.childNode v idx)).card).sum := by
      have hfin_eq : sys.subtreeSet v =
          insert v (slots.toFinset.biUnion fun idx => sys.subtreeSet (sys.childNode v idx)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset]
        constructor
        · exact hpart x
        · rintro (rfl | ⟨idx, hidx, hx⟩)
          · exact sys.self_mem_subtreeSet x
          · exact (sys.subtreeSet_child_ssubset hv (List.mem_filter.mp hidx).2).subset hx
      rw [hfin_eq, Finset.card_insert_of_notMem, Finset.card_biUnion]
      · rw [add_comm]
        congr 1
        rw [← List.sum_toFinset _ hslots_nodup]
      · intro i hi j hj hne
        exact hdisj_ch (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
          (List.mem_filter.mp (List.mem_toFinset.mp hj)).2 hne
      · simp only [Finset.mem_biUnion, List.mem_toFinset, not_exists, not_and]
        intro idx hidx
        exact hnot_v (List.mem_filter.mp hidx).2
    -- Helper on flattened child lists
    have hflat_len : subLists.flatten.length =
        2 * (slots.map fun idx => (sys.subtreeSet (sys.childNode v idx)).card).sum := by
      rw [List.length_flatten, List.map_map]
      have hmap : subLists.map List.length =
          slots.map (fun idx => 2 * (sys.subtreeSet (sys.childNode v idx)).card) := by
        refine List.ext_getElem (by simp [subLists]) fun i h1 h2 => ?_
        simp only [subLists, List.getElem_map, List.getElem_attach]
        exact (hih_slot ⟨slots[i]'(by simpa using h2), List.getElem_mem _⟩).2.2.2.2.2.2.1
      rw [← List.map_map, hmap, ← List.sum_map_mul_left]
    have hflat_exit : (subLists.flatten.filter (fun e => !e.entering)).length =
        (slots.map fun idx => (sys.subtreeSet (sys.childNode v idx)).card).sum := by
      rw [List.filter_flatten, List.length_flatten]
      have hmap : (subLists.map (List.filter fun e => !e.entering)).map List.length =
          slots.map (fun idx => (sys.subtreeSet (sys.childNode v idx)).card) := by
        refine List.ext_getElem (by simp [subLists]) fun i h1 h2 => ?_
        simp only [subLists, List.getElem_map, List.getElem_attach]
        exact (hih_slot ⟨slots[i]'(by simpa using h2), List.getElem_mem _⟩).2.2.2.2.2.2.2.2.1
      rw [hmap]
    have hflat_enter : (subLists.flatten.filter (fun e => e.entering)).length =
        (slots.map fun idx => (sys.subtreeSet (sys.childNode v idx)).card).sum := by
      rw [List.filter_flatten, List.length_flatten]
      have hmap : (subLists.map (List.filter fun e => e.entering)).map List.length =
          slots.map (fun idx => (sys.subtreeSet (sys.childNode v idx)).card) := by
        refine List.ext_getElem (by simp [subLists]) fun i h1 h2 => ?_
        simp only [subLists, List.getElem_map, List.getElem_attach]
        exact (hih_slot ⟨slots[i]'(by simpa using h2), List.getElem_mem _⟩).2.2.2.2.2.2.2.2.2
      rw [hmap]
    -- Prefix balance on balanced blocks: `#exit ≤ #enter` on every prefix of `subLists.flatten`
    have hflat_bal : ∀ (bs : List (List (EulerCursor M c))),
        (∀ b ∈ bs,
          (b.filter (fun e => !e.entering)).length = (b.filter (fun e => e.entering)).length ∧
          ∀ k, 0 < k → k < b.length →
            ((b.take k).filter (fun e => !e.entering)).length <
              ((b.take k).filter (fun e => e.entering)).length) →
        ∀ k ≤ bs.flatten.length,
          ((bs.flatten.take k).filter (fun e => !e.entering)).length ≤
            ((bs.flatten.take k).filter (fun e => e.entering)).length := by
      intro bs hbs
      induction bs with
      | nil =>
        intro k hk
        simp only [List.flatten_nil, List.length_nil, Nat.le_zero] at hk
        subst hk; simp
      | cons b rest ihb =>
        intro k hk
        have hb := hbs b (by simp)
        have hrest : ∀ b' ∈ rest, _ := fun b' hb' => hbs b' (by simp [hb'])
        simp only [List.flatten_cons] at hk ⊢
        by_cases hkb : k ≤ b.length
        · rw [List.take_append_of_le_length hkb]
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp
          · rcases lt_or_eq_of_le hkb with hlt | rfl
            · exact (hb.2 k hkpos hlt).le
            · simp [hb.1]
        · rw [List.take_append, List.take_of_length_le (by omega), List.filter_append,
            List.filter_append, List.length_append, List.length_append, hb.1]
          have hrem := ihb hrest (k - b.length) (by rw [List.length_append] at hk; omega)
          omega
    -- Consecutive `eulerNext` step property on `[⟨v, true⟩] ++ subLists.flatten ++ [⟨v, false⟩]`
    have hL_eq : sys.eulerListAux τ v hv = [⟨v, true⟩] ++ subLists.flatten ++ [⟨v, false⟩] :=
      sys.eulerListAux_eq τ v hv
    set L := sys.eulerListAux τ v hv
    have hhead : L.head? = some ⟨v, true⟩ := by rw [hL_eq]; rfl
    have hlast : L.getLast? = some ⟨v, false⟩ := by
      rw [hL_eq, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
    have hlen : L.length = 2 * (sys.subtreeSet v).card := by
      rw [hL_eq]; simp only [List.length_append, List.length_singleton, hflat_len, hcard_sum]
      omega
    have hexit : (L.filter (fun e => !e.entering)).length = (sys.subtreeSet v).card := by
      rw [hL_eq]
      simp only [List.filter_append, List.filter_cons, List.filter_nil, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_nil,
        List.length_singleton, hflat_exit, hcard_sum]
      omega
    have henter : (L.filter (fun e => e.entering)).length = (sys.subtreeSet v).card := by
      rw [hL_eq]
      simp only [List.filter_append, List.filter_cons, List.filter_nil, Bool.false_eq_true,
        ↓reduceIte, List.length_append, List.length_nil, List.length_singleton, hflat_enter,
        hcard_sum]
      omega
    have hbal : ∀ k, 0 < k → k < L.length →
        ((L.take k).filter (fun e => !e.entering)).length <
          ((L.take k).filter (fun e => e.entering)).length := by
      intro k hk0 hklt
      rw [hL_eq] at hklt ⊢
      have hsub_len : k - 1 ≤ subLists.flatten.length := by
        simp only [List.length_append, List.length_singleton] at hklt; omega
      have htake :
          (([EulerCursor.mk v true] ++ subLists.flatten ++ [EulerCursor.mk v false]).take k) =
          EulerCursor.mk v true :: (subLists.flatten.take (k - 1)) := by
        rw [List.take_append_of_le_length
          (by simp only [List.length_append, List.length_singleton]; omega)]
        cases k with
        | zero => omega
        | succ k' => simp
      rw [htake]
      simp only [List.filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hb := hflat_bal subLists (fun b hb => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
        have hp := hih_slot p
        exact ⟨by rw [hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2], hp.2.2.2.2.2.2.2.1⟩)
        (k - 1) hsub_len
      omega
    -- Membership, coverage, and nodup
    have hmem_sub : ∀ e ∈ L, e.node ∈ sys.subtreeSet v := by
      intro e he
      rw [hL_eq] at he
      rcases List.mem_append.mp he with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · rw [List.mem_singleton.mp h1a]; exact sys.self_mem_subtreeSet v
        · obtain ⟨Lc, hLc, he'⟩ := List.mem_flatten.mp h1b
          obtain ⟨⟨idx, hidx⟩, _, rfl⟩ := List.mem_map.mp hLc
          exact (sys.subtreeSet_child_ssubset hv (List.mem_filter.mp hidx).2).subset
            ((hih_slot ⟨idx, hidx⟩).2.2.2.2.1 e he')
      · rw [List.mem_singleton.mp h2]; exact sys.self_mem_subtreeSet v
    have hcov : ∀ x ∈ sys.subtreeSet v, ⟨x, true⟩ ∈ L ∧ ⟨x, false⟩ ∈ L := by
      intro x hx
      rw [hL_eq]
      rcases hpart x hx with rfl | ⟨idx, hidx, hxc⟩
      · simp
      · have hc := (hih_slot ⟨idx, hidx⟩).2.2.2.2.2.1 x hxc
        have hmem_flat : ∀ b, ⟨x, b⟩ ∈ sys.eulerListAux τ (sys.childNode v idx)
            (sys.inTree_child hv (List.mem_filter.mp hidx).2) →
            ⟨x, b⟩ ∈ subLists.flatten := fun b hb =>
          List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_attach _ _, rfl⟩, hb⟩
        exact ⟨List.mem_append_left _ (List.mem_append_right _ (hmem_flat true hc.1)),
          List.mem_append_left _ (List.mem_append_right _ (hmem_flat false hc.2))⟩
    have hnodup : L.Nodup := by
      have hflat_nodup : subLists.flatten.Nodup := by
        rw [List.nodup_flatten]
        refine ⟨fun b hb => ?_, ?_⟩
        · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
          exact (hih_slot p).2.2.2.1
        · rw [List.pairwise_map]
          have hpw : slots.attach.Pairwise (fun p q => p.val ≠ q.val) := by
            have h1 : (slots.attach.map Subtype.val).Pairwise (· ≠ ·) := by
              simpa [List.Nodup] using hslots_nodup
            exact List.pairwise_map.mp h1
          refine hpw.imp fun {p q} hpq => ?_
          intro e he1 he2
          have hm1 := (hih_slot p).2.2.2.2.1 e he1
          have hm2 := (hih_slot q).2.2.2.2.1 e he2
          exact Finset.disjoint_left.mp
            (hdisj_ch (List.mem_filter.mp p.property).2 (List.mem_filter.mp q.property).2 hpq) hm1
                hm2
      have hnot_in_flat : ∀ b : Bool, ⟨v, b⟩ ∉ subLists.flatten := by
        intro b hm
        obtain ⟨L', hL', he'⟩ := List.mem_flatten.mp hm
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hL'
        have hm' := (hih_slot p).2.2.2.2.1 ⟨v, b⟩ he'
        exact hnot_v (List.mem_filter.mp p.property).2 hm'
      rw [hL_eq, List.append_assoc, List.singleton_append, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hm
        rcases List.mem_append.mp hm with hf | hs
        · exact hnot_in_flat true hf
        · have heq := List.mem_singleton.mp hs
          cases heq
      · rw [List.nodup_append]
        exact ⟨hflat_nodup, List.nodup_singleton _, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; intro heq; subst heq; exact hnot_in_flat false ha⟩
    -- Consecutive `eulerNext` steps via `eulerNext_bracket`
    have hsteps : ∀ (i : ℕ) (hi : i + 1 < L.length),
        sys.eulerNext (L[i]'(by omega)) = L[i + 1]'hi := by
      have hbr := sys.eulerNext_bracket v slots subLists
        (fun idx => by simp [slots, childSlots]) hslots_sorted (by simp [subLists])
        (fun j hj => by
          have hj_s : slots[j]'hj ∈ slots := List.getElem_mem hj
          have hp := hih_slot ⟨slots[j]'hj, hj_s⟩
          dsimp only at hp
          have hpos : 0 < (sys.subtreeSet (sys.childNode v (slots[j]'hj))).card :=
            Finset.card_pos.mpr ⟨_, sys.self_mem_subtreeSet _⟩
          have hsub_eq : subLists[j]'(by simp [subLists]; omega) =
              sys.eulerListAux τ (sys.childNode v (slots[j]'hj))
                (sys.inTree_child hv (List.mem_filter.mp hj_s).2) := by
            simp [subLists]
          simp only [hsub_eq]
          exact ⟨by rw [hp.2.2.2.2.2.2.1]; omega, hp.1, hp.2.1, hp.2.2.1⟩)
      intro i hi
      simpa only [hL_eq] using hbr i (by simpa only [hL_eq] using hi)
    exact ⟨hhead, hlast, hsteps, hnodup, hmem_sub, hcov, hlen, hbal, hexit, henter⟩

/-- Full Euler tour list of `Tree(τ)` starting at `(⟨none, τ⟩, true)`. -/
private noncomputable def rootTour (sys : CatStepSys M c) (τ : Fin c → Bool) :
    List (EulerCursor M c) :=
  sys.eulerListAux τ ⟨none, τ⟩ ⟨0, rfl⟩

/-- Non-root tree size `|Tree(τ)|` (excluding the virtual super-root `⟨none, τ⟩`). -/
noncomputable def treeSize (sys : CatStepSys M c) (τ : Fin c → Bool) : ℕ :=
  (sys.subtreeSet ⟨none, τ⟩).card - 1

/-- Pre-order list of non-root nodes `(u, w)` in `Tree(τ)`. -/
noncomputable def preOrderNodes (sys : CatStepSys M c) (τ : Fin c → Bool) :
    List (Fin M × (Fin c → Bool)) :=
  ((sys.rootTour τ).filter fun e => e.entering && e.node.clean.isSome).filterMap fun e =>
    e.node.clean.map fun u => (u, e.node.tape)

theorem length_preOrderNodes (sys : CatStepSys M c) (τ : Fin c → Bool) :
    (sys.preOrderNodes τ).length = sys.treeSize τ := by
  set L := sys.eulerListAux τ ⟨none, τ⟩ ⟨0, rfl⟩
  have hsp := sys.eulerListAux_spec τ _ ⟨none, τ⟩ ⟨0, rfl⟩ rfl
  dsimp only at hsp
  change L.head? = some ⟨⟨none, τ⟩, true⟩ ∧ L.getLast? = some ⟨⟨none, τ⟩, false⟩ ∧
    (∀ (i : ℕ) (hi : i + 1 < L.length), sys.eulerNext (L[i]'(by omega)) = L[i + 1]'hi) ∧
    L.Nodup ∧ (∀ e ∈ L, e.node ∈ sys.subtreeSet ⟨none, τ⟩) ∧
    (∀ x ∈ sys.subtreeSet ⟨none, τ⟩, ⟨x, true⟩ ∈ L ∧ ⟨x, false⟩ ∈ L) ∧
    L.length = 2 * (sys.subtreeSet ⟨none, τ⟩).card ∧
    (∀ k, 0 < k → k < L.length →
      ((L.take k).filter (fun e => !e.entering)).length <
        ((L.take k).filter (fun e => e.entering)).length) ∧
    (L.filter (fun e => !e.entering)).length = (sys.subtreeSet ⟨none, τ⟩).card ∧
    (L.filter (fun e => e.entering)).length = (sys.subtreeSet ⟨none, τ⟩).card at hsp
  have hhd : L = ⟨⟨none, τ⟩, true⟩ :: L.tail := by
    cases h : L with
    | nil => have h1 := hsp.1; rw [h] at h1; cases h1
    | cons a tl =>
      have h1 := hsp.1; rw [h, List.head?_cons, Option.some.injEq] at h1
      subst h1; rfl
  have htail_clean : ∀ e ∈ L.tail, e.node.clean.isSome = true ∨ e = ⟨⟨none, τ⟩, false⟩ := by
    intro e he
    have heL : e ∈ L := by rw [hhd]; exact List.mem_cons_of_mem _ he
    rcases e with ⟨⟨ou, w⟩, ent⟩
    cases ou with
    | some u => left; rfl
    | none =>
      right
      have hmem := hsp.2.2.2.2.1 ⟨⟨none, w⟩, ent⟩ heL
      obtain ⟨d, hd⟩ := (sys.mem_subtreeSet).mp hmem
      obtain ⟨_, heq⟩ := parentIter_root_eq hd
      have hw : w = τ := congrArg TreeNode.tape heq.symm
      subst hw
      cases ent with
      | false => rfl
      | true =>
        have hnd := hsp.2.2.2.1
        rw [hhd, List.nodup_cons] at hnd
        exact absurd he hnd.1
  have hlen_fm : ∀ l : List (EulerCursor M c),
      (∀ e ∈ l, e.node.clean.isSome = true) →
      (l.filterMap fun e => e.node.clean.map fun u => (u, e.node.tape)).length = l.length := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a tl ih =>
      have ha := hl a (by simp)
      cases hcl : a.node.clean with
      | none => rw [hcl] at ha; cases ha
      | some u => simp [hcl, ih fun e he => hl e (by simp [he])]
  unfold preOrderNodes treeSize rootTour
  change ((L.filter fun e => e.entering && e.node.clean.isSome).filterMap fun e =>
    e.node.clean.map fun u => (u, e.node.tape)).length = (sys.subtreeSet ⟨none, τ⟩).card - 1
  rw [hlen_fm _ (fun e he => (Bool.and_eq_true _ _).mp (List.mem_filter.mp he).2 |>.2)]
  have hfilt : (L.filter fun e => e.entering && e.node.clean.isSome) =
      (L.tail.filter fun e => e.entering) := by
    conv_lhs => rw [hhd]
    simp only [List.filter_cons, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine List.filter_congr fun e he => ?_
    rcases htail_clean e he with hsome | rfl
    · simp [hsome]
    · simp
  rw [hfilt]
  have henter := hsp.2.2.2.2.2.2.2.2.2
  rw [hhd, List.filter_cons] at henter
  simp only [↓reduceIte, List.length_cons] at henter
  omega

/-- Public membership characterization of `preOrderNodes`: `(u, w)` appears in
`sys.preOrderNodes τ` iff `⟨some u, w⟩` lies in `Tree(τ)`. -/
theorem mem_preOrderNodes_iff (sys : CatStepSys M c) (τ : Fin c → Bool)
    (v : Fin M × (Fin c → Bool)) :
    v ∈ sys.preOrderNodes τ ↔ sys.inTree τ ⟨some v.1, v.2⟩ := by
  have hsp := sys.eulerListAux_spec τ _ ⟨none, τ⟩ ⟨0, rfl⟩ rfl
  dsimp only at hsp
  constructor
  · intro hv
    rw [preOrderNodes, List.mem_filterMap] at hv
    obtain ⟨e, heF, hmap⟩ := hv
    have heL : e ∈ sys.rootTour τ := (List.mem_filter.mp heF).1
    rcases e with ⟨⟨ou, w⟩, ent⟩
    cases ou with
    | none => simp at hmap
    | some u =>
      simp only [Option.map_some, Option.some.injEq] at hmap
      rcases hmap with rfl
      exact (sys.mem_subtreeSet).mp (hsp.2.2.2.2.1 _ heL)
  · intro hv
    have hmem_sub : ⟨some v.1, v.2⟩ ∈ sys.subtreeSet ⟨none, τ⟩ := (sys.mem_subtreeSet).mpr hv
    have hmem_tour : ⟨⟨some v.1, v.2⟩, true⟩ ∈ sys.rootTour τ :=
      (hsp.2.2.2.2.2.1 _ hmem_sub).1
    rw [preOrderNodes, List.mem_filterMap]
    exact ⟨⟨⟨some v.1, v.2⟩, true⟩, List.mem_filter.mpr ⟨hmem_tour, rfl⟩, rfl⟩

/-- `preOrderNodes τ` lists each non-root node of `Tree(τ)` without duplicates. -/
theorem nodup_preOrderNodes (sys : CatStepSys M c) (τ : Fin c → Bool) :
    (sys.preOrderNodes τ).Nodup := by
  have hsp := sys.eulerListAux_spec τ _ ⟨none, τ⟩ ⟨0, rfl⟩ rfl
  dsimp only at hsp
  have haux : ∀ l : List (EulerCursor M c), l.Nodup →
      (∀ e ∈ l, e.entering = true ∧ e.node.clean.isSome = true) →
      (l.filterMap fun e => e.node.clean.map fun u => (u, e.node.tape)).Nodup := by
    intro l hnd hall
    induction l with
    | nil => exact List.nodup_nil
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨ha_ent, ha_some⟩ := hall a (by simp)
      rcases a with ⟨⟨_ | u, w⟩, ent⟩
      · cases ha_some
      · simp only [List.filterMap_cons, Option.map_some, List.nodup_cons]
        refine ⟨fun hmem => hnd.1 ?_, ih hnd.2 fun e he => hall e (by simp [he])⟩
        rw [List.mem_filterMap] at hmem
        obtain ⟨e, he, hmap⟩ := hmem
        obtain ⟨he_ent, _⟩ := hall e (by simp [he])
        rcases e with ⟨⟨_ | u', w'⟩, ent'⟩
        · cases hmap
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
          obtain ⟨rfl, rfl⟩ := hmap
          have hent : ent' = ent := he_ent.trans ha_ent.symm
          subst hent
          exact he
  exact haux _ (hsp.2.2.2.1.filter _) fun e he =>
    (Bool.and_eq_true _ _).mp (List.mem_filter.mp he).2

/-- Public cardinality characterization of `treeSize`: `sys.treeSize τ` equals the number of
non-root nodes `(u, w)` in `Tree(τ)`. -/
theorem treeSize_eq (sys : CatStepSys M c) (τ : Fin c → Bool) :
    sys.treeSize τ =
      Nat.card {v : Fin M × (Fin c → Bool) // sys.inTree τ ⟨some v.1, v.2⟩} := by
  classical
  rw [← sys.length_preOrderNodes τ, ← List.toFinset_card_of_nodup (sys.nodup_preOrderNodes τ),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext v
  simp [sys.mem_preOrderNodes_iff]

/-- Iterating `eulerNext` traces `rootTour τ` step by step. -/
private theorem eulerNext_iterate_rootTour (sys : CatStepSys M c) (τ : Fin c → Bool) :
    ∀ (t : ℕ) (ht : t < (sys.rootTour τ).length),
      sys.eulerNext^[t] ⟨⟨none, τ⟩, true⟩ = (sys.rootTour τ)[t]'ht := by
  have hsp := sys.eulerListAux_spec τ _ ⟨none, τ⟩ ⟨0, rfl⟩ rfl
  dsimp only at hsp
  intro t
  induction t with
  | zero =>
    intro ht
    have hhd : (sys.rootTour τ).head? = some ⟨⟨none, τ⟩, true⟩ := hsp.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem ht, Option.some.injEq] at hhd
    exact hhd.symm
  | succ t ih =>
    intro ht
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact hsp.2.2.1 t ht

/-- One forward Euler-tour step `eulerNext` preserves membership in `sys.inTree τ`. -/
theorem inTree_eulerNext (sys : CatStepSys M c) (τ : Fin c → Bool) (e : EulerCursor M c)
    (he : sys.inTree τ e.node) : sys.inTree τ (sys.eulerNext e).node := by
  rcases e with ⟨v, ent⟩
  cases ent with
  | true =>
    simp only [eulerNext, ↓reduceIte]
    cases hf : findNext (sys.isChild v) 0 with
    | none => exact he
    | some idx =>
      exact sys.inTree_child he ((findNext_eq_some_iff _ _ _).mp hf).2.1
  | false =>
    rcases v with ⟨_ | u, w⟩
    · exact he
    · obtain ⟨d, hd⟩ := he
      cases d with
      | zero => simp [parentIter] at hd
      | succ d =>
        simp only [parentIter] at hd
        cases hs : sys.step u w with
        | none => rw [hs] at hd; cases hd
        | some p =>
          rw [hs, Option.bind_some] at hd
          have hp : sys.inTree τ p := ⟨d, hd⟩
          simp only [eulerNext, Bool.false_eq_true, ↓reduceIte, hs]
          cases hf : findNext (sys.isChild p) ((sys.childIdx u w).val + 1) with
          | none => exact hp
          | some idx =>
            exact sys.inTree_child hp ((findNext_eq_some_iff _ _ _).mp hf).2.1

/-- Walking forward from `⟨⟨none, τ⟩, true⟩` for `t` steps, `eulerPrev^[t]` returns to the root. -/
theorem eulerPrev_eulerNext_iterate (sys : CatStepSys M c) (τ : Fin c → Bool) :
    ∀ (t : ℕ) (e : EulerCursor M c), sys.inTree τ e.node →
      sys.eulerPrev^[t] (sys.eulerNext^[t] e) = e := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro e he
    rw [Function.iterate_succ_apply' (f := sys.eulerPrev),
      Function.iterate_succ_apply (f := sys.eulerNext),
      ih (sys.eulerNext e) (sys.inTree_eulerNext τ e he),
      sys.eulerPrev_eulerNext e (sys.inTree_validNode he)]

/-- **Euler-tour pre-order walk bound**: for every `k < sys.treeSize τ`, there is a unique step
count `0 < t ≤ 2 * k + 1` such that `eulerNext^[t] ⟨⟨none, τ⟩, true⟩` lands on the `k`-th
pre-order non-root node `(u*, w*)` (with `entering = true`), never revisits root strictly before
`t`, enters exactly `k` non-root nodes strictly before `t`, and `eulerPrev^[t]` restores
`⟨⟨none, τ⟩, true⟩`. -/
theorem euler_preOrder_bound (sys : CatStepSys M c) (τ : Fin c → Bool) {k : ℕ}
    (hk : k < sys.treeSize τ) :
    let v := (sys.preOrderNodes τ)[k]'(by rw [length_preOrderNodes]; exact hk)
    ∃ t : ℕ, 0 < t ∧ t ≤ 2 * k + 1 ∧
      t < 2 * (sys.treeSize τ + 1) ∧
      sys.eulerNext^[t] ⟨⟨none, τ⟩, true⟩ = ⟨⟨some v.1, v.2⟩, true⟩ ∧
      sys.eulerPrev^[t] ⟨⟨some v.1, v.2⟩, true⟩ = ⟨⟨none, τ⟩, true⟩ ∧
      (∀ r, 0 < r → r ≤ t → (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).node.clean.isSome = true) ∧
      ((List.range t).filter fun r =>
        0 < r ∧ (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).entering).length = k := by
  set L := sys.eulerListAux τ ⟨none, τ⟩ ⟨0, rfl⟩
  have hsp := sys.eulerListAux_spec τ _ ⟨none, τ⟩ ⟨0, rfl⟩ rfl
  dsimp only at hsp
  change L.head? = some ⟨⟨none, τ⟩, true⟩ ∧ L.getLast? = some ⟨⟨none, τ⟩, false⟩ ∧
    (∀ (i : ℕ) (hi : i + 1 < L.length), sys.eulerNext (L[i]'(by omega)) = L[i + 1]'hi) ∧
    L.Nodup ∧ (∀ e ∈ L, e.node ∈ sys.subtreeSet ⟨none, τ⟩) ∧
    (∀ x ∈ sys.subtreeSet ⟨none, τ⟩, ⟨x, true⟩ ∈ L ∧ ⟨x, false⟩ ∈ L) ∧
    L.length = 2 * (sys.subtreeSet ⟨none, τ⟩).card ∧
    (∀ k, 0 < k → k < L.length →
      ((L.take k).filter (fun e => !e.entering)).length <
        ((L.take k).filter (fun e => e.entering)).length) ∧
    (L.filter (fun e => !e.entering)).length = (sys.subtreeSet ⟨none, τ⟩).card ∧
    (L.filter (fun e => e.entering)).length = (sys.subtreeSet ⟨none, τ⟩).card at hsp
  have hL_len_tree : L.length = 2 * (sys.treeSize τ + 1) := by
    have hpos : 0 < (sys.subtreeSet ⟨none, τ⟩).card :=
      Finset.card_pos.mpr ⟨_, sys.self_mem_subtreeSet ⟨none, τ⟩⟩
    have hl := hsp.2.2.2.2.2.2.1
    unfold treeSize; omega
  have hhd : L = ⟨⟨none, τ⟩, true⟩ :: L.tail := by
    cases h : L with
    | nil => have h1 := hsp.1; rw [h] at h1; cases h1
    | cons a tl =>
      have h1 := hsp.1; rw [h, List.head?_cons, Option.some.injEq] at h1
      subst h1; rfl
  have hLpos : 0 < L.length := by rw [hL_len_tree]; omega
  have hlast_eq : L[L.length - 1]'(by omega) = ⟨⟨none, τ⟩, false⟩ := by
    have hgl := hsp.2.1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hgl
    exact hgl
  have hmid_some : ∀ (r : ℕ) (hr0 : 0 < r) (hr : r + 1 < L.length),
      (L[r]'(by omega)).node.clean.isSome = true := by
    intro r hr0 hr
    cases hcl : (L[r]'(by omega)).node.clean with
    | some _ => rfl
    | none =>
      exfalso
      have hmem := hsp.2.2.2.2.1 (L[r]'(by omega)) (List.getElem_mem _)
      obtain ⟨d, hd⟩ := (sys.mem_subtreeSet).mp hmem
      have hrw : (L[r]'(by omega)).node = ⟨none, (L[r]'(by omega)).node.tape⟩ := by
        cases hnd : (L[r]'(by omega)).node; simp [hnd] at hcl; simp [hcl]
      rw [hrw] at hd
      obtain ⟨_, heq⟩ := parentIter_root_eq hd
      have ht : (L[r]'(by omega)).node.tape = τ := congrArg TreeNode.tape heq.symm
      cases hent : (L[r]'(by omega)).entering with
      | true =>
        have h0 : L[0]'hLpos = ⟨⟨none, τ⟩, true⟩ := by
          have h1 := hsp.1
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hLpos, Option.some.injEq] at h1
          exact h1
        have heq0 : L[r]'(by omega) = L[0]'hLpos := by
          rw [h0]
          cases hLr : L[r]'(by omega) with
          | mk nd ent =>
            cases nd with
            | mk cl tp =>
              simp only [hLr] at hcl ht hent
              subst hcl; subst ht; subst hent; rfl
        have hidx : (⟨r, by omega⟩ : Fin L.length) = ⟨0, hLpos⟩ :=
          List.nodup_iff_injective_getElem.mp hsp.2.2.2.1 heq0
        have hv : r = 0 := congrArg Fin.val hidx
        omega
      | false =>
        have heq1 : L[r]'(by omega) = L[L.length - 1]'(by omega) := by
          rw [hlast_eq]
          cases hLr : L[r]'(by omega) with
          | mk nd ent =>
            cases nd with
            | mk cl tp =>
              simp only [hLr] at hcl ht hent
              subst hcl; subst ht; subst hent; rfl
        have hidx : (⟨r, by omega⟩ : Fin L.length) = ⟨L.length - 1, by omega⟩ :=
          List.nodup_iff_injective_getElem.mp hsp.2.2.2.1 heq1
        have hv : r = L.length - 1 := congrArg Fin.val hidx
        omega
  let entFins : List (Fin L.length) :=
    (List.finRange L.length).filter fun r => 0 < r.val && (L[r.val]'r.isLt).entering
  have hMpos : 0 < M := by
    by_contra hM0
    have hM : M = 0 := by omega
    have hcard1 : (sys.subtreeSet ⟨none, τ⟩).card = 1 := by
      have hsub : sys.subtreeSet ⟨none, τ⟩ = {⟨none, τ⟩} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          obtain ⟨d, hd⟩ := (sys.mem_subtreeSet).mp hx
          rcases x with ⟨_ | u, w⟩
          · exact (parentIter_root_eq hd).2.symm
          · exact Fin.elim0 (hM ▸ u)
        · rintro rfl; exact sys.self_mem_subtreeSet _
      rw [hsub, Finset.card_singleton]
    simp only [treeSize, hcard1, Nat.sub_self] at hk
    exact Nat.not_lt_zero _ hk
  have hpre_eq : sys.preOrderNodes τ =
      entFins.map fun r =>
        match (L[r.val]'r.isLt).node.clean with
        | some u => (u, (L[r.val]'r.isLt).node.tape)
        | none => (⟨0, hMpos⟩, τ) := by
    unfold preOrderNodes rootTour
    change ((L.filter fun e => e.entering && e.node.clean.isSome).filterMap fun e =>
      e.node.clean.map fun u => (u, e.node.tape)) = _
    have hL_fin : L = (List.finRange L.length).map (fun r : Fin L.length => L[r.val]'r.isLt) := by
      refine List.ext_getElem (by simp) fun i h1 h2 => by simp
    conv_lhs => rw [hL_fin, List.filter_map]
    have hfc : (fun r : Fin L.length =>
          (L[r.val]'r.isLt).entering && (L[r.val]'r.isLt).node.clean.isSome) =
        (fun r : Fin L.length => 0 < r.val && (L[r.val]'r.isLt).entering) := by
      funext r
      by_cases hr0 : r.val = 0
      · have h0 : L[r.val]'r.isLt = ⟨⟨none, τ⟩, true⟩ := by
          have h1 := hsp.1
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hLpos, Option.some.injEq] at h1
          simpa [hr0] using h1
        rw [h0]; simp [hr0]
      · by_cases hlast : r.val + 1 = L.length
        · have h1 : L[r.val]'r.isLt = ⟨⟨none, τ⟩, false⟩ := by
            have heq : r.val = L.length - 1 := by omega
            simpa [heq] using hlast_eq
          simp [h1]
        · have hsm := hmid_some r.val (by omega) (by omega)
          simp [show 0 < r.val by omega, hsm]
    have hfilt_eq : (List.finRange L.length).filter
        ((fun e : EulerCursor M c => e.entering && e.node.clean.isSome) ∘
          fun r : Fin L.length => L[r.val]'r.isLt) = entFins := by
      change (List.finRange L.length).filter (fun r : Fin L.length =>
          (L[r.val]'r.isLt).entering && (L[r.val]'r.isLt).node.clean.isSome) = _
      rw [hfc]
    rw [hfilt_eq, List.filterMap_map]
    change (entFins.filterMap _) = entFins.map _
    have hmap_eq : ∀ (xs : List (Fin L.length)),
        (∀ r ∈ xs, (L[r.val]'r.isLt).node.clean.isSome = true) →
        xs.filterMap (fun r => (L[r.val]'r.isLt).node.clean.map
            fun u => (u, (L[r.val]'r.isLt).node.tape)) =
          xs.map (fun r => match (L[r.val]'r.isLt).node.clean with
            | some u => (u, (L[r.val]'r.isLt).node.tape)
            | none => (⟨0, hMpos⟩, τ)) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons r tl ih =>
        have hr := hxs r (by simp)
        cases hcl : (L[r.val]'r.isLt).node.clean with
        | none => rw [hcl] at hr; cases hr
        | some u => simp [hcl, ih fun y hy => hxs y (by simp [hy])]
    refine hmap_eq entFins fun r hr => ?_
    have hr' := List.mem_filter.mp hr
    have hr0 : 0 < r.val := by simpa using (Bool.and_eq_true _ _).mp hr'.2 |>.1
    have hre : (L[r.val]'r.isLt).entering = true := (Bool.and_eq_true _ _).mp hr'.2 |>.2
    have hne_last : r.val + 1 < L.length := by
      by_contra hge
      have heq : r.val = L.length - 1 := by omega
      have h1 : L[r.val]'r.isLt = ⟨⟨none, τ⟩, false⟩ := by simpa [heq] using hlast_eq
      rw [h1] at hre; cases hre
    exact hmid_some r.val hr0 hne_last
  have hent_len : entFins.length = sys.treeSize τ := by
    have := congrArg List.length hpre_eq
    rw [length_preOrderNodes, List.length_map] at this
    exact this.symm
  let tFin : Fin L.length := entFins[k]'(by omega)
  let t : ℕ := tFin.val
  have ht_lt : t < L.length := tFin.isLt
  have ht_mem : tFin ∈ entFins := List.getElem_mem _
  have ht_pos : 0 < t := by
    have := (Bool.and_eq_true _ _).mp (List.mem_filter.mp ht_mem).2 |>.1
    simpa [t] using this
  have ht_ent : (L[t]'ht_lt).entering = true :=
    (Bool.and_eq_true _ _).mp (List.mem_filter.mp ht_mem).2 |>.2
  have ht_lt_last : t + 1 < L.length := by
    by_contra hge
    have heq : t = L.length - 1 := by omega
    have h1 : L[t]'ht_lt = ⟨⟨none, τ⟩, false⟩ := by simpa [heq] using hlast_eq
    rw [h1] at ht_ent; cases ht_ent
  have ht_some : (L[t]'ht_lt).node.clean.isSome = true := hmid_some t ht_pos ht_lt_last
  -- Count entering elements strictly before `t` = `k`
  have hent_sorted : entFins.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange L.length).filter _
  have hcount_before : ((List.range t).filter fun r =>
      0 < r ∧ (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).entering).length = k := by
    have htake_eq : entFins.filter (fun r => decide (r.val < t)) = entFins.take k := by
      have hlt_iff : ∀ (j : ℕ) (hj : j < entFins.length),
          (entFins[j]'hj).val < t ↔ j < k := by
        intro j hj
        constructor
        · intro hlt
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
          · exact lt_irrefl _ hlt
          · have := List.pairwise_iff_getElem.mp hent_sorted k j (by omega) hj hgt
            exact lt_asymm this hlt
        · intro hlt
          exact List.pairwise_iff_getElem.mp hent_sorted j k hj (by omega) hlt
      have hsplit : entFins = entFins.take k ++ entFins.drop k :=
        (List.take_append_drop k entFins).symm
      conv_lhs => rw [hsplit, List.filter_append]
      have hleft : (entFins.take k).filter (fun r => decide (r.val < t)) =
          entFins.take k := by
        rw [List.filter_eq_self]
        intro r hr
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        rw [List.length_take] at hj
        rw [List.getElem_take, decide_eq_true_eq]
        exact (hlt_iff j (by omega)).mpr (by omega)
      have hright : (entFins.drop k).filter (fun r => decide (r.val < t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        rw [List.length_drop] at hj
        rw [List.getElem_drop, decide_eq_true_eq]
        exact mt (hlt_iff (k + j) (by omega)).mp (by omega)
      rw [hleft, hright, List.append_nil]
    have hmap_eq : (entFins.take k).map Fin.val =
        (List.range t).filter fun r =>
          0 < r ∧ (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).entering := by
      rw [← htake_eq]
      have hrange_fin : List.range L.length = (List.finRange L.length).map Fin.val := by
        refine List.ext_getElem (by simp) fun i h1 h2 => by simp
      have hsub_range : List.range t =
          (List.range L.length).filter (fun r => decide (r < t)) := by
        have hsp2 : List.range L.length =
            List.range t ++ (List.range (L.length - t)).map (t + ·) := by
          refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
          rw [List.length_range] at h1
          rw [List.getElem_range]
          by_cases hi : i < t
          · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
            simp only [List.length_range]; omega
        rw [hsp2, List.filter_append]
        have hl1 : (List.range t).filter (fun r => decide (r < t)) = List.range t := by
          rw [List.filter_eq_self]; intro r hr; simp [List.mem_range.mp hr]
        have hl2 : ((List.range (L.length - t)).map (t + ·)).filter
            (fun r => decide (r < t)) = [] := by
          rw [List.filter_eq_nil_iff]; intro r hr
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr; simp
        rw [hl1, hl2, List.append_nil]
      rw [hsub_range, hrange_fin, List.filter_map, List.filter_map, List.filter_filter,
        List.filter_filter]
      congr 1
      refine List.filter_congr fun r _ => ?_
      simp only [Function.comp_apply]
      by_cases hrt : r.val < t
      · have htour : sys.eulerNext^[r.val] ⟨⟨none, τ⟩, true⟩ = L[r.val]'r.isLt :=
          sys.eulerNext_iterate_rootTour τ r.val r.isLt
        rw [htour]
        simp [hrt, Bool.and_comm]
      · simp [hrt]
    rw [← hmap_eq, List.length_map, List.length_take]
    omega
  -- Now derive `t ≤ 2 * k + 1` from `hsp`'s prefix balance on `L.take t`!
  have htake_ent : ((L.take t).filter (fun e => e.entering)).length = k + 1 := by
    have htake_map : L.take t =
        (List.range t).map (fun r => sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩) := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
      rw [List.length_take] at h1
      have hi_lt : i < t := by omega
      rw [List.getElem_take, List.getElem_map, List.getElem_range]
      exact (sys.eulerNext_iterate_rootTour τ i (lt_trans hi_lt ht_lt)).symm
    rw [htake_map, List.filter_map, List.length_map]
    simp only [Function.comp_def]
    have hsplit : List.range t = 0 :: (List.range (t - 1)).map (· + 1) := by
      cases ht_eq : t with
      | zero => omega
      | succ t' => exact List.range_succ_eq_map
    have hcnt' : ((List.range t).filter fun r =>
        (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).entering).length =
        1 + ((List.range t).filter fun r =>
          0 < r ∧ (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).entering).length := by
      rw [hsplit, List.filter_cons, List.filter_cons]
      simp only [Function.iterate_zero_apply, ↓reduceIte, Nat.lt_irrefl, false_and,
        decide_false, Bool.false_eq_true, List.length_cons]
      have heq_f : ((List.range (t - 1)).map (· + 1)).filter
          (fun r => (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).entering) =
          ((List.range (t - 1)).map (· + 1)).filter
            (fun r => decide (0 < r ∧ (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).entering = true)) := by
        refine List.filter_congr fun r hr => ?_
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
        simp
      rw [heq_f]; omega
    rw [hcnt', hcount_before]; omega
  have hbal_t := hsp.2.2.2.2.2.2.2.1 t ht_pos ht_lt
  have hlen_split : ((L.take t).filter (fun e => e.entering)).length +
      ((L.take t).filter (fun e => !e.entering)).length = t := by
    have h1 : ∀ l : List (EulerCursor M c),
        (l.filter (fun e => e.entering)).length + (l.filter (fun e => !e.entering)).length =
          l.length := fun l => by
      induction l with
      | nil => rfl
      | cons a tl ih => cases ha : a.entering <;> simp [ha] <;> omega
    have h2 := h1 (L.take t)
    rw [List.length_take, Nat.min_eq_left ht_lt.le] at h2
    exact h2
  have ht_le : t ≤ 2 * k + 1 := by omega
  -- Match `L[t]` with `v = (sys.preOrderNodes τ)[k]`
  have hnode_eq : L[t]'ht_lt =
      ⟨⟨some ((sys.preOrderNodes τ)[k]'(by rw [length_preOrderNodes]; exact hk)).1,
        ((sys.preOrderNodes τ)[k]'(by rw [length_preOrderNodes]; exact hk)).2⟩, true⟩ := by
    have hv_eq : (sys.preOrderNodes τ)[k]'(by rw [length_preOrderNodes]; exact hk) =
        match (L[t]'ht_lt).node.clean with
        | some u => (u, (L[t]'ht_lt).node.tape)
        | none => (⟨0, hMpos⟩, τ) := by
      simp only [hpre_eq, List.getElem_map]
      rfl
    cases hcl : (L[t]'ht_lt).node.clean with
    | none => rw [hcl] at ht_some; cases ht_some
    | some u =>
      simp only [hv_eq, hcl]
      cases hLt : L[t]'ht_lt with
      | mk nd ent =>
        cases nd with
        | mk cl tp =>
          simp only [hLt] at hcl ht_ent
          subst hcl; subst ht_ent; rfl
  refine ⟨t, ht_pos, ht_le, hL_len_tree ▸ ht_lt, ?_, ?_, ?_, hcount_before⟩
  · have htr : sys.eulerNext^[t] ⟨⟨none, τ⟩, true⟩ = L[t]'ht_lt :=
      sys.eulerNext_iterate_rootTour τ t ht_lt
    rw [htr, hnode_eq]
  · have htr : sys.eulerNext^[t] ⟨⟨none, τ⟩, true⟩ = L[t]'ht_lt :=
      sys.eulerNext_iterate_rootTour τ t ht_lt
    rw [← hnode_eq, ← htr]
    exact sys.eulerPrev_eulerNext_iterate τ t ⟨⟨none, τ⟩, true⟩ ⟨0, rfl⟩
  · intro r hr0 hr
    have hr_lt : r < L.length := lt_of_le_of_lt hr ht_lt
    have htr : sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩ = L[r]'hr_lt :=
      sys.eulerNext_iterate_rootTour τ r hr_lt
    rw [htr]
    exact hmid_some r hr0 (by omega)

/-- Executable forward walk from `⟨⟨none, τ⟩, true⟩` for up to `fuel` steps, stopping at the
`k`-th non-root pre-order node (0-indexed: `rem = k + 1` remaining entries). -/
@[expose] def walkForward (sys : CatStepSys M c) :
    ℕ → ℕ → EulerCursor M c → EulerCursor M c
  | 0, _, e => e
  | fuel + 1, rem, e =>
    let e' := sys.eulerNext e
    if e'.entering && e'.node.clean.isSome then
      if rem = 0 then e'
      else sys.walkForward fuel (rem - 1) e'
    else
      sys.walkForward fuel rem e'

/-- Executable backward walk from `⟨⟨some u*, w*⟩, true⟩` for up to `fuel` steps until hitting
`⟨⟨none, τ⟩, true⟩`, returning `(recoveredRootTape, recoveredRank)`. -/
@[expose] def walkBackward (sys : CatStepSys M c) :
    ℕ → ℕ → EulerCursor M c → (Fin c → Bool) × ℕ
  | 0, acc, e => (e.node.tape, acc)
  | fuel + 1, acc, e =>
    let e' := sys.eulerPrev e
    if e'.entering then
      match e'.node.clean with
      | none => (e'.node.tape, acc)
      | some _ => sys.walkBackward fuel (acc + 1) e'
    else
      sys.walkBackward fuel acc e'

/-- One `c + (q₀ + 1)`-bit catalytic compression block holding `(τ, k)` (or `(w*, u*, false)`). -/
structure CompBlock (c q0 : ℕ) : Type where
  /-- First `c` bits (`τ` when uncompressed, `w*` when compressed). -/
  tape : Fin c → Bool
  /-- Next `q₀` bits (low `q₀` bits of `k` when uncompressed, `u*` when compressed). -/
  low : Fin q0 → Bool
  /-- Top bit (MSB of `k` when uncompressed, freed to `false` when compressed). -/
  topBit : Bool
  deriving DecidableEq

/-- Decode `n` little-endian bits into a natural number `< 2 ^ n`. -/
@[expose] def bitsToNat {n : ℕ} (b : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if b i then 2 ^ i.val else 0

/-- Encode a natural number into `n` little-endian bits. -/
@[expose] def natToBits (n x : ℕ) : Fin n → Bool :=
  fun i => x.testBit i.val

private theorem bitsToNat_lt {n : ℕ} (b : Fin n → Bool) : bitsToNat b < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin n, if b i.castSucc then 2 ^ i.val else 0) < 2 ^ n :=
      ih (fun i => b i.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    split_ifs <;> omega

private theorem bitsToNat_natToBits {n x : ℕ} (hx : x < 2 ^ n) :
    bitsToNat (natToBits n x) = x := by
  induction n generalizing x with
  | zero => simp only [pow_zero] at hx; simp [bitsToNat]; omega
  | succ n ih =>
    unfold bitsToNat natToBits
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlow : (∑ i : Fin n, if x.testBit i.val then 2 ^ i.val else 0) = x % 2 ^ n := by
      have hmod := ih (Nat.mod_lt x (Nat.two_pow_pos n))
      unfold bitsToNat natToBits at hmod
      rw [← hmod]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
    rw [hlow, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : x / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]; simpa [pow_succ, mul_comm] using hx
    have hdm := Nat.div_add_mod x (2 ^ n)
    cases hq : x / 2 ^ n with
    | zero => simp [hq] at hdm ⊢; omega
    | succ q' =>
      have hq0 : q' = 0 := by omega
      subst hq0
      simp [hq] at hdm ⊢; omega

private theorem natToBits_bitsToNat {n : ℕ} (b : Fin n → Bool) :
    natToBits n (bitsToNat b) = b := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have hsum : bitsToNat b =
        bitsToNat (fun i : Fin n => b i.castSucc) + if b (Fin.last n) then 2 ^ n else 0 := by
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc]
      simp
    have hlt := bitsToNat_lt (fun i : Fin n => b i.castSucc)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [natToBits, Fin.val_last, hsum, Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases hbl : b (Fin.last n) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.div_eq_of_lt hlt]; rfl
      | true =>
        simp only [↓reduceIte, Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt]; rfl
    · have hj : (natToBits n (bitsToNat fun i : Fin n => b i.castSucc)) j = b j.castSucc :=
        congrFun (ih fun i => b i.castSucc) j
      simp only [natToBits, Fin.val_castSucc, hsum] at hj ⊢
      cases b (Fin.last n) with
      | false => simpa using hj
      | true =>
        simp only [↓reduceIte]
        have hmod : (bitsToNat (fun i : Fin n => b i.castSucc) + 2 ^ n) % 2 ^ n =
            bitsToNat (fun i : Fin n => b i.castSucc) := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have htb := Nat.testBit_mod_two_pow (bitsToNat (fun i : Fin n => b i.castSucc) + 2 ^ n)
          n j.val
        rw [hmod, decide_eq_true j.isLt, Bool.true_and] at htb
        rw [← htb, hj]

/-- **1-bit-freeing block compression (`compressBlock`)**: given `b = (τ, k)` with `k < 2 ^ (q₀+1)`,
runs `walkForward` from `⟨⟨none, τ⟩, true⟩` to the `k`-th pre-order node `(u*, w*)` with fuel
`2 ^ (q₀ + 2)` (each `eulerNext` step scans `2 * M` slots via `findNext`; no formal machine cost
model is attached here), storing `w*` in `tape`, `u*` in `low`, and `false` in `topBit`. -/
@[expose] def compressBlock (sys : CatStepSys M c) (q0 : ℕ) (b : CompBlock c q0) :
    CompBlock c q0 :=
  let k := bitsToNat b.low + if b.topBit then 2 ^ q0 else 0
  let e := sys.walkForward (2 ^ (q0 + 2)) k ⟨⟨none, b.tape⟩, true⟩
  let uVal := match e.node.clean with | some u => u.val | none => 0
  ⟨e.node.tape, natToBits q0 uVal, false⟩

/-- **Exact inverse block decompression (`uncompressBlock`)**: reads `u*` from `low`, runs
`walkBackward` from `⟨⟨some u*, w*⟩, true⟩` to `⟨⟨none, τ⟩, true⟩` with fuel `2 ^ (q₀ + 2)`, and
restores `τ`, `low`, and `topBit` bit-for-bit. -/
@[expose] def uncompressBlock (sys : CatStepSys M c) (q0 : ℕ) (b : CompBlock c q0) :
    CompBlock c q0 :=
  let uVal := bitsToNat b.low
  if hM : uVal < M then
    let res := sys.walkBackward (2 ^ (q0 + 2)) 0 ⟨⟨some ⟨uVal, hM⟩, b.tape⟩, true⟩
    ⟨res.1, natToBits q0 res.2, res.2.testBit q0⟩
  else b

/-- Interface lemma: `compressBlock` sets `topBit := false` by construction (definitional `rfl`;
the mathematical compression content is `uncompressBlock_compressBlock` / `compressBlock_injOn`). -/
theorem compressBlock_frees_bit (sys : CatStepSys M c) (q0 : ℕ) (b : CompBlock c q0) :
    (sys.compressBlock q0 b).topBit = false := rfl

private theorem walkForward_spec (sys : CatStepSys M c) :
    ∀ (t fuel rem : ℕ) (e : EulerCursor M c),
      t ≤ fuel →
      0 < t →
      (sys.eulerNext^[t] e).entering = true →
      (sys.eulerNext^[t] e).node.clean.isSome = true →
      ((List.range t).filter fun r =>
        0 < r ∧ (sys.eulerNext^[r] e).entering = true ∧
          (sys.eulerNext^[r] e).node.clean.isSome = true).length = rem →
      sys.walkForward fuel rem e = sys.eulerNext^[t] e := by
  intro t
  induction t with
  | zero => intro _ _ _ _ ht; omega
  | succ t ih =>
    intro fuel rem e hle _ hent hsome hcnt
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [walkForward]
      have hsplit : List.range (t + 1) = 0 :: (List.range t).map (· + 1) :=
        List.range_succ_eq_map
      rw [hsplit, List.filter_cons] at hcnt
      simp only [Nat.lt_irrefl, false_and, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnt
      cases t with
      | zero =>
        simp only [List.range_zero, List.map_nil, List.filter_nil, List.length_nil] at hcnt
        subst hcnt
        rw [show (0 : ℕ) + 1 = 1 from rfl, Function.iterate_one] at hent hsome ⊢
        simp [hent, hsome]
      | succ t' =>
        have hstep1 : ((List.range (t' + 1)).map (· + 1)) =
            1 :: (List.range t').map (fun r => r + 2) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
        rw [hstep1, List.filter_cons] at hcnt
        have hshift : (((List.range t').map (fun r => r + 2)).filter fun r =>
            decide (0 < r ∧ (sys.eulerNext^[r] e).entering = true ∧
              (sys.eulerNext^[r] e).node.clean.isSome = true)).length =
            ((List.range (t' + 1)).filter fun r =>
              decide (0 < r ∧ (sys.eulerNext^[r] (sys.eulerNext e)).entering = true ∧
                (sys.eulerNext^[r] (sys.eulerNext e)).node.clean.isSome = true)).length := by
          rw [List.range_succ_eq_map (n := t'), List.filter_cons]
          simp only [Nat.lt_irrefl, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [List.filter_map, List.filter_map, List.length_map, List.length_map]
          exact congrArg List.length (List.filter_congr fun r _ => by
            simp only [Function.comp_apply, Nat.succ_eq_add_one]
            rw [show r + 2 = (r + 1) + 1 by omega, Function.iterate_succ_apply]
            simp [show 0 < r + 1 + 1 by omega, show 0 < r + 1 by omega])
        by_cases h1 : (sys.eulerNext e).entering = true ∧ (sys.eulerNext e).node.clean.isSome = true
        · simp only [Function.iterate_one, Nat.zero_lt_one, h1, and_self, decide_true,
            ↓reduceIte, List.length_cons] at hcnt
          have hrem_pos : rem ≠ 0 := by omega
          simp only [h1.1, h1.2, Bool.and_self, ↓reduceIte, hrem_pos]
          rw [Function.iterate_succ_apply]
          refine ih fuel (rem - 1) (sys.eulerNext e) (by omega) (by omega)
            (by rwa [← Function.iterate_succ_apply]) (by rwa [← Function.iterate_succ_apply]) ?_
          rw [← hshift]; omega
        · have hf1 :
              ((sys.eulerNext e).entering && (sys.eulerNext e).node.clean.isSome) = false := by
            cases ha : (sys.eulerNext e).entering <;>
              cases hb : (sys.eulerNext e).node.clean.isSome <;> simp_all
          have hcond_f : decide (0 < 1 ∧ (sys.eulerNext^[1] e).entering = true ∧
              (sys.eulerNext^[1] e).node.clean.isSome = true) = false := by
            simp only [Function.iterate_one, Nat.zero_lt_one, true_and, decide_eq_false_iff_not]
            exact h1
          rw [hcond_f] at hcnt
          simp only [Bool.false_eq_true, ↓reduceIte] at hcnt
          simp only [hf1, Bool.false_eq_true, ↓reduceIte]
          rw [Function.iterate_succ_apply]
          refine ih fuel rem (sys.eulerNext e) (by omega) (by omega)
            (by rwa [← Function.iterate_succ_apply]) (by rwa [← Function.iterate_succ_apply]) ?_
          rw [← hshift]; exact hcnt

private theorem walkBackward_spec (sys : CatStepSys M c) :
    ∀ (t fuel acc : ℕ) (e : EulerCursor M c),
      t ≤ fuel →
      0 < t →
      (sys.eulerPrev^[t] e).entering = true →
      (sys.eulerPrev^[t] e).node.clean = none →
      (∀ r, 0 < r → r < t → (sys.eulerPrev^[r] e).node.clean.isSome = true) →
      sys.walkBackward fuel acc e =
        ((sys.eulerPrev^[t] e).node.tape,
          acc + ((List.range t).filter fun r =>
            0 < r ∧ (sys.eulerPrev^[r] e).entering = true).length) := by
  intro t
  induction t with
  | zero => intro _ _ _ _ ht; omega
  | succ t ih =>
    intro fuel acc e hle _ hent hclean hmid
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [walkBackward]
      cases t with
      | zero =>
        rw [show (0 : ℕ) + 1 = 1 from rfl, Function.iterate_one] at hent hclean ⊢
        simp [hent, hclean]
      | succ t' =>
        have h1_some : (sys.eulerPrev e).node.clean.isSome = true := by
          simpa using hmid 1 (by omega) (by omega)
        have hsplit : List.range (t' + 2) = 0 :: 1 :: (List.range t').map (· + 2) := by
          rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
        have hshift : (((List.range t').map (fun r => r + 2)).filter fun r =>
            decide (0 < r ∧ (sys.eulerPrev^[r] e).entering = true)).length =
            ((List.range (t' + 1)).filter fun r =>
              decide (0 < r ∧ (sys.eulerPrev^[r] (sys.eulerPrev e)).entering = true)).length := by
          rw [List.range_succ_eq_map (n := t'), List.filter_cons]
          simp only [Nat.lt_irrefl, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [List.filter_map, List.filter_map, List.length_map, List.length_map]
          exact congrArg List.length (List.filter_congr fun r _ => by
            simp only [Function.comp_apply, Nat.succ_eq_add_one]
            rw [show r + 2 = (r + 1) + 1 by omega, Function.iterate_succ_apply]
            simp [show 0 < r + 1 + 1 by omega, show 0 < r + 1 by omega])
        cases hpe : (sys.eulerPrev e).entering with
        | true =>
          cases hpc : (sys.eulerPrev e).node.clean with
          | none => rw [hpc] at h1_some; cases h1_some
          | some u =>
            simp only [↓reduceIte]
            rw [ih fuel (acc + 1) (sys.eulerPrev e) (by omega) (by omega)
              (by rwa [← Function.iterate_succ_apply])
              (by rwa [← Function.iterate_succ_apply])
              (fun r hr0 hrt => by
                rw [← Function.iterate_succ_apply]
                exact hmid (r + 1) (by omega) (by omega))]
            refine Prod.ext (by rw [← Function.iterate_succ_apply]) ?_
            rw [hsplit, List.filter_cons, List.filter_cons]
            simp only [Nat.lt_irrefl, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
              Function.iterate_one, Nat.zero_lt_one, hpe, and_self, decide_true, List.length_cons,
              hshift]
            omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih fuel acc (sys.eulerPrev e) (by omega) (by omega)
            (by rwa [← Function.iterate_succ_apply])
            (by rwa [← Function.iterate_succ_apply])
            (fun r hr0 hrt => by
              rw [← Function.iterate_succ_apply]
              exact hmid (r + 1) (by omega) (by omega))]
          refine Prod.ext (by rw [← Function.iterate_succ_apply]) ?_
          rw [hsplit, List.filter_cons, List.filter_cons]
          simp only [Nat.lt_irrefl, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
            Function.iterate_one, Nat.zero_lt_one, hpe, and_false, hshift]

/-- **Lossless 1-bit-freeing block compression (`uncompressBlock_compressBlock`)**: whenever
`M ≤ 2 ^ q₀` and `2 ^ (q₀ + 1) ≤ sys.treeSize b.tape`, compressing `b` and uncompressing restores
`b` bit-for-bit. -/
theorem uncompressBlock_compressBlock (sys : CatStepSys M c) (q0 : ℕ) (hM : M ≤ 2 ^ q0)
    (b : CompBlock c q0) (htree : 2 ^ (q0 + 1) ≤ sys.treeSize b.tape) :
    sys.uncompressBlock q0 (sys.compressBlock q0 b) = b := by
  let k := bitsToNat b.low + if b.topBit then 2 ^ q0 else 0
  have hk_lt_pow : k < 2 ^ (q0 + 1) := by
    have hl := bitsToNat_lt b.low
    dsimp only [k]; rw [pow_succ]; cases b.topBit <;> simp <;> omega
  have hk_lt : k < sys.treeSize b.tape := lt_of_lt_of_le hk_lt_pow htree
  obtain ⟨t, ht_pos, ht_le, ht_tour, hfwd, hbwd, hmid, hcnt⟩ :=
    sys.euler_preOrder_bound b.tape hk_lt
  set v := (sys.preOrderNodes b.tape)[k]'(by rw [length_preOrderNodes]; exact hk_lt)
  have ht_fuel : t ≤ 2 ^ (q0 + 2) := by
    have : 2 * k + 1 ≤ 2 ^ (q0 + 2) := by rw [pow_succ]; omega
    omega
  have hwf : sys.walkForward (2 ^ (q0 + 2)) k ⟨⟨none, b.tape⟩, true⟩ =
      ⟨⟨some v.1, v.2⟩, true⟩ := by
    rw [← hfwd]
    refine sys.walkForward_spec t (2 ^ (q0 + 2)) k ⟨⟨none, b.tape⟩, true⟩ ht_fuel ht_pos
      (by rw [hfwd]) (by rw [hfwd]; rfl) ?_
    rw [← hcnt]
    congr 1
    refine List.filter_congr fun r hr => ?_
    have hr_lt : r < t := List.mem_range.mp hr
    by_cases hr0 : 0 < r
    · simp [hr0, hmid r hr0 hr_lt.le]
    · simp [hr0]
  have hwb_rev : ∀ r, r ≤ t →
      sys.eulerPrev^[r] ⟨⟨some v.1, v.2⟩, true⟩ =
        sys.eulerNext^[t - r] ⟨⟨none, b.tape⟩, true⟩ := by
    intro r hr
    conv_lhs => rw [← hfwd, show t = r + (t - r) by omega, Function.iterate_add_apply]
    have hin : sys.inTree b.tape (sys.eulerNext^[t - r] ⟨⟨none, b.tape⟩, true⟩).node := by
      have hsp := sys.eulerListAux_spec b.tape _ ⟨none, b.tape⟩ ⟨0, rfl⟩ rfl
      have hpos : 0 < (sys.subtreeSet ⟨none, b.tape⟩).card :=
        Finset.card_pos.mpr ⟨_, sys.self_mem_subtreeSet ⟨none, b.tape⟩⟩
      have hlen_rt : (sys.rootTour b.tape).length = 2 * (sys.treeSize b.tape + 1) := by
        have hl := hsp.2.2.2.2.2.2.1
        change (sys.rootTour b.tape).length = 2 * (sys.subtreeSet ⟨none, b.tape⟩).card at hl
        unfold treeSize; omega
      have hr_len : t - r < (sys.rootTour b.tape).length := by omega
      rw [sys.eulerNext_iterate_rootTour b.tape (t - r) hr_len]
      have hmem := hsp.2.2.2.2.1 ((sys.rootTour b.tape)[t - r]'hr_len) (List.getElem_mem hr_len)
      exact (sys.mem_subtreeSet).mp hmem
    exact sys.eulerPrev_eulerNext_iterate b.tape r _ hin
  have hwb : sys.walkBackward (2 ^ (q0 + 2)) 0 ⟨⟨some v.1, v.2⟩, true⟩ = (b.tape, k) := by
    rw [sys.walkBackward_spec t (2 ^ (q0 + 2)) 0 ⟨⟨some v.1, v.2⟩, true⟩ ht_fuel ht_pos
      (by rw [hbwd]) (by rw [hbwd]) (fun r hr0 hrt => by
        rw [hwb_rev r hrt.le]; exact hmid (t - r) (by omega) (by omega))]
    refine Prod.ext (by rw [hbwd]) ?_
    dsimp only
    rw [Nat.zero_add, ← hcnt]
    -- Reverse-index bijection `r ↦ t - r` on `{1, …, t - 1}`
    have hlen_card : ∀ (P : ℕ → Bool),
        ((List.range t).filter P).length = ((Finset.range t).filter fun r => P r = true).card := by
      intro P
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter P)]
      congr 1; ext r; simp
    rw [hlen_card, hlen_card]
    refine Finset.card_bij (fun r _ => t - r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hr ⊢
      refine ⟨by omega, by omega, ?_⟩
      simpa [hwb_rev r hr.1.le] using hr.2.2
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hr
      refine ⟨t - r, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      refine ⟨by omega, by omega, ?_⟩
      rw [hwb_rev (t - r) (by omega), show t - (t - r) = r by omega]
      exact hr.2.2
  -- Final assembly
  unfold uncompressBlock compressBlock
  dsimp only
  change (let uVal := bitsToNat (natToBits q0
      (match (sys.walkForward (2 ^ (q0 + 2)) k ⟨⟨none, b.tape⟩, true⟩).node.clean with
       | some u => u.val | none => 0))
    if hM' : uVal < M then
      let res := sys.walkBackward (2 ^ (q0 + 2)) 0
        ⟨⟨some ⟨uVal, hM'⟩, (sys.walkForward (2 ^ (q0 + 2)) k ⟨⟨none, b.tape⟩, true⟩).node.tape⟩,
          true⟩
      ⟨res.1, natToBits q0 res.2, res.2.testBit q0⟩
    else ⟨(sys.walkForward (2 ^ (q0 + 2)) k ⟨⟨none, b.tape⟩, true⟩).node.tape,
      natToBits q0 (match (sys.walkForward (2 ^ (q0 + 2)) k ⟨⟨none, b.tape⟩, true⟩).node.clean with
        | some u => u.val | none => 0), false⟩) = b
  rw [hwf]
  dsimp only
  have hv_lt : v.1.val < 2 ^ q0 := lt_of_lt_of_le v.1.isLt hM
  rw [bitsToNat_natToBits hv_lt]
  simp only [v.1.isLt, ↓reduceDIte, Fin.eta, hwb]
  cases b with
  | mk tp lo tb =>
    congr 1
    · funext i
      dsimp only [natToBits, k]
      have hlo := bitsToNat_lt lo
      have hmod := Nat.testBit_mod_two_pow (bitsToNat lo + if tb then 2 ^ q0 else 0) q0 i.val
      have hmod_val : (bitsToNat lo + if tb then 2 ^ q0 else 0) % 2 ^ q0 = bitsToNat lo := by
        cases tb <;> simp [Nat.mod_eq_of_lt hlo]
      rw [hmod_val, decide_eq_true i.isLt, Bool.true_and] at hmod
      rw [← hmod]
      exact congrFun (natToBits_bitsToNat lo) i
    · dsimp only [k]
      have hlo := bitsToNat_lt lo
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases tb with
      | false => simp [Nat.div_eq_of_lt hlo]
      | true => simp [Nat.add_div_right _ (Nat.two_pow_pos q0), Nat.div_eq_of_lt hlo]

/-- **1-bit-freeing injective block compression**: when `M ≤ 2 ^ q₀`, `compressBlock q0` is
injective on `{b | 2 ^ (q₀ + 1) ≤ sys.treeSize b.tape}` and maps every block into
`{b | b.topBit = false}`. -/
theorem compressBlock_injOn (sys : CatStepSys M c) (q0 : ℕ) (hM : M ≤ 2 ^ q0) :
    Set.InjOn (sys.compressBlock q0) {b | 2 ^ (q0 + 1) ≤ sys.treeSize b.tape} ∧
    ∀ b, (sys.compressBlock q0 b).topBit = false :=
  ⟨fun b₁ hb₁ b₂ hb₂ heq => by
    have h1 := sys.uncompressBlock_compressBlock q0 hM b₁ hb₁
    have h2 := sys.uncompressBlock_compressBlock q0 hM b₂ hb₂
    rw [← h1, ← h2, heq],
   fun b => sys.compressBlock_frees_bit q0 b⟩

end CatStepSys

/-! ### Mixed-radix clean-configuration bridge from `MultiTapeNTM` to `CatStepSys` -/

private def optBoolToNat : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

private def natToOptBool : ℕ → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

private theorem natToOptBool_optBoolToNat (o : Option Bool) :
    natToOptBool (optBoolToNat o) = o := by
  rcases o with _ | _ | _ <;> rfl

private theorem optBoolToNat_lt (o : Option Bool) : optBoolToNat o < 3 := by
  rcases o with _ | _ | _ <;> decide

private def outStOfList : List Bool → ℕ
  | [] => 0
  | [true] => 1
  | _ => 2

private def nextOutSt (st : ℕ) : Option Bool → ℕ
  | none => st
  | some true => if st = 0 then 1 else 2
  | some false => 2

private def listOfOutSt : ℕ → List Bool
  | 0 => []
  | 1 => [true]
  | _ => [false]

private theorem outStOfList_listOfOutSt {x : ℕ} (hx : x < 3) :
    outStOfList (listOfOutSt x) = x := by
  interval_cases x <;> rfl

private theorem outStOfList_append (out : List Bool) (o : Option Bool) :
    outStOfList (out ++ o.toList) = nextOutSt (outStOfList out) o := by
  cases out with
  | nil => rcases o with _ | _ | _ <;> rfl
  | cons a tl =>
    cases tl with
    | nil => cases a <;> rcases o with _ | _ | _ <;> rfl
    | cons b tl' =>
      rcases o with _ | _ | _ <;> simp [outStOfList, nextOutSt]

private theorem outStOfList_eq_one_iff (out : List Bool) :
    outStOfList out = 1 ↔ out = [true] := by
  cases out with
  | nil => simp [outStOfList]
  | cons a tl =>
    cases tl with
    | nil => cases a <;> simp [outStOfList]
    | cons _ _ => simp [outStOfList]

/-- Base-3 encoding of a clean tape on window `[0, W)` (mapping `j ↦ f j`). -/
private def encodeBase3 : (W : ℕ) → (ℕ → Option Bool) → ℕ
  | 0, _ => 0
  | W + 1, f => optBoolToNat (f 0) + 3 * encodeBase3 W (fun j => f (j + 1))

private theorem encodeBase3_lt (W : ℕ) (f : ℕ → Option Bool) :
    encodeBase3 W f < 3 ^ W := by
  induction W generalizing f with
  | zero => simp [encodeBase3]
  | succ W ih =>
    simp only [encodeBase3, pow_succ']
    have h0 := optBoolToNat_lt (f 0)
    have h1 := ih (fun j => f (j + 1))
    omega

private theorem encodeBase3_digit (W : ℕ) (f : ℕ → Option Bool) :
    ∀ j < W, (encodeBase3 W f / 3 ^ j) % 3 = optBoolToNat (f j) := by
  induction W generalizing f with
  | zero => intro j hj; omega
  | succ W ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [encodeBase3, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (optBoolToNat_lt (f 0))]
    | succ j =>
      simp only [encodeBase3, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 3),
        Nat.div_eq_of_lt (optBoolToNat_lt (f 0)), Nat.zero_add]
      exact ih (fun r => f (r + 1)) j (by omega)

private theorem encodeBase3_update (W : ℕ) (f : ℕ → Option Bool) (j : ℕ) (hj : j < W)
    (v : Option Bool) :
    encodeBase3 W (Function.update f j v) =
      encodeBase3 W f + optBoolToNat v * 3 ^ j - optBoolToNat (f j) * 3 ^ j := by
  induction W generalizing f j with
  | zero => omega
  | succ W ih =>
    cases j with
    | zero =>
      have hsub : (fun r => Function.update f 0 v (r + 1)) = (fun r => f (r + 1)) := by
        funext r; simp
      simp only [encodeBase3, Function.update_self, hsub, pow_zero, mul_one]
      omega
    | succ j =>
      have h0 : Function.update f (j + 1) v 0 = f 0 := by simp
      have hsub : (fun r => Function.update f (j + 1) v (r + 1)) =
          Function.update (fun r => f (r + 1)) j v := by
        funext r
        by_cases hr : r = j
        · subst hr; simp
        · simp [hr]
      simp only [encodeBase3, h0, hsub, ih (fun r => f (r + 1)) j (by omega), pow_succ']
      have hpow_pos : 0 < 3 ^ j := Nat.pow_pos (by decide)
      have hle : optBoolToNat (f (j + 1)) * 3 ^ j ≤ encodeBase3 W (fun r => f (r + 1)) := by
        have hd := encodeBase3_digit W (fun r => f (r + 1)) j (by omega)
        have hdm := Nat.div_add_mod (encodeBase3 W (fun r => f (r + 1))) (3 ^ j)
        have hdm3 := Nat.div_add_mod (encodeBase3 W (fun r => f (r + 1)) / 3 ^ j) 3
        rw [hd] at hdm3
        have hq : optBoolToNat (f (j + 1)) ≤ encodeBase3 W (fun r => f (r + 1)) / 3 ^ j := by omega
        calc optBoolToNat (f (j + 1)) * 3 ^ j
            ≤ (encodeBase3 W (fun r => f (r + 1)) / 3 ^ j) * 3 ^ j :=
              Nat.mul_le_mul_right _ hq
          _ ≤ encodeBase3 W (fun r => f (r + 1)) := by rw [mul_comm]; omega
      have hmul : 3 * (encodeBase3 W (fun r => f (r + 1)) + optBoolToNat v * 3 ^ j -
            optBoolToNat (f (j + 1)) * 3 ^ j) =
          3 * encodeBase3 W (fun r => f (r + 1)) + optBoolToNat v * (3 * 3 ^ j) -
            optBoolToNat (f (j + 1)) * (3 * 3 ^ j) := by
        have hle1 : optBoolToNat (f (j + 1)) * 3 ^ j ≤
            encodeBase3 W (fun r => f (r + 1)) + optBoolToNat v * 3 ^ j := by omega
        have hle2 : optBoolToNat (f (j + 1)) * (3 * 3 ^ j) ≤
            3 * encodeBase3 W (fun r => f (r + 1)) + optBoolToNat v * (3 * 3 ^ j) := by
          have h3 : optBoolToNat (f (j + 1)) * (3 * 3 ^ j) =
              3 * (optBoolToNat (f (j + 1)) * 3 ^ j) := by ring
          omega
        zify [hle1, hle2]
        ring
      rw [hmul]
      have hle3 : optBoolToNat (f (j + 1)) * (3 * 3 ^ j) ≤
          3 * encodeBase3 W (fun r => f (r + 1)) := by
        have h3 : optBoolToNat (f (j + 1)) * (3 * 3 ^ j) =
            3 * (optBoolToNat (f (j + 1)) * 3 ^ j) := by ring
        omega
      omega

/-- Pack a fixed-length vector `v : Fin k → ℕ` in radix `B` (least-significant first). -/
private def packRadix {k : ℕ} (B : ℕ) (v : Fin k → ℕ) : ℕ :=
  match k with
  | 0 => 0
  | _ + 1 => v 0 + B * packRadix B (fun i => v i.succ)

private theorem packRadix_lt {k : ℕ} (B : ℕ) (v : Fin k → ℕ) (hv : ∀ i, v i < B) :
    packRadix B v < B ^ k := by
  induction k with
  | zero => simp [packRadix]
  | succ k ih =>
    simp only [packRadix, pow_succ']
    have h0 := hv 0
    have h1 := ih (fun i => v i.succ) (fun i => hv i.succ)
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) h0
    nlinarith

private theorem packRadix_digit {k : ℕ} (B : ℕ) (v : Fin k → ℕ) (hv : ∀ i, v i < B) (i : Fin k) :
    (packRadix B v / B ^ i.val) % B = v i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [packRadix, Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hv 0)]
    · simp only [packRadix, Fin.val_succ, pow_succ']
      have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hv 0)
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hv 0), Nat.zero_add]
      exact ih (fun r => v r.succ) (fun r => hv r.succ) j

/-- Total number of clean configuration codes for `(k, cardState, n, W, B3, c)`. -/
@[expose] def cleanCount (k cardState n W B3 c : ℕ) : ℕ :=
  3 * ((c + 2) * ((n + 2) * ((cardState + 1) * (W ^ k * B3 ^ k))))

/-- Pack `(outSt, catPosP1, inPos, stCode, cPos, cTape)` into a single natural number
`< cleanCount k cardState n W B3 c`. -/
private def packClean {k : ℕ} (cardState n W B3 c : ℕ)
    (outSt catPosP1 inPos stCode : ℕ) (cPos cTape : Fin k → ℕ) : ℕ :=
  outSt + 3 * (catPosP1 + (c + 2) * (inPos + (n + 2) *
    (stCode + (cardState + 1) * (packRadix W cPos + W ^ k * packRadix B3 cTape))))

/-- Mixed-radix output-status field (`0`, `1`, or `2`) unpacked from a clean-state code `u`. -/
@[expose] def uOutSt (u : ℕ) : ℕ := u % 3

/-- Mixed-radix catalytic head offset (`+ 1`) unpacked from a clean-state code `u`. -/
@[expose] def uCatPosP1 (c u : ℕ) : ℕ := (u / 3) % (c + 2)

/-- Mixed-radix input head offset unpacked from a clean-state code `u`. -/
@[expose] def uInPos (n c u : ℕ) : ℕ := (u / (3 * (c + 2))) % (n + 2)

/-- Mixed-radix control-state code (`0` for halted, `q + 1` for running) unpacked from `u`. -/
@[expose] def uStateCode (cardState n c u : ℕ) : ℕ :=
  (u / (3 * (c + 2) * (n + 2))) % (cardState + 1)

/-- Mixed-radix packed clean-work-tape head positions unpacked from a clean-state code `u`. -/
@[expose] def uCleanPosPack (cardState n W c k u : ℕ) : ℕ :=
  (u / (3 * (c + 2) * (n + 2) * (cardState + 1))) % W ^ k

/-- Mixed-radix packed clean-work-tape contents unpacked from a clean-state code `u`. -/
@[expose] def uCleanTapePack (cardState n W c k u : ℕ) : ℕ :=
  u / (3 * (c + 2) * (n + 2) * (cardState + 1) * W ^ k)

private theorem packClean_lt {k : ℕ} {cardState n W B3 c outSt catPosP1 inPos stCode : ℕ}
    {cPos cTape : Fin k → ℕ}
    (ho : outSt < 3) (hc : catPosP1 < c + 2) (hi : inPos < n + 2) (hs : stCode < cardState + 1)
    (hp : ∀ i, cPos i < W) (ht : ∀ i, cTape i < B3) :
    packClean cardState n W B3 c outSt catPosP1 inPos stCode cPos cTape <
      cleanCount k cardState n W B3 c := by
  have h1 : packRadix W cPos < W ^ k := packRadix_lt W cPos hp
  have h2 : packRadix B3 cTape < B3 ^ k := packRadix_lt B3 cTape ht
  have h3 : packRadix W cPos + W ^ k * packRadix B3 cTape < W ^ k * B3 ^ k := by
    have hWp : 0 < W ^ k := lt_of_le_of_lt (Nat.zero_le _) h1
    nlinarith
  have h4 : stCode + (cardState + 1) * (packRadix W cPos + W ^ k * packRadix B3 cTape) <
      (cardState + 1) * (W ^ k * B3 ^ k) := by nlinarith
  have h5 : inPos + (n + 2) * (stCode + (cardState + 1) *
      (packRadix W cPos + W ^ k * packRadix B3 cTape)) <
      (n + 2) * ((cardState + 1) * (W ^ k * B3 ^ k)) := by nlinarith
  have h6 : catPosP1 + (c + 2) * (inPos + (n + 2) *
      (stCode + (cardState + 1) * (packRadix W cPos + W ^ k * packRadix B3 cTape))) <
      (c + 2) * ((n + 2) * ((cardState + 1) * (W ^ k * B3 ^ k))) := by nlinarith
  unfold packClean cleanCount
  omega

private theorem unpack_packClean {k : ℕ} {cardState n W B3 c outSt catPosP1 inPos stCode : ℕ}
    {cPos cTape : Fin k → ℕ}
    (ho : outSt < 3) (hc : catPosP1 < c + 2) (hi : inPos < n + 2) (hs : stCode < cardState + 1)
    (hp : ∀ i, cPos i < W) :
    let u := packClean cardState n W B3 c outSt catPosP1 inPos stCode cPos cTape
    uOutSt u = outSt ∧ uCatPosP1 c u = catPosP1 ∧ uInPos n c u = inPos ∧
    uStateCode cardState n c u = stCode ∧
    uCleanPosPack cardState n W c k u = packRadix W cPos ∧
    uCleanTapePack cardState n W c k u = packRadix B3 cTape := by
  intro u
  have h1 : packRadix W cPos < W ^ k := packRadix_lt W cPos hp
  have hW : 0 < W ^ k := lt_of_le_of_lt (Nat.zero_le _) h1
  have hdiv3 : u / 3 = catPosP1 + (c + 2) * (inPos + (n + 2) *
      (stCode + (cardState + 1) * (packRadix W cPos + W ^ k * packRadix B3 cTape))) := by
    simp only [u, packClean, Nat.add_mul_div_left _ _ (by decide : 0 < 3),
      Nat.div_eq_of_lt ho, Nat.zero_add]
  have hdivC : u / (3 * (c + 2)) = inPos + (n + 2) *
      (stCode + (cardState + 1) * (packRadix W cPos + W ^ k * packRadix B3 cTape)) := by
    rw [← Nat.div_div_eq_div_mul, hdiv3, Nat.add_mul_div_left _ _ (by omega : 0 < c + 2),
      Nat.div_eq_of_lt hc, Nat.zero_add]
  have hdivN : u / (3 * (c + 2) * (n + 2)) =
      stCode + (cardState + 1) * (packRadix W cPos + W ^ k * packRadix B3 cTape) := by
    rw [← Nat.div_div_eq_div_mul, hdivC, Nat.add_mul_div_left _ _ (by omega : 0 < n + 2),
      Nat.div_eq_of_lt hi, Nat.zero_add]
  have hdivS : u / (3 * (c + 2) * (n + 2) * (cardState + 1)) =
      packRadix W cPos + W ^ k * packRadix B3 cTape := by
    rw [← Nat.div_div_eq_div_mul, hdivN, Nat.add_mul_div_left _ _ (by omega : 0 < cardState + 1),
      Nat.div_eq_of_lt hs, Nat.zero_add]
  have hdivW : u / (3 * (c + 2) * (n + 2) * (cardState + 1) * W ^ k) = packRadix B3 cTape := by
    rw [← Nat.div_div_eq_div_mul, hdivS, Nat.add_mul_div_left _ _ hW,
      Nat.div_eq_of_lt h1, Nat.zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, hdivW⟩
  · simp [uOutSt, u, packClean, Nat.mod_eq_of_lt ho]
  · simp [uCatPosP1, hdiv3, Nat.mod_eq_of_lt hc]
  · simp [uInPos, hdivC, Nat.mod_eq_of_lt hi]
  · simp [uStateCode, hdivN, Nat.mod_eq_of_lt hs]
  · simp [uCleanPosPack, hdivS, Nat.mod_eq_of_lt h1]

@[instance_reducible]
private noncomputable def actionFintype (k : ℕ) (State : Type) [Fintype State] :
    Fintype (Action (k + 1) Bool State) :=
  Fintype.ofEquiv
    (SignType × (Fin (k + 1) → Option (Option Bool) × SignType) × Option Bool × Option State)
    { toFun := fun ⟨i, w, o, s⟩ => ⟨i, w, o, s⟩
      invFun := fun a => (a.inputTape, a.workTapes, a.output, a.state)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Finite transition table extracted from any finite-state `MultiTapeNTM (k + 1) Bool State`. -/
private noncomputable def ntmMaxDeg {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) : ℕ := by
  classical
  let eS := Fintype.equivFin State
  letI : Fintype (Action (k + 1) Bool State) := actionFintype k State
  exact max 1 (Finset.univ.sup fun key :
      Fin (Fintype.card State) × Option Bool × (Fin k → Option Bool) × Option Bool =>
    (Finset.univ.filter fun act : Action (k + 1) Bool State =>
      ntm.Tr (eS.symm key.1) key.2.1 (Fin.lastCases key.2.2.2 key.2.2.1) act).card)

/-- Indexed lookup of the `b`-th valid action of `ntm` at `(q, inSym, workSyms, catSym)`. -/
private noncomputable def ntmBranchAct {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State)
    (q : Fin (Fintype.card State)) (inSym : Option Bool) (workSyms : Fin k → Option Bool)
    (catSym : Option Bool) (b : ℕ) : Option (Action (k + 1) Bool State) := by
  classical
  let eS := Fintype.equivFin State
  letI : Fintype (Action (k + 1) Bool State) := actionFintype k State
  let acts := (Finset.univ.filter fun act : Action (k + 1) Bool State =>
    ntm.Tr (eS.symm q) inSym (Fin.lastCases catSym workSyms) act).toList
  exact acts[b]?

private theorem ntmBranchAct_iff {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State)
    (q : Fin (Fintype.card State)) (inSym : Option Bool) (workSyms : Fin k → Option Bool)
    (catSym : Option Bool) (act : Action (k + 1) Bool State) :
    ntm.Tr ((Fintype.equivFin State).symm q) inSym (Fin.lastCases catSym workSyms) act ↔
      ∃ b < ntmMaxDeg ntm, ntmBranchAct ntm q inSym workSyms catSym b = some act := by
  classical
  let _ : Fintype (Action (k + 1) Bool State) := actionFintype k State
  unfold ntmBranchAct ntmMaxDeg
  set S : Finset (Action (k + 1) Bool State) :=
    Finset.univ.filter fun a =>
      ntm.Tr ((Fintype.equivFin State).symm q) inSym (Fin.lastCases catSym workSyms) a
  have hcard_le : S.card ≤ max 1 (Finset.univ.sup fun key :
      Fin (Fintype.card State) × Option Bool × (Fin k → Option Bool) × Option Bool =>
    (Finset.univ.filter fun a : Action (k + 1) Bool State =>
      ntm.Tr ((Fintype.equivFin State).symm key.1) key.2.1
        (Fin.lastCases key.2.2.2 key.2.2.1) a).card) := by
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup (f := fun key :
        Fin (Fintype.card State) × Option Bool × (Fin k → Option Bool) × Option Bool =>
      (Finset.univ.filter fun a : Action (k + 1) Bool State =>
        ntm.Tr ((Fintype.equivFin State).symm key.1) key.2.1
          (Fin.lastCases key.2.2.2 key.2.2.1) a).card)
      (Finset.mem_univ (q, inSym, workSyms, catSym))
  constructor
  · intro htr
    have hmem : act ∈ S.toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩)
    obtain ⟨b, hb, hget⟩ := List.getElem_of_mem hmem
    refine ⟨b, lt_of_lt_of_le (by rwa [Finset.length_toList] at hb) hcard_le, ?_⟩
    rw [List.getElem?_eq_getElem hb, hget]
  · rintro ⟨b, _, hget⟩
    have hmem : act ∈ S.toList := List.mem_of_getElem? hget
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2

private theorem ntmBranchAct_zero_isSome {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State)
    (q : Fin (Fintype.card State)) (inSym : Option Bool) (workSyms : Fin k → Option Bool)
    (catSym : Option Bool)
    (hex : ∃ act, ntm.Tr ((Fintype.equivFin State).symm q) inSym
      (Fin.lastCases catSym workSyms) act) :
    ∃ act, ntmBranchAct ntm q inSym workSyms catSym 0 = some act ∧
      ntm.Tr ((Fintype.equivFin State).symm q) inSym (Fin.lastCases catSym workSyms) act := by
  classical
  let _ : Fintype (Action (k + 1) Bool State) := actionFintype k State
  obtain ⟨act0, htr0⟩ := hex
  unfold ntmBranchAct
  set S : Finset (Action (k + 1) Bool State) :=
    Finset.univ.filter fun a =>
      ntm.Tr ((Fintype.equivFin State).symm q) inSym (Fin.lastCases catSym workSyms) a
  have hpos : 0 < S.toList.length := by
    rw [Finset.length_toList]
    exact Finset.card_pos.mpr ⟨act0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr0⟩⟩
  refine ⟨S.toList[0]'hpos, List.getElem?_eq_getElem hpos, ?_⟩
  have hmem : S.toList[0]'hpos ∈ S := Finset.mem_toList.mp (List.getElem_mem hpos)
  exact (Finset.mem_filter.mp hmem).2

private def signMoveNat (bound pos : ℕ) (d : SignType) : Option ℕ :=
  match d with
  | .neg => if 0 < pos then some (pos - 1) else none
  | .zero => if pos < bound then some pos else none
  | .pos => if pos + 1 < bound then some (pos + 1) else none

private theorem signMoveNat_of_int {bound : ℕ} {z : ℤ} {off : ℕ} {d : SignType}
    (h1 : 0 ≤ z + off) (h2 : z + off < bound)
    (h1' : 0 ≤ z + (d.cast : ℤ) + off) (h2' : z + (d.cast : ℤ) + off < bound) :
    signMoveNat bound (z + off).toNat d = some (z + (d.cast : ℤ) + off).toNat := by
  cases d <;> simp only [signMoveNat, SignType.cast] at h1' h2' ⊢ <;>
    (rw [ite_eq_left_iff.mpr fun h => absurd (by omega) h]; congr 1; omega)

private theorem int_of_signMoveNat_isSome {bound pos : ℕ} {d : SignType}
    (hpos : pos < bound) (hok : (signMoveNat bound pos d).isSome = true) :
    0 ≤ (pos : ℤ) + (d.cast : ℤ) ∧ (pos : ℤ) + (d.cast : ℤ) < bound := by
  cases d with
  | zero => simp only [SignType.cast]; omega
  | neg =>
    simp only [signMoveNat, SignType.cast] at hok ⊢
    by_cases h : 0 < pos
    · omega
    · simp [h] at hok
  | pos =>
    simp only [signMoveNat, SignType.cast] at hok ⊢
    by_cases h : pos + 1 < bound
    · omega
    · simp [h] at hok

private def clampMoveIn (n pos : ℕ) (d : SignType) : ℕ :=
  match d with
  | .neg => pos - 1
  | .zero => pos
  | .pos => min (n + 1) (pos + 1)

private theorem clampMoveIn_eq {n : ℕ} (pos : Fin (n + 2)) (d : SignType) :
    (moveInputPos pos d).val = clampMoveIn n pos.val d := by
  have h := val_moveInputPos_eq pos d
  have hlt := pos.isLt
  rcases d with _ | _ | _ <;> simp only [clampMoveIn, SignType.cast] at h ⊢ <;> omega

private def calcCatFlip (inCat : Bool) (catW : Option (Option Bool))
    (catSym : Option Bool) : Bool :=
  if inCat then
    match catW with
    | some (some b') =>
      match catSym with
      | some b0 => b' != b0
      | none => false
    | _ => false
  else false

/-- Pure natural-number transition on encoded clean configuration `u` for nondeterministic branch
`b` of `ntm`, using `wLen` as the clamped exponent ceiling for `3 ^ pos`. Returns
`some (u', flip)` iff the transition stays inside clean window `[0, W)` and preserves
`IsBinaryCatalytic c`. -/
private noncomputable def ntmStepCode {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) (n W B3 c wLen u : ℕ)
    (inSym catSym : Option Bool) (b : ℕ) : Option (ℕ × Bool) :=
  let cardS := Fintype.card State
  let outSt := uOutSt u
  let catPosP1 := uCatPosP1 c u
  let inPos := uInPos n c u
  let stCode := uStateCode cardS n c u
  let posPack := uCleanPosPack cardS n W c k u
  let tapePack := uCleanTapePack cardS n W c k u
  if hst : 1 ≤ stCode ∧ stCode ≤ cardS then
    let q : Fin cardS := ⟨stCode - 1, by omega⟩
    let cPos : Fin k → ℕ := fun i => (posPack / W ^ i.val) % W
    let cTape : Fin k → ℕ := fun i => (tapePack / B3 ^ i.val) % B3
    let workSyms : Fin k → Option Bool := fun i =>
      natToOptBool ((cTape i / 3 ^ min (cPos i) wLen) % 3)
    match ntmBranchAct ntm q inSym workSyms catSym b with
    | none => none
    | some act =>
      let okPos : Bool :=
        (List.finRange k).all fun i => (signMoveNat W (cPos i) (act.workTapes i.castSucc).2).isSome
      let catMove := signMoveNat (c + 2) catPosP1 (act.workTapes (Fin.last k)).2
      let catW := (act.workTapes (Fin.last k)).1
      let inCat : Bool := decide (1 ≤ catPosP1 ∧ catPosP1 ≤ c)
      let okCat : Bool :=
        catMove.isSome &&
        if inCat then
          match catW with
          | none => true
          | some (some _) => true
          | some none => false
        else
          match catW with
          | none => true
          | some none => true
          | some (some _) => false
      if okPos && okCat then
        let cPos' : Fin k → ℕ := fun i =>
          (signMoveNat W (cPos i) (act.workTapes i.castSucc).2).getD 0
        let cTape' : Fin k → ℕ := fun i =>
          let p := 3 ^ min (cPos i) wLen
          let oldD := (cTape i / p) % 3
          let newD := match (act.workTapes i.castSucc).1 with
            | none => oldD
            | some sym => optBoolToNat sym
          cTape i + newD * p - oldD * p
        let stCode' : ℕ := match act.state with
          | none => 0
          | some q' => (Fintype.equivFin State q').val + 1
        let inPos' := clampMoveIn n inPos act.inputTape
        let catPosP1' := catMove.getD 0
        let outSt' := nextOutSt outSt act.output
        let fl : Bool := calcCatFlip inCat catW catSym
        some (packClean cardS n W B3 c outSt' catPosP1' inPos' stCode' cPos' cTape', fl)
      else none
  else none

/-- Canonical `CatStepSys` induced by branch `0` (`δ₀`) of `ntm` on input `w`, clean window `s`,
and catalytic length `c`. -/
noncomputable def ntmCatSys {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) (w : List Bool) (s c : ℕ) :
    CatStepSys (cleanCount k (Fintype.card State) w.length (2 * s + 1) (3 ^ (2 * s + 1)) c) c where
  isHalted u := decide (uStateCode (Fintype.card State) w.length c u.val = 0)
  catPos u :=
    let cp := uCatPosP1 c u.val
    if 1 ≤ cp ∧ cp ≤ c then cp - 1 else c
  nextClean u catSym :=
    let W := 2 * s + 1
    let B3 := 3 ^ W
    let M := cleanCount k (Fintype.card State) w.length W B3 c
    let ip := uInPos w.length c u.val
    let inSym := if h : 1 ≤ ip ∧ ip ≤ w.length then some (w[ip - 1]'(by omega)) else none
    match ntmStepCode ntm w.length W B3 c W u.val inSym catSym 0 with
    | none => none
    | some (u', fl) => if h' : u' < M then some (⟨u', h'⟩, fl) else none

/-- Nondeterministic edge test on `(Fin M × (Fin c → Bool))` across all branches
`b < ntmMaxDeg ntm`. -/
noncomputable def ntmBranchEdge {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) (w : List Bool) (s c : ℕ)
    (v₁ v₂ : Fin (cleanCount k (Fintype.card State) w.length (2 * s + 1) (3 ^ (2 * s + 1)) c) ×
      (Fin c → Bool)) : Bool :=
  let W := 2 * s + 1
  let B3 := 3 ^ W
  let ip := uInPos w.length c v₁.1.val
  let inSym := if h : 1 ≤ ip ∧ ip ≤ w.length then some (w[ip - 1]'(by omega)) else none
  let cp := uCatPosP1 c v₁.1.val
  let catSym := if h : 1 ≤ cp ∧ cp ≤ c then some (v₁.2 ⟨cp - 1, by omega⟩) else none
  (List.range (ntmMaxDeg ntm)).any fun b =>
    match ntmStepCode ntm w.length W B3 c W v₁.1.val inSym catSym b with
    | none => false
    | some (u', fl) =>
      decide (u' = v₂.1.val) &&
      decide (condFlipAt v₁.2 (if 1 ≤ cp ∧ cp ≤ c then cp - 1 else c) fl = v₂.2)

/-- Accepting predicate on encoded clean configurations: halted (`stateCode = 0`) and
`outSt = 1`. -/
def isAcceptingCode (cardState n c u : ℕ) : Bool :=
  decide (uStateCode cardState n c u = 0 ∧ uOutSt u = 1)

/-- Initial clean configuration code for `catalyticInitNTM ntm w τ`. -/
noncomputable def initCleanCode {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) (n s c : ℕ) : ℕ :=
  packClean (k := k) (Fintype.card State) n (2 * s + 1) (3 ^ (2 * s + 1)) c
    0 1 1 ((Fintype.equivFin State ntm.q₀).val + 1) (fun _ => s) (fun _ => 0)

theorem initCleanCode_lt {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) (n s c : ℕ) :
    initCleanCode ntm n s c <
      cleanCount k (Fintype.card State) n (2 * s + 1) (3 ^ (2 * s + 1)) c :=
  packClean_lt (k := k) (by decide) (by omega) (by omega)
    (by have := (Fintype.equivFin State ntm.q₀).isLt; omega)
    (fun _ => by omega) (fun _ => Nat.pow_pos (by decide))

/-- Encode any `Cfg` satisfying `CleanInWindow s` and `IsBinaryCatalytic c` into
`(Fin M, Fin c → Bool)`. -/
noncomputable def encodeNtmCfg {k : ℕ} {State : Type} [Fintype State] {w : List Bool}
    {s c : ℕ} (cfg : Cfg (k + 1) Bool State w)
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))) :
    Fin (cleanCount k (Fintype.card State) w.length (2 * s + 1) (3 ^ (2 * s + 1)) c) ×
      (Fin c → Bool) :=
  let cardS := Fintype.card State
  let W := 2 * s + 1
  let B3 := 3 ^ W
  let outSt := outStOfList cfg.output
  let catPosP1 := (cfg.workTapePos (Fin.last k) + 1).toNat
  let inPos := cfg.inputPos.val
  let stCode := match cfg.state with
    | none => 0
    | some q => (Fintype.equivFin State q).val + 1
  let cPos : Fin k → ℕ := fun i => (cfg.workTapePos i.castSucc + s).toNat
  let cTape : Fin k → ℕ := fun i =>
    encodeBase3 W (fun j => cfg.workTapes i.castSucc ((j : ℤ) - s))
  (⟨packClean cardS w.length W B3 c outSt catPosP1 inPos stCode cPos cTape,
    packClean_lt
      (by unfold outSt outStOfList; split <;> decide)
      (by have := hcat.1; have := hcat.2.1; dsimp only [catPosP1]; omega)
      cfg.inputPos.isLt
      (by cases hq : cfg.state with
        | none => simp [stCode, hq]
        | some q => have := (Fintype.equivFin State q).isLt; simp [stCode, hq]; omega)
      (fun i => by have := hwin i; dsimp only [cPos, W]; omega)
      (fun i => encodeBase3_lt W _)⟩,
   fun j : Fin c => (cfg.workTapes (Fin.last k) (j.val : ℤ)).getD false)

private theorem encodeNtmCfg_congr {k : ℕ} {State : Type} [Fintype State] {w : List Bool}
    {s c : ℕ} {cfg₁ cfg₂ : Cfg (k + 1) Bool State w} (heq : cfg₁ = cfg₂)
    (hwin₁ : CleanInWindow s cfg₁) (hwin₂ : CleanInWindow s cfg₂)
    (hcat₁ : IsBinaryCatalytic c (cfg₁.workTapes (Fin.last k)) (cfg₁.workTapePos (Fin.last k)))
    (hcat₂ : IsBinaryCatalytic c (cfg₂.workTapes (Fin.last k)) (cfg₂.workTapePos (Fin.last k))) :
    encodeNtmCfg cfg₁ hwin₁ hcat₁ = encodeNtmCfg cfg₂ hwin₂ hcat₂ := by
  subst heq; rfl

/-- Encoding `catalyticInitNTM ntm w (List.ofFn τ)` yields `(initCleanCode, τ)`. -/
theorem encodeNtmCfg_init {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) (w : List Bool) (s c : ℕ) (τ : Fin c → Bool)
    (hwin : CleanInWindow s (catalyticInitNTM ntm w (List.ofFn τ)))
    (hcat : IsBinaryCatalytic c
      ((catalyticInitNTM ntm w (List.ofFn τ)).workTapes (Fin.last k))
      ((catalyticInitNTM ntm w (List.ofFn τ)).workTapePos (Fin.last k))) :
    encodeNtmCfg (catalyticInitNTM ntm w (List.ofFn τ)) hwin hcat =
      (⟨initCleanCode ntm w.length s c, initCleanCode_lt ntm w.length s c⟩, τ) := by
  have henc0 : ∀ W : ℕ, encodeBase3 W (fun _ => none) = 0 := fun W => by
    induction W with
    | zero => rfl
    | succ W ih => simp [encodeBase3, optBoolToNat, ih]
  refine Prod.ext (Fin.ext ?_) (funext fun j => ?_)
  · simp [encodeNtmCfg, initCleanCode, catalyticInitNTM, outStOfList, Fin.castSucc_ne_last, henc0]
  · simp [encodeNtmCfg, catalyticInitNTM, catalyticTape]

/-- Clean tapes remain blank outside `[-s, s]` along every in-window run path from initial
catalytic configuration. -/
private theorem ntm_cleanTape_none_outside {k : ℕ} {State : Type*} {w τ : List Bool} {s : ℕ}
    (ntm : MultiTapeNTM (k + 1) Bool State) (p : ntm.RunPath w)
    (hhead : p.head = catalyticInitNTM ntm w τ)
    (hwin : ∀ cfg ∈ p, CleanInWindow s cfg) :
    ∀ (idx : Fin (p.length + 1)) (i : Fin k) (z : ℤ), s < z.natAbs →
      (p idx).workTapes i.castSucc z = none := by
  intro ⟨m, hm⟩
  induction m with
  | zero =>
    intro i z _
    have h0 : p ⟨0, hm⟩ = catalyticInitNTM ntm w τ := hhead
    rw [h0]
    simp [catalyticInitNTM, Fin.castSucc_ne_last]
  | succ m ih =>
    intro i z hz
    have hstep : ntm.Step (p ⟨m, by omega⟩) (p ⟨m + 1, hm⟩) := p.step ⟨m, by omega⟩
    have hprev := ih (by omega) i z hz
    cases hq : (p ⟨m, by omega⟩).state with
    | none =>
      have heq : p ⟨m + 1, hm⟩ = p ⟨m, by omega⟩ := (MultiTapeNTM.step_of_halt hq).mp hstep
      rw [heq]; exact hprev
    | some q =>
      simp only [MultiTapeNTM.Step, hq] at hstep
      obtain ⟨act, _, heq⟩ := hstep
      rw [heq]
      simp only [Action.apply]
      cases (act.workTapes i.castSucc).1 with
      | none => exact hprev
      | some sym =>
        have hpos : ((p ⟨m, by omega⟩).workTapePos i.castSucc).natAbs ≤ s :=
          hwin (p ⟨m, by omega⟩) ⟨⟨m, by omega⟩, rfl⟩ i
        have hne : z ≠ (p ⟨m, by omega⟩).workTapePos i.castSucc := by
          intro h; rw [h] at hz; omega
        dsimp only
        rw [Function.update_of_ne hne]
        exact hprev

/-- One step of `ntm` from an in-window binary-catalytic configuration matches `ntmStepCode`. -/
private theorem ntmStepCode_of_step {k : ℕ} {State : Type} [Fintype State] {w : List Bool}
    {s c : ℕ} (ntm : MultiTapeNTM (k + 1) Bool State)
    {cfg cfg' : Cfg (k + 1) Bool State w}
    (hwin : CleanInWindow s cfg) (hwin' : CleanInWindow s cfg')
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    (hcat' : IsBinaryCatalytic c (cfg'.workTapes (Fin.last k)) (cfg'.workTapePos (Fin.last k)))
    (_hout : ∀ (i : Fin k) (z : ℤ), s < z.natAbs → cfg.workTapes i.castSucc z = none)
    {q : State} (hq : cfg.state = some q)
    {act : Action (k + 1) Bool State} (happly : act.apply cfg = cfg')
    {b : ℕ}
    (hbr : ntmBranchAct ntm (Fintype.equivFin State q) cfg.inputSymbol
      (fun i => cfg.workTapeSymbols i.castSucc) (cfg.workTapeSymbols (Fin.last k)) b = some act) :
    ∃ fl : Bool,
      ntmStepCode ntm w.length (2 * s + 1) (3 ^ (2 * s + 1)) c (2 * s + 1)
        (encodeNtmCfg cfg hwin hcat).1.val
        (if h : 1 ≤ uInPos w.length c (encodeNtmCfg cfg hwin hcat).1.val ∧
            uInPos w.length c (encodeNtmCfg cfg hwin hcat).1.val ≤ w.length then
          some (w[uInPos w.length c (encodeNtmCfg cfg hwin hcat).1.val - 1]'(by omega)) else none)
        (if h : 1 ≤ uCatPosP1 c (encodeNtmCfg cfg hwin hcat).1.val ∧
            uCatPosP1 c (encodeNtmCfg cfg hwin hcat).1.val ≤ c then
          some ((encodeNtmCfg cfg hwin hcat).2
            ⟨uCatPosP1 c (encodeNtmCfg cfg hwin hcat).1.val - 1, by omega⟩) else none) b =
        some ((encodeNtmCfg cfg' hwin' hcat').1.val, fl) ∧
      condFlipAt (encodeNtmCfg cfg hwin hcat).2
        (if 1 ≤ uCatPosP1 c (encodeNtmCfg cfg hwin hcat).1.val ∧
            uCatPosP1 c (encodeNtmCfg cfg hwin hcat).1.val ≤ c then
          uCatPosP1 c (encodeNtmCfg cfg hwin hcat).1.val - 1 else c) fl =
        (encodeNtmCfg cfg' hwin' hcat').2 := by
  let v := encodeNtmCfg cfg hwin hcat
  let v' := encodeNtmCfg cfg' hwin' hcat'
  let cp := uCatPosP1 c v.1.val
  let ip := uInPos w.length c v.1.val
  let inSym := if h : 1 ≤ ip ∧ ip ≤ w.length then some (w[ip - 1]'(by omega)) else none
  let catSym := if h : 1 ≤ cp ∧ cp ≤ c then some (v.2 ⟨cp - 1, by omega⟩) else none
  let cardS := Fintype.card State
  let W := 2 * s + 1
  let B3 := 3 ^ W
  have hunp := unpack_packClean
    (cardState := cardS) (n := w.length) (W := W) (B3 := B3) (c := c)
    (outSt := outStOfList cfg.output) (catPosP1 := (cfg.workTapePos (Fin.last k) + 1).toNat)
    (inPos := cfg.inputPos.val) (stCode := (Fintype.equivFin State q).val + 1)
    (cPos := fun i => (cfg.workTapePos i.castSucc + s).toNat)
    (cTape := fun i => encodeBase3 W (fun j => cfg.workTapes i.castSucc ((j : ℤ) - s)))
    (by unfold outStOfList; split <;> decide)
    (by have := hcat.1; have := hcat.2.1; omega)
    cfg.inputPos.isLt
    (by have := (Fintype.equivFin State q).isLt; omega)
    (fun i => by have := hwin i; omega)
  have hv_eq : v.1.val = packClean cardS w.length W B3 c (outStOfList cfg.output)
      (cfg.workTapePos (Fin.last k) + 1).toNat cfg.inputPos.val
      ((Fintype.equivFin State q).val + 1)
      (fun i => (cfg.workTapePos i.castSucc + s).toNat)
      (fun i => encodeBase3 W (fun j => cfg.workTapes i.castSucc ((j : ℤ) - s))) := by
    dsimp only [v, encodeNtmCfg, cardS, W, B3]
    rw [hq]
  rw [← hv_eq] at hunp
  obtain ⟨hOut, hCp, hIp, hSt, hPosP, hTapeP⟩ := hunp
  have hcp_val : cp = (cfg.workTapePos (Fin.last k) + 1).toNat := hCp
  have hip_val : ip = cfg.inputPos.val := hIp
  have hinSym_eq : inSym = cfg.inputSymbol := by
    dsimp only [inSym]
    simp only [hip_val]
    by_cases h0 : cfg.inputPos.val = 0
    · rw [inputSymbol_eq_none_of_boundary (Or.inl h0)]
      simp [h0]
    · by_cases hr : cfg.inputPos.val = w.length + 1
      · rw [inputSymbol_eq_none_of_boundary (Or.inr hr)]
        have hcond : ¬ (1 ≤ cfg.inputPos.val ∧ cfg.inputPos.val ≤ w.length) := by omega
        simp [hcond]
      · have hlt := cfg.inputPos.isLt
        have hcond : 1 ≤ cfg.inputPos.val ∧ cfg.inputPos.val ≤ w.length := by omega
        rw [inputSymbolInner (cfg.inputPos.val - 1) (by omega) (by omega)]
        simp [hcond]
  have hcatSym_eq : catSym = cfg.workTapeSymbols (Fin.last k) := by
    dsimp only [catSym]
    simp only [hcp_val, Cfg.workTapeSymbols]
    have h1 := hcat.1; have h2 := hcat.2.1; have h3 := hcat.2.2 (cfg.workTapePos (Fin.last k))
    by_cases hin : 1 ≤ (cfg.workTapePos (Fin.last k) + 1).toNat ∧
        (cfg.workTapePos (Fin.last k) + 1).toNat ≤ c
    · have hcond : 0 ≤ cfg.workTapePos (Fin.last k) ∧ cfg.workTapePos (Fin.last k) < c := by omega
      simp only [hin, and_self, ↓reduceDIte]
      simp only [hcond, and_self, ↓reduceIte] at h3
      have hz : (((cfg.workTapePos (Fin.last k) + 1).toNat - 1 : ℕ) : ℤ) =
          cfg.workTapePos (Fin.last k) := by omega
      dsimp only [v, encodeNtmCfg]; rw [hz]
      cases hval : cfg.workTapes (Fin.last k) (cfg.workTapePos (Fin.last k)) with
      | none => rw [hval] at h3; cases h3
      | some b0 => rfl
    · have hcond : ¬ (0 ≤ cfg.workTapePos (Fin.last k) ∧ cfg.workTapePos (Fin.last k) < c) := by
        omega
      simp only [hin, ↓reduceDIte]
      simp only [hcond, ↓reduceIte] at h3
      exact h3.symm
  have hcPos_eq : ∀ i : Fin k, (uCleanPosPack cardS w.length W c k v.1.val / W ^ i.val) % W =
      (cfg.workTapePos i.castSucc + s).toNat := fun i => by
    rw [hPosP]
    exact packRadix_digit W _ (fun j => by have := hwin j; omega) i
  have hcTape_eq : ∀ i : Fin k, (uCleanTapePack cardS w.length W c k v.1.val / B3 ^ i.val) % B3 =
      encodeBase3 W (fun j => cfg.workTapes i.castSucc ((j : ℤ) - s)) := fun i => by
    rw [hTapeP]
    exact packRadix_digit B3 _ (fun j => encodeBase3_lt W _) i
  have hwork_eq : (fun i : Fin k => natToOptBool (((uCleanTapePack cardS w.length W c k v.1.val /
        B3 ^ i.val) % B3 / 3 ^ min ((uCleanPosPack cardS w.length W c k v.1.val / W ^ i.val) % W) W)
        % 3)) = fun i => cfg.workTapeSymbols i.castSucc := by
    funext i
    rw [hcPos_eq i, hcTape_eq i]
    have hlt : (cfg.workTapePos i.castSucc + s).toNat < W := by have := hwin i; omega
    rw [Nat.min_eq_left hlt.le, encodeBase3_digit W _ _ hlt, natToOptBool_optBoolToNat]
    have hz : (((cfg.workTapePos i.castSucc + s).toNat : ℕ) : ℤ) - s =
        cfg.workTapePos i.castSucc := by have := hwin i; omega
    simp only [Cfg.workTapeSymbols, hz]
  have hpos_move : ∀ i : Fin k,
      signMoveNat W (cfg.workTapePos i.castSucc + s).toNat (act.workTapes i.castSucc).2 =
        some (cfg'.workTapePos i.castSucc + s).toNat := fun i => by
    have hp' : cfg'.workTapePos i.castSucc =
        cfg.workTapePos i.castSucc + ((act.workTapes i.castSucc).2.cast : ℤ) := by
      rw [← happly]; rfl
    have hw1 := hwin i; have hw2 := hwin' i; rw [hp'] at hw2 ⊢
    exact signMoveNat_of_int (by omega) (by omega) (by omega) (by omega)
  have hcat_move : signMoveNat (c + 2) cp (act.workTapes (Fin.last k)).2 =
      some (cfg'.workTapePos (Fin.last k) + 1).toNat := by
    have hp' : cfg'.workTapePos (Fin.last k) =
        cfg.workTapePos (Fin.last k) + ((act.workTapes (Fin.last k)).2.cast : ℤ) := by
      rw [← happly]; rfl
    have hc1 := hcat.1; have hc2 := hcat.2.1; have hc1' := hcat'.1; have hc2' := hcat'.2.1
    rw [hp'] at hc1' hc2' ⊢; rw [hcp_val]
    exact signMoveNat_of_int (off := 1) (by omega) (by omega) (by omega) (by omega)
  have hokCat : (if decide (1 ≤ cp ∧ cp ≤ c) = true then
      match (act.workTapes (Fin.last k)).1 with
      | none => true | some (some _) => true | some none => false
    else
      match (act.workTapes (Fin.last k)).1 with
      | none => true | some none => true | some (some _) => false) = true := by
    have hwt' := hcat'.2.2 (cfg.workTapePos (Fin.last k))
    have hwt_eq : cfg'.workTapes (Fin.last k) (cfg.workTapePos (Fin.last k)) =
        match (act.workTapes (Fin.last k)).1 with
        | none => cfg.workTapes (Fin.last k) (cfg.workTapePos (Fin.last k))
        | some sym => sym := by
      rw [← happly]
      cases hw : (act.workTapes (Fin.last k)).1 with
      | none => simp [Action.apply, hw]
      | some sym => simp [Action.apply, hw]
    rw [hwt_eq] at hwt'
    have h1 := hcat.1; have h2 := hcat.2.1
    by_cases hin : 1 ≤ cp ∧ cp ≤ c
    · have hcond : 0 ≤ cfg.workTapePos (Fin.last k) ∧ cfg.workTapePos (Fin.last k) < c := by
        rw [hcp_val] at hin; omega
      simp only [hcond, and_self, ↓reduceIte] at hwt'
      simp only [hin, and_self, decide_true, ↓reduceIte]
      cases hw : (act.workTapes (Fin.last k)).1 with
      | none => rfl
      | some o =>
        cases o with
        | none => rw [hw] at hwt'; simp at hwt'
        | some _ => rfl
    · have hcond : ¬ (0 ≤ cfg.workTapePos (Fin.last k) ∧ cfg.workTapePos (Fin.last k) < c) := by
        rw [hcp_val] at hin; omega
      simp only [hcond, ↓reduceIte] at hwt'
      simp only [hin, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hw : (act.workTapes (Fin.last k)).1 with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some b0 => rw [hw] at hwt'; cases hwt'
  let fl : Bool := calcCatFlip (decide (1 ≤ cp ∧ cp ≤ c)) (act.workTapes (Fin.last k)).1 catSym
  refine ⟨fl, ?_, ?_⟩
  · unfold ntmStepCode
    dsimp only
    have hst_cond : 1 ≤ uStateCode cardS w.length c v.1.val ∧
        uStateCode cardS w.length c v.1.val ≤ cardS := by
      rw [hSt]; have := (Fintype.equivFin State q).isLt; omega
    have hq_eq : (⟨uStateCode cardS w.length c v.1.val - 1, by omega⟩ : Fin cardS) =
        Fintype.equivFin State q := by
      apply Fin.ext; simp [hSt]
    have hokP : (List.finRange k).all (fun i =>
        (signMoveNat W ((uCleanPosPack cardS w.length W c k v.1.val / W ^ i.val) % W)
          (act.workTapes i.castSucc).2).isSome) = true := by
      rw [List.all_eq_true]
      intro i _; rw [hcPos_eq i, hpos_move i]; rfl
    have hbr' : ntmBranchAct ntm ⟨uStateCode cardS w.length c v.1.val - 1, by omega⟩ inSym
        (fun i => natToOptBool (((uCleanTapePack cardS w.length W c k v.1.val / B3 ^ i.val) % B3 /
          3 ^ min ((uCleanPosPack cardS w.length W c k v.1.val / W ^ i.val) % W) W) % 3))
        catSym b = some act := by
      rw [hq_eq, hinSym_eq, hwork_eq, hcatSym_eq]; exact hbr
    have hst_cond' : 1 ≤ uStateCode (Fintype.card State) w.length c
          (encodeNtmCfg cfg hwin hcat).1.val ∧
        uStateCode (Fintype.card State) w.length c (encodeNtmCfg cfg hwin hcat).1.val ≤
          Fintype.card State := hst_cond
    simp only [hst_cond', and_self, ↓reduceDIte]
    change (match ntmBranchAct ntm ⟨uStateCode cardS w.length c v.1.val - 1, _⟩ inSym
        (fun i => natToOptBool (((uCleanTapePack cardS w.length W c k v.1.val / B3 ^ i.val) % B3 /
          3 ^ min ((uCleanPosPack cardS w.length W c k v.1.val / W ^ i.val) % W) W) % 3))
        catSym b with
      | none => none
      | some a => _) = _
    rw [hbr']
    dsimp only
    have hokC_full : ((signMoveNat (c + 2) cp (act.workTapes (Fin.last k)).2).isSome &&
        if decide (1 ≤ cp ∧ cp ≤ c) = true then
          match (act.workTapes (Fin.last k)).1 with
          | none => true | some (some _) => true | some none => false
        else
          match (act.workTapes (Fin.last k)).1 with
          | none => true | some none => true | some (some _) => false) = true := by
      rw [hcat_move, hokCat]; rfl
    change (if ((List.finRange k).all (fun i =>
        (signMoveNat W ((uCleanPosPack cardS w.length W c k v.1.val / W ^ i.val) % W)
          (act.workTapes i.castSucc).2).isSome) &&
        ((signMoveNat (c + 2) cp (act.workTapes (Fin.last k)).2).isSome &&
          if decide (1 ≤ cp ∧ cp ≤ c) = true then
            match (act.workTapes (Fin.last k)).1 with
            | none => true | some (some _) => true | some none => false
          else
            match (act.workTapes (Fin.last k)).1 with
            | none => true | some none => true | some (some _) => false)) = true then _
      else none) = some (v'.1.val, fl)
    rw [hokP, hokC_full]
    simp only [Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    have hcPos'_eq : (fun i : Fin k =>
        (signMoveNat W ((uCleanPosPack cardS w.length W c k v.1.val / W ^ i.val) % W)
          (act.workTapes i.castSucc).2).getD 0) =
        fun i => (cfg'.workTapePos i.castSucc + s).toNat := by
      funext i; rw [hcPos_eq i, hpos_move i]; rfl
    have hcTape'_eq : (fun i : Fin k =>
        (uCleanTapePack cardS w.length W c k v.1.val / B3 ^ i.val) % B3 +
          (match (act.workTapes i.castSucc).1 with
            | none => ((uCleanTapePack cardS w.length W c k v.1.val / B3 ^ i.val) % B3 /
                3 ^ min ((uCleanPosPack cardS w.length W c k v.1.val / W ^ i.val) % W) W) % 3
            | some sym => optBoolToNat sym) *
            3 ^ min ((uCleanPosPack cardS w.length W c k v.1.val / W ^ i.val) % W) W -
          ((uCleanTapePack cardS w.length W c k v.1.val / B3 ^ i.val) % B3 /
            3 ^ min ((uCleanPosPack cardS w.length W c k v.1.val / W ^ i.val) % W) W) % 3 *
            3 ^ min ((uCleanPosPack cardS w.length W c k v.1.val / W ^ i.val) % W) W) =
        fun i => encodeBase3 W (fun j => cfg'.workTapes i.castSucc ((j : ℤ) - s)) := by
      funext i
      rw [hcPos_eq i, hcTape_eq i]
      have hlt : (cfg.workTapePos i.castSucc + s).toNat < W := by have := hwin i; omega
      rw [Nat.min_eq_left hlt.le, encodeBase3_digit W _ _ hlt]
      have hz : (((cfg.workTapePos i.castSucc + s).toNat : ℕ) : ℤ) - s =
          cfg.workTapePos i.castSucc := by have := hwin i; omega
      cases hw : (act.workTapes i.castSucc).1 with
      | none =>
        have hwt : cfg'.workTapes i.castSucc = cfg.workTapes i.castSucc := by
          rw [← happly]; simp [Action.apply, hw]
        rw [hwt]; exact Nat.add_sub_cancel _ _
      | some sym =>
        have hwt : (fun j : ℕ => cfg'.workTapes i.castSucc ((j : ℤ) - s)) =
            Function.update (fun j : ℕ => cfg.workTapes i.castSucc ((j : ℤ) - s))
              (cfg.workTapePos i.castSucc + s).toNat sym := by
          funext j
          rw [← happly]; simp only [Action.apply, hw]
          by_cases hj : j = (cfg.workTapePos i.castSucc + s).toNat
          · subst hj; rw [hz]; simp
          · have hne : (j : ℤ) - s ≠ cfg.workTapePos i.castSucc := by
              have := hwin i; omega
            simp [hj, hne]
        rw [hwt, encodeBase3_update W _ _ hlt sym]
    have hst'_eq : (match act.state with
          | none => 0 | some q' => (Fintype.equivFin State q').val + 1) =
        (match cfg'.state with | none => 0 | some q' => (Fintype.equivFin State q').val + 1) := by
      rw [← happly]; rfl
    have hip'_eq : clampMoveIn w.length ip act.inputTape = cfg'.inputPos.val := by
      rw [← happly, hip_val, ← clampMoveIn_eq]; rfl
    have hcp'_eq : (signMoveNat (c + 2) cp (act.workTapes (Fin.last k)).2).getD 0 =
        (cfg'.workTapePos (Fin.last k) + 1).toNat := by
      rw [hcat_move]; rfl
    have hout'_eq : nextOutSt (uOutSt v.1.val) act.output = outStOfList cfg'.output := by
      rw [hOut, ← outStOfList_append, ← happly]; rfl
    change packClean cardS w.length W B3 c
        (nextOutSt (uOutSt v.1.val) act.output)
        ((signMoveNat (c + 2) cp (act.workTapes (Fin.last k)).2).getD 0)
        (clampMoveIn w.length ip act.inputTape)
        (match act.state with | none => 0 | some q' => (Fintype.equivFin State q').val + 1)
        (fun i => (signMoveNat W ((uCleanPosPack cardS w.length W c k v.1.val / W ^ i.val) % W)
          (act.workTapes i.castSucc).2).getD 0) _ =
      packClean cardS w.length W B3 c (outStOfList cfg'.output)
        (cfg'.workTapePos (Fin.last k) + 1).toNat cfg'.inputPos.val
        (match cfg'.state with | none => 0 | some q' => (Fintype.equivFin State q').val + 1)
        (fun i => (cfg'.workTapePos i.castSucc + s).toNat)
        (fun i => encodeBase3 W (fun j => cfg'.workTapes i.castSucc ((j : ℤ) - s)))
    rw [hout'_eq, hcp'_eq, hip'_eq, hst'_eq, hcPos'_eq, hcTape'_eq]
  · funext j
    have hwt_j : cfg'.workTapes (Fin.last k) (j.val : ℤ) =
        match (act.workTapes (Fin.last k)).1 with
        | none => cfg.workTapes (Fin.last k) (j.val : ℤ)
        | some sym =>
          if (j.val : ℤ) = cfg.workTapePos (Fin.last k) then sym
          else cfg.workTapes (Fin.last k) (j.val : ℤ) := by
      rw [← happly]
      cases hw : (act.workTapes (Fin.last k)).1 with
      | none => simp [Action.apply, hw]
      | some sym =>
        simp only [Action.apply, hw]
        by_cases hj : (j.val : ℤ) = cfg.workTapePos (Fin.last k)
        · simp [hj]
        · simp [hj]
    have h1 := hcat.1; have h2 := hcat.2.1
    change condFlipAt v.2 (if 1 ≤ cp ∧ cp ≤ c then cp - 1 else c) fl j = v'.2 j
    by_cases hin : 1 ≤ cp ∧ cp ≤ c
    · have hpos_lt : cp - 1 < c := by omega
      have hpos_z : ((cp - 1 : ℕ) : ℤ) = cfg.workTapePos (Fin.last k) := by rw [hcp_val]; omega
      simp only [hin, and_self, ↓reduceIte, fl, decide_true]
      by_cases hj : j.val = cp - 1
      · have hjeq : j = ⟨cp - 1, hpos_lt⟩ := Fin.ext hj
        have hcat_some : catSym = some (v.2 ⟨cp - 1, hpos_lt⟩) := by
          dsimp only [catSym]; simp [hin]
        have hwt_pos : cfg'.workTapes (Fin.last k) ((cp - 1 : ℕ) : ℤ) =
            match (act.workTapes (Fin.last k)).1 with
            | none => cfg.workTapes (Fin.last k) ((cp - 1 : ℕ) : ℤ)
            | some sym =>
              if ((cp - 1 : ℕ) : ℤ) = cfg.workTapePos (Fin.last k) then sym
              else cfg.workTapes (Fin.last k) ((cp - 1 : ℕ) : ℤ) := by
          simpa [hj] using hwt_j
        rw [hjeq, condFlipAt_apply_eq v.2 (cp - 1) _ hpos_lt]
        simp only [calcCatFlip, ↓reduceIte, hcat_some]
        cases hw : (act.workTapes (Fin.last k)).1 with
        | none =>
          dsimp only [v', v, encodeNtmCfg]; simp only [hwt_pos, hw, Bool.xor_false]
        | some o =>
          cases o with
          | none =>
            simp only [hin, and_self, decide_true, ↓reduceIte, hw] at hokCat
            cases hokCat
          | some b' =>
            dsimp only [v', encodeNtmCfg]
            rw [hwt_pos, hw, hpos_z]
            simp only [↓reduceIte, Option.getD_some]
            cases b' <;> cases (v.2 ⟨cp - 1, hpos_lt⟩) <;> rfl
      · have hne : j ≠ ⟨cp - 1, hpos_lt⟩ := fun h => hj (congrArg Fin.val h)
        have hjz : (j.val : ℤ) ≠ cfg.workTapePos (Fin.last k) := by rw [← hpos_z]; omega
        have hcf : condFlipAt v.2 (cp - 1)
            (calcCatFlip true (act.workTapes (Fin.last k)).1 catSym) j = v.2 j := by
          unfold condFlipAt
          split_ifs
          · exact flipAt_ne _ hne
          · rfl
        rw [hcf]
        dsimp only [v', v, encodeNtmCfg]
        simp only [hwt_j]
        cases (act.workTapes (Fin.last k)).1 <;> simp [hjz]
    · have hjz : (j.val : ℤ) ≠ cfg.workTapePos (Fin.last k) := by
        rw [hcp_val] at hin; have := j.isLt; omega
      simp only [hin, ↓reduceIte, fl, calcCatFlip, decide_false, Bool.false_eq_true,
        condFlipAt_false]
      dsimp only [v', v, encodeNtmCfg]
      simp only [hwt_j]
      cases (act.workTapes (Fin.last k)).1 <;> simp [hjz]

/-- Decode any encoded `(u, w)` back into a concrete `Cfg (k + 1) Bool State w_in` (matching
`encodeNtmCfg` on all in-window binary-catalytic configurations with blank outer clean cells). -/
noncomputable def decodeNtmCfg {k : ℕ} {State : Type} [Fintype State] (w : List Bool)
    (s c : ℕ) (u : Fin (cleanCount k (Fintype.card State) w.length (2 * s + 1)
      (3 ^ (2 * s + 1)) c)) (cat : Fin c → Bool) : Cfg (k + 1) Bool State w :=
  let cardS := Fintype.card State
  let W := 2 * s + 1
  let B3 := 3 ^ W
  let stCode := uStateCode cardS w.length c u.val
  let inPos := uInPos w.length c u.val
  let cp := uCatPosP1 c u.val
  let posPack := uCleanPosPack cardS w.length W c k u.val
  let tapePack := uCleanTapePack cardS w.length W c k u.val
  let outSt := uOutSt u.val
  { state := if h : 1 ≤ stCode ∧ stCode ≤ cardS then
        some ((Fintype.equivFin State).symm ⟨stCode - 1, by omega⟩)
      else none
    inputPos := ⟨inPos, Nat.mod_lt _ (by omega)⟩
    workTapes := Fin.lastCases (catalyticTape (List.ofFn cat)) fun i z =>
      if h : z.natAbs ≤ s then
        let cTape := (tapePack / B3 ^ i.val) % B3
        natToOptBool ((cTape / 3 ^ (z + s).toNat) % 3)
      else none
    workTapePos := Fin.lastCases ((cp : ℤ) - 1) fun i =>
      (((posPack / W ^ i.val) % W : ℕ) : ℤ) - s
    output := listOfOutSt outSt }

/-- Every decoded configuration satisfies `CleanInWindow s`. -/
theorem decodeNtmCfg_cleanInWindow {k : ℕ} {State : Type} [Fintype State] (w : List Bool)
    (s c : ℕ) (u : Fin (cleanCount k (Fintype.card State) w.length (2 * s + 1)
      (3 ^ (2 * s + 1)) c)) (cat : Fin c → Bool) :
    CleanInWindow s (decodeNtmCfg (State := State) w s c u cat) := by
  intro i
  simp only [decodeNtmCfg, Fin.lastCases_castSucc]
  have hlt : (uCleanPosPack (Fintype.card State) w.length (2 * s + 1) c k u.val /
      (2 * s + 1) ^ i.val) % (2 * s + 1) < 2 * s + 1 := Nat.mod_lt _ (by omega)
  omega

/-- Every decoded configuration satisfies `IsBinaryCatalytic c`. -/
theorem decodeNtmCfg_isBinaryCatalytic {k : ℕ} {State : Type} [Fintype State]
    (w : List Bool) (s c : ℕ) (u : Fin (cleanCount k (Fintype.card State) w.length (2 * s + 1)
      (3 ^ (2 * s + 1)) c)) (cat : Fin c → Bool) :
    IsBinaryCatalytic c ((decodeNtmCfg (State := State) w s c u cat).workTapes (Fin.last k))
      ((decodeNtmCfg (State := State) w s c u cat).workTapePos (Fin.last k)) := by
  have hlt : uCatPosP1 c u.val < c + 2 := Nat.mod_lt _ (by omega)
  refine ⟨by simp only [decodeNtmCfg, Fin.lastCases_last]; omega,
    by simp only [decodeNtmCfg, Fin.lastCases_last]; omega, fun z => ?_⟩
  simp only [decodeNtmCfg, Fin.lastCases_last, catalyticTape]
  split_ifs with h1 h2 h2
  · simp [show z.toNat < c by omega]
  · omega
  · simp [show ¬ z.toNat < c by omega]
  · rfl

/-- `encodeNtmCfg` is a left inverse to `decodeNtmCfg`. -/
theorem encodeNtmCfg_decodeNtmCfg {k : ℕ} {State : Type} [Fintype State] (w : List Bool)
    (s c : ℕ) (u : Fin (cleanCount k (Fintype.card State) w.length (2 * s + 1)
      (3 ^ (2 * s + 1)) c)) (cat : Fin c → Bool) :
    encodeNtmCfg (decodeNtmCfg (State := State) w s c u cat)
      (decodeNtmCfg_cleanInWindow w s c u cat)
      (decodeNtmCfg_isBinaryCatalytic w s c u cat) = (u, cat) := by
  let cardS := Fintype.card State
  let W := 2 * s + 1
  let B3 := 3 ^ W
  -- Show any natural number `x < B ^ k` equals `packRadix B (fun i => (x / B^i) % B)`
  have hpack_id : ∀ {m : ℕ} (B x : ℕ), x < B ^ m →
      packRadix (k := m) B (fun i => (x / B ^ i.val) % B) = x := by
    intro m
    induction m with
    | zero => intro B x hx; simp only [pow_zero] at hx; simp [packRadix]; omega
    | succ m ih =>
      intro B x hx
      have hB : 0 < B := by
        by_contra h0; have : B = 0 := by omega
        subst this; simp at hx
      have hdiv_lt : x / B < B ^ m := by
        rw [Nat.div_lt_iff_lt_mul hB]; simpa [pow_succ, mul_comm] using hx
      simp only [packRadix, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ']
      have hsub : (fun i : Fin m => (x / (B * B ^ i.val)) % B) =
          fun i : Fin m => ((x / B) / B ^ i.val) % B := by
        funext i; rw [← Nat.div_div_eq_div_mul]
      rw [hsub, ih B (x / B) hdiv_lt]
      have hdm := Nat.div_add_mod x B; omega
  have hb3_id : ∀ (y : ℕ), y < B3 →
      encodeBase3 W (fun j => if h : ((j : ℤ) - s).natAbs ≤ s then
        natToOptBool ((y / 3 ^ (((j : ℤ) - s) + s).toNat) % 3) else none) = y := by
    intro y hy
    have hrec : ∀ (m z : ℕ), z < 3 ^ m →
        encodeBase3 m (fun j => natToOptBool ((z / 3 ^ j) % 3)) = z := by
      intro m
      induction m with
      | zero => intro z hz; simp only [pow_zero] at hz; simp [encodeBase3]; omega
      | succ m ih =>
        intro z hz
        simp only [encodeBase3, pow_zero, Nat.div_one]
        have hopt : optBoolToNat (natToOptBool (z % 3)) = z % 3 := by
          have : z % 3 < 3 := Nat.mod_lt z (by decide)
          interval_cases (z % 3) <;> rfl
        rw [hopt]
        have hsub : (fun j => natToOptBool ((z / 3 ^ (j + 1)) % 3)) =
            fun j => natToOptBool (((z / 3) / 3 ^ j) % 3) := by
          funext j; rw [pow_succ', ← Nat.div_div_eq_div_mul]
        rw [hsub, ih (z / 3) (by
          rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ, mul_comm] using hz)]
        have hdm := Nat.div_add_mod z 3; omega
    have hcongr : ∀ m (f g : ℕ → Option Bool), (∀ j < m, f j = g j) →
        encodeBase3 m f = encodeBase3 m g := by
      intro m
      induction m with
      | zero => intro _ _ _; rfl
      | succ m ih =>
        intro f g hfg
        simp only [encodeBase3, hfg 0 (by omega),
          ih (fun r => f (r + 1)) (fun r => g (r + 1)) (fun r hr => hfg (r + 1) (by omega))]
    rw [hcongr W _ (fun j => natToOptBool ((y / 3 ^ j) % 3)) (fun j hj => by
      have hcond : ((j : ℤ) - s).natAbs ≤ s := by omega
      have hjz : (((j : ℤ) - s) + s).toNat = j := by omega
      simp [hcond])]
    exact hrec W y hy
  refine Prod.ext (Fin.ext ?_) (funext fun j => ?_)
  · dsimp only [encodeNtmCfg, decodeNtmCfg]
    have hOut_eq : outStOfList (listOfOutSt (uOutSt u.val)) = uOutSt u.val :=
      outStOfList_listOfOutSt (Nat.mod_lt _ (by decide))
    have hCp_eq : ((uCatPosP1 c u.val : ℤ) - 1 + 1).toNat = uCatPosP1 c u.val := by omega
    have hSt_eq : (match (if h : 1 ≤ uStateCode cardS w.length c u.val ∧
          uStateCode cardS w.length c u.val ≤ cardS then
          some ((Fintype.equivFin State).symm ⟨uStateCode cardS w.length c u.val - 1, by omega⟩)
        else none) with | none => 0 | some q => (Fintype.equivFin State q).val + 1) =
        uStateCode cardS w.length c u.val := by
      have hlt : uStateCode cardS w.length c u.val < cardS + 1 := Nat.mod_lt _ (by omega)
      by_cases h0 : uStateCode cardS w.length c u.val = 0
      · simp [h0]
      · have hcnd : 1 ≤ uStateCode cardS w.length c u.val ∧
            uStateCode cardS w.length c u.val ≤ cardS := by omega
        simp only [hcnd, and_self, ↓reduceDIte, Equiv.apply_symm_apply]
        change uStateCode cardS w.length c u.val - 1 + 1 = uStateCode cardS w.length c u.val
        omega
    have hPos_eq : packRadix W (fun i : Fin k =>
        ((((uCleanPosPack cardS w.length W c k u.val / W ^ i.val) % W : ℕ) : ℤ) - s + s).toNat) =
        uCleanPosPack cardS w.length W c k u.val := by
      have hfn : (fun i : Fin k =>
          ((((uCleanPosPack cardS w.length W c k u.val / W ^ i.val) % W : ℕ) : ℤ) - s + s).toNat) =
          fun i : Fin k => (uCleanPosPack cardS w.length W c k u.val / W ^ i.val) % W := by
        funext i; omega
      rw [hfn]
      exact hpack_id W _ (Nat.mod_lt _ (Nat.pow_pos (by omega)))
    have hTape_eq : packRadix B3 (fun i : Fin k =>
        encodeBase3 W (fun j => if h : ((j : ℤ) - s).natAbs ≤ s then
          natToOptBool (((uCleanTapePack cardS w.length W c k u.val / B3 ^ i.val) % B3 /
            3 ^ (((j : ℤ) - s) + s).toNat) % 3)
        else none)) = uCleanTapePack cardS w.length W c k u.val := by
      have hfn : (fun i : Fin k =>
          encodeBase3 W (fun j => if h : ((j : ℤ) - s).natAbs ≤ s then
            natToOptBool (((uCleanTapePack cardS w.length W c k u.val / B3 ^ i.val) % B3 /
              3 ^ (((j : ℤ) - s) + s).toNat) % 3)
          else none)) =
          fun i : Fin k => (uCleanTapePack cardS w.length W c k u.val / B3 ^ i.val) % B3 := by
        funext i; exact hb3_id _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      rw [hfn]
      have hlt_tp : uCleanTapePack cardS w.length W c k u.val < B3 ^ k := by
        unfold uCleanTapePack
        have hu : u.val < 3 * ((c + 2) * ((w.length + 2) * ((cardS + 1) * (W ^ k * B3 ^ k)))) :=
          u.isLt
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have hmul : B3 ^ k * (3 * (c + 2) * (w.length + 2) * (cardS + 1) * W ^ k) =
            3 * ((c + 2) * ((w.length + 2) * ((cardS + 1) * (W ^ k * B3 ^ k)))) := by ring
        rw [hmul]; exact hu
      exact hpack_id B3 _ hlt_tp
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    unfold packClean
    dsimp only [cardS, W, B3] at hSt_eq hPos_eq hTape_eq
    rw [hOut_eq, hCp_eq, hSt_eq, hPos_eq, hTape_eq]
    unfold uOutSt uCatPosP1 uInPos uStateCode uCleanPosPack uCleanTapePack
    simp only [← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  · simp [encodeNtmCfg, decodeNtmCfg, catalyticTape]

/-- Reverse step bridge: if `ntmStepCode` produces `some (u', fl)` from `(u, cat)` on branch `b`,
then `decodeNtmCfg` makes a genuine `ntm.Step` to a configuration encoding to
`(u', condFlipAt cat (catPos u) fl)`. -/
private theorem step_of_ntmStepCode {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) (w : List Bool) (s c : ℕ)
    (u : Fin (cleanCount k (Fintype.card State) w.length (2 * s + 1) (3 ^ (2 * s + 1)) c))
    (cat : Fin c → Bool) (b : ℕ) (hb : b < ntmMaxDeg ntm) {u' : ℕ} {fl : Bool}
    (hstep :
      let cp := uCatPosP1 c u.val
      let ip := uInPos w.length c u.val
      let inSym := if h : 1 ≤ ip ∧ ip ≤ w.length then some (w[ip - 1]'(by omega)) else none
      let catSym := if h : 1 ≤ cp ∧ cp ≤ c then some (cat ⟨cp - 1, by omega⟩) else none
      ntmStepCode ntm w.length (2 * s + 1) (3 ^ (2 * s + 1)) c (2 * s + 1) u.val inSym catSym b =
        some (u', fl)) :
    ∃ (cfg' : Cfg (k + 1) Bool State w) (hwin' : CleanInWindow s cfg')
      (hcat' : IsBinaryCatalytic c (cfg'.workTapes (Fin.last k)) (cfg'.workTapePos (Fin.last k))),
      ntm.Step (decodeNtmCfg w s c u cat) cfg' ∧
      (encodeNtmCfg cfg' hwin' hcat').1.val = u' ∧
      (encodeNtmCfg cfg' hwin' hcat').2 =
        condFlipAt cat (if 1 ≤ uCatPosP1 c u.val ∧ uCatPosP1 c u.val ≤ c then
          uCatPosP1 c u.val - 1 else c) fl := by
  let cardS := Fintype.card State
  let W := 2 * s + 1
  let B3 := 3 ^ W
  let cfg := decodeNtmCfg (State := State) w s c u cat
  have hwin := decodeNtmCfg_cleanInWindow (State := State) w s c u cat
  have hcat := decodeNtmCfg_isBinaryCatalytic (State := State) w s c u cat
  have henc := encodeNtmCfg_decodeNtmCfg (State := State) w s c u cat
  dsimp only at hstep
  unfold ntmStepCode at hstep
  dsimp only at hstep
  by_cases hst : 1 ≤ uStateCode (Fintype.card State) w.length c u.val ∧
      uStateCode (Fintype.card State) w.length c u.val ≤ Fintype.card State
  · simp only [hst, and_self, ↓reduceDIte] at hstep
    let q : Fin cardS := ⟨uStateCode cardS w.length c u.val - 1, by
      change uStateCode (Fintype.card State) w.length c u.val - 1 < Fintype.card State; omega⟩
    have hq_cfg : cfg.state = some ((Fintype.equivFin State).symm q) := by
      dsimp only [cfg, decodeNtmCfg]
      simp only [hst, and_self, ↓reduceDIte]
      rfl
    have hin_eq : (if h : 1 ≤ uInPos w.length c u.val ∧ uInPos w.length c u.val ≤ w.length then
        some (w[uInPos w.length c u.val - 1]'(by omega)) else none) = cfg.inputSymbol := by
      have hlt : uInPos w.length c u.val < w.length + 2 := Nat.mod_lt _ (by omega)
      by_cases h0 : uInPos w.length c u.val = 0
      · rw [inputSymbol_eq_none_of_boundary (Or.inl h0)]
        simp [h0]
      · by_cases hr : uInPos w.length c u.val = w.length + 1
        · rw [inputSymbol_eq_none_of_boundary (Or.inr hr)]
          have hcnd : ¬ (1 ≤ uInPos w.length c u.val ∧ uInPos w.length c u.val ≤ w.length) := by
            omega
          simp [hcnd]
        · have hcnd : 1 ≤ uInPos w.length c u.val ∧ uInPos w.length c u.val ≤ w.length := by omega
          rw [inputSymbolInner (uInPos w.length c u.val - 1)
            (by dsimp only [cfg, decodeNtmCfg]; omega) (by omega)]
          simp [hcnd]
    have hcat_eq : (if h : 1 ≤ uCatPosP1 c u.val ∧ uCatPosP1 c u.val ≤ c then
        some (cat ⟨uCatPosP1 c u.val - 1, by omega⟩) else none) =
        cfg.workTapeSymbols (Fin.last k) := by
      simp only [cfg, decodeNtmCfg, Cfg.workTapeSymbols, Fin.lastCases_last, catalyticTape]
      by_cases hin : 1 ≤ uCatPosP1 c u.val ∧ uCatPosP1 c u.val ≤ c
      · have htn : ((uCatPosP1 c u.val : ℤ) - 1).toNat = uCatPosP1 c u.val - 1 := by omega
        simp [hin, htn, show uCatPosP1 c u.val - 1 < c by omega]
      · have hlt : uCatPosP1 c u.val < c + 2 := Nat.mod_lt _ (by omega)
        by_cases hz : uCatPosP1 c u.val = 0
        · simp [hz]
        · have h0 : (0 : ℤ) ≤ (uCatPosP1 c u.val : ℤ) - 1 := by omega
          have hge : (List.ofFn cat).length ≤ ((uCatPosP1 c u.val : ℤ) - 1).toNat := by
            simp; omega
          simp only [hin, ↓reduceDIte, h0, ↓reduceIte, List.getElem?_eq_none hge]
    have hwork_eq : (fun i : Fin k => natToOptBool
        (((uCleanTapePack cardS w.length W c k u.val / B3 ^ i.val) % B3 /
          3 ^ min ((uCleanPosPack cardS w.length W c k u.val / W ^ i.val) % W) W) % 3)) =
        fun i => cfg.workTapeSymbols i.castSucc := by
      funext i
      have hlt : (uCleanPosPack cardS w.length W c k u.val / W ^ i.val) % W < W :=
        Nat.mod_lt _ (by omega)
      have hcond :
          ((((uCleanPosPack cardS w.length W c k u.val / W ^ i.val) % W : ℕ) : ℤ) - s).natAbs
            ≤ s := by omega
      have hadd :
          ((((uCleanPosPack cardS w.length W c k u.val / W ^ i.val) % W : ℕ) : ℤ) - s + s).toNat
            = (uCleanPosPack cardS w.length W c k u.val / W ^ i.val) % W := by omega
      simp only [cfg, decodeNtmCfg, Cfg.workTapeSymbols, Fin.lastCases_castSucc, hcond, ↓reduceDIte,
        hadd, Nat.min_eq_left hlt.le, cardS, W, B3]
    cases hbr : ntmBranchAct ntm q
        (if h : 1 ≤ uInPos w.length c u.val ∧ uInPos w.length c u.val ≤ w.length then
          some (w[uInPos w.length c u.val - 1]'(by omega)) else none)
        (fun i : Fin k => natToOptBool
          (((uCleanTapePack cardS w.length W c k u.val / B3 ^ i.val) % B3 /
            3 ^ min ((uCleanPosPack cardS w.length W c k u.val / W ^ i.val) % W) W) % 3))
        (if h : 1 ≤ uCatPosP1 c u.val ∧ uCatPosP1 c u.val ≤ c then
          some (cat ⟨uCatPosP1 c u.val - 1, by omega⟩) else none) b with
    | none =>
      change (match ntmBranchAct ntm q _ _ _ b with | none => none | some _ => _) = _ at hstep
      rw [hbr] at hstep; cases hstep
    | some act =>
      change (match ntmBranchAct ntm q _ _ _ b with | none => none | some _ => _) = _ at hstep
      rw [hbr] at hstep
      dsimp only at hstep
      let okPos : Bool := (List.finRange k).all fun i =>
        (signMoveNat W ((uCleanPosPack cardS w.length W c k u.val / W ^ i.val) % W)
          (act.workTapes i.castSucc).2).isSome
      let okCat : Bool :=
        (signMoveNat (c + 2) (uCatPosP1 c u.val) (act.workTapes (Fin.last k)).2).isSome &&
        if decide (1 ≤ uCatPosP1 c u.val ∧ uCatPosP1 c u.val ≤ c) = true then
          match (act.workTapes (Fin.last k)).1 with
          | none => true | some (some _) => true | some none => false
        else
          match (act.workTapes (Fin.last k)).1 with
          | none => true | some none => true | some (some _) => false
      by_cases hok : (okPos && okCat) = true
      · have hstep' : (if (okPos && okCat) = true then _ else none) = some (u', fl) := hstep
        simp only [hok, ↓reduceIte] at hstep'
        obtain ⟨hokP, hokC⟩ := (Bool.and_eq_true _ _).mp hok
        obtain ⟨hcm, hcw⟩ := (Bool.and_eq_true _ _).mp hokC
        have hbr_cfg : ntmBranchAct ntm (Fintype.equivFin State ((Fintype.equivFin State).symm q))
            cfg.inputSymbol (fun i => cfg.workTapeSymbols i.castSucc)
            (cfg.workTapeSymbols (Fin.last k)) b = some act := by
          rw [Equiv.apply_symm_apply, ← hin_eq, ← hwork_eq, ← hcat_eq]
          exact hbr
        have htr : ntm.Tr ((Fintype.equivFin State).symm q)
            cfg.inputSymbol cfg.workTapeSymbols act := by
          have hfc : cfg.workTapeSymbols =
              Fin.lastCases (cfg.workTapeSymbols (Fin.last k))
                (fun i => cfg.workTapeSymbols i.castSucc) := by
            funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
          rw [hfc]
          have := (ntmBranchAct_iff ntm q cfg.inputSymbol
            (fun i => cfg.workTapeSymbols i.castSucc) (cfg.workTapeSymbols (Fin.last k)) act).mpr
            ⟨b, hb, by rwa [Equiv.apply_symm_apply] at hbr_cfg⟩
          exact this
        let cfg' := act.apply cfg
        have hstep_ntm : ntm.Step cfg cfg' := by
          simp only [MultiTapeNTM.Step, hq_cfg]
          exact ⟨act, htr, rfl⟩
        have hwin' : CleanInWindow s cfg' := by
          intro i
          have hi := (List.all_eq_true.mp hokP) i (List.mem_finRange i)
          simp only [cfg', Action.apply, cfg, decodeNtmCfg, Fin.lastCases_castSucc]
          have hlt : (uCleanPosPack cardS w.length W c k u.val / W ^ i.val) % W < W :=
            Nat.mod_lt _ (by omega)
          have hb := int_of_signMoveNat_isSome hlt hi
          dsimp only [cardS, W] at hb
          omega
        have hcat' : IsBinaryCatalytic c (cfg'.workTapes (Fin.last k))
            (cfg'.workTapePos (Fin.last k)) := by
          have hpos_b : -1 ≤ cfg'.workTapePos (Fin.last k) ∧ cfg'.workTapePos (Fin.last k) ≤ c := by
            simp only [cfg', Action.apply, cfg, decodeNtmCfg, Fin.lastCases_last]
            have hlt : uCatPosP1 c u.val < c + 2 := Nat.mod_lt _ (by omega)
            have hb := int_of_signMoveNat_isSome hlt hcm
            omega
          refine ⟨hpos_b.1, hpos_b.2, fun z => ?_⟩
          have hz_orig := hcat.2.2 z
          by_cases hzeq : z = cfg.workTapePos (Fin.last k)
          · subst hzeq
            simp only [cfg', Action.apply]
            have hcp_z : (uCatPosP1 c u.val : ℤ) - 1 = cfg.workTapePos (Fin.last k) := by
              simp [cfg, decodeNtmCfg]
            by_cases hin : 1 ≤ uCatPosP1 c u.val ∧ uCatPosP1 c u.val ≤ c
            · have hcond : 0 ≤ cfg.workTapePos (Fin.last k) ∧
                  cfg.workTapePos (Fin.last k) < c := by omega
              simp only [hcond, and_self, ↓reduceIte] at hz_orig ⊢
              simp only [hin, and_self, decide_true, ↓reduceIte] at hcw
              cases hw : (act.workTapes (Fin.last k)).1 with
              | none => exact hz_orig
              | some o =>
                cases o with
                | none => rw [hw] at hcw; cases hcw
                | some b' => simp
            · have hcond : ¬ (0 ≤ cfg.workTapePos (Fin.last k) ∧
                  cfg.workTapePos (Fin.last k) < c) := by
                have := Nat.mod_lt (u.val / 3) (show 0 < c + 2 by omega); omega
              simp only [hcond, ↓reduceIte] at hz_orig ⊢
              simp only [hin, decide_false, Bool.false_eq_true, ↓reduceIte] at hcw
              cases hw : (act.workTapes (Fin.last k)).1 with
              | none => exact hz_orig
              | some o =>
                cases o with
                | none => simp
                | some b' => rw [hw] at hcw; cases hcw
          · simp only [cfg', Action.apply]
            cases (act.workTapes (Fin.last k)).1 with
            | none => exact hz_orig
            | some sym => simpa [Function.update_of_ne hzeq] using hz_orig
        have hout_none : ∀ (i : Fin k) (z : ℤ), s < z.natAbs →
            cfg.workTapes i.castSucc z = none := by
          intro i z hz
          simp only [cfg, decodeNtmCfg, Fin.lastCases_castSucc, show ¬ z.natAbs ≤ s by omega,
            ↓reduceDIte]
        obtain ⟨fl2, hstep2, hfl2⟩ := ntmStepCode_of_step ntm hwin hwin' hcat hcat' hout_none
          hq_cfg rfl hbr_cfg
        simp only [henc] at hstep2 hfl2
        have hstep_orig : ntmStepCode ntm w.length W B3 c W u.val
            (if h : 1 ≤ uInPos w.length c u.val ∧ uInPos w.length c u.val ≤ w.length then
              some (w[uInPos w.length c u.val - 1]'(by omega)) else none)
            (if h : 1 ≤ uCatPosP1 c u.val ∧ uCatPosP1 c u.val ≤ c then
              some (cat ⟨uCatPosP1 c u.val - 1, by omega⟩) else none) b = some (u', fl) := by
          unfold ntmStepCode; dsimp only
          simp only [hst, and_self, ↓reduceDIte]
          change (match ntmBranchAct ntm q _ _ _ b with | none => none | some _ => _) = _
          rw [hbr]; dsimp only
          change (if (okPos && okCat) = true then _ else none) = some (u', fl)
          simp only [hok, ↓reduceIte]
          exact hstep'
        have heq_res := Option.some.inj (hstep2.symm.trans hstep_orig)
        obtain ⟨hu_eq, hfl_eq⟩ := Prod.mk.inj heq_res
        refine ⟨cfg', hwin', hcat', hstep_ntm, hu_eq, ?_⟩
        rw [← hfl_eq, hfl2]
      · have hstep' : (if (okPos && okCat) = true then _ else none) = some (u', fl) := hstep
        simp only [hok] at hstep'
        cases hstep'
  · rw [dite_eq_right_iff.mpr fun h => absurd h hst] at hstep; cases hstep

/-- Core equivalence on `Cfg`: identical control state, input head, all tapes, all work-tape heads,
and 3-valued output status `outStOfList`. -/
private def CfgCoreEq {k : ℕ} {State : Type*} {w : List Bool}
    (c₁ c₂ : Cfg (k + 1) Bool State w) : Prop :=
  c₁.state = c₂.state ∧ c₁.inputPos = c₂.inputPos ∧ c₁.workTapes = c₂.workTapes ∧
    c₁.workTapePos = c₂.workTapePos ∧ outStOfList c₁.output = outStOfList c₂.output

private theorem cfgCoreEq_step {k : ℕ} {State : Type*} {w : List Bool}
    (ntm : MultiTapeNTM (k + 1) Bool State) {c₁ c₂ c₂' : Cfg (k + 1) Bool State w}
    (heq : CfgCoreEq c₁ c₂) (hstep : ntm.Step c₂ c₂') :
    ∃ c₁', ntm.Step c₁ c₁' ∧ CfgCoreEq c₁' c₂' := by
  obtain ⟨hs, hi, hwt, hwp, hout⟩ := heq
  cases hq : c₂.state with
  | none =>
    have hq1 : c₁.state = none := hs.trans hq
    have h2 : c₂' = c₂ := (MultiTapeNTM.step_of_halt hq).mp hstep
    subst h2
    exact ⟨c₁, (MultiTapeNTM.step_of_halt hq1).mpr rfl, hs, hi, hwt, hwp, hout⟩
  | some q =>
    have hq1 : c₁.state = some q := hs.trans hq
    simp only [MultiTapeNTM.Step, hq] at hstep
    obtain ⟨act, htr, rfl⟩ := hstep
    have hin : c₁.inputSymbol = c₂.inputSymbol := by simp only [Cfg.inputSymbol, hi]
    have hws : c₁.workTapeSymbols = c₂.workTapeSymbols := by
      funext i; simp only [Cfg.workTapeSymbols, hwt, hwp]
    refine ⟨act.apply c₁, ?_, ?_⟩
    · simp only [MultiTapeNTM.Step, hq1, hin, hws]
      exact ⟨act, htr, rfl⟩
    · refine ⟨rfl, by simp [Action.apply, hi], by simp [Action.apply, hwt, hwp],
        by simp [Action.apply, hwp], ?_⟩
      simp only [Action.apply, outStOfList_append, hout]

private theorem cfgCoreEq_decode_encode {k : ℕ} {State : Type} [Fintype State] {w : List Bool}
    {s c : ℕ} (cfg : Cfg (k + 1) Bool State w)
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    (hout : ∀ (i : Fin k) (z : ℤ), s < z.natAbs → cfg.workTapes i.castSucc z = none) :
    CfgCoreEq cfg (decodeNtmCfg w s c (encodeNtmCfg cfg hwin hcat).1
      (encodeNtmCfg cfg hwin hcat).2) := by
  set cardS := Fintype.card State
  set W := 2 * s + 1
  set B3 := 3 ^ W
  set stCode := match cfg.state with | none => 0 | some q => (Fintype.equivFin State q).val + 1
  have hunp := unpack_packClean (cardState := cardS) (n := w.length) (W := W) (B3 := B3) (c := c)
    (outSt := outStOfList cfg.output)
    (catPosP1 := (cfg.workTapePos (Fin.last k) + 1).toNat)
    (inPos := cfg.inputPos.val) (stCode := stCode)
    (cPos := fun i => (cfg.workTapePos i.castSucc + s).toNat)
    (cTape := fun i => encodeBase3 W (fun j => cfg.workTapes i.castSucc ((j : ℤ) - s)))
    (by unfold outStOfList; split <;> decide)
    (by have := hcat.1; have := hcat.2.1; omega)
    cfg.inputPos.isLt
    (by cases hq : cfg.state with
      | none => simp [stCode, hq]
      | some q => have := (Fintype.equivFin State q).isLt; simp [stCode, hq]; omega)
    (fun i => by have := hwin i; omega)
  have hu_eq : (encodeNtmCfg cfg hwin hcat).1.val =
      packClean cardS w.length W B3 c (outStOfList cfg.output)
        (cfg.workTapePos (Fin.last k) + 1).toNat cfg.inputPos.val stCode
        (fun i => (cfg.workTapePos i.castSucc + s).toNat)
        (fun i => encodeBase3 W (fun j => cfg.workTapes i.castSucc ((j : ℤ) - s))) := rfl
  rw [← hu_eq] at hunp
  obtain ⟨hOut, hCp, hIp, hSt, hPosP, hTapeP⟩ := hunp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [decodeNtmCfg]
    have hSt' : uStateCode (Fintype.card State) w.length c (encodeNtmCfg cfg hwin hcat).1.val =
        stCode := hSt
    cases hq : cfg.state with
    | none =>
      have h0 : uStateCode (Fintype.card State) w.length c (encodeNtmCfg cfg hwin hcat).1.val = 0 :=
        hSt'.trans (by simp [stCode, hq])
      have hneg : ¬ (1 ≤ uStateCode (Fintype.card State) w.length c
            (encodeNtmCfg cfg hwin hcat).1.val ∧
          uStateCode (Fintype.card State) w.length c (encodeNtmCfg cfg hwin hcat).1.val ≤
            Fintype.card State) := by omega
      simp only [hneg, ↓reduceDIte]
    | some q =>
      have hlt := (Fintype.equivFin State q).isLt
      have hq' : uStateCode (Fintype.card State) w.length c (encodeNtmCfg cfg hwin hcat).1.val =
          (Fintype.equivFin State q).val + 1 := hSt'.trans (by simp [stCode, hq])
      have hcnd : 1 ≤ uStateCode (Fintype.card State) w.length c
            (encodeNtmCfg cfg hwin hcat).1.val ∧
          uStateCode (Fintype.card State) w.length c (encodeNtmCfg cfg hwin hcat).1.val ≤
            Fintype.card State := by omega
      simp only [hcnd, and_self, ↓reduceDIte]
      congr 1
      have hfin : (⟨uStateCode (Fintype.card State) w.length c
            (encodeNtmCfg cfg hwin hcat).1.val - 1,
          by omega⟩ : Fin (Fintype.card State)) = Fintype.equivFin State q := by
        apply Fin.ext; simp [hq']
      rw [hfin, Equiv.symm_apply_apply]
  · apply Fin.ext; simp only [decodeNtmCfg, hIp]
  · funext idx z
    refine Fin.lastCases ?_ (fun i => ?_) idx
    · simp only [decodeNtmCfg, Fin.lastCases_last, catalyticTape]
      have hz := hcat.2.2 z
      by_cases h0 : 0 ≤ z ∧ z < c
      · simp only [h0, and_self, ↓reduceIte] at hz ⊢
        simp only [List.getElem?_ofFn, show z.toNat < c by omega, ↓reduceDIte, encodeNtmCfg]
        have hzc : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h0.1
        rw [hzc]
        cases hval : cfg.workTapes (Fin.last k) z with
        | none => rw [hval] at hz; cases hz
        | some b => rfl
      · simp only [h0, ↓reduceIte] at hz
        rw [hz]
        split_ifs with h1
        · simp [show ¬ z.toNat < c by omega]
        · rfl
    · simp only [decodeNtmCfg, Fin.lastCases_castSucc]
      by_cases hz : z.natAbs ≤ s
      · simp only [hz, ↓reduceDIte]
        rw [show uCleanTapePack (Fintype.card State) w.length (2 * s + 1) c k
            (encodeNtmCfg cfg hwin hcat).1.val = packRadix B3
            (fun i => encodeBase3 W (fun j => cfg.workTapes i.castSucc ((j : ℤ) - s))) from hTapeP]
        have hd := packRadix_digit B3
          (fun i => encodeBase3 W (fun j => cfg.workTapes i.castSucc ((j : ℤ) - s)))
          (fun j => encodeBase3_lt W _) i
        dsimp only [W, B3] at hd
        rw [hd]
        have hlt : (z + s).toNat < 2 * s + 1 := by omega
        rw [encodeBase3_digit (2 * s + 1) _ _ hlt, natToOptBool_optBoolToNat]
        have hzc : (((z + s).toNat : ℕ) : ℤ) - s = z := by omega
        rw [hzc]
      · simp only [hz, ↓reduceDIte]
        exact hout i z (by omega)
  · funext idx
    refine Fin.lastCases ?_ (fun i => ?_) idx
    · simp only [decodeNtmCfg, Fin.lastCases_last, hCp]
      have := hcat.1; omega
    · simp only [decodeNtmCfg, Fin.lastCases_castSucc]
      rw [show uCleanPosPack (Fintype.card State) w.length (2 * s + 1) c k
          (encodeNtmCfg cfg hwin hcat).1.val = packRadix W
          (fun i => (cfg.workTapePos i.castSucc + s).toNat) from hPosP]
      have hd := packRadix_digit W (fun i => (cfg.workTapePos i.castSucc + s).toNat)
        (fun j => by have := hwin j; omega) i
      dsimp only [W] at hd
      rw [hd]
      have := hwin i; omega
  · simp only [decodeNtmCfg, hOut]
    have hlt : outStOfList cfg.output < 3 := by unfold outStOfList; split <;> decide
    interval_cases (outStOfList cfg.output) <;> rfl

/-- Total clean configuration count for `ntm` on input length `n`, clean window `s`, and
catalytic space `c`. -/
noncomputable abbrev ntmCleanCard {k : ℕ} {State : Type} [Fintype State]
    (_ntm : MultiTapeNTM (k + 1) Bool State) (n s c : ℕ) : ℕ :=
  cleanCount k (Fintype.card State) n (2 * s + 1) (3 ^ (2 * s + 1)) c

/-- Induced directed graph adjacency on the `treeSize τ` non-root nodes of `Tree(τ)`. -/
noncomputable def case1TreeAdj {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) (w : List Bool) (s c : ℕ) (τ : Fin c → Bool) :
    Fin ((ntmCatSys ntm w s c).treeSize τ) → Fin ((ntmCatSys ntm w s c).treeSize τ) → Bool :=
  fun i j =>
    let sys := ntmCatSys ntm w s c
    ntmBranchEdge ntm w s c
      ((sys.preOrderNodes τ)[i.val]'(by rw [sys.length_preOrderNodes]; exact i.isLt))
      ((sys.preOrderNodes τ)[j.val]'(by rw [sys.length_preOrderNodes]; exact j.isLt))

/-- Public specification of `case1TreeAdj`: entry `(i, j)` tests `ntmBranchEdge` between the `i`-th
and `j`-th non-root pre-order nodes of `Tree(τ)`. -/
theorem case1TreeAdj_apply {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) (w : List Bool) (s c : ℕ) (τ : Fin c → Bool)
    (i j : Fin ((ntmCatSys ntm w s c).treeSize τ)) :
    case1TreeAdj ntm w s c τ i j =
      let sys := ntmCatSys ntm w s c
      ntmBranchEdge ntm w s c
        ((sys.preOrderNodes τ)[i.val]'(by rw [sys.length_preOrderNodes]; exact i.isLt))
        ((sys.preOrderNodes τ)[j.val]'(by rw [sys.length_preOrderNodes]; exact j.isLt)) := by
  rfl

/-- `initCleanCode` decodes to the exact initial catalytic configuration `catalyticInitNTM`. -/
theorem decodeNtmCfg_initCleanCode {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) (w : List Bool) (s c : ℕ) (τ : Fin c → Bool) :
    decodeNtmCfg (State := State) w s c
      ⟨initCleanCode ntm w.length s c, initCleanCode_lt ntm w.length s c⟩ τ =
      catalyticInitNTM ntm w (List.ofFn τ) := by
  have hwin : CleanInWindow s (catalyticInitNTM ntm w (List.ofFn τ)) := fun _ => by
    simp [catalyticInitNTM]
  have hcat : IsBinaryCatalytic c
      ((catalyticInitNTM ntm w (List.ofFn τ)).workTapes (Fin.last k))
      ((catalyticInitNTM ntm w (List.ofFn τ)).workTapePos (Fin.last k)) := by
    refine ⟨by simp [catalyticInitNTM], by simp [catalyticInitNTM], fun z => ?_⟩
    simp only [catalyticInitNTM, ↓reduceIte, catalyticTape]
    split_ifs with h1 h2 h2
    · simp [show z.toNat < c by omega]
    · omega
    · simp [show ¬ z.toNat < c by omega]
    · rfl
  have hout : ∀ (i : Fin k) (z : ℤ), s < z.natAbs →
      (catalyticInitNTM ntm w (List.ofFn τ)).workTapes i.castSucc z = none := fun _ _ _ => by
    simp [catalyticInitNTM, Fin.castSucc_ne_last]
  have hcore := cfgCoreEq_decode_encode (catalyticInitNTM ntm w (List.ofFn τ)) hwin hcat hout
  have hinit := encodeNtmCfg_init ntm w s c τ hwin hcat
  rw [hinit] at hcore
  obtain ⟨hs, hi, hwt, hwp, ho⟩ := hcore
  have hout_eq : (decodeNtmCfg (State := State) w s c
      ⟨initCleanCode ntm w.length s c, initCleanCode_lt ntm w.length s c⟩ τ).output =
      (catalyticInitNTM ntm w (List.ofFn τ)).output := by
    have hlt : uOutSt (initCleanCode ntm w.length s c) < 3 := Nat.mod_lt _ (by decide)
    have h0 : uOutSt (initCleanCode ntm w.length s c) = 0 := by
      have hst := outStOfList_listOfOutSt hlt
      change outStOfList (decodeNtmCfg (State := State) w s c
        ⟨initCleanCode ntm w.length s c, initCleanCode_lt ntm w.length s c⟩ τ).output = _ at hst
      rw [← ho] at hst
      exact hst.symm
    change listOfOutSt (uOutSt (initCleanCode ntm w.length s c)) = []
    rw [h0]; rfl
  cases h1 : decodeNtmCfg (State := State) w s c
      ⟨initCleanCode ntm w.length s c, initCleanCode_lt ntm w.length s c⟩ τ with
  | mk st₁ ip₁ wt₁ wp₁ out₁ =>
    cases h2 : catalyticInitNTM ntm w (List.ofFn τ) with
    | mk st₂ ip₂ wt₂ wp₂ out₂ =>
      rw [h1, h2] at hs hi hwt hwp hout_eq
      dsimp only at hs hi hwt hwp hout_eq
      simp only [hs, hi, hwt, hwp, hout_eq]

/-- Public characterization of `isAcceptingCode` on decoded configurations: `u` is accepting iff
`decodeNtmCfg w s c u cat` is halted with output `[true]`. -/
theorem isAcceptingCode_iff_decode {k : ℕ} {State : Type} [Fintype State]
    (w : List Bool) (s c : ℕ)
    (u : Fin (cleanCount k (Fintype.card State) w.length (2 * s + 1) (3 ^ (2 * s + 1)) c))
    (cat : Fin c → Bool) :
    isAcceptingCode (Fintype.card State) w.length c u.val = true ↔
      (decodeNtmCfg (State := State) w s c u cat).Halted ∧
      (decodeNtmCfg (State := State) w s c u cat).output = [true] := by
  have hst_lt : uStateCode (Fintype.card State) w.length c u.val < Fintype.card State + 1 :=
    Nat.mod_lt _ (by omega)
  have hout_lt : uOutSt u.val < 3 := Nat.mod_lt _ (by decide)
  simp only [isAcceptingCode, decide_eq_true_eq, Cfg.Halted, decodeNtmCfg]
  constructor
  · rintro ⟨hst, ho⟩
    have hneg : ¬(1 ≤ uStateCode (Fintype.card State) w.length c u.val ∧
        uStateCode (Fintype.card State) w.length c u.val ≤ Fintype.card State) := by omega
    simp [hneg, ho, listOfOutSt]
  · rintro ⟨hh, ho⟩
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hcnd : 1 ≤ uStateCode (Fintype.card State) w.length c u.val ∧
          uStateCode (Fintype.card State) w.length c u.val ≤ Fintype.card State := by omega
      simp [hcnd] at hh
    · interval_cases uOutSt u.val
      · simp [listOfOutSt] at ho
      · rfl
      · simp [listOfOutSt] at ho

/-- Public characterization of `isAcceptingCode` on encoded configurations: an encoded
configuration is accepting iff the underlying `Cfg` is halted with output `[true]`. -/
theorem isAcceptingCode_encodeNtmCfg_iff {k : ℕ} {State : Type} [Fintype State]
    {w : List Bool} {s c : ℕ} (cfg : Cfg (k + 1) Bool State w)
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))) :
    isAcceptingCode (Fintype.card State) w.length c (encodeNtmCfg cfg hwin hcat).1.val = true ↔
      cfg.Halted ∧ cfg.output = [true] := by
  have hunp := unpack_packClean (cardState := Fintype.card State) (n := w.length)
    (W := 2 * s + 1) (B3 := 3 ^ (2 * s + 1)) (c := c)
    (outSt := outStOfList cfg.output) (catPosP1 := (cfg.workTapePos (Fin.last k) + 1).toNat)
    (inPos := cfg.inputPos.val)
    (stCode := match cfg.state with | none => 0 | some q => (Fintype.equivFin State q).val + 1)
    (cPos := fun i => (cfg.workTapePos i.castSucc + s).toNat)
    (cTape := fun i => encodeBase3 (2 * s + 1) (fun j => cfg.workTapes i.castSucc ((j : ℤ) - s)))
    (by unfold outStOfList; split <;> decide)
    (by have := hcat.1; have := hcat.2.1; omega) cfg.inputPos.isLt
    (by cases hq : cfg.state with
      | none => simp
      | some q => have := (Fintype.equivFin State q).isLt; dsimp only; omega)
    (fun i => by have := hwin i; omega)
  have hOut : uOutSt (encodeNtmCfg cfg hwin hcat).1.val = outStOfList cfg.output := hunp.1
  have hSt : uStateCode (Fintype.card State) w.length c (encodeNtmCfg cfg hwin hcat).1.val =
      (match cfg.state with | none => 0 | some q => (Fintype.equivFin State q).val + 1) :=
    hunp.2.2.2.1
  simp only [isAcceptingCode, decide_eq_true_eq, hSt, hOut, outStOfList_eq_one_iff, Cfg.Halted]
  cases cfg.state <;> simp

/-- Public semantic characterization of `ntmCatSys.isHalted`: `u` is halted in `ntmCatSys` iff its
decoded configuration is halted. -/
theorem ntmCatSys_isHalted_iff {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) (w : List Bool) (s c : ℕ)
    (u : Fin (ntmCleanCard ntm w.length s c)) (cat : Fin c → Bool) :
    (ntmCatSys ntm w s c).isHalted u = true ↔
      (decodeNtmCfg (State := State) w s c u cat).Halted := by
  have hst_lt : uStateCode (Fintype.card State) w.length c u.val < Fintype.card State + 1 :=
    Nat.mod_lt _ (by omega)
  simp only [ntmCatSys, decide_eq_true_eq, Cfg.Halted, decodeNtmCfg]
  constructor
  · intro h0
    have hneg : ¬(1 ≤ uStateCode (Fintype.card State) w.length c u.val ∧
        uStateCode (Fintype.card State) w.length c u.val ≤ Fintype.card State) := by omega
    simp [hneg]
  · intro hh
    by_contra hne
    have hcnd : 1 ≤ uStateCode (Fintype.card State) w.length c u.val ∧
        uStateCode (Fintype.card State) w.length c u.val ≤ Fintype.card State := by omega
    simp [hcnd] at hh

/-- Public semantic characterization of `ntmBranchEdge`: `(v₁, v₂)` is an edge iff `decodeNtmCfg`
of `v₁` is non-halted and makes a genuine `ntm.Step` to an in-window binary-catalytic configuration
whose encoding is `v₂`. -/
theorem ntmBranchEdge_iff {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) (w : List Bool) (s c : ℕ)
    (v₁ v₂ : Fin (ntmCleanCard ntm w.length s c) × (Fin c → Bool)) :
    ntmBranchEdge ntm w s c v₁ v₂ = true ↔
      ¬(decodeNtmCfg (State := State) w s c v₁.1 v₁.2).Halted ∧
      ∃ (cfg' : Cfg (k + 1) Bool State w) (hwin' : CleanInWindow s cfg')
        (hcat' : IsBinaryCatalytic c (cfg'.workTapes (Fin.last k))
          (cfg'.workTapePos (Fin.last k))),
        ntm.Step (decodeNtmCfg w s c v₁.1 v₁.2) cfg' ∧
        encodeNtmCfg cfg' hwin' hcat' = v₂ := by
  constructor
  · intro hedge
    simp only [ntmBranchEdge, List.any_eq_true, List.mem_range] at hedge
    obtain ⟨b, hb, hmatch⟩ := hedge
    cases hst : ntmStepCode ntm w.length (2 * s + 1) (3 ^ (2 * s + 1)) c (2 * s + 1)
        v₁.1.val _ _ b with
    | none => rw [hst] at hmatch; cases hmatch
    | some res =>
      rcases res with ⟨u', fl⟩
      rw [hst] at hmatch
      obtain ⟨hu', hfl'⟩ := (Bool.and_eq_true _ _).mp hmatch
      simp only [decide_eq_true_eq] at hu' hfl'
      have hnh : ¬(decodeNtmCfg (State := State) w s c v₁.1 v₁.2).Halted := by
        intro hh
        have hst0 : uStateCode (Fintype.card State) w.length c v₁.1.val = 0 :=
          by simpa [ntmCatSys] using (ntmCatSys_isHalted_iff ntm w s c v₁.1 v₁.2).mpr hh
        have hneg : ¬(1 ≤ uStateCode (Fintype.card State) w.length c v₁.1.val ∧
            uStateCode (Fintype.card State) w.length c v₁.1.val ≤ Fintype.card State) := by omega
        unfold ntmStepCode at hst
        dsimp only at hst
        rw [dite_eq_right_iff.mpr fun h => absurd h hneg] at hst
        cases hst
      obtain ⟨cfg', hwin', hcat', hstep_c, henc1, henc2⟩ :=
        step_of_ntmStepCode ntm w s c v₁.1 v₁.2 b hb hst
      exact ⟨hnh, cfg', hwin', hcat', hstep_c,
        Prod.ext (Fin.ext (henc1.trans hu')) (henc2.trans hfl')⟩
  · rintro ⟨hnh, cfg', hwin', hcat', hstep, henc⟩
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hnh
    simp only [MultiTapeNTM.Step, hq] at hstep
    obtain ⟨act, htr, happly⟩ := hstep
    let cfg₁ := decodeNtmCfg (State := State) w s c v₁.1 v₁.2
    have hwin₁ := decodeNtmCfg_cleanInWindow (State := State) w s c v₁.1 v₁.2
    have hcat₁ := decodeNtmCfg_isBinaryCatalytic (State := State) w s c v₁.1 v₁.2
    have hfc : cfg₁.workTapeSymbols =
        Fin.lastCases (cfg₁.workTapeSymbols (Fin.last k))
          (fun i => cfg₁.workTapeSymbols i.castSucc) := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    obtain ⟨b, hb, hbr⟩ := (ntmBranchAct_iff ntm (Fintype.equivFin State q)
      cfg₁.inputSymbol (fun i => cfg₁.workTapeSymbols i.castSucc)
      (cfg₁.workTapeSymbols (Fin.last k)) act).mp
        (by rw [Equiv.symm_apply_apply, ← hfc]; exact htr)
    have hout : ∀ (i : Fin k) (z : ℤ), s < z.natAbs → cfg₁.workTapes i.castSucc z = none := by
      intro i z hz
      simp [cfg₁, decodeNtmCfg, Fin.lastCases_castSucc, show ¬z.natAbs ≤ s by omega]
    obtain ⟨fl, hcode, hfl⟩ :=
      ntmStepCode_of_step ntm hwin₁ hwin' hcat₁ hcat' hout hq happly.symm hbr
    have henc₁ : encodeNtmCfg (decodeNtmCfg (State := State) w s c v₁.1 v₁.2) hwin₁ hcat₁ = v₁ :=
      encodeNtmCfg_decodeNtmCfg (State := State) w s c v₁.1 v₁.2
    simp only [henc₁, henc] at hcode hfl
    simp only [ntmBranchEdge, List.any_eq_true, List.mem_range]
    exact ⟨b, hb, by rw [hcode]; simp [hfl]⟩

/-- Public characterization of root transitions in `ntmCatSys`: `step u cat` moves to the virtual
super-root `⟨none, cat'⟩` iff `decodeNtmCfg w s c u cat` is halted and `cat' = cat`. -/
theorem ntmCatSys_step_eq_root_iff {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) (w : List Bool) (s c : ℕ)
    (u : Fin (ntmCleanCard ntm w.length s c)) (cat cat' : Fin c → Bool) :
    (ntmCatSys ntm w s c).step u cat = some ⟨none, cat'⟩ ↔
      (decodeNtmCfg (State := State) w s c u cat).Halted ∧ cat' = cat := by
  unfold CatStepSys.step
  by_cases hh : (ntmCatSys ntm w s c).isHalted u = true
  · simp only [hh, ↓reduceIte, Option.some.injEq, CatStepSys.TreeNode.mk.injEq, true_and,
      (ntmCatSys_isHalted_iff ntm w s c u cat).mp hh, eq_comm]
  · simp only [hh]
    have hnh : ¬(decodeNtmCfg (State := State) w s c u cat).Halted := fun h =>
      hh ((ntmCatSys_isHalted_iff ntm w s c u cat).mpr h)
    cases (ntmCatSys ntm w s c).nextClean u _ with
    | none => simp [hnh]
    | some p => simp [hnh]

/-- Every non-root transition of `ntmCatSys` (its deterministic branch-`0` transition `δ₀`) is a
valid edge of `ntmBranchEdge` (and hence, by `ntmBranchEdge_iff`, a genuine `ntm.Step`). -/
theorem ntmCatSys_step_some_imp_ntmBranchEdge {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) (w : List Bool) (s c : ℕ)
    {u u' : Fin (ntmCleanCard ntm w.length s c)} {cat cat' : Fin c → Bool}
    (hstep : (ntmCatSys ntm w s c).step u cat = some ⟨some u', cat'⟩) :
    ntmBranchEdge ntm w s c (u, cat) (u', cat') = true := by
  unfold CatStepSys.step at hstep
  cases hh : (ntmCatSys ntm w s c).isHalted u with
  | true =>
    rw [hh] at hstep
    simp at hstep
  | false =>
    rw [hh] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    let cp := uCatPosP1 c u.val
    let ip := uInPos w.length c u.val
    let inSym := if h : 1 ≤ ip ∧ ip ≤ w.length then some (w[ip - 1]'(by omega)) else none
    let catSym := if h : 1 ≤ cp ∧ cp ≤ c then some (cat ⟨cp - 1, by omega⟩) else none
    have hsym_eq : (if h : (ntmCatSys ntm w s c).catPos u < c then
        some (cat ⟨(ntmCatSys ntm w s c).catPos u, h⟩) else none) = catSym := by
      simp only [ntmCatSys, catSym, cp]
      by_cases hcnd : 1 ≤ uCatPosP1 c u.val ∧ uCatPosP1 c u.val ≤ c
      · simp only [hcnd, and_self, ↓reduceIte, ↓reduceDIte,
          show uCatPosP1 c u.val - 1 < c by omega]
      · simp only [hcnd, ↓reduceIte, ↓reduceDIte, Nat.lt_irrefl]
    rw [hsym_eq] at hstep
    have hfl_clean : ∀ fl : Bool,
        condFlipAt cat ((ntmCatSys ntm w s c).catPos u)
          (fl && decide ((ntmCatSys ntm w s c).catPos u < c)) =
        condFlipAt cat (if 1 ≤ cp ∧ cp ≤ c then cp - 1 else c) fl := fun fl => by
      simp only [ntmCatSys, cp]
      by_cases hcnd : 1 ≤ uCatPosP1 c u.val ∧ uCatPosP1 c u.val ≤ c
      · simp [hcnd, show uCatPosP1 c u.val - 1 < c by omega]
      · simp [hcnd, condFlipAt]
    simp only [hfl_clean] at hstep
    cases hnext : (ntmCatSys ntm w s c).nextClean u catSym with
    | none => rw [hnext] at hstep; cases hstep
    | some p =>
      rcases p with ⟨uNext, fl⟩
      rw [hnext] at hstep
      simp only [Option.some.injEq, CatStepSys.TreeNode.mk.injEq, Option.some.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      dsimp only [ntmCatSys] at hnext
      cases hcode : ntmStepCode ntm w.length (2 * s + 1) (3 ^ (2 * s + 1)) c (2 * s + 1) u.val
          inSym catSym 0 with
      | none => rw [hcode] at hnext; cases hnext
      | some res =>
        rcases res with ⟨uVal, fl'⟩
        rw [hcode] at hnext
        dsimp only at hnext
        split_ifs at hnext with hlt
        simp only [Option.some.injEq, Prod.mk.injEq] at hnext
        obtain ⟨hu_eq, rfl⟩ := hnext
        have huVal : uVal = uNext.val := congrArg Fin.val hu_eq
        have hdeg : 0 < ntmMaxDeg ntm := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
        simp only [ntmBranchEdge, List.any_eq_true, List.mem_range]
        refine ⟨0, hdeg, ?_⟩
        change (match ntmStepCode ntm w.length (2 * s + 1) (3 ^ (2 * s + 1)) c (2 * s + 1) u.val
            inSym catSym 0 with
          | none => false
          | some (uNext', fl'') =>
            decide (uNext' = uNext.val) &&
            decide (condFlipAt cat (if 1 ≤ cp ∧ cp ≤ c then cp - 1 else c) fl'' =
              condFlipAt cat (if 1 ≤ cp ∧ cp ≤ c then cp - 1 else c) fl')) = true
        rw [hcode]
        simp [huVal]

/-- **Two-case reachability bridge from `DecidesCatalyticallyNTM` to `ntmCatSys` &
`ntmBranchEdge`:**
1. Every initial catalytic tape `τ` has `⟨some uInit, τ⟩` in `Tree(τ)` (`1 ≤ treeSize τ`), and
   `a ∈ A` iff `rStart` reaches an accepting node in the induced `S`-vertex graph on
   `preOrderNodes τ` (even with unreachable garden-of-Eden nodes in `Tree(τ)`).
2. `a ∈ A` iff `(uInit, 0^c)` reaches an accepting halted `(uAcc, 0^c)` in `ntmBranchEdge`. -/
private theorem cnl_reachability_bridge {α : Type} {k : ℕ} {State : Type} [Fintype State]
    {enc : α ↪ List Bool} {A : Set α} {s c : α → ℕ}
    {ntm : MultiTapeNTM (k + 1) Bool State} (hdec : DecidesCatalyticallyNTM ntm enc A s c)
    (a : α) :
    let sys := ntmCatSys ntm (enc a) (s a) (c a)
    let uInit : Fin (ntmCleanCard ntm (enc a).length (s a) (c a)) :=
      ⟨initCleanCode ntm (enc a).length (s a) (c a), initCleanCode_lt ntm _ _ _⟩
    (∀ τ : Fin (c a) → Bool,
      sys.inTree τ ⟨some uInit, τ⟩ ∧
      (a ∈ A ↔ ∃ rStart rAcc : Fin (sys.treeSize τ),
        (sys.preOrderNodes τ)[rStart.val]'(by rw [sys.length_preOrderNodes]; exact rStart.isLt) =
          (uInit, τ) ∧
        isAcceptingCode (Fintype.card State) (enc a).length (c a)
          ((sys.preOrderNodes τ)[rAcc.val]'(by
            rw [sys.length_preOrderNodes]; exact rAcc.isLt)).1.val = true ∧
        Relation.ReflTransGen (fun i j => case1TreeAdj ntm (enc a) (s a) (c a) τ i j = true)
          rStart rAcc)) ∧
    (a ∈ A ↔ ∃ uAcc : Fin (ntmCleanCard ntm (enc a).length (s a) (c a)),
      isAcceptingCode (Fintype.card State) (enc a).length (c a) uAcc.val = true ∧
      Relation.ReflTransGen (fun v₁ v₂ => ntmBranchEdge ntm (enc a) (s a) (c a) v₁ v₂ = true)
        (uInit, fun _ => false) (uAcc, fun _ => false)) := by
  dsimp only
  let sys := ntmCatSys ntm (enc a) (s a) (c a)
  let uInit : Fin (ntmCleanCard ntm (enc a).length (s a) (c a)) :=
    ⟨initCleanCode ntm (enc a).length (s a) (c a), initCleanCode_lt ntm _ _ _⟩
  have hunp_enc : ∀ (cfg : Cfg (k + 1) Bool State (enc a)) (hwin : CleanInWindow (s a) cfg)
      (hcat : IsBinaryCatalytic (c a) (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))),
      uOutSt (encodeNtmCfg cfg hwin hcat).1.val = outStOfList cfg.output ∧
      uStateCode (Fintype.card State) (enc a).length (c a) (encodeNtmCfg cfg hwin hcat).1.val =
        (match cfg.state with | none => 0 | some q => (Fintype.equivFin State q).val + 1) := by
    intro cfg hwin hcat
    have hunp := unpack_packClean (cardState := Fintype.card State) (n := (enc a).length)
      (W := 2 * s a + 1) (B3 := 3 ^ (2 * s a + 1)) (c := c a)
      (outSt := outStOfList cfg.output) (catPosP1 := (cfg.workTapePos (Fin.last k) + 1).toNat)
      (inPos := cfg.inputPos.val)
      (stCode := match cfg.state with | none => 0 | some q => (Fintype.equivFin State q).val + 1)
      (cPos := fun i => (cfg.workTapePos i.castSucc + s a).toNat)
      (cTape := fun i => encodeBase3 (2 * s a + 1)
        (fun j => cfg.workTapes i.castSucc ((j : ℤ) - s a)))
      (by unfold outStOfList; split <;> decide)
      (by have := hcat.1; have := hcat.2.1; omega) cfg.inputPos.isLt
      (by cases hq : cfg.state with
        | none => simp
        | some q => have := (Fintype.equivFin State q).isLt; dsimp only; omega)
      (fun i => by have := hwin i; omega)
    exact ⟨hunp.1, hunp.2.2.2.1⟩
  have hreach_inTree : ∀ (τ : Fin (c a) → Bool) (p : ntm.RunPath (enc a))
      (hp : p.head = catalyticInitNTM ntm (enc a) (List.ofFn τ)),
      let hinv := (hdec a (List.ofFn τ) (by simp)).1 p hp p.last p.last_mem
      sys.inTree τ ⟨some (encodeNtmCfg p.last hinv.1 hinv.2).1,
        (encodeNtmCfg p.last hinv.1 hinv.2).2⟩ := by
    intro τ p hp hinv
    obtain ⟨hstay, hnostuck, ⟨T, hT⟩, hrest, _⟩ := hdec a (List.ofFn τ) (by simp)
    have hhal_in : ∀ (p : ntm.RunPath (enc a))
        (hp : p.head = catalyticInitNTM ntm (enc a) (List.ofFn τ)),
        p.last.Halted →
        let hi := hstay p hp p.last p.last_mem
        sys.inTree τ ⟨some (encodeNtmCfg p.last hi.1 hi.2).1,
          (encodeNtmCfg p.last hi.1 hi.2).2⟩ := by
      intro p hp hh hi
      have hcat_eq : p.last.workTapes (Fin.last k) = catalyticTape (List.ofFn τ) := hrest p hp hh
      have htp : (encodeNtmCfg p.last hi.1 hi.2).2 = τ := by
        funext j; simp [encodeNtmCfg, hcat_eq, catalyticTape]
      have hst := (hunp_enc p.last hi.1 hi.2).2
      have hhal : sys.isHalted (encodeNtmCfg p.last hi.1 hi.2).1 = true := by
        simp [sys, ntmCatSys, hst, hh]
      exact ⟨1, by simp [CatStepSys.parentIter, CatStepSys.step, hhal, htp]⟩
    have hgo : ∀ (rem : ℕ) (p : ntm.RunPath (enc a))
        (hp : p.head = catalyticInitNTM ntm (enc a) (List.ofFn τ)),
        T ≤ p.time + rem →
        let hi := hstay p hp p.last p.last_mem
        sys.inTree τ ⟨some (encodeNtmCfg p.last hi.1 hi.2).1,
          (encodeNtmCfg p.last hi.1 hi.2).2⟩ := by
      intro rem
      induction rem with
      | zero => intro p hp hle _; exact hhal_in p hp (hT p hp (by omega))
      | succ rem ih =>
        intro p hp hle hi
        by_cases hh : p.last.Halted
        · exact hhal_in p hp hh
        · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hh
          obtain ⟨cfg1, hstep1⟩ := hnostuck p hp hh
          simp only [MultiTapeNTM.Step, hq] at hstep1
          obtain ⟨act1, htr1, _⟩ := hstep1
          have hfc : p.last.workTapeSymbols =
              Fin.lastCases (p.last.workTapeSymbols (Fin.last k))
                (fun i => p.last.workTapeSymbols i.castSucc) := by
            funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
          obtain ⟨act0, hbr0, htr0⟩ := ntmBranchAct_zero_isSome ntm (Fintype.equivFin State q)
            p.last.inputSymbol (fun i => p.last.workTapeSymbols i.castSucc)
            (p.last.workTapeSymbols (Fin.last k))
            ⟨act1, by rw [Equiv.symm_apply_apply, ← hfc]; exact htr1⟩
          have hstep0 : ntm.Step p.last (act0.apply p.last) := by
            simp only [MultiTapeNTM.Step, hq]
            exact ⟨act0, by rw [hfc]; simpa [Equiv.symm_apply_apply] using htr0, rfl⟩
          let p' : ntm.RunPath (enc a) := p.snoc (act0.apply p.last) hstep0
          have hp' : p'.head = catalyticInitNTM ntm (enc a) (List.ofFn τ) := by
            simpa [p'] using hp
          have hi' := hstay p' hp' p'.last p'.last_mem
          have hsub_ih := ih p' hp' (by
            have htm : p'.time = p.time + 1 := by simp [p', MultiTapeNTM.RunPath.time]
            omega)
          have hout := ntm_cleanTape_none_outside ntm p hp (fun c hc => (hstay p hp c hc).1)
            (Fin.last p.length)
          obtain ⟨fl, hcode0, hfl0⟩ := ntmStepCode_of_step ntm hi.1 hi'.1 hi.2 hi'.2 hout hq
            (RelSeries.last_snoc p (act0.apply p.last) hstep0).symm hbr0
          have hst := (hunp_enc p.last hi.1 hi.2).2
          have hnhal : sys.isHalted (encodeNtmCfg p.last hi.1 hi.2).1 = false := by
            simp [sys, ntmCatSys, hst, hq]
          have hsys_step : sys.step (encodeNtmCfg p.last hi.1 hi.2).1
              (encodeNtmCfg p.last hi.1 hi.2).2 =
              some ⟨some (encodeNtmCfg p'.last hi'.1 hi'.2).1,
                (encodeNtmCfg p'.last hi'.1 hi'.2).2⟩ := by
            unfold CatStepSys.step
            rw [hnhal]
            simp only [Bool.false_eq_true, ↓reduceIte, sys, ntmCatSys]
            let cp0 := uCatPosP1 (c a) (encodeNtmCfg p.last hi.1 hi.2).1.val
            have hsym_eq : (if h : (if 1 ≤ cp0 ∧ cp0 ≤ c a then cp0 - 1 else c a) < c a then
                some ((encodeNtmCfg p.last hi.1 hi.2).2 ⟨_, h⟩) else none) =
                (if h : 1 ≤ cp0 ∧ cp0 ≤ c a then
                some ((encodeNtmCfg p.last hi.1 hi.2).2 ⟨cp0 - 1, by omega⟩) else none) := by
              by_cases hcnd : 1 ≤ cp0 ∧ cp0 ≤ c a
              · simp only [hcnd, and_self, ↓reduceIte, ↓reduceDIte, show cp0 - 1 < c a by omega]
              · simp only [hcnd, ↓reduceIte, ↓reduceDIte, Nat.lt_irrefl]
            dsimp only [cp0] at hsym_eq
            rw [hsym_eq, hcode0]
            simp only [(encodeNtmCfg p'.last hi'.1 hi'.2).1.isLt, ↓reduceDIte, Fin.eta]
            have hfl_clean : condFlipAt (encodeNtmCfg p.last hi.1 hi.2).2
                (if 1 ≤ cp0 ∧ cp0 ≤ c a then cp0 - 1 else c a)
                (fl && decide ((if 1 ≤ cp0 ∧ cp0 ≤ c a then cp0 - 1 else c a) < c a)) =
                condFlipAt (encodeNtmCfg p.last hi.1 hi.2).2
                  (if 1 ≤ cp0 ∧ cp0 ≤ c a then cp0 - 1 else c a) fl := by
              by_cases hcnd : 1 ≤ cp0 ∧ cp0 ≤ c a
              · simp [hcnd, show cp0 - 1 < c a by omega]
              · simp [hcnd, condFlipAt]
            dsimp only [cp0] at hfl_clean
            rw [hfl_clean, hfl0]
          obtain ⟨d, hd⟩ := hsub_ih
          refine ⟨d + 1, ?_⟩
          simp only [CatStepSys.parentIter, hsys_step, Option.bind_some]
          exact hd
    exact hgo T p hp (by omega)
  have hmem_pre : ∀ (τ : Fin (c a) → Bool)
      (v : Fin (ntmCleanCard ntm (enc a).length (s a) (c a)) × (Fin (c a) → Bool)),
      sys.inTree τ ⟨some v.1, v.2⟩ →
      ∃ r : Fin (sys.treeSize τ),
        (sys.preOrderNodes τ)[r.val]'(by rw [sys.length_preOrderNodes]; exact r.isLt) = v := by
    intro τ v hv
    have hsp := sys.eulerListAux_spec τ _ ⟨none, τ⟩ ⟨0, rfl⟩ rfl
    dsimp only at hsp
    have hmem_sub : ⟨some v.1, v.2⟩ ∈ sys.subtreeSet ⟨none, τ⟩ := (sys.mem_subtreeSet).mpr hv
    have hmem_tour : ⟨⟨some v.1, v.2⟩, true⟩ ∈ sys.rootTour τ := (hsp.2.2.2.2.2.1 _ hmem_sub).1
    have hmem_pre : v ∈ sys.preOrderNodes τ := by
      rw [CatStepSys.preOrderNodes, List.mem_filterMap]
      exact ⟨⟨⟨some v.1, v.2⟩, true⟩, List.mem_filter.mpr ⟨hmem_tour, rfl⟩, rfl⟩
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem_pre
    exact ⟨⟨idx, by rwa [sys.length_preOrderNodes] at hidx⟩, hget⟩
  have hpath_to_tree : ∀ (τ : Fin (c a) → Bool) (p : ntm.RunPath (enc a))
      (hp : p.head = catalyticInitNTM ntm (enc a) (List.ofFn τ)),
      let hi := (hdec a (List.ofFn τ) (by simp)).1 p hp p.last p.last_mem
      ∃ rStart rEnd : Fin (sys.treeSize τ),
        (sys.preOrderNodes τ)[rStart.val]'(by rw [sys.length_preOrderNodes]; exact rStart.isLt) =
          (uInit, τ) ∧
        (sys.preOrderNodes τ)[rEnd.val]'(by rw [sys.length_preOrderNodes]; exact rEnd.isLt) =
          encodeNtmCfg p.last hi.1 hi.2 ∧
        Relation.ReflTransGen (fun i j => case1TreeAdj ntm (enc a) (s a) (c a) τ i j = true)
          rStart rEnd := by
    intro τ p hp
    induction p using RelSeries.inductionOn' with
    | singleton c0 =>
      intro hi
      have h0 : c0 = catalyticInitNTM ntm (enc a) (List.ofFn τ) := hp
      subst h0
      let p0 : ntm.RunPath (enc a) :=
        RelSeries.singleton _ (catalyticInitNTM ntm (enc a) (List.ofFn τ))
      have hin0 := hreach_inTree τ p0 rfl
      have hinit_eq : encodeNtmCfg p0.last hi.1 hi.2 = (uInit, τ) := by
        have hi0_init : CleanInWindow (s a) (catalyticInitNTM ntm (enc a) (List.ofFn τ)) ∧
            IsBinaryCatalytic (c a)
              ((catalyticInitNTM ntm (enc a) (List.ofFn τ)).workTapes (Fin.last k))
              ((catalyticInitNTM ntm (enc a) (List.ofFn τ)).workTapePos (Fin.last k)) := by
          simpa only [RelSeries.last_singleton] using hi
        exact (encodeNtmCfg_congr (RelSeries.last_singleton _)
            hi.1 hi0_init.1 hi.2 hi0_init.2).trans
          (encodeNtmCfg_init ntm (enc a) (s a) (c a) τ hi0_init.1 hi0_init.2)
      have hin0' : sys.inTree τ ⟨some uInit, τ⟩ := by
        have h1 : (encodeNtmCfg p0.last hi.1 hi.2).1 = uInit := congrArg Prod.fst hinit_eq
        have h2 : (encodeNtmCfg p0.last hi.1 hi.2).2 = τ := congrArg Prod.snd hinit_eq
        dsimp only at hin0
        rwa [h1, h2] at hin0
      obtain ⟨r0, hr0⟩ := hmem_pre τ (uInit, τ) hin0'
      exact ⟨r0, r0, hr0, hr0.trans hinit_eq.symm, .refl⟩
    | snoc p c1 hst ih =>
      intro hi
      have hp0 : p.head = catalyticInitNTM ntm (enc a) (List.ofFn τ) := by simpa using hp
      have hi0 := (hdec a (List.ofFn τ) (by simp)).1 p hp0 p.last p.last_mem
      obtain ⟨rStart, rPrev, hrS, hrP, hrt⟩ := ih hp0
      cases hq : p.last.state with
      | none =>
        have heq : (p.snoc c1 hst).last = p.last := by
          rw [RelSeries.last_snoc]; exact (MultiTapeNTM.step_of_halt hq).mp hst
        have hce : encodeNtmCfg (p.snoc c1 hst).last hi.1 hi.2 =
            encodeNtmCfg p.last hi0.1 hi0.2 :=
          encodeNtmCfg_congr heq hi.1 hi0.1 hi.2 hi0.2
        exact ⟨rStart, rPrev, hrS, hce.symm ▸ hrP, hrt⟩
      | some q =>
        change ntm.Step p.last c1 at hst
        simp only [MultiTapeNTM.Step, hq] at hst
        obtain ⟨act, htr, rfl⟩ := hst
        have hfc : p.last.workTapeSymbols =
            Fin.lastCases (p.last.workTapeSymbols (Fin.last k))
              (fun i => p.last.workTapeSymbols i.castSucc) := by
          funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        obtain ⟨b, hb, hbr⟩ := (ntmBranchAct_iff ntm (Fintype.equivFin State q)
          p.last.inputSymbol (fun i => p.last.workTapeSymbols i.castSucc)
          (p.last.workTapeSymbols (Fin.last k)) act).mp
            (by rw [Equiv.symm_apply_apply, ← hfc]; exact htr)
        have hout := ntm_cleanTape_none_outside ntm p hp0
          (fun c hc => ((hdec a (List.ofFn τ) (by simp)).1 p hp0 c hc).1) (Fin.last p.length)
        obtain ⟨fl, hcode, hfl⟩ := ntmStepCode_of_step ntm hi0.1 hi.1 hi0.2 hi.2 hout hq
          (RelSeries.last_snoc p (act.apply p.last) _).symm hbr
        have hin1 := hreach_inTree τ (p.snoc (act.apply p.last) _) hp
        obtain ⟨rEnd, hrE⟩ := hmem_pre τ (encodeNtmCfg (p.snoc (act.apply p.last) _).last hi.1 hi.2)
          hin1
        refine ⟨rStart, rEnd, hrS, hrE, hrt.tail ?_⟩
        dsimp only [sys] at hrP hrE
        simp only [case1TreeAdj, hrP, hrE, ntmBranchEdge, List.any_eq_true, List.mem_range]
        exact ⟨b, hb, by rw [hcode]; simp [hfl]⟩
  have hmap_tree : ∀ (τ : Fin (c a) → Bool) {r₁ r₂ : Fin (sys.treeSize τ)},
      Relation.ReflTransGen (fun i j => case1TreeAdj ntm (enc a) (s a) (c a) τ i j = true) r₁ r₂ →
      Relation.ReflTransGen (fun v₁ v₂ => ntmBranchEdge ntm (enc a) (s a) (c a) v₁ v₂ = true)
        ((sys.preOrderNodes τ)[r₁.val]'(by rw [sys.length_preOrderNodes]; exact r₁.isLt))
        ((sys.preOrderNodes τ)[r₂.val]'(by rw [sys.length_preOrderNodes]; exact r₂.isLt)) := by
    intro τ r₁ r₂ h
    induction h with
    | refl => exact .refl
    | tail _ hedge ih => exact ih.tail hedge
  have hpath_to_edge : ∀ (τ : Fin (c a) → Bool) (p : ntm.RunPath (enc a))
      (hp : p.head = catalyticInitNTM ntm (enc a) (List.ofFn τ)),
      let hi := (hdec a (List.ofFn τ) (by simp)).1 p hp p.last p.last_mem
      Relation.ReflTransGen (fun v₁ v₂ => ntmBranchEdge ntm (enc a) (s a) (c a) v₁ v₂ = true)
        (uInit, τ) (encodeNtmCfg p.last hi.1 hi.2) := by
    intro τ p hp hi
    obtain ⟨rStart, rEnd, hrS, hrE, hrt⟩ := hpath_to_tree τ p hp
    have hm := hmap_tree τ hrt
    rwa [hrS, hrE] at hm
  have hedge_to_path : ∀ (τ : Fin (c a) → Bool)
      (v : Fin (ntmCleanCard ntm (enc a).length (s a) (c a)) × (Fin (c a) → Bool)),
      Relation.ReflTransGen (fun v₁ v₂ => ntmBranchEdge ntm (enc a) (s a) (c a) v₁ v₂ = true)
        (uInit, τ) v →
      ∃ p : ntm.RunPath (enc a), p.head = catalyticInitNTM ntm (enc a) (List.ofFn τ) ∧
        CfgCoreEq p.last (decodeNtmCfg (enc a) (s a) (c a) v.1 v.2) := by
    intro τ v hrt
    induction hrt with
    | refl =>
      let p0 : ntm.RunPath (enc a) :=
        RelSeries.singleton _ (catalyticInitNTM ntm (enc a) (List.ofFn τ))
      have hi0 := (hdec a (List.ofFn τ) (by simp)).1 p0 rfl p0.last p0.last_mem
      have hout0 : ∀ (i : Fin k) (z : ℤ), s a < z.natAbs →
          p0.last.workTapes i.castSucc z = none := fun i z _ => by
        simp [p0, catalyticInitNTM, Fin.castSucc_ne_last]
      have hcore := cfgCoreEq_decode_encode p0.last hi0.1 hi0.2 hout0
      have hinit_eq : encodeNtmCfg p0.last hi0.1 hi0.2 = (uInit, τ) := by
        have hi0_init : CleanInWindow (s a) (catalyticInitNTM ntm (enc a) (List.ofFn τ)) ∧
            IsBinaryCatalytic (c a)
              ((catalyticInitNTM ntm (enc a) (List.ofFn τ)).workTapes (Fin.last k))
              ((catalyticInitNTM ntm (enc a) (List.ofFn τ)).workTapePos (Fin.last k)) := hi0
        exact (encodeNtmCfg_congr (RelSeries.last_singleton _)
          hi0.1 hi0_init.1 hi0.2 hi0_init.2).trans
          (encodeNtmCfg_init ntm (enc a) (s a) (c a) τ hi0_init.1 hi0_init.2)
      have h1 : (encodeNtmCfg p0.last hi0.1 hi0.2).1 = uInit := congrArg Prod.fst hinit_eq
      have h2 : (encodeNtmCfg p0.last hi0.1 hi0.2).2 = τ := congrArg Prod.snd hinit_eq
      rw [h1, h2] at hcore
      exact ⟨p0, rfl, hcore⟩
    | @tail v₁ v₂ _ hedge ih =>
      obtain ⟨p, hp, hcore⟩ := ih
      simp only [ntmBranchEdge, List.any_eq_true, List.mem_range] at hedge
      obtain ⟨b, hb, hmatch⟩ := hedge
      cases hst : ntmStepCode ntm (enc a).length (2 * s a + 1) (3 ^ (2 * s a + 1)) (c a)
          (2 * s a + 1) v₁.1.val _ _ b with
      | none => rw [hst] at hmatch; cases hmatch
      | some res =>
        rcases res with ⟨u', fl⟩
        rw [hst] at hmatch
        obtain ⟨hu', hfl'⟩ := (Bool.and_eq_true _ _).mp hmatch
        simp only [decide_eq_true_eq] at hu' hfl'
        obtain ⟨cfg', hwin', hcat', hstep_c, henc1, henc2⟩ :=
          step_of_ntmStepCode ntm (enc a) (s a) (c a) v₁.1 v₁.2 b hb hst
        obtain ⟨c1', hstep1, hcore1⟩ := cfgCoreEq_step ntm hcore hstep_c
        let p' := p.snoc c1' hstep1
        have hp' : p'.head = catalyticInitNTM ntm (enc a) (List.ofFn τ) := by simpa [p'] using hp
        have hi' := (hdec a (List.ofFn τ) (by simp)).1 p' hp' p'.last p'.last_mem
        have hout' := ntm_cleanTape_none_outside ntm p' hp'
          (fun c hc => ((hdec a (List.ofFn τ) (by simp)).1 p' hp' c hc).1) (Fin.last p'.length)
        have henc_eq : encodeNtmCfg p'.last hi'.1 hi'.2 = v₂ := by
          have hce : encodeNtmCfg p'.last hi'.1 hi'.2 = encodeNtmCfg cfg' hwin' hcat' := by
            obtain ⟨hs, hi, hwt, hwp, hout_eq⟩ := hcore1
            have hls : p'.last = c1' := RelSeries.last_snoc p c1' hstep1
            refine Prod.ext (Fin.ext ?_) (funext fun j => by simp [encodeNtmCfg, hls, hwt])
            simp only [encodeNtmCfg, hls, hs, hi, hwt, hwp, hout_eq]
          rw [hce]
          exact Prod.ext (Fin.ext (henc1.trans hu')) (henc2.trans hfl')
        have hcore2 := cfgCoreEq_decode_encode p'.last hi'.1 hi'.2 hout'
        rw [henc_eq] at hcore2
        exact ⟨p', hp', hcore2⟩
  have hacc_of_enc : ∀ (τ : Fin (c a) → Bool) (p : ntm.RunPath (enc a))
      (hp : p.head = catalyticInitNTM ntm (enc a) (List.ofFn τ)),
      let hi := (hdec a (List.ofFn τ) (by simp)).1 p hp p.last p.last_mem
      p.last.Halted → p.last.output = [true] →
      isAcceptingCode (Fintype.card State) (enc a).length (c a)
        (encodeNtmCfg p.last hi.1 hi.2).1.val = true := by
    intro τ p hp hi hh hout
    obtain ⟨ho, hst⟩ := hunp_enc p.last hi.1 hi.2
    simp [isAcceptingCode, hst, ho, hh, hout, outStOfList]
  have hacc_of_core : ∀ (c1 : Cfg (k + 1) Bool State (enc a))
      (u : Fin (ntmCleanCard ntm (enc a).length (s a) (c a))) (cat : Fin (c a) → Bool),
      CfgCoreEq c1 (decodeNtmCfg (enc a) (s a) (c a) u cat) →
      isAcceptingCode (Fintype.card State) (enc a).length (c a) u.val = true →
      c1.Halted ∧ c1.output = [true] := by
    intro c1 u cat hcore hacc
    obtain ⟨hst, ho⟩ := by simpa [isAcceptingCode] using hacc
    refine ⟨?_, (outStOfList_eq_one_iff _).mp ?_⟩
    · change c1.state = none
      rw [hcore.1]; simp [decodeNtmCfg, hst]
    · rw [hcore.2.2.2.2]; simp [decodeNtmCfg, ho, listOfOutSt, outStOfList]
  constructor
  · intro τ
    refine ⟨?_, ?_⟩
    · let p0 : ntm.RunPath (enc a) :=
        RelSeries.singleton _ (catalyticInitNTM ntm (enc a) (List.ofFn τ))
      have h0 := hreach_inTree τ p0 rfl
      have hi0 := (hdec a (List.ofFn τ) (by simp)).1 p0 rfl p0.last p0.last_mem
      have hinit_eq := encodeNtmCfg_init ntm (enc a) (s a) (c a) τ hi0.1 hi0.2
      change sys.inTree τ ⟨some (encodeNtmCfg p0.last hi0.1 hi0.2).1,
        (encodeNtmCfg p0.last hi0.1 hi0.2).2⟩ at h0
      have hls : p0.last = catalyticInitNTM ntm (enc a) (List.ofFn τ) := rfl
      simpa only [hls, hinit_eq] using h0
    · constructor
      · intro ha
        obtain ⟨p, hp, hh, hout⟩ := ((hdec a (List.ofFn τ) (by simp)).2.2.2.2).mp ha
        obtain ⟨rStart, rEnd, hrS, hrE, hrt⟩ := hpath_to_tree τ p hp
        exact ⟨rStart, rEnd, hrS, hrE ▸ hacc_of_enc τ p hp hh hout, hrt⟩
      · rintro ⟨rStart, rAcc, hrS, hacc, hrt⟩
        have hm := hmap_tree τ hrt
        rw [hrS] at hm
        obtain ⟨p, hp, hcore⟩ := hedge_to_path τ _ hm
        obtain ⟨hh, hout⟩ := hacc_of_core p.last _ _ hcore hacc
        exact ((hdec a (List.ofFn τ) (by simp)).2.2.2.2).mpr ⟨p, hp, hh, hout⟩
  · constructor
    · intro ha
      let z0 : Fin (c a) → Bool := fun _ => false
      obtain ⟨p, hp, hh, hout⟩ := ((hdec a (List.ofFn z0) (by simp)).2.2.2.2).mp ha
      have hi := (hdec a (List.ofFn z0) (by simp)).1 p hp p.last p.last_mem
      have hrest := (hdec a (List.ofFn z0) (by simp)).2.2.2.1 p hp hh
      have htp : (encodeNtmCfg p.last hi.1 hi.2).2 = z0 := by
        funext j; simp [encodeNtmCfg, hrest, catalyticTape]
      have hrt := hpath_to_edge z0 p hp
      dsimp only at hrt
      have hpair : encodeNtmCfg p.last hi.1 hi.2 = ((encodeNtmCfg p.last hi.1 hi.2).1, z0) :=
        Prod.ext rfl htp
      rw [hpair] at hrt
      exact ⟨(encodeNtmCfg p.last hi.1 hi.2).1, hacc_of_enc z0 p hp hh hout, hrt⟩
    · rintro ⟨uAcc, hacc, hrt⟩
      let z0 : Fin (c a) → Bool := fun _ => false
      obtain ⟨p, hp, hcore⟩ := hedge_to_path z0 (uAcc, z0) hrt
      obtain ⟨hh, hout⟩ := hacc_of_core p.last uAcc z0 hcore hacc
      exact ((hdec a (List.ofFn z0) (by simp)).2.2.2.2).mpr ⟨p, hp, hh, hout⟩

/-! ### Case 1 (`ZMod (2 ^ m)` matrix powering) and Case 2 (`2 ^ (q₀ + c)`-step reachability) -/

/-- **Case 1 (`ZMod (2 ^ m)` matrix powering on `Tree(τ)`)**: adapted from the small-tree case of
[KouckyMertzPyneSami2025] (library-specific formulation; not a verbatim numbered theorem of the
paper, and no machine-level space bound is formalized here). For any native `CNSPACE` decider `ntm`
and any initial catalytic tape `τ`, `1 ≤ |Tree(τ)|` and `a ∈ A` iff entry `(rStart, rAcc)` of
`(reflAdjMat (case1TreeAdj τ)) ^ (2 ^ d)` over `ZMod (2 ^ m)` (`d = ⌈log₂ S⌉`, `m = 2 * S * d + 1`)
is nonzero for some accepting `rAcc`. Matrix-register restoration for `matPowIterStep` is proved
separately (for any matrix) in `Cslib.Catalytic.matPowIterStep_spec`. -/
theorem cnl_case1_matPow_iff {α : Type} {k : ℕ} {State : Type} [Fintype State]
    {enc : α ↪ List Bool} {A : Set α} {s c : α → ℕ}
    {ntm : MultiTapeNTM (k + 1) Bool State} (hdec : DecidesCatalyticallyNTM ntm enc A s c)
    (a : α) (τ : Fin (c a) → Bool) :
    let w := enc a
    let sys := ntmCatSys ntm w (s a) (c a)
    let S := sys.treeSize τ
    let d := Nat.clog 2 S
    let m := Cslib.Catalytic.reachBitWidth S
    let A_mat := Cslib.Catalytic.reflAdjMat (R := ZMod (2 ^ m))
      (case1TreeAdj ntm w (s a) (c a) τ)
    let uInit : Fin (ntmCleanCard ntm w.length (s a) (c a)) :=
      ⟨initCleanCode ntm w.length (s a) (c a), initCleanCode_lt ntm _ _ _⟩
    1 ≤ S ∧
    (a ∈ A ↔ ∃ rStart rAcc : Fin S,
      (sys.preOrderNodes τ)[rStart.val]'(by rw [sys.length_preOrderNodes]; exact rStart.isLt) =
        (uInit, τ) ∧
      isAcceptingCode (Fintype.card State) w.length (c a)
        ((sys.preOrderNodes τ)[rAcc.val]'(by rw [sys.length_preOrderNodes]; exact rAcc.isLt)).1.val
        = true ∧
      (A_mat ^ (2 ^ d)) rStart rAcc ≠ 0) := by
  dsimp only
  set w := enc a
  set sys := ntmCatSys ntm w (s a) (c a)
  set S := sys.treeSize τ
  set d := Nat.clog 2 S
  set m := Cslib.Catalytic.reachBitWidth S
  set A_mat := Cslib.Catalytic.reflAdjMat (R := ZMod (2 ^ m))
    (case1TreeAdj ntm w (s a) (c a) τ)
  set uInit : Fin (ntmCleanCard ntm w.length (s a) (c a)) :=
    ⟨initCleanCode ntm w.length (s a) (c a), initCleanCode_lt ntm _ _ _⟩
  obtain ⟨h1, _⟩ := cnl_reachability_bridge hdec a
  obtain ⟨hin, hiff⟩ := h1 τ
  have hS_pos : 1 ≤ S := by
    have hmem : ⟨some uInit, τ⟩ ∈ sys.subtreeSet ⟨none, τ⟩ := (sys.mem_subtreeSet).mpr hin
    have hroot : ⟨none, τ⟩ ∈ sys.subtreeSet ⟨none, τ⟩ := sys.self_mem_subtreeSet _
    have hne : (⟨some uInit, τ⟩ : CatStepSys.TreeNode _ _) ≠ ⟨none, τ⟩ := by intro h; cases h
    have h2 : 2 ≤ (sys.subtreeSet ⟨none, τ⟩).card :=
      Finset.one_lt_card.mpr ⟨_, hmem, _, hroot, hne⟩
    change 1 ≤ (sys.subtreeSet ⟨none, τ⟩).card - 1; omega
  refine ⟨hS_pos, ?_⟩
  rw [hiff]
  refine exists_congr fun rStart => exists_congr fun rAcc =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  exact (Cslib.Catalytic.reflAdjMat_zmod_pow_ne_zero_iff hS_pos _ rStart rAcc).symm

/-- **Case 2 (`2 ^ (q₀ + c)`-step reachability on `ntmBranchEdge`)**: adapted from the large-tree
case of [KouckyMertzPyneSami2025] (library-specific formulation; not a verbatim numbered theorem of
the paper). For any native `CNSPACE` decider `ntm`, letting `M = ntmCleanCard` and
`q₀ = Nat.log2 M + 1`, `a ∈ A` iff `(uInit, 0^c)` reaches an accepting halted configuration
`(uAcc, 0^c)` in at most `2 ^ (q₀ + c a)` steps of `ntmBranchEdge`. This states extensional
bounded-length reachability (not a space-bounded Savitch simulation); lossless 1-bit-freeing block
compression is proved separately in `CatStepSys.uncompressBlock_compressBlock` /
`CatStepSys.compressBlock_injOn`. -/
theorem cnl_case2_reach_iff {α : Type} {k : ℕ} {State : Type} [Fintype State]
    {enc : α ↪ List Bool} {A : Set α} {s c : α → ℕ}
    {ntm : MultiTapeNTM (k + 1) Bool State} (hdec : DecidesCatalyticallyNTM ntm enc A s c)
    (a : α) :
    let w := enc a
    let M := ntmCleanCard ntm w.length (s a) (c a)
    let q0 := Nat.log2 M + 1
    let uInit : Fin M :=
      ⟨initCleanCode ntm w.length (s a) (c a), initCleanCode_lt ntm _ _ _⟩
    a ∈ A ↔ ∃ uAcc : Fin M,
      isAcceptingCode (Fintype.card State) w.length (c a) uAcc.val = true ∧
      Relation.RelatesWithinSteps
        (fun v₁ v₂ => ntmBranchEdge ntm w (s a) (c a) v₁ v₂ = true)
        (uInit, fun _ => false) (uAcc, fun _ => false) (2 ^ (q0 + c a)) := by
  dsimp only
  set w := enc a
  set M := ntmCleanCard ntm w.length (s a) (c a)
  set q0 := Nat.log2 M + 1
  let uInit : Fin M :=
    ⟨initCleanCode ntm w.length (s a) (c a), initCleanCode_lt ntm _ _ _⟩
  obtain ⟨_, h2⟩ := cnl_reachability_bridge hdec a
  have hM_le : M ≤ 2 ^ q0 := (Nat.lt_log2_self (n := M)).le
  rw [h2]
  refine exists_congr fun uAcc => and_congr_right fun _ => ?_
  have hcard : Nat.card (Fin M × (Fin (c a) → Bool)) ≤ 2 ^ (q0 + c a) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, pow_add]
    exact Nat.mul_le_mul_right _ hM_le
  constructor
  · intro hrt
    exact (Relation.reflTransGen_iff_relatesWithinSteps
      (r := fun v₁ v₂ => ntmBranchEdge ntm w (s a) (c a) v₁ v₂ = true)
      (a := (uInit, fun _ => false)) (b := (uAcc, fun _ => false))
      (N := 2 ^ (q0 + c a)) (Nat.le_succ_of_le hcard)).mp hrt
  · intro hws
    exact hws.reflTransGen

/-! ### Downstream visibility specifications for Slice 1b (`CNLCollapse`) -/

/-- Full Euler tour termination and size count on `Tree(τ)`: starting from `⟨⟨none, τ⟩, true⟩`,
`eulerNext` visits `S = sys.treeSize τ` non-root entries at steps `0 < r < 2 * S + 1` (all with
`clean.isSome = true`) and reaches `⟨⟨none, τ⟩, false⟩` at step `2 * S + 1`. -/
theorem CatStepSys.euler_tour_spec {M c : ℕ} (sys : CatStepSys M c) (τ : Fin c → Bool) :
    let S := sys.treeSize τ
    sys.eulerNext^[2 * S + 1] ⟨⟨none, τ⟩, true⟩ = ⟨⟨none, τ⟩, false⟩ ∧
    (∀ r, 0 < r → r < 2 * S + 1 →
      (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).node.clean.isSome = true) ∧
    ((List.range (2 * S + 1)).filter fun r =>
      0 < r ∧ (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).entering).length = S := by
  dsimp only
  set L := sys.rootTour τ
  have hsp := sys.eulerListAux_spec τ _ ⟨none, τ⟩ ⟨0, rfl⟩ rfl
  dsimp only at hsp
  have hL_len : (sys.rootTour τ).length = 2 * (sys.treeSize τ + 1) := by
    have hpos : 0 < (sys.subtreeSet ⟨none, τ⟩).card :=
      Finset.card_pos.mpr ⟨_, sys.self_mem_subtreeSet ⟨none, τ⟩⟩
    have hl : (sys.rootTour τ).length = 2 * (sys.subtreeSet ⟨none, τ⟩).card := hsp.2.2.2.2.2.2.1
    unfold CatStepSys.treeSize; omega
  have hLpos : 0 < L.length := by change 0 < (sys.rootTour τ).length; omega
  have h0 : L[0]'hLpos = ⟨⟨none, τ⟩, true⟩ := by
    have h1 : L.head? = some ⟨⟨none, τ⟩, true⟩ := hsp.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hLpos, Option.some.injEq] at h1
    exact h1
  have hlast : L[2 * sys.treeSize τ + 1]'(by change _ < (sys.rootTour τ).length; omega) =
      ⟨⟨none, τ⟩, false⟩ := by
    have hgl : L.getLast? = some ⟨⟨none, τ⟩, false⟩ := hsp.2.1
    have hidx : L.length - 1 = 2 * sys.treeSize τ + 1 := by
      change (sys.rootTour τ).length - 1 = _; omega
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hgl
    simpa only [hidx] using hgl
  refine ⟨?_, ?_, ?_⟩
  · rw [sys.eulerNext_iterate_rootTour τ (2 * sys.treeSize τ + 1) (by omega), hlast]
  · intro r hr0 hr
    rw [sys.eulerNext_iterate_rootTour τ r (by omega)]
    have hrL : r < L.length := by change r < (sys.rootTour τ).length; omega
    cases hcl : (L[r]'hrL).node.clean with
    | some _ => rfl
    | none =>
      exfalso
      have hmem := hsp.2.2.2.2.1 (L[r]'hrL) (List.getElem_mem _)
      obtain ⟨d, hd⟩ := (sys.mem_subtreeSet).mp hmem
      have hrw : (L[r]'hrL).node = ⟨none, (L[r]'hrL).node.tape⟩ := by
        cases hnd : (L[r]'hrL).node; simp [hnd] at hcl; simp [hcl]
      rw [hrw] at hd
      have ht : (L[r]'hrL).node.tape = τ :=
        congrArg CatStepSys.TreeNode.tape (CatStepSys.parentIter_root_eq hd).2.symm
      cases hent : (L[r]'hrL).entering with
      | true =>
        have heq0 : L[r]'hrL = L[0]'hLpos := by
          rw [h0]
          cases hLr : L[r]'hrL with
          | mk nd ent =>
            cases nd with
            | mk cl tp => simp only [hLr] at hcl ht hent; subst hcl; subst ht; subst hent; rfl
        have hv := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hsp.2.2.2.1
          (a₁ := ⟨r, hrL⟩) (a₂ := ⟨0, hLpos⟩) heq0)
        dsimp only at hv; omega
      | false =>
        have hlastL : 2 * sys.treeSize τ + 1 < L.length := by
          change _ < (sys.rootTour τ).length; omega
        have heq1 : L[r]'hrL = L[2 * sys.treeSize τ + 1]'hlastL := by
          rw [hlast]
          cases hLr : L[r]'hrL with
          | mk nd ent =>
            cases nd with
            | mk cl tp => simp only [hLr] at hcl ht hent; subst hcl; subst ht; subst hent; rfl
        have hv := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hsp.2.2.2.1
          (a₁ := ⟨r, hrL⟩) (a₂ := ⟨2 * sys.treeSize τ + 1, hlastL⟩) heq1)
        dsimp only at hv; omega
  · have hL_map : L = (List.range (2 * sys.treeSize τ + 2)).map
        (fun r => sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩) := by
      refine List.ext_getElem (by change (sys.rootTour τ).length = _; simp [hL_len]; omega)
        fun i h1 h2 => ?_
      rw [List.getElem_map, List.getElem_range]
      exact (sys.eulerNext_iterate_rootTour τ i h1).symm
    have hent_all : ((List.range (2 * sys.treeSize τ + 2)).filter
        fun r => (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).entering).length = sys.treeSize τ + 1 := by
      have h1 : (L.filter fun e => e.entering).length = (sys.subtreeSet ⟨none, τ⟩).card :=
        hsp.2.2.2.2.2.2.2.2.2
      rw [hL_map, List.filter_map, List.length_map] at h1
      have hpos : 0 < (sys.subtreeSet ⟨none, τ⟩).card :=
        Finset.card_pos.mpr ⟨_, sys.self_mem_subtreeSet ⟨none, τ⟩⟩
      change ((List.range (2 * sys.treeSize τ + 2)).filter
        fun r => (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).entering).length =
        (sys.subtreeSet ⟨none, τ⟩).card at h1
      have hts : sys.treeSize τ = (sys.subtreeSet ⟨none, τ⟩).card - 1 := rfl
      omega
    have hsplit : List.range (2 * sys.treeSize τ + 2) =
        List.range (2 * sys.treeSize τ + 1) ++ [2 * sys.treeSize τ + 1] := List.range_succ
    rw [hsplit, List.filter_append, List.length_append] at hent_all
    have hlast_f : ([2 * sys.treeSize τ + 1].filter
        fun r => (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).entering).length = 0 := by
      rw [List.filter_cons, sys.eulerNext_iterate_rootTour τ (2 * sys.treeSize τ + 1) (by omega),
        hlast]
      simp
    rw [hlast_f, Nat.add_zero] at hent_all
    have hsplit0 : List.range (2 * sys.treeSize τ + 1) =
        0 :: (List.range (2 * sys.treeSize τ)).map (· + 1) := List.range_succ_eq_map
    rw [hsplit0, List.filter_cons] at hent_all ⊢
    simp only [Function.iterate_zero_apply, ↓reduceIte, List.length_cons, Nat.lt_irrefl, false_and,
      decide_false, Bool.false_eq_true] at hent_all ⊢
    have hcongr : ((List.range (2 * sys.treeSize τ)).map (· + 1)).filter
        (fun r => decide (0 < r ∧ (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).entering = true)) =
        ((List.range (2 * sys.treeSize τ)).map (· + 1)).filter
          (fun r => (sys.eulerNext^[r] ⟨⟨none, τ⟩, true⟩).entering) := by
      refine List.filter_congr fun r hr => ?_
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
      simp
    rw [hcongr]; omega

private theorem packRadix_eq_sum {k : ℕ} (B : ℕ) (v : Fin k → ℕ) :
    packRadix B v = ∑ i : Fin k, v i * B ^ i.val := by
  induction k with
  | zero => simp [packRadix]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [packRadix, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ',
      ih (fun j => v j.succ), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Single-action mixed-radix transition body shared by `evalBranchClamped` and its low-space
`ComputableInSpace` lowerings. -/
@[expose] def evalBranchAct {k cardS : ℕ} (n W B3 c outSt catPosP1 inPos : ℕ)
    (cPos cTape : Fin k → ℕ) (catSym : Option Bool) (act : Action (k + 1) Bool (Fin cardS)) :
    Option (ℕ × Bool) :=
  let okPos : Bool :=
    (List.finRange k).all fun i =>
      match (act.workTapes i.castSucc).2 with
      | .neg => decide (0 < cPos i)
      | .zero => decide (cPos i < W)
      | .pos => decide (cPos i + 1 < W)
  let catOkMove : Bool :=
    match (act.workTapes (Fin.last k)).2 with
    | .neg => decide (0 < catPosP1)
    | .zero => decide (catPosP1 < c + 2)
    | .pos => decide (catPosP1 + 1 < c + 2)
  let inCat : Bool := decide (1 ≤ catPosP1 ∧ catPosP1 ≤ c)
  let catW := (act.workTapes (Fin.last k)).1
  let okCat : Bool :=
    catOkMove &&
    if inCat then
      match catW with | none => true | some (some _) => true | some none => false
    else
      match catW with | none => true | some none => true | some (some _) => false
  if okPos && okCat then
    let cPos' : Fin k → ℕ := fun i =>
      match (act.workTapes i.castSucc).2 with
      | .neg => cPos i - 1 | .zero => cPos i | .pos => cPos i + 1
    let cTape' : Fin k → ℕ := fun i =>
      let p3 := 3 ^ min (min (cPos i) W) B3.size
      let oldD := (cTape i / p3) % 3
      let newD := match (act.workTapes i.castSucc).1 with
        | none => oldD
        | some none => 0
        | some (some false) => 1
        | some (some true) => 2
      cTape i + newD * p3 - oldD * p3
    let stCode' : ℕ := match act.state with | none => 0 | some q' => q'.val + 1
    let inPos' : ℕ := match act.inputTape with
      | .neg => inPos - 1 | .zero => inPos | .pos => min (n + 1) (inPos + 1)
    let catPosP1' : ℕ := match (act.workTapes (Fin.last k)).2 with
      | .neg => catPosP1 - 1 | .zero => catPosP1 | .pos => catPosP1 + 1
    let outSt' : ℕ := match act.output with
      | none => outSt
      | some true => if outSt = 0 then 1 else 2
      | some false => 2
    let fl : Bool := if inCat then
      match catW, catSym with
      | some (some b'), some b0 => b' != b0
      | _, _ => false
      else false
    some (outSt' + 3 * (catPosP1' + (c + 2) * (inPos' + (n + 2) *
      (stCode' + (cardS + 1) * ((∑ i : Fin k, cPos' i * W ^ i.val) +
        W ^ k * (∑ i : Fin k, cTape' i * B3 ^ i.val))))), fl)
  else none

/-- Clamped mixed-radix transition evaluator for `ntmCatSys` / `ntmBranchEdge`: clamps
`3 ^ min (cPos i) W` by `B3.size` and guards `b < maxDeg` so low-space bounds hold unconditionally
for arbitrary `B3`, while agreeing with `ntmCatSys_step_spec` whenever `B3 = 3 ^ W` and
`b < maxDeg`. -/
@[expose] def evalBranchClamped {k cardS : ℕ} (maxDeg : ℕ)
    (branchAct : Fin cardS → Option Bool → (Fin k → Option Bool) → Option Bool → ℕ →
      Option (Action (k + 1) Bool (Fin cardS)))
    (n W B3 c u : ℕ) (inSym catSym : Option Bool) (b : ℕ) : Option (ℕ × Bool) :=
  let outSt := uOutSt u
  let catPosP1 := uCatPosP1 c u
  let inPos := uInPos n c u
  let stCode := uStateCode cardS n c u
  let posPack := uCleanPosPack cardS n W c k u
  let tapePack := uCleanTapePack cardS n W c k u
  if hst : 1 ≤ stCode ∧ stCode ≤ cardS ∧ b < maxDeg then
    let q : Fin cardS := ⟨stCode - 1, by omega⟩
    let cPos : Fin k → ℕ := fun i => (posPack / W ^ i.val) % W
    let cTape : Fin k → ℕ := fun i => (tapePack / B3 ^ i.val) % B3
    let workSyms : Fin k → Option Bool := fun i =>
      let d := (cTape i / 3 ^ min (min (cPos i) W) B3.size) % 3
      if d = 0 then none else if d = 1 then some false else some true
    (branchAct q inSym workSyms catSym b).bind
      (evalBranchAct n W B3 c outSt catPosP1 inPos cPos cTape catSym)
  else none

private theorem le_size_three_pow (W : ℕ) : W ≤ (3 ^ W).size := by
  have h1 : 2 ^ W ≤ 3 ^ W := Nat.pow_le_pow_left (by decide) W
  by_contra hlt
  have hle : (3 ^ W).size ≤ W := by omega
  have h2 : 3 ^ W < 2 ^ (3 ^ W).size := Nat.lt_size_self (3 ^ W)
  have h3 : 2 ^ (3 ^ W).size ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hle
  omega

/-- Clamped-evaluator variant of `ntmCatSys_step_spec`, expressing `ntmCatSys.nextClean` and
`ntmBranchEdge` directly in terms of `evalBranchClamped`. -/
theorem ntmCatSys_step_spec_clamped {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) :
    ∃ (maxDeg q0Code : ℕ)
      (branchAct : Fin (Fintype.card State) → Option Bool → (Fin k → Option Bool) →
        Option Bool → ℕ → Option (Action (k + 1) Bool (Fin (Fintype.card State)))),
      1 ≤ maxDeg ∧ q0Code < Fintype.card State ∧
      (∀ (n s c : ℕ),
        initCleanCode ntm n s c =
          3 * (1 + (c + 2) * (1 + (n + 2) *
            ((q0Code + 1) + (Fintype.card State + 1) *
              ∑ i : Fin k, s * (2 * s + 1) ^ i.val)))) ∧
      (∀ (n c u : ℕ),
        isAcceptingCode (Fintype.card State) n c u =
          decide (uStateCode (Fintype.card State) n c u = 0 ∧ uOutSt u = 1)) ∧
      (∀ (w : List Bool) (s c : ℕ),
        let cardS := Fintype.card State
        let W := 2 * s + 1
        let B3 := 3 ^ W
        let M := cleanCount k cardS w.length W B3 c
        (∀ u : Fin M,
          (ntmCatSys ntm w s c).isHalted u = decide (uStateCode cardS w.length c u.val = 0)) ∧
        (∀ u : Fin M,
          (ntmCatSys ntm w s c).catPos u =
            let cp := uCatPosP1 c u.val
            if 1 ≤ cp ∧ cp ≤ c then cp - 1 else c) ∧
        (∀ (u : Fin M) (catSym : Option Bool),
          (ntmCatSys ntm w s c).nextClean u catSym =
            let ip := uInPos w.length c u.val
            let inSym := if h : 1 ≤ ip ∧ ip ≤ w.length then some (w[ip - 1]'(by omega)) else none
            match evalBranchClamped maxDeg branchAct w.length W B3 c u.val inSym catSym 0 with
            | none => none
            | some (u', fl) => if h' : u' < M then some (⟨u', h'⟩, fl) else none) ∧
        (∀ v₁ v₂ : Fin M × (Fin c → Bool),
          ntmBranchEdge ntm w s c v₁ v₂ =
            let ip := uInPos w.length c v₁.1.val
            let inSym := if h : 1 ≤ ip ∧ ip ≤ w.length then some (w[ip - 1]'(by omega)) else none
            let cp := uCatPosP1 c v₁.1.val
            let catSym := if h : 1 ≤ cp ∧ cp ≤ c then some (v₁.2 ⟨cp - 1, by omega⟩) else none
            (List.range maxDeg).any fun b =>
              match evalBranchClamped maxDeg branchAct w.length W B3 c v₁.1.val inSym catSym b with
              | none => false
              | some (u', fl) =>
                decide (u' = v₂.1.val) &&
                decide (condFlipAt v₁.2 (if 1 ≤ cp ∧ cp ≤ c then cp - 1 else c) fl = v₂.2))) := by
  let eS := Fintype.equivFin State
  refine ⟨ntmMaxDeg ntm, (eS ntm.q₀).val, fun q inSym wSym cSym b =>
    (ntmBranchAct ntm q inSym wSym cSym b).map fun act =>
      { act with state := act.state.map eS }, le_max_left _ _, (eS ntm.q₀).isLt, ?_, ?_, ?_⟩
  · intro n s c
    simp only [initCleanCode, packClean, packRadix_eq_sum, zero_mul, Finset.sum_const_zero,
      mul_zero, add_zero, zero_add]; rfl
  · intro n c u; rfl
  · intro w s c cardS W B3 M
    have hmin : ∀ x : ℕ, min (min x W) B3.size = min x W := fun x =>
      Nat.min_eq_left ((Nat.min_le_right x W).trans (le_size_three_pow W))
    have heval : ∀ u inSym catSym b, b < ntmMaxDeg ntm →
        ntmStepCode ntm w.length W B3 c W u inSym catSym b =
          evalBranchClamped (ntmMaxDeg ntm) (fun q inS wS cS b =>
            (ntmBranchAct ntm q inS wS cS b).map fun act =>
              { act with state := act.state.map eS }) w.length W B3 c u inSym catSym b := by
      intro u inSym catSym b hb
      unfold ntmStepCode evalBranchClamped evalBranchAct
      simp only [hb, and_true, hmin]
      by_cases hst : 1 ≤ uStateCode cardS w.length c u ∧ uStateCode cardS w.length c u ≤ cardS
      · rw [dite_eq_left_of_eq_true (eq_true hst), dite_eq_left_of_eq_true (eq_true hst)]
        have hnat3 : ∀ d : ℕ, natToOptBool d =
            if d = 0 then none else if d = 1 then some false else some true := fun d => by
          rcases d with _ | _ | _ <;> rfl
        have hws : (fun i : Fin k => natToOptBool (((uCleanTapePack cardS w.length W c k u /
            B3 ^ i.val) % B3 / 3 ^ min ((uCleanPosPack cardS w.length W c k u / W ^ i.val) % W) W) %
            3)) = (fun i : Fin k => let d := ((uCleanTapePack cardS w.length W c k u / B3 ^ i.val) %
              B3 / 3 ^ min ((uCleanPosPack cardS w.length W c k u / W ^ i.val) % W) W) % 3;
              if d = 0 then none else if d = 1 then some false else some true) :=
          funext fun i => hnat3 _
        cases hba : ntmBranchAct ntm ⟨uStateCode cardS w.length c u - 1, by omega⟩
            inSym (fun i : Fin k => natToOptBool (((uCleanTapePack cardS w.length
              W c k u / B3 ^ i.val) % B3 /
              3 ^ min ((uCleanPosPack cardS w.length W c k u / W ^ i.val) % W) W) % 3))
            catSym b with
        | none =>
          rw [← hws, hba]; rfl
        | some act =>
          rw [← hws, hba]; simp only [Option.map_some, Option.bind_some]
          set cp := uCatPosP1 c u
          set ip := uInPos w.length c u
          set cPos : Fin k → ℕ :=
            fun i => (uCleanPosPack cardS w.length W c k u / W ^ i.val) % W
          set cTape : Fin k → ℕ :=
            fun i => (uCleanTapePack cardS w.length W c k u / B3 ^ i.val) % B3
          have hsign_isSome : ∀ (bd p : ℕ) (d : SignType),
              (signMoveNat bd p d).isSome = match d with
                | .neg => decide (0 < p) | .zero => decide (p < bd) | .pos => decide (p + 1 < bd) :=
            fun bd p d => by cases d <;> simp only [signMoveNat] <;> split_ifs <;> simp_all
          have hsign_getD : ∀ (bd p : ℕ) (d : SignType),
              (signMoveNat bd p d).isSome = true →
              (signMoveNat bd p d).getD 0 = match d with
                | .neg => p - 1 | .zero => p | .pos => p + 1 :=
            fun bd p d h => by
              cases d <;> simp only [signMoveNat] at h ⊢ <;> split_ifs at h ⊢ <;> simp_all
          have hokP_eq : ((List.finRange k).all fun i =>
              (signMoveNat W (cPos i) (act.workTapes i.castSucc).2).isSome) =
              ((List.finRange k).all fun i => match (act.workTapes i.castSucc).2 with
                | .neg => decide (0 < cPos i) | .zero => decide (cPos i < W)
                | .pos => decide (cPos i + 1 < W)) := by
            congr 1; funext i; exact hsign_isSome _ _ _
          have hokC_eq : (signMoveNat (c + 2) cp (act.workTapes (Fin.last k)).2).isSome =
              match (act.workTapes (Fin.last k)).2 with
              | .neg => decide (0 < cp) | .zero => decide (cp < c + 2)
              | .pos => decide (cp + 1 < c + 2) := hsign_isSome _ _ _
          set okAll : Bool :=
            ((List.finRange k).all fun i => match (act.workTapes i.castSucc).2 with
              | .neg => decide (0 < cPos i) | .zero => decide (cPos i < W)
              | .pos => decide (cPos i + 1 < W)) &&
            ((match (act.workTapes (Fin.last k)).2 with
              | .neg => decide (0 < cp) | .zero => decide (cp < c + 2)
              | .pos => decide (cp + 1 < c + 2)) &&
              if decide (1 ≤ cp ∧ cp ≤ c) = true then
                match (act.workTapes (Fin.last k)).1 with
                | none => true | some (some _) => true | some none => false
              else
                match (act.workTapes (Fin.last k)).1 with
                | none => true | some none => true | some (some _) => false)
          have hok_lhs : (((List.finRange k).all fun i =>
              (signMoveNat W (cPos i) (act.workTapes i.castSucc).2).isSome) &&
            ((signMoveNat (c + 2) cp (act.workTapes (Fin.last k)).2).isSome &&
              if decide (1 ≤ cp ∧ cp ≤ c) = true then
                match (act.workTapes (Fin.last k)).1 with
                | none => true | some (some _) => true | some none => false
              else
                match (act.workTapes (Fin.last k)).1 with
                | none => true | some none => true | some (some _) => false)) = okAll := by
            rw [hokP_eq, hokC_eq]
          have hok_rhs : (((List.finRange k).all fun i => match (act.workTapes i.castSucc).2 with
              | .neg => decide (0 < (uCleanPosPack cardS w.length W c k u / W ^ i.val) % W)
              | .zero => decide ((uCleanPosPack cardS w.length W c k u / W ^ i.val) % W < W)
              | .pos => decide ((uCleanPosPack cardS w.length W c k u / W ^ i.val) % W + 1 < W)) &&
            ((match (act.workTapes (Fin.last k)).2 with
              | .neg => decide (0 < uCatPosP1 c u)
              | .zero => decide (uCatPosP1 c u < c + 2)
              | .pos => decide (uCatPosP1 c u + 1 < c + 2)) &&
              if decide (1 ≤ uCatPosP1 c u ∧ uCatPosP1 c u ≤ c) = true then
                match (act.workTapes (Fin.last k)).1 with
                | none => true | some (some _) => true | some none => false
              else
                match (act.workTapes (Fin.last k)).1 with
                | none => true | some none => true | some (some _) => false)) = okAll := rfl
          change (if _ = true then _ else none) = (if _ = true then _ else none)
          rw [hok_lhs]; erw [hok_rhs]
          by_cases hok : okAll = true
          · simp only [hok, ↓reduceIte]
            obtain ⟨hokP, hokC⟩ := (Bool.and_eq_true _ _).mp hok
            have hcat_ok :
                (signMoveNat (c + 2) cp (act.workTapes (Fin.last k)).2).isSome = true := by
              rw [hokC_eq]; exact ((Bool.and_eq_true _ _).mp hokC).1
            have hpos_ok : ∀ i : Fin k,
                (signMoveNat W (cPos i) (act.workTapes i.castSucc).2).isSome = true := fun i => by
              rw [hsign_isSome]
              exact (List.all_eq_true.mp hokP) i (List.mem_finRange i)
            congr 1; apply Prod.ext
            · unfold packClean
              rw [packRadix_eq_sum, packRadix_eq_sum]
              have hcp_eq := hsign_getD (c + 2) cp (act.workTapes (Fin.last k)).2 hcat_ok
              have hps_eq : ∀ i : Fin k,
                  (signMoveNat W (cPos i) (act.workTapes i.castSucc).2).getD 0 =
                  match (act.workTapes i.castSucc).2 with
                  | .neg => cPos i - 1 | .zero => cPos i | .pos => cPos i + 1 :=
                fun i => hsign_getD _ _ _ (hpos_ok i)
              refine congrArg₂ (· + ·) (by rcases act.output with _ | _ | _ <;> rfl)
                (congrArg (3 * ·) (congrArg₂ (· + ·)
                  (by rw [hcp_eq]; cases (act.workTapes (Fin.last k)).2 <;> rfl)
                (congrArg ((c + 2) * ·) (congrArg₂ (· + ·)
                  (by cases act.inputTape <;> rfl)
                (congrArg ((w.length + 2) * ·) (congrArg₂ (· + ·)
                  (by cases act.state <;> rfl)
                (congrArg ((cardS + 1) * ·) (congrArg₂ (· + ·)
                  (Finset.sum_congr rfl fun i _ => by
                    rw [hps_eq i]; cases (act.workTapes i.castSucc).2 <;> rfl)
                  (congrArg (W ^ k * ·) (Finset.sum_congr rfl fun i _ => by
                    rcases (act.workTapes i.castSucc).1 with _ | _ | _ | _ <;> rfl))))))))))
            · unfold calcCatFlip
              by_cases hc : decide (1 ≤ cp ∧ cp ≤ c) = true
              · simp only [hc, ↓reduceIte]
                rcases (act.workTapes (Fin.last k)).1 with _ | _ | _ <;> cases catSym <;> rfl
              · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
          · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte]
      · rw [dite_eq_right_of_eq_false (eq_false hst), dite_eq_right_of_eq_false (eq_false hst)]
    have heval' : ∀ u inSym catSym b, b < ntmMaxDeg ntm →
        ntmStepCode ntm w.length (2 * s + 1) (3 ^ (2 * s + 1)) c (2 * s + 1) u inSym catSym b =
          evalBranchClamped (ntmMaxDeg ntm) (fun q inS wS cS b =>
            (ntmBranchAct ntm q inS wS cS b).map fun act =>
              { act with state := act.state.map eS }) w.length (2 * s + 1) (3 ^ (2 * s + 1)) c
            u inSym catSym b := heval
    refine ⟨fun u => rfl, fun u => rfl, fun u catSym => ?_, fun v₁ v₂ => ?_⟩
    · simp only [ntmCatSys]
      rw [heval' _ _ _ 0 (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))]
      rfl
    · simp only [ntmBranchEdge]
      apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
      exact exists_congr fun b => and_congr_right fun hb => by rw [heval' _ _ _ b hb]; rfl

/-- Concrete finite-table arithmetic characterization of `ntmCatSys`, `ntmBranchEdge`,
`initCleanCode`, and `isAcceptingCode` for downstream space-bounded simulation. -/
theorem ntmCatSys_step_spec {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM (k + 1) Bool State) :
    ∃ (maxDeg q0Code : ℕ)
      (branchAct : Fin (Fintype.card State) → Option Bool → (Fin k → Option Bool) →
        Option Bool → ℕ → Option (Action (k + 1) Bool (Fin (Fintype.card State)))),
      1 ≤ maxDeg ∧ q0Code < Fintype.card State ∧
      (∀ (n s c : ℕ),
        initCleanCode ntm n s c =
          3 * (1 + (c + 2) * (1 + (n + 2) *
            ((q0Code + 1) + (Fintype.card State + 1) *
              ∑ i : Fin k, s * (2 * s + 1) ^ i.val)))) ∧
      (∀ (n c u : ℕ),
        isAcceptingCode (Fintype.card State) n c u =
          decide ((u / (3 * (c + 2) * (n + 2))) % (Fintype.card State + 1) = 0 ∧ u % 3 = 1)) ∧
      (∀ (w : List Bool) (s c : ℕ),
        let cardS := Fintype.card State
        let W := 2 * s + 1
        let B3 := 3 ^ W
        let M := cleanCount k cardS w.length W B3 c
        let evalBranch (u : ℕ) (inSym catSym : Option Bool) (b : ℕ) : Option (ℕ × Bool) :=
          let outSt := u % 3
          let catPosP1 := (u / 3) % (c + 2)
          let inPos := (u / (3 * (c + 2))) % (w.length + 2)
          let stCode := (u / (3 * (c + 2) * (w.length + 2))) % (cardS + 1)
          let posPack := (u / (3 * (c + 2) * (w.length + 2) * (cardS + 1))) % W ^ k
          let tapePack := u / (3 * (c + 2) * (w.length + 2) * (cardS + 1) * W ^ k)
          if hst : 1 ≤ stCode ∧ stCode ≤ cardS then
            let q : Fin cardS := ⟨stCode - 1, by omega⟩
            let cPos : Fin k → ℕ := fun i => (posPack / W ^ i.val) % W
            let cTape : Fin k → ℕ := fun i => (tapePack / B3 ^ i.val) % B3
            let workSyms : Fin k → Option Bool := fun i =>
              match (cTape i / 3 ^ min (cPos i) W) % 3 with
              | 0 => none | 1 => some false | _ => some true
            match branchAct q inSym workSyms catSym b with
            | none => none
            | some act =>
              let okPos : Bool :=
                (List.finRange k).all fun i =>
                  match (act.workTapes i.castSucc).2 with
                  | .neg => decide (0 < cPos i)
                  | .zero => decide (cPos i < W)
                  | .pos => decide (cPos i + 1 < W)
              let catOkMove : Bool :=
                match (act.workTapes (Fin.last k)).2 with
                | .neg => decide (0 < catPosP1)
                | .zero => decide (catPosP1 < c + 2)
                | .pos => decide (catPosP1 + 1 < c + 2)
              let inCat : Bool := decide (1 ≤ catPosP1 ∧ catPosP1 ≤ c)
              let catW := (act.workTapes (Fin.last k)).1
              let okCat : Bool :=
                catOkMove &&
                if inCat then
                  match catW with | none => true | some (some _) => true | some none => false
                else
                  match catW with | none => true | some none => true | some (some _) => false
              if okPos && okCat then
                let cPos' : Fin k → ℕ := fun i =>
                  match (act.workTapes i.castSucc).2 with
                  | .neg => cPos i - 1 | .zero => cPos i | .pos => cPos i + 1
                let cTape' : Fin k → ℕ := fun i =>
                  let p3 := 3 ^ min (cPos i) W
                  let oldD := (cTape i / p3) % 3
                  let newD := match (act.workTapes i.castSucc).1 with
                    | none => oldD
                    | some none => 0
                    | some (some false) => 1
                    | some (some true) => 2
                  cTape i + newD * p3 - oldD * p3
                let stCode' : ℕ := match act.state with | none => 0 | some q' => q'.val + 1
                let inPos' : ℕ := match act.inputTape with
                  | .neg => inPos - 1 | .zero => inPos | .pos => min (w.length + 1) (inPos + 1)
                let catPosP1' : ℕ := match (act.workTapes (Fin.last k)).2 with
                  | .neg => catPosP1 - 1 | .zero => catPosP1 | .pos => catPosP1 + 1
                let outSt' : ℕ := match act.output with
                  | none => outSt
                  | some true => if outSt = 0 then 1 else 2
                  | some false => 2
                let fl : Bool := if inCat then
                  match catW, catSym with
                  | some (some b'), some b0 => b' != b0
                  | _, _ => false
                  else false
                some (outSt' + 3 * (catPosP1' + (c + 2) * (inPos' + (w.length + 2) *
                  (stCode' + (cardS + 1) * ((∑ i : Fin k, cPos' i * W ^ i.val) +
                    W ^ k * (∑ i : Fin k, cTape' i * B3 ^ i.val))))), fl)
              else none
          else none
        (∀ u : Fin M,
          (ntmCatSys ntm w s c).isHalted u =
            decide ((u.val / (3 * (c + 2) * (w.length + 2))) % (cardS + 1) = 0)) ∧
        (∀ u : Fin M,
          (ntmCatSys ntm w s c).catPos u =
            let cp := (u.val / 3) % (c + 2)
            if 1 ≤ cp ∧ cp ≤ c then cp - 1 else c) ∧
        (∀ (u : Fin M) (catSym : Option Bool),
          (ntmCatSys ntm w s c).nextClean u catSym =
            let ip := (u.val / (3 * (c + 2))) % (w.length + 2)
            let inSym := if h : 1 ≤ ip ∧ ip ≤ w.length then some (w[ip - 1]'(by omega)) else none
            match evalBranch u.val inSym catSym 0 with
            | none => none
            | some (u', fl) => if h' : u' < M then some (⟨u', h'⟩, fl) else none) ∧
        (∀ v₁ v₂ : Fin M × (Fin c → Bool),
          ntmBranchEdge ntm w s c v₁ v₂ =
            let ip := (v₁.1.val / (3 * (c + 2))) % (w.length + 2)
            let inSym := if h : 1 ≤ ip ∧ ip ≤ w.length then some (w[ip - 1]'(by omega)) else none
            let cp := (v₁.1.val / 3) % (c + 2)
            let catSym := if h : 1 ≤ cp ∧ cp ≤ c then some (v₁.2 ⟨cp - 1, by omega⟩) else none
            (List.range maxDeg).any fun b =>
              match evalBranch v₁.1.val inSym catSym b with
              | none => false
              | some (u', fl) =>
                decide (u' = v₂.1.val) &&
                decide (condFlipAt v₁.2 (if 1 ≤ cp ∧ cp ≤ c then cp - 1 else c) fl = v₂.2))) := by
  obtain ⟨maxDeg, q0Code, branchAct, hdeg, hq0, hinit, hacc, hstep⟩ :=
    ntmCatSys_step_spec_clamped ntm
  refine ⟨maxDeg, q0Code, branchAct, hdeg, hq0, hinit, hacc, ?_⟩
  intro w s c cardS W B3 M evalBranch
  obtain ⟨hHalt, hCatP, hNext, hEdge⟩ := hstep w s c
  have hmin : ∀ x : ℕ, min (min x W) B3.size = min x W := fun x =>
    Nat.min_eq_left ((Nat.min_le_right x W).trans (le_size_three_pow W))
  have heq : ∀ u inSym catSym b, b < maxDeg →
      evalBranchClamped maxDeg branchAct w.length W B3 c u inSym catSym b =
        evalBranch u inSym catSym b := fun u inSym catSym b hb => by
    unfold evalBranchClamped evalBranchAct uOutSt uCatPosP1 uInPos uStateCode uCleanPosPack
      uCleanTapePack
    dsimp only [evalBranch]
    simp only [hb, and_true, hmin]
    by_cases hst : 1 ≤ u / (3 * (c + 2) * (w.length + 2)) % (cardS + 1) ∧
        u / (3 * (c + 2) * (w.length + 2)) % (cardS + 1) ≤ cardS
    · rw [dite_eq_left_of_eq_true (eq_true hst), dite_eq_left_of_eq_true (eq_true hst)]
      cases hba : branchAct ⟨u / (3 * (c + 2) * (w.length + 2)) % (cardS + 1) - 1, by omega⟩
          inSym (fun i : Fin k => let d := ((u / (3 * (c + 2) * (w.length + 2) * (cardS + 1) *
            W ^ k) / B3 ^ i.val) % B3 / 3 ^ min ((u / (3 * (c + 2) * (w.length + 2) *
            (cardS + 1)) % W ^ k / W ^ i.val) % W) W) % 3;
            if d = 0 then none else if d = 1 then some false else some true) catSym b with
      | none =>
        simp only [Option.bind_none]; symm; split
        · rfl
        · rename_i act' hR; exfalso
          have hEq : none = some act' :=
            hba.symm.trans ((congrArg (fun ws => branchAct _ inSym ws catSym b)
              (funext fun i => by rcases (_ % 3) with _ | _ | _ <;> rfl)).trans hR)
          cases hEq
      | some act =>
        simp only [Option.bind_some]; symm; split
        · rename_i hR; exfalso
          have hEq : some act = none :=
            hba.symm.trans ((congrArg (fun ws => branchAct _ inSym ws catSym b)
              (funext fun i => by rcases (_ % 3) with _ | _ | _ <;> rfl)).trans hR)
          cases hEq
        · rename_i act' hR; symm
          have hEq : some act = some act' :=
            hba.symm.trans ((congrArg (fun ws => branchAct _ inSym ws catSym b)
              (funext fun i => by rcases (_ % 3) with _ | _ | _ <;> rfl)).trans hR)
          obtain rfl := Option.some.inj hEq
          refine ite_congr ?_ (fun _ => ?_) (fun _ => rfl)
          · refine congrArg (· = true) (congrArg₂ (· && ·) ?_ (congrArg₂ (· && ·) ?_ ?_))
            · exact congrArg (List.all (List.finRange k))
                (funext fun i => by cases (act.workTapes i.castSucc).2 <;> rfl)
            · cases (act.workTapes (Fin.last k)).2 <;> rfl
            · split_ifs <;> rcases (act.workTapes (Fin.last k)).1 with _ | _ | _ <;> rfl
          · refine congrArg some (Prod.ext ?_ ?_)
            · refine congrArg₂ (· + ·) (by rcases act.output with _ | _ | _ <;> rfl)
                (congrArg (3 * ·) (congrArg₂ (· + ·)
                  (by cases (act.workTapes (Fin.last k)).2 <;> rfl)
                (congrArg ((c + 2) * ·) (congrArg₂ (· + ·)
                  (by cases act.inputTape <;> rfl)
                (congrArg ((w.length + 2) * ·) (congrArg₂ (· + ·)
                  (by cases act.state <;> rfl)
                (congrArg ((cardS + 1) * ·) (congrArg₂ (· + ·)
                  (Finset.sum_congr rfl fun i _ => by cases (act.workTapes i.castSucc).2 <;> rfl)
                  (congrArg (W ^ k * ·) (Finset.sum_congr rfl fun i _ => by
                    rcases (act.workTapes i.castSucc).1 with _ | _ | _ | _ <;> rfl))))))))))
            · split_ifs <;> rcases (act.workTapes (Fin.last k)).1 with _ | _ | _ <;>
                cases catSym <;> rfl
    · rw [dite_eq_right_of_eq_false (eq_false hst), dite_eq_right_of_eq_false (eq_false hst)]
  have heq' : ∀ u inSym catSym b, b < maxDeg →
      evalBranchClamped maxDeg branchAct w.length (2 * s + 1) (3 ^ (2 * s + 1)) c u inSym catSym
        b = evalBranch u inSym catSym b := heq
  refine ⟨hHalt, hCatP, fun u catSym => ?_, fun v₁ v₂ => ?_⟩
  · simp only [hNext u catSym, uInPos]; rw [heq' _ _ _ 0 (by omega)]; rfl
  · simp only [hEdge v₁ v₂, uInPos, uCatPosP1]
    apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
    exact exists_congr fun b => and_congr_right fun hb => by rw [heq' _ _ _ b hb]; rfl

end Cslib.Complexity
