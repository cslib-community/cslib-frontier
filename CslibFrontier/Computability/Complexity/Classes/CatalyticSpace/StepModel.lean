/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Classes.ZPP
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.BranchingProgram.Space
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.RP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Native catalytic space (`CSPACE`, `CL`) and `L ⊆ CL ⊆ ZPP`

Formalizes deterministic catalytic Turing machines directly on `Turing.MultiTapeTM (k + 1) Bool
State` [BuhrmanCleveKouckyLoffSpeelman2014]:

- Tapes `0, …, k - 1` (`Fin.castSucc`) are **clean** work tapes initialized to blank (`none`), with
  head positions confined to `[-s, s]` (`CleanInWindow`).
- Tape `k` (`Fin.last k`) is an **in-place strictly binary catalytic tape** preloaded with an
  arbitrary initial string `τ : List Bool` of length `c` (`catalyticTape τ`, `catalyticInit`).
  During the entire run, cells `0, …, c - 1` stay strictly binary (`some false` or `some true`,
  never `none`), cells outside `[0, c)` remain `none`, and the catalytic head stays in `[-1, c]`
  (`IsBinaryCatalytic`).
- On every input `a` and every initial catalytic string `τ` of length `c a`, the machine must halt
  with output `[decide (a ∈ A)]` and **restore tape `k` identically to `catalyticTape τ`**
  (`DecidesCatalytically`).

Keeping the `c` catalytic cells strictly binary (`2^c` states rather than `3^c`) is essential for
Buhrman–Cleve–Koucký–Loff–Speelman's trajectory-disjointness bound: because the machine is
deterministic and restores `τ` upon halting, the runs from distinct initial catalytic strings `τ`
never merge on `(state, inputPos, workTapes, workTapePos)` (ignoring write-only `output`). Hence
the sum of first-halting times over all `τ ∈ {0, 1}^c` is at most `C_clean · 2^c`, so by Markov's
inequality at least half of all `τ ∈ {0, 1}^c` halt within `< 2 · C_clean` steps. Simulating the
catalytic machine on `encProd enc encBits (a, τ) = delimit (enc a) ++ τ` via an explicit
`(k + 1)`-tape `preloadSimTM` and `Turing.MultiTapeTM.Universal.runBool` proves **`CL ⊆ ZPP`**.

## Main definitions

* `Cslib.Complexity.CatalyticStep.catalyticTape`,
  `Cslib.Complexity.CatalyticStep.catalyticInit`: initial binary catalytic tape
  and preloaded `MultiTapeTM` configuration.
* `Cslib.Complexity.CatalyticStep.CleanInWindow`,
  `Cslib.Complexity.CatalyticStep.IsBinaryCatalytic`: clean workspace and
  in-place strictly binary catalytic invariants.
* `Cslib.Complexity.CatalyticStep.DecidesCatalytically`: catalytic decidability on `MultiTapeTM`.
* `Cslib.Complexity.CatalyticStep.CSPACE`: catalytic space class `CSPACE(s, c)`.
* `Cslib.Complexity.CatalyticStep.CL`: catalytic logarithmic space `CSPACE(O(log n), poly(n))`.

## Main results

* `Cslib.Complexity.CatalyticStep.L_subset_CL`: **`L ⊆ CL`**.
* `Cslib.Complexity.CatalyticStep.compl_mem_CL`,
  `Cslib.Complexity.CatalyticStep.compl_mem_CL_iff`: **`coCL = CL`**.
* `Cslib.Complexity.CatalyticStep.CL_subset_ZPP`: **`CL ⊆ ZPP`**
  [BuhrmanCleveKouckyLoffSpeelman2014].
* `Cslib.Complexity.CatalyticStep.CL_subset_RP`,
  `Cslib.Complexity.CatalyticStep.CL_subset_coRP`,
  `Cslib.Complexity.CatalyticStep.CL_subset_NP_inter_coNP`,
  `Cslib.Complexity.CatalyticStep.CL_subset_BPP`,
  `Cslib.Complexity.CatalyticStep.CL_subset_PPolyOn`,
  `Cslib.Complexity.CatalyticStep.CL_subset_PSPACE`: immediate inclusions
  through `ZPP`.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open Finset

/-! ### Catalytic tape and class definitions -/

/-- A `ℤ`-indexed tape storing `τ : List Bool` on cells `0, …, τ.length - 1` and `none` outside. -/
@[expose] def catalyticTape (τ : List Bool) : ℤ → Option Bool :=
  fun z => if 0 ≤ z then τ[z.toNat]? else none

@[simp] theorem catalyticTape_nil : catalyticTape [] = fun _ => none := by
  funext z
  simp [catalyticTape]

theorem catalyticTape_injective {τ₁ τ₂ : List Bool} (hlen : τ₁.length = τ₂.length)
    (h : catalyticTape τ₁ = catalyticTape τ₂) : τ₁ = τ₂ := by
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have hz := congrFun h (i : ℤ)
  simp only [catalyticTape, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at hz
  exact hz

/-- Initial configuration of a `(k + 1)`-tape machine with `k` blank clean work tapes and tape
`Fin.last k` preloaded with the binary catalytic word `τ`. -/
@[expose] def catalyticInit {k : ℕ} {State : Type*} (tm : MultiTapeTM (k + 1) Bool State)
    (input τ : List Bool) : Cfg (k + 1) Bool State input where
  state := some tm.q₀
  inputPos := 1
  workTapes i := if i = Fin.last k then catalyticTape τ else fun _ => none
  workTapePos _ := 0
  output := []

/-- All `k` clean work-tape heads (`Fin.castSucc`) lie inside the symmetric window `[-s, s]`. -/
@[expose] def CleanInWindow {k : ℕ} {State : Type*} {input : List Bool} (s : ℕ)
    (cfg : Cfg (k + 1) Bool State input) : Prop :=
  ∀ i : Fin k, (cfg.workTapePos i.castSucc).natAbs ≤ s

/-- In-place strictly binary catalytic invariant on `c` cells: head in `[-1, c]`, cells in `[0, c)`
strictly binary (`some false` or `some true`), and cells outside `[0, c)` blank (`none`). -/
@[expose] def IsBinaryCatalytic (c : ℕ) (tape : ℤ → Option Bool) (pos : ℤ) : Prop :=
  -1 ≤ pos ∧ pos ≤ c ∧ ∀ z : ℤ, if 0 ≤ z ∧ z < c then (tape z).isSome else tape z = none

/-- `tm` catalytically decides `A` (under `enc`) in clean space `s` and catalytic space `c`: for
every input `a` and every binary string `τ` of length `c a`, clean heads stay within `[-s a, s a]`,
the catalytic tape stays strictly binary on `[0, c a)` with head in `[-1, c a]`, and `tm` halts
with output `[decide (a ∈ A)]` while restoring tape `Fin.last k` identically to
`catalyticTape τ`. -/
@[expose] def DecidesCatalytically {α : Type} {k : ℕ} {State : Type*}
    (tm : MultiTapeTM (k + 1) Bool State) (enc : α ↪ List Bool) (A : Set α)
    (s c : α → ℕ) : Prop :=
  ∀ (a : α) (τ : List Bool), τ.length = c a →
    (∀ t, CleanInWindow (s a) (tm.step^[t] (catalyticInit tm (enc a) τ))) ∧
    (∀ t, IsBinaryCatalytic (c a)
      ((tm.step^[t] (catalyticInit tm (enc a) τ)).workTapes (Fin.last k))
      ((tm.step^[t] (catalyticInit tm (enc a) τ)).workTapePos (Fin.last k))) ∧
    ∃ T, (tm.step^[T] (catalyticInit tm (enc a) τ)).Halted ∧
      (tm.step^[T] (catalyticInit tm (enc a) τ)).workTapes (Fin.last k) = catalyticTape τ ∧
      (tm.step^[T] (catalyticInit tm (enc a) τ)).output =
        [open scoped Classical in decide (a ∈ A)]

/-- Problems decidable in deterministic catalytic space: clean space `s(|enc a|)` and strictly
binary in-place catalytic space `c(|enc a|)` [BuhrmanCleveKouckyLoffSpeelman2014]. -/
@[expose] def CSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM (k + 1) Bool State),
    DecidesCatalytically tm enc A (fun a => s (enc a).length) (fun a => c (enc a).length)}

/-- **`CL`**: deterministic catalytic logarithmic space, `CSPACE(O(log n), poly(n))`
[BuhrmanCleveKouckyLoffSpeelman2014]. -/
@[expose] def CL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ CSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

/-- Clean space bounds in `CSPACE` are monotone. -/
theorem CSPACE_mono_space {α : Type} {enc : α ↪ List Bool} {s s' c : ℕ → ℕ}
    (hs : ∀ n, s n ≤ s' n) : CSPACE enc s c ⊆ CSPACE enc s' c := by
  rintro A ⟨k, State, hFin, tm, hdec⟩
  refine ⟨k, State, hFin, tm, fun a τ hlen => ?_⟩
  obtain ⟨hclean, hcat, hhalt⟩ := hdec a τ hlen
  exact ⟨fun t i => (hclean t i).trans (hs _), hcat, hhalt⟩

/-! ### `L ⊆ CL` and complement closure `coCL = CL` -/

/-- Append an untouched dummy catalytic tape `Fin.last k` to a `k`-tape machine. -/
private noncomputable def withDummyCatalytic {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) : MultiTapeTM (k + 1) Bool State :=
  MultiTapeTM.ofTr tm.q₀ fun q inp work =>
    let act := tm.tr q inp (fun i => work i.castSucc)
    { inputTape := act.inputTape
      workTapes := Fin.lastCases (none, 0) act.workTapes
      output := act.output
      state := act.state }

private theorem step_withDummyCatalytic {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) (w : List Bool) (t : ℕ) :
    let c := tm.step^[t] (tm.initCfg w)
    let c' := (withDummyCatalytic tm).step^[t] (catalyticInit (withDummyCatalytic tm) w [])
    c'.state = c.state ∧ c'.inputPos = c.inputPos ∧
      (∀ i : Fin k, c'.workTapes i.castSucc = c.workTapes i) ∧
      c'.workTapes (Fin.last k) = (fun _ => none) ∧
      (∀ i : Fin k, c'.workTapePos i.castSucc = c.workTapePos i) ∧
      c'.workTapePos (Fin.last k) = 0 ∧ c'.output = c.output := by
  induction t with
  | zero =>
    refine ⟨rfl, rfl, fun i => ?_, ?_, fun _ => rfl, rfl, rfl⟩
    · simp [catalyticInit, MultiTapeNTM.initCfg]
    · simp [catalyticInit]
  | succ t ih =>
    obtain ⟨hst, hin, hwt, hcat, hwp, hcp, hout⟩ := ih
    simp only [Function.iterate_succ_apply']
    set c := tm.step^[t] (tm.initCfg w)
    set c' := (withDummyCatalytic tm).step^[t] (catalyticInit (withDummyCatalytic tm) w [])
    cases hq : c.state with
    | none =>
      have hq' : c'.state = none := hst.trans hq
      rw [step_of_halt hq, step_of_halt hq']
      exact ⟨hst, hin, hwt, hcat, hwp, hcp, hout⟩
    | some q =>
      have hq' : c'.state = some q := hst.trans hq
      rw [step_of_state hq, step_of_state hq']
      have hinSym : c'.inputSymbol = c.inputSymbol := by
        simp only [Cfg.inputSymbol, hin]
      have hworkSym : (fun i : Fin k => c'.workTapeSymbols i.castSucc) = c.workTapeSymbols := by
        funext i
        simp only [Cfg.workTapeSymbols, hwt i, hwp i]
      dsimp only [withDummyCatalytic]
      rw [tr_ofTr, hinSym, hworkSym]
      dsimp only [Action.apply]
      refine ⟨rfl, by rw [hin], fun i => ?_, ?_, fun i => ?_, ?_, by rw [hout]⟩
      · simp [Fin.lastCases_castSucc, hwt i, hwp i]
      · simp [Fin.lastCases_last, hcat]
      · simp [Fin.lastCases_castSucc, hwp i]
      · simp [Fin.lastCases_last, hcp]

/-- **`L ⊆ CL`**: every deterministic logspace language is decided catalytically with `0`
catalytic bits. -/
theorem L_subset_CL {α : Type} {enc : α ↪ List Bool} : L enc ⊆ CL enc := by
  classical
  rintro A ⟨f, ⟨t, d, k, State, hFin, tm, htm⟩, hA⟩
  refine ⟨d, 0, k, State, hFin, withDummyCatalytic tm, fun a τ hτ => ?_⟩
  have hnil : τ = [] := List.length_eq_zero_iff.mp (by simpa using hτ)
  subst hnil
  obtain ⟨⟨uHalt, hhalt_u, hout_u⟩, _, hspace⟩ := htm a
  refine ⟨fun u i => ?_, fun u => ?_, uHalt, ?_, ?_, ?_⟩
  · have hstep := step_withDummyCatalytic tm (enc a) u
    rw [hstep.2.2.2.2.1 i]
    have hfit := tm.fitsIn_runFrom hspace u
    exact hfit.pos_le i
  · have hstep := step_withDummyCatalytic tm (enc a) u
    rw [hstep.2.2.2.1, hstep.2.2.2.2.2.1]
    refine ⟨by omega, by simp, fun z => ?_⟩
    simp only [Polynomial.eval_zero, Nat.cast_zero,
      show ¬(0 ≤ z ∧ z < (0 : ℤ)) by omega, ↓reduceIte]
  · have hstep := step_withDummyCatalytic tm (enc a) uHalt
    change ((withDummyCatalytic tm).step^[uHalt] _).state = none
    rw [hstep.1]
    exact hhalt_u
  · have hstep := step_withDummyCatalytic tm (enc a) uHalt
    rw [hstep.2.2.2.1, catalyticTape_nil]
  · have hstep := step_withDummyCatalytic tm (enc a) uHalt
    rw [hstep.2.2.2.2.2.2]
    change (tm.runFrom (tm.initCfg (enc a)) uHalt).output = _
    rw [hout_u]
    change [f a] = [decide (a ∈ A)]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact (hA a).symm

/-- Negate every emitted output bit without touching any tape or control state. -/
private noncomputable def negateOutputTM {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) : MultiTapeTM k Bool State :=
  MultiTapeTM.ofTr tm.q₀ fun q inp work =>
    let act := tm.tr q inp work
    { act with output := act.output.map (!·) }

private theorem step_negateOutputTM {k : ℕ} {State : Type*} {w : List Bool}
    (tm : MultiTapeTM k Bool State) (cfg : Cfg k Bool State w) (t : ℕ) :
    let c := tm.step^[t] cfg
    let c' := (negateOutputTM tm).step^[t] { cfg with output := cfg.output.map (!·) }
    c'.state = c.state ∧ c'.inputPos = c.inputPos ∧ c'.workTapes = c.workTapes ∧
      c'.workTapePos = c.workTapePos ∧ c'.output = c.output.map (!·) := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨hst, hin, hwt, hwp, hout⟩ := ih
    simp only [Function.iterate_succ_apply']
    set c := tm.step^[t] cfg
    set c' := (negateOutputTM tm).step^[t] { cfg with output := cfg.output.map (!·) }
    cases hq : c.state with
    | none =>
      have hq' : c'.state = none := hst.trans hq
      rw [step_of_halt hq, step_of_halt hq']
      exact ⟨hst, hin, hwt, hwp, hout⟩
    | some q =>
      have hq' : c'.state = some q := hst.trans hq
      rw [step_of_state hq, step_of_state hq']
      have hinSym : c'.inputSymbol = c.inputSymbol := by
        simp only [Cfg.inputSymbol, hin]
      have hworkSym : c'.workTapeSymbols = c.workTapeSymbols := by
        funext i; simp only [Cfg.workTapeSymbols, hwt, hwp]
      dsimp only [negateOutputTM]
      rw [tr_ofTr, hinSym, hworkSym]
      dsimp only [Action.apply]
      refine ⟨rfl, by rw [hin], by rw [hwt, hwp], by rw [hwp], ?_⟩
      rw [hout, List.map_append]
      cases (tm.tr q c.inputSymbol c.workTapeSymbols).output <;> rfl

/-- **`coCL = CL`**: `CSPACE` is closed under complement. -/
theorem compl_mem_CSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ} {A : Set α}
    (hA : A ∈ CSPACE enc s c) : Aᶜ ∈ CSPACE enc s c := by
  classical
  obtain ⟨k, State, hFin, tm, hdec⟩ := hA
  refine ⟨k, State, hFin, negateOutputTM tm, fun a τ hτ => ?_⟩
  obtain ⟨hclean, hcat, T, hhalt, hrest, hout⟩ := hdec a τ hτ
  have hinit : catalyticInit (negateOutputTM tm) (enc a) τ =
      { catalyticInit tm (enc a) τ with output := (catalyticInit tm (enc a) τ).output.map (!·) } :=
    rfl
  refine ⟨fun t i => ?_, fun t => ?_, T, ?_, ?_, ?_⟩
  · have h := step_negateOutputTM tm (catalyticInit tm (enc a) τ) t
    rw [hinit, h.2.2.2.1]; exact hclean t i
  · have h := step_negateOutputTM tm (catalyticInit tm (enc a) τ) t
    rw [hinit, h.2.2.1, h.2.2.2.1]; exact hcat t
  · have h := step_negateOutputTM tm (catalyticInit tm (enc a) τ) T
    change ((negateOutputTM tm).step^[T] _).state = none
    rw [hinit, h.1]; exact hhalt
  · have h := step_negateOutputTM tm (catalyticInit tm (enc a) τ) T
    rw [hinit, h.2.2.1]; exact hrest
  · have h := step_negateOutputTM tm (catalyticInit tm (enc a) τ) T
    rw [hinit, h.2.2.2.2, hout]
    simp [Set.mem_compl_iff]

/-- **`coCL = CL`**: catalytic logarithmic space is closed under complement. -/
theorem compl_mem_CL {α : Type} {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ CL enc) :
    Aᶜ ∈ CL enc := by
  obtain ⟨d, p, h⟩ := hA
  exact ⟨d, p, compl_mem_CSPACE h⟩

theorem compl_mem_CL_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    Aᶜ ∈ CL enc ↔ A ∈ CL enc :=
  ⟨fun h => compl_compl A ▸ compl_mem_CL h, compl_mem_CL⟩

/-! ### Trajectory-disjointness and Markov runtime bound -/

private theorem cleanTape_eq_none_of_gt {k : ℕ} {State : Type*}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) (s : ℕ)
    (hwin : ∀ t, CleanInWindow s (tm.step^[t] (catalyticInit tm w τ))) :
    ∀ (t : ℕ) (i : Fin k) (z : ℤ), s < z.natAbs →
      (tm.step^[t] (catalyticInit tm w τ)).workTapes i.castSucc z = none
  | 0, i, _, _ => by simp [catalyticInit, Fin.castSucc_ne_last]
  | t + 1, i, z, hz => by
    simp only [Function.iterate_succ_apply']
    cases hq : (tm.step^[t] (catalyticInit tm w τ)).state with
    | none =>
      rw [step_of_halt hq]
      exact cleanTape_eq_none_of_gt tm w τ s hwin t i z hz
    | some q =>
      rw [step_workTapes_of_state hq]
      cases ((tm.tr q _ _).workTapes i.castSucc).1 with
      | none => exact cleanTape_eq_none_of_gt tm w τ s hwin t i z hz
      | some sym =>
        have hpos : ((tm.step^[t] (catalyticInit tm w τ)).workTapePos i.castSucc).natAbs ≤ s :=
          hwin t i
        have hne : z ≠ (tm.step^[t] (catalyticInit tm w τ)).workTapePos i.castSucc := by
          intro heq; subst heq; omega
        dsimp only
        rw [Function.update_of_ne hne]
        exact cleanTape_eq_none_of_gt tm w τ s hwin t i z hz

/-- Steps depend only on `(state, inputPos, workTapes, workTapePos)`, never on write-only
`output`. -/
private theorem step_iterate_core_eq {k : ℕ} {State : Type*} {w : List Bool}
    (tm : MultiTapeTM k Bool State) :
    ∀ (d : ℕ) {c₁ c₂ : Cfg k Bool State w},
      c₁.state = c₂.state → c₁.inputPos = c₂.inputPos →
      c₁.workTapes = c₂.workTapes → c₁.workTapePos = c₂.workTapePos →
      (tm.step^[d] c₁).state = (tm.step^[d] c₂).state ∧
      (tm.step^[d] c₁).inputPos = (tm.step^[d] c₂).inputPos ∧
      (tm.step^[d] c₁).workTapes = (tm.step^[d] c₂).workTapes ∧
      (tm.step^[d] c₁).workTapePos = (tm.step^[d] c₂).workTapePos
  | 0, _, _, hs, hi, ht, hp => ⟨hs, hi, ht, hp⟩
  | d + 1, c₁, c₂, hs, hi, ht, hp => by
    obtain ⟨hs', hi', ht', hp'⟩ := step_iterate_core_eq tm d hs hi ht hp
    simp only [Function.iterate_succ_apply']
    cases hq : (tm.step^[d] c₁).state with
    | none =>
      have hq2 : (tm.step^[d] c₂).state = none := hs'.symm.trans hq
      rw [step_of_halt hq, step_of_halt hq2]
      exact ⟨hs', hi', ht', hp'⟩
    | some q =>
      have hq2 : (tm.step^[d] c₂).state = some q := hs'.symm.trans hq
      rw [step_of_state hq, step_of_state hq2]
      have hin : (tm.step^[d] c₁).inputSymbol = (tm.step^[d] c₂).inputSymbol := by
        simp only [Cfg.inputSymbol, hi']
      have hw : (tm.step^[d] c₁).workTapeSymbols = (tm.step^[d] c₂).workTapeSymbols := by
        funext i; simp only [Cfg.workTapeSymbols, ht', hp']
      rw [hin, hw]
      exact ⟨rfl, by simp [Action.apply, hi'], by simp [Action.apply, ht', hp'],
        by simp [Action.apply, hp']⟩

private theorem step_iterate_eq_of_halted {k : ℕ} {State : Type*} {w : List Bool}
    (tm : MultiTapeTM k Bool State) {cfg : Cfg k Bool State w} {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (hh : (tm.step^[t₁] cfg).state = none) :
    tm.step^[t₂] cfg = tm.step^[t₁] cfg := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega), step_of_halt hh]

private abbrev CleanCode (k : ℕ) (State : Type) (n s c : ℕ) : Type :=
  Option State × Fin (n + 2) × (Fin k → Fin (2 * s + 1)) ×
    (Fin k → Fin (2 * s + 1) → Option Bool) × Fin (c + 2)

private def cleanCard (k cardState n s c : ℕ) : ℕ :=
  (cardState + 1) * (n + 2) * (2 * s + 1) ^ k * 3 ^ (k * (2 * s + 1)) * (c + 2)

private theorem card_cleanCode (k : ℕ) (State : Type) [Fintype State] (n s c : ℕ) :
    Fintype.card (CleanCode k State n s c) = cleanCard k (Fintype.card State) n s c := by
  simp only [CleanCode, cleanCard, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Nat.pow_mul]
  ring

/-- **BCKLS trajectory-disjointness + Markov bound**: for any catalytic machine on input `w` with
clean window `s` and binary catalytic length `c`, at least half of all `τ : Fin c → Bool` halt
strictly before `2 * cleanCard k (Fintype.card State) w.length s c` steps. -/
private theorem catalytic_markov_fast_count {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM (k + 1) Bool State) (w : List Bool) (s c : ℕ)
    (hwin : ∀ τ : Fin c → Bool, ∀ t,
      CleanInWindow s (tm.step^[t] (catalyticInit tm w (List.ofFn τ))))
    (hcat : ∀ τ : Fin c → Bool, ∀ t, IsBinaryCatalytic c
      ((tm.step^[t] (catalyticInit tm w (List.ofFn τ))).workTapes (Fin.last k))
      ((tm.step^[t] (catalyticInit tm w (List.ofFn τ))).workTapePos (Fin.last k)))
    (hhalt : ∀ τ : Fin c → Bool, ∃ T,
      (tm.step^[T] (catalyticInit tm w (List.ofFn τ))).Halted ∧
      (tm.step^[T] (catalyticInit tm w (List.ofFn τ))).workTapes (Fin.last k) =
        catalyticTape (List.ofFn τ)) :
    let B := 2 * cleanCard k (Fintype.card State) w.length s c
    2 ^ c ≤ 2 * (Finset.univ.filter fun τ : Fin c → Bool =>
      ∃ T < B, (tm.step^[T] (catalyticInit tm w (List.ofFn τ))).Halted).card := by
  classical
  have hex (τ : Fin c → Bool) :
      ∃ T, (tm.step^[T] (catalyticInit tm w (List.ofFn τ))).Halted :=
    let ⟨T, hT, _⟩ := hhalt τ; ⟨T, hT⟩
  let firstHalt : (Fin c → Bool) → ℕ := fun τ => Nat.find (hex τ)
  have hfirst_spec (τ : Fin c → Bool) :
      (tm.step^[firstHalt τ] (catalyticInit tm w (List.ofFn τ))).Halted :=
    Nat.find_spec (hex τ)
  have hfirst_rest (τ : Fin c → Bool) :
      (tm.step^[firstHalt τ] (catalyticInit tm w (List.ofFn τ))).workTapes (Fin.last k) =
        catalyticTape (List.ofFn τ) := by
    obtain ⟨T, hT, hrest⟩ := hhalt τ
    have hle : firstHalt τ ≤ T := Nat.find_min' (hex τ) hT
    rw [← step_iterate_eq_of_halted tm hle (hfirst_spec τ)]
    exact hrest
  let encode : (Σ τ : Fin c → Bool, Fin (firstHalt τ + 1)) →
      CleanCode k State w.length s c × (Fin c → Bool) := fun ⟨τ, t⟩ =>
    let cfg := tm.step^[t.val] (catalyticInit tm w (List.ofFn τ))
    ((cfg.state,
      cfg.inputPos,
      fun i : Fin k => ⟨(cfg.workTapePos i.castSucc + s).toNat, by
        have h : (cfg.workTapePos i.castSucc).natAbs ≤ s := hwin τ t.val i
        omega⟩,
      fun i : Fin k => fun j : Fin (2 * s + 1) => cfg.workTapes i.castSucc ((j.val : ℤ) - s),
      ⟨(cfg.workTapePos (Fin.last k) + 1).toNat, by
        have h1 : -1 ≤ cfg.workTapePos (Fin.last k) := (hcat τ t.val).1
        have h2 : cfg.workTapePos (Fin.last k) ≤ c := (hcat τ t.val).2.1
        omega⟩),
     fun j : Fin c => (cfg.workTapes (Fin.last k) (j.val : ℤ)).getD false)
  have hinj : Function.Injective encode := by
    rintro ⟨τ₁, t₁⟩ ⟨τ₂, t₂⟩ heq
    simp only [encode, Prod.mk.injEq] at heq
    obtain ⟨⟨hstate, hinPos, hcleanPos, hcleanTape, hcatPos⟩, hcatBits⟩ := heq
    set c₁ := tm.step^[t₁.val] (catalyticInit tm w (List.ofFn τ₁))
    set c₂ := tm.step^[t₂.val] (catalyticInit tm w (List.ofFn τ₂))
    have hwp : c₁.workTapePos = c₂.workTapePos := by
      funext idx
      refine Fin.lastCases ?_ (fun i => ?_) idx
      · have h1 : -1 ≤ c₁.workTapePos (Fin.last k) := (hcat τ₁ t₁.val).1
        have h2 : -1 ≤ c₂.workTapePos (Fin.last k) := (hcat τ₂ t₂.val).1
        have hv : (c₁.workTapePos (Fin.last k) + 1).toNat =
            (c₂.workTapePos (Fin.last k) + 1).toNat := congrArg Fin.val hcatPos
        omega
      · have h1 : (c₁.workTapePos i.castSucc).natAbs ≤ s := hwin τ₁ t₁.val i
        have h2 : (c₂.workTapePos i.castSucc).natAbs ≤ s := hwin τ₂ t₂.val i
        have hv : (c₁.workTapePos i.castSucc + s).toNat =
            (c₂.workTapePos i.castSucc + s).toNat := congrArg (fun f => (f i).val) hcleanPos
        omega
    have hwt : c₁.workTapes = c₂.workTapes := by
      funext idx z
      refine Fin.lastCases ?_ (fun i => ?_) idx
      · have h1 := (hcat τ₁ t₁.val).2.2 z
        have h2 := (hcat τ₂ t₂.val).2.2 z
        by_cases hz : 0 ≤ z ∧ z < c
        · simp only [hz, and_self, ↓reduceIte] at h1 h2
          have hb := congrFun hcatBits ⟨z.toNat, by omega⟩
          have hzcast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz.1
          rw [hzcast] at hb
          cases hv1 : c₁.workTapes (Fin.last k) z <;> cases hv2 : c₂.workTapes (Fin.last k) z
          · rfl
          · exfalso; change (c₁.workTapes (Fin.last k) z).isSome = true at h1
            rw [hv1] at h1; cases h1
          · exfalso; change (c₂.workTapes (Fin.last k) z).isSome = true at h2
            rw [hv2] at h2; cases h2
          · simp only [hv1, hv2, Option.getD_some] at hb; rw [hb]
        · simp only [hz, ↓reduceIte] at h1 h2
          rw [h1, h2]
      · by_cases hz : z.natAbs ≤ s
        · have hj := congrFun (congrFun hcleanTape i) ⟨(z + s).toNat, by omega⟩
          have hzcast : (((z + s).toNat : ℕ) : ℤ) - s = z := by omega
          simpa only [hzcast] using hj
        · rw [cleanTape_eq_none_of_gt tm w (List.ofFn τ₁) s (hwin τ₁) t₁.val i z (by omega),
            cleanTape_eq_none_of_gt tm w (List.ofFn τ₂) s (hwin τ₂) t₂.val i z (by omega)]
    have hd1 : firstHalt τ₂ ≤ t₂.val + (firstHalt τ₁ - t₁.val) := by
      have hcore := step_iterate_core_eq tm (firstHalt τ₁ - t₁.val) hstate hinPos hwt hwp
      have hh1 : (tm.step^[firstHalt τ₁ - t₁.val] c₁).state = none := by
        dsimp only [c₁]
        rw [← Function.iterate_add_apply, show firstHalt τ₁ - t₁.val + t₁.val = firstHalt τ₁ by
          have := t₁.isLt; omega]
        exact hfirst_spec τ₁
      have hh2 : (tm.step^[t₂.val + (firstHalt τ₁ - t₁.val)]
          (catalyticInit tm w (List.ofFn τ₂))).state = none := by
        rw [Nat.add_comm t₂.val _, Function.iterate_add_apply]
        exact hcore.1.symm.trans hh1
      exact Nat.find_min' _ hh2
    have hd2 : firstHalt τ₁ ≤ t₁.val + (firstHalt τ₂ - t₂.val) := by
      have hcore := step_iterate_core_eq tm (firstHalt τ₂ - t₂.val) hstate hinPos hwt hwp
      have hh2 : (tm.step^[firstHalt τ₂ - t₂.val] c₂).state = none := by
        dsimp only [c₂]
        rw [← Function.iterate_add_apply, show firstHalt τ₂ - t₂.val + t₂.val = firstHalt τ₂ by
          have := t₂.isLt; omega]
        exact hfirst_spec τ₂
      have hh1 : (tm.step^[t₁.val + (firstHalt τ₂ - t₂.val)]
          (catalyticInit tm w (List.ofFn τ₁))).state = none := by
        rw [Nat.add_comm t₁.val _, Function.iterate_add_apply]
        exact hcore.1.trans hh2
      exact Nat.find_min' _ hh1
    have hrem : firstHalt τ₁ - t₁.val = firstHalt τ₂ - t₂.val := by
      have := t₁.isLt; have := t₂.isLt; omega
    have hcore_end := step_iterate_core_eq tm (firstHalt τ₁ - t₁.val) hstate hinPos hwt hwp
    have hcat_eq : catalyticTape (List.ofFn τ₁) = catalyticTape (List.ofFn τ₂) := by
      rw [← hfirst_rest τ₁, ← hfirst_rest τ₂]
      have he1 : firstHalt τ₁ - t₁.val + t₁.val = firstHalt τ₁ := by have := t₁.isLt; omega
      have he2 : firstHalt τ₁ - t₁.val + t₂.val = firstHalt τ₂ := by have := t₂.isLt; omega
      have hwt_end := congrFun hcore_end.2.2.1 (Fin.last k)
      dsimp only [c₁, c₂] at hwt_end
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, he1, he2] at hwt_end
      exact hwt_end
    have hlist_eq : List.ofFn τ₁ = List.ofFn τ₂ :=
      catalyticTape_injective (by simp) hcat_eq
    have hτ_eq : τ₁ = τ₂ := by
      funext j
      have := congrArg (fun l => l[j.val]?) hlist_eq
      simpa [List.getElem?_ofFn, j.isLt] using this
    subst hτ_eq
    have ht_eq : t₁.val = t₂.val := by have := t₁.isLt; have := t₂.isLt; omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext ht_eq))
  have hsum_le : ∑ τ : Fin c → Bool, (firstHalt τ + 1) ≤
      cleanCard k (Fintype.card State) w.length s c * 2 ^ c := by
    have hcard := Fintype.card_le_of_injective encode hinj
    rw [Fintype.card_prod, card_cleanCode] at hcard
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hcard
    exact hcard
  set C := cleanCard k (Fintype.card State) w.length s c
  set B := 2 * C
  let slow := Finset.univ.filter fun τ : Fin c → Bool => B ≤ firstHalt τ
  let fast := Finset.univ.filter fun τ : Fin c → Bool => firstHalt τ < B
  have hslow_sum : slow.card * (B + 1) ≤ ∑ τ : Fin c → Bool, (firstHalt τ + 1) := by
    calc slow.card * (B + 1)
        = ∑ _τ ∈ slow, (B + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ τ ∈ slow, (firstHalt τ + 1) := sum_le_sum fun τ hτ => by
          have := (mem_filter.mp hτ).2; omega
      _ ≤ ∑ τ : Fin c → Bool, (firstHalt τ + 1) :=
          sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hslow_le : 2 * slow.card ≤ 2 ^ c := by
    have h1 : slow.card * (2 * C + 1) ≤ C * 2 ^ c := hslow_sum.trans hsum_le
    rcases eq_or_ne C 0 with hC | hC
    · rw [hC] at h1
      have hs0 : slow.card = 0 := by simpa using h1
      rw [hs0]; simp
    · have h2 : C * (2 * slow.card) ≤ C * 2 ^ c := by nlinarith
      exact Nat.le_of_mul_le_mul_left h2 (Nat.pos_of_ne_zero hC)
  have hpart : fast.card + slow.card = 2 ^ c := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin c → Bool))) (fun τ => firstHalt τ < B)
    simp only [not_lt, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    exact h
  have hsub : fast ⊆ Finset.univ.filter fun τ : Fin c → Bool =>
      ∃ T < B, (tm.step^[T] (catalyticInit tm w (List.ofFn τ))).Halted := fun τ hτ => by
    rw [mem_filter] at hτ ⊢
    exact ⟨Finset.mem_univ τ, firstHalt τ, hτ.2, hfirst_spec τ⟩
  have hle_card : fast.card ≤ _ := card_le_card hsub
  omega

/-- Polynomial upper bound on `cleanCard` for log clean space and polynomial catalytic space. -/
private theorem exists_poly_bound_cleanCard (k cardState d : ℕ) (p : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ n : ℕ,
      4 * n + 3 * p.eval n + 6 +
        3 * (2 * cleanCard k cardState n (d * (Nat.log2 n + 1)) (p.eval n)) ≤ Q.eval n := by
  have h3pow (n : ℕ) :
      3 ^ (k * (2 * (d * (Nat.log2 n + 1)) + 1)) ≤
        2 ^ (2 * k * (2 * d + 1)) * (n + 1) ^ (4 * k * d) := by
    have hlog : 2 ^ Nat.log2 n ≤ n + 1 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact (Nat.log2_self_le hn).trans (Nat.le_succ n)
    calc 3 ^ (k * (2 * (d * (Nat.log2 n + 1)) + 1))
        ≤ 4 ^ (k * (2 * (d * (Nat.log2 n + 1)) + 1)) := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (2 * (k * (2 * (d * (Nat.log2 n + 1)) + 1))) := by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul]
      _ = 2 ^ (2 * k * (2 * d + 1)) * (2 ^ Nat.log2 n) ^ (4 * k * d) := by
          rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
      _ ≤ 2 ^ (2 * k * (2 * d + 1)) * (n + 1) ^ (4 * k * d) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog _)
  have h2s (n : ℕ) : 2 * (d * (Nat.log2 n + 1)) + 1 ≤ (2 * d + 1) * (n + 1) := by
    have : Nat.log2 n ≤ n := Nat.log2_le_self n
    nlinarith
  let polyClean : Polynomial ℕ :=
    Polynomial.C ((cardState + 1) * (2 * d + 1) ^ k * 2 ^ (2 * k * (2 * d + 1))) *
      (Polynomial.X + 2) * (Polynomial.X + 1) ^ (k + 4 * k * d) * (p + 2)
  refine ⟨Polynomial.C 4 * Polynomial.X + Polynomial.C 3 * p + Polynomial.C 6 +
    Polynomial.C 6 * polyClean, fun n => ?_⟩
  have hclean_le : cleanCard k cardState n (d * (Nat.log2 n + 1)) (p.eval n) ≤
      polyClean.eval n := by
    simp only [cleanCard, polyClean, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    have hpow1 : (2 * (d * (Nat.log2 n + 1)) + 1) ^ k ≤ (2 * d + 1) ^ k * (n + 1) ^ k := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (h2s n) k
    have hpow2 := h3pow n
    calc (cardState + 1) * (n + 2) * (2 * (d * (Nat.log2 n + 1)) + 1) ^ k *
            3 ^ (k * (2 * (d * (Nat.log2 n + 1)) + 1)) * (p.eval n + 2)
        ≤ (cardState + 1) * (n + 2) * ((2 * d + 1) ^ k * (n + 1) ^ k) *
            (2 ^ (2 * k * (2 * d + 1)) * (n + 1) ^ (4 * k * d)) * (p.eval n + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow1) hpow2)
      _ = (cardState + 1) * (2 * d + 1) ^ k * 2 ^ (2 * k * (2 * d + 1)) * (n + 2) *
            (n + 1) ^ (k + 4 * k * d) * (p.eval n + 2) := by
          rw [pow_add]; ring
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-! ### Explicit `(k + 1)`-tape preloading simulator on `frame w ++ τ` -/

/-- Control states for simulating a catalytic `(k + 1)`-tape machine on `frame w ++ τ`. -/
private inductive PreloadState (State : Type)
  | skipFrameEven
  | skipFrameOdd
  | copyCat
  | rewindCat
  | rewindInput
  | atLeft (q : State)
  | atMid (q : State)
  | atRight (q : State)
  | stepRightCheck (q : State)
  | stepLeft2 (q : State)
  | checkLeft (q : State)

private def preloadStateEquiv (State : Type) : PreloadState State ≃ Fin 5 ⊕ (Fin 6 × State) where
  toFun
    | .skipFrameEven => .inl 0
    | .skipFrameOdd => .inl 1
    | .copyCat => .inl 2
    | .rewindCat => .inl 3
    | .rewindInput => .inl 4
    | .atLeft q => .inr (0, q)
    | .atMid q => .inr (1, q)
    | .atRight q => .inr (2, q)
    | .stepRightCheck q => .inr (3, q)
    | .stepLeft2 q => .inr (4, q)
    | .checkLeft q => .inr (5, q)
  invFun
    | .inl ⟨0, _⟩ => .skipFrameEven
    | .inl ⟨1, _⟩ => .skipFrameOdd
    | .inl ⟨2, _⟩ => .copyCat
    | .inl ⟨3, _⟩ => .rewindCat
    | .inl ⟨4, _⟩ => .rewindInput
    | .inr (⟨0, _⟩, q) => .atLeft q
    | .inr (⟨1, _⟩, q) => .atMid q
    | .inr (⟨2, _⟩, q) => .atRight q
    | .inr (⟨3, _⟩, q) => .stepRightCheck q
    | .inr (⟨4, _⟩, q) => .stepLeft2 q
    | .inr (⟨5, _⟩, q) => .checkLeft q
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with ⟨i, hi⟩ | ⟨⟨i, hi⟩, q⟩
    · interval_cases i <;> rfl
    · interval_cases i <;> rfl

private instance instFintypePreloadState {State : Type} [Fintype State] :
    Fintype (PreloadState State) :=
  Fintype.ofEquiv _ (preloadStateEquiv State).symm

/-- Action that leaves all `k + 1` work tapes untouched, moves input head by `dir`, emits nothing,
and moves to `next`. -/
private def stayAction {k : ℕ} {State : Type} (dir : SignType)
    (next : Option (PreloadState State)) : Action (k + 1) Bool (PreloadState State) where
  inputTape := dir
  workTapes _ := (none, 0)
  output := none
  state := next

/-- Action touching only the catalytic tape `Fin.last k`. -/
private def catAction {k : ℕ} {State : Type} (inDir : SignType)
    (write : Option (Option Bool)) (catDir : SignType)
    (next : Option (PreloadState State)) : Action (k + 1) Bool (PreloadState State) where
  inputTape := inDir
  workTapes := Fin.lastCases (write, catDir) (fun _ => (none, 0))
  output := none
  state := next

/-- Given `tm : MultiTapeTM (k + 1) Bool State`, `preloadSimTM tm` reads `frame w ++ τ`, copies `τ`
onto tape `Fin.last k`, rewinds both heads, and simulates `tm` on `w` (in `≤ 3` steps per step of
`tm`). -/
private noncomputable def preloadSimTM {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) : MultiTapeTM (k + 1) Bool (PreloadState State) :=
  MultiTapeTM.ofTr .skipFrameEven fun s inp work =>
    match s with
    | .skipFrameEven =>
      match inp with
      | some true => stayAction 1 (some .skipFrameOdd)
      | _ => stayAction 1 (some .copyCat)
    | .skipFrameOdd => stayAction 1 (some .skipFrameEven)
    | .copyCat =>
      match inp with
      | some b => catAction 1 (some (some b)) 1 (some .copyCat)
      | none => catAction 0 none (-1) (some .rewindCat)
    | .rewindCat =>
      match work (Fin.last k) with
      | some _ => catAction 0 none (-1) (some .rewindCat)
      | none => catAction (-1) none 1 (some .rewindInput)
    | .rewindInput =>
      match inp with
      | some _ => stayAction (-1) (some .rewindInput)
      | none => stayAction 1 (some (.stepRightCheck tm.q₀))
    | .atLeft q =>
      let act := tm.tr q none work
      match act.state with
      | none => { act with inputTape := 0, state := none }
      | some q' =>
        match act.inputTape with
        | .pos => { act with inputTape := 1, state := some (.stepRightCheck q') }
        | _ => { act with inputTape := 0, state := some (.atLeft q') }
    | .atMid q =>
      let act := tm.tr q inp work
      match act.state with
      | none => { act with inputTape := 0, state := none }
      | some q' =>
        match act.inputTape with
        | .zero => { act with inputTape := 0, state := some (.atMid q') }
        | .pos => { act with inputTape := 1, state := some (.stepRightCheck q') }
        | .neg => { act with inputTape := (-1), state := some (.stepLeft2 q') }
    | .atRight q =>
      let act := tm.tr q none work
      match act.state with
      | none => { act with inputTape := 0, state := none }
      | some q' =>
        match act.inputTape with
        | .neg => { act with inputTape := (-1), state := some (.checkLeft q') }
        | _ => { act with inputTape := 0, state := some (.atRight q') }
    | .stepRightCheck q =>
      match inp with
      | some true => stayAction 1 (some (.atMid q))
      | _ => stayAction 0 (some (.atRight q))
    | .stepLeft2 q => stayAction (-1) (some (.checkLeft q))
    | .checkLeft q =>
      match inp with
      | some _ => stayAction 0 (some (.atMid q))
      | none => stayAction 0 (some (.atLeft q))

/-- Simulation relation between `tm` on `w` and `preloadSimTM tm` on `frame w ++ τ`. -/
private def SimRel {k : ℕ} {State : Type} {w τ : List Bool}
    (cfg : Cfg (k + 1) Bool State w)
    (scfg : Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ)) : Prop :=
  scfg.workTapes = cfg.workTapes ∧
  scfg.workTapePos = cfg.workTapePos ∧
  scfg.output = cfg.output ∧
  match cfg.state with
  | none => scfg.state = none
  | some q =>
    (cfg.inputPos.val = 0 → scfg.state = some (.atLeft q) ∧ scfg.inputPos.val = 0) ∧
    (0 < cfg.inputPos.val ∧ cfg.inputPos.val ≤ w.length →
      scfg.state = some (.atMid q) ∧ scfg.inputPos.val = 2 * cfg.inputPos.val) ∧
    (cfg.inputPos.val = w.length + 1 →
      scfg.state = some (.atRight q) ∧ scfg.inputPos.val = 2 * w.length + 1)

private theorem moveInputPos_pos_val {n : ℕ} {p : Fin (n + 2)} (hp : p.val < n + 1) :
    (moveInputPos p .pos).val = p.val + 1 := by
  have := moveInputPos_pos_of_ne_right p (by omega)
  exact congrArg Fin.val this

private theorem moveInputPos_one_val {n : ℕ} {p : Fin (n + 2)} (hp : p.val < n + 1) :
    (moveInputPos p 1).val = p.val + 1 :=
  moveInputPos_pos_val hp

private theorem moveInputPos_neg_val {n : ℕ} {p : Fin (n + 2)} (hp : 0 < p.val) :
    (moveInputPos p .neg).val = p.val - 1 := by
  have hne : p ≠ 0 := fun h => by
    have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
  exact congrArg Fin.val (moveInputPos_neg_of_ne_left p hne)

private theorem moveInputPos_neg_one_val {n : ℕ} {p : Fin (n + 2)} (hp : 0 < p.val) :
    (moveInputPos p (-1)).val = p.val - 1 :=
  moveInputPos_neg_val hp

private theorem moveInputPos_signZero {n : ℕ} (p : Fin (n + 2)) :
    moveInputPos p .zero = p :=
  moveInputPos_zero p

private theorem update_catalyticTape_take (τ : List Bool) {j : ℕ} (hj : j < τ.length) :
    Function.update (catalyticTape (τ.take j)) (j : ℤ) (some τ[j]) =
      catalyticTape (τ.take (j + 1)) := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz
    simp only [Function.update_self, catalyticTape, Int.natCast_nonneg, ↓reduceIte,
      Int.toNat_natCast, List.getElem?_take_of_lt (Nat.lt_succ_self j),
      List.getElem?_eq_getElem hj]
  · rw [Function.update_of_ne hz]
    simp only [catalyticTape]
    split_ifs with h0
    · by_cases hlt : z.toNat < j
      · rw [List.getElem?_take_of_lt hlt, List.getElem?_take_of_lt (by omega)]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rfl

private theorem preload_skipFrame {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) :
    ∀ (i : ℕ) (hi : i ≤ w.length),
      (preloadSimTM tm).step^[2 * i] ((preloadSimTM tm).initCfg (delimit w ++ τ)) =
        (⟨some .skipFrameEven,
          ⟨2 * i + 1, by rw [List.length_append, length_delimit]; omega⟩,
          fun _ _ => none, fun _ => 0, []⟩ :
          Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ))
  | 0, _ => by
    simp only [Nat.mul_zero, Function.iterate_zero_apply, MultiTapeNTM.initCfg, Cfg.init]
    rfl
  | i + 1, hi => by
    have ih := preload_skipFrame tm w τ i (by omega)
    have hstep_eq :
        (preloadSimTM tm).step^[2 * (i + 1)] ((preloadSimTM tm).initCfg (delimit w ++ τ)) =
          (preloadSimTM tm).step^[(2 * i + 1) + 1] ((preloadSimTM tm).initCfg (delimit w ++ τ)) :=
      congrArg (fun n => (preloadSimTM tm).step^[n] ((preloadSimTM tm).initCfg (delimit w ++ τ)))
        (by omega)
    rw [hstep_eq, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    conv_lhs => arg 1; rw [step_of_state rfl]
    have hlt_y : 2 * i < (delimit w ++ τ).length := by
      rw [List.length_append, length_delimit]; omega
    have hin : (⟨some .skipFrameEven, ⟨2 * i + 1, by omega⟩, fun _ _ => none, fun _ => 0, []⟩ :
        Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ)).inputSymbol = some true := by
      have h1 := inputSymbolInner (cfg := (⟨some .skipFrameEven, ⟨2 * i + 1, by omega⟩,
        fun _ _ => none, fun _ => 0, []⟩ :
        Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ))) (2 * i)
        (by dsimp only; omega) hlt_y
      rw [h1, ← List.getElem?_eq_getElem hlt_y,
        List.getElem?_append_left (by rw [length_delimit]; omega),
        getElem?_delimit_two_mul (by omega)]
    simp only [preloadSimTM, tr_ofTr, hin, stayAction, Action.apply, Option.toList_none,
      List.append_nil, SignType.coe_zero, add_zero]
    rw [step_of_state rfl]
    simp only [tr_ofTr, Action.apply, Option.toList_none, List.append_nil, SignType.coe_zero,
      add_zero]
    ext1
    · rfl
    · apply Fin.ext
      rw [moveInputPos_one_val (by
        rw [moveInputPos_one_val (by dsimp only; rw [List.length_append, length_delimit]; omega)]
        dsimp only; rw [List.length_append, length_delimit]; omega),
        moveInputPos_one_val (by dsimp only; rw [List.length_append, length_delimit]; omega)]
      dsimp only; omega
    · rfl
    · rfl
    · rfl

private theorem preload_copyCat {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) :
    ∀ (j : ℕ) (hj : j ≤ τ.length),
      (preloadSimTM tm).step^[j]
        (⟨some .copyCat,
          ⟨2 * w.length + 2, by rw [List.length_append, length_delimit]; omega⟩,
          fun _ _ => none, fun _ => 0, []⟩ :
          Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ)) =
        ⟨some .copyCat,
          ⟨2 * w.length + 2 + j, by rw [List.length_append, length_delimit]; omega⟩,
          fun idx => if idx = Fin.last k then catalyticTape (τ.take j) else fun _ => none,
          fun idx => if idx = Fin.last k then (j : ℤ) else 0, []⟩
  | 0, _ => by
    simp only [Function.iterate_zero_apply, add_zero, List.take_zero, catalyticTape_nil,
      Nat.cast_zero, ite_self]
  | j + 1, hj => by
    have ih := preload_copyCat tm w τ j (by omega)
    rw [Function.iterate_succ_apply', ih, step_of_state rfl]
    have hlt_y : 2 * w.length + 1 + j < (delimit w ++ τ).length := by
      rw [List.length_append, length_delimit]; omega
    set c0 : Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ) :=
      ⟨some .copyCat, ⟨2 * w.length + 2 + j, by omega⟩,
        fun idx => if idx = Fin.last k then catalyticTape (τ.take j) else fun _ => none,
        fun idx => if idx = Fin.last k then (j : ℤ) else 0, []⟩
    have hin : c0.inputSymbol = some τ[j] := by
      have h1 := inputSymbolInner (cfg := c0) (2 * w.length + 1 + j) (by dsimp only [c0]; omega)
        hlt_y
      rw [h1, ← List.getElem?_eq_getElem hlt_y,
        List.getElem?_append_right (by rw [length_delimit]; omega), length_delimit,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega)]
    change ((((preloadSimTM tm).tr .copyCat c0.inputSymbol c0.workTapeSymbols).apply c0)) = _
    simp only [preloadSimTM, tr_ofTr, hin, catAction, Action.apply, Option.toList_none,
      List.append_nil, c0]
    ext1
    · rfl
    · apply Fin.ext
      rw [moveInputPos_one_val (by dsimp only; rw [List.length_append, length_delimit]; omega)]
      dsimp only; omega
    · funext idx z
      refine Fin.lastCases ?_ (fun i => ?_) idx
      · simp only [Fin.lastCases_last, ↓reduceIte]
        exact congrFun (update_catalyticTape_take τ (by omega)) z
      · simp only [Fin.lastCases_castSucc, Fin.castSucc_ne_last, ↓reduceIte]
    · funext idx
      refine Fin.lastCases ?_ (fun i => ?_) idx
      · simp only [Fin.lastCases_last, ↓reduceIte, SignType.coe_one, Nat.cast_add, Nat.cast_one]
      · simp only [Fin.lastCases_castSucc, Fin.castSucc_ne_last, ↓reduceIte, SignType.coe_zero,
          add_zero]
    · rfl

private theorem preload_rewindCat {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) :
    ∀ (d : ℕ), d ≤ τ.length →
      (preloadSimTM tm).step^[d]
        (⟨some .rewindCat,
          ⟨(delimit w ++ τ).length + 1, Nat.lt_succ_self _⟩,
          fun idx => if idx = Fin.last k then catalyticTape τ else fun _ => none,
          fun idx => if idx = Fin.last k then (τ.length : ℤ) - 1 else 0, []⟩ :
          Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ)) =
        ⟨some .rewindCat,
          ⟨(delimit w ++ τ).length + 1, Nat.lt_succ_self _⟩,
          fun idx => if idx = Fin.last k then catalyticTape τ else fun _ => none,
          fun idx => if idx = Fin.last k then (τ.length : ℤ) - 1 - d else 0, []⟩
  | 0, _ => by simp
  | d + 1, hd => by
    have ih := preload_rewindCat tm w τ d (by omega)
    rw [Function.iterate_succ_apply', ih, step_of_state rfl]
    have hidx : τ.length - 1 - d < τ.length := by omega
    set c0 : Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ) :=
      ⟨some .rewindCat, ⟨(delimit w ++ τ).length + 1, by omega⟩,
        fun idx => if idx = Fin.last k then catalyticTape τ else fun _ => none,
        fun idx => if idx = Fin.last k then (τ.length : ℤ) - 1 - d else 0, []⟩
    have hws : c0.workTapeSymbols (Fin.last k) = some τ[τ.length - 1 - d] := by
      simp only [c0, Cfg.workTapeSymbols, ↓reduceIte, catalyticTape]
      have hnn : 0 ≤ (τ.length : ℤ) - 1 - d := by omega
      have htn : ((τ.length : ℤ) - 1 - d).toNat = τ.length - 1 - d := by omega
      simp only [hnn, ↓reduceIte, htn, List.getElem?_eq_getElem hidx]
    change (((preloadSimTM tm).tr .rewindCat c0.inputSymbol c0.workTapeSymbols).apply c0) = _
    simp only [preloadSimTM, tr_ofTr, hws, catAction, Action.apply, Option.toList_none,
      List.append_nil, moveInputPos_zero, c0]
    ext1
    · rfl
    · rfl
    · funext idx z
      refine Fin.lastCases ?_ (fun i => ?_) idx <;>
        simp [Fin.lastCases_last, Fin.lastCases_castSucc]
    · funext idx
      refine Fin.lastCases ?_ (fun i => ?_) idx
      · simp only [Fin.lastCases_last, ↓reduceIte, SignType.coe_neg, SignType.coe_one,
          Nat.cast_add, Nat.cast_one]
        omega
      · simp only [Fin.lastCases_castSucc, Fin.castSucc_ne_last, ↓reduceIte, SignType.coe_zero,
          add_zero]
    · rfl

private theorem preload_rewindInput {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) :
    ∀ (d : ℕ) (hd : d ≤ (delimit w ++ τ).length),
      (preloadSimTM tm).step^[d]
        (⟨some .rewindInput,
          ⟨(delimit w ++ τ).length, by omega⟩,
          fun idx => if idx = Fin.last k then catalyticTape τ else fun _ => none,
          fun _ => 0, []⟩ :
          Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ)) =
        ⟨some .rewindInput,
          ⟨(delimit w ++ τ).length - d, by omega⟩,
          fun idx => if idx = Fin.last k then catalyticTape τ else fun _ => none,
          fun _ => 0, []⟩
  | 0, _ => by simp
  | d + 1, hd => by
    have ih := preload_rewindInput tm w τ d (by omega)
    rw [Function.iterate_succ_apply', ih, step_of_state rfl]
    have hlt : (delimit w ++ τ).length - d - 1 < (delimit w ++ τ).length := by omega
    set c0 : Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ) :=
      ⟨some .rewindInput, ⟨(delimit w ++ τ).length - d, by omega⟩,
        fun idx => if idx = Fin.last k then catalyticTape τ else fun _ => none,
        fun _ => 0, []⟩
    have hin : c0.inputSymbol = some (delimit w ++ τ)[(delimit w ++ τ).length - d - 1] :=
      inputSymbolInner ((delimit w ++ τ).length - d - 1) (by dsimp only [c0]; omega) hlt
    change (((preloadSimTM tm).tr .rewindInput c0.inputSymbol c0.workTapeSymbols).apply c0) = _
    simp only [preloadSimTM, tr_ofTr, hin, stayAction, Action.apply, Option.toList_none,
      List.append_nil, SignType.coe_zero, add_zero, c0]
    ext1
    · rfl
    · apply Fin.ext
      rw [moveInputPos_neg_one_val (by dsimp only; omega)]
      dsimp only; omega
    · rfl
    · rfl
    · rfl

private theorem preload_reaches_init {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) (w τ : List Bool) :
    SimRel (catalyticInit tm w τ)
      ((preloadSimTM tm).step^[4 * w.length + 3 * τ.length + 6]
        ((preloadSimTM tm).initCfg (delimit w ++ τ))) := by
  set y := delimit w ++ τ
  have hylen : y.length = 2 * w.length + 1 + τ.length := by rw [List.length_append, length_delimit]
  have h1 := preload_skipFrame tm w τ w.length le_rfl
  have h1b : (preloadSimTM tm).step^[2 * w.length + 1] ((preloadSimTM tm).initCfg y) =
      ⟨some .copyCat, ⟨2 * w.length + 2, by omega⟩, fun _ _ => none, fun _ => 0, []⟩ := by
    rw [Function.iterate_succ_apply', h1, step_of_state rfl]
    set c1 : Cfg (k + 1) Bool (PreloadState State) y :=
      ⟨some .skipFrameEven, ⟨2 * w.length + 1, by omega⟩, fun _ _ => none, fun _ => 0, []⟩
    have hin : c1.inputSymbol = some false := by
      have ha := inputSymbolInner (cfg := c1) (2 * w.length) (by dsimp only [c1]; omega) (by omega)
      rw [ha, ← List.getElem?_eq_getElem (by omega),
        List.getElem?_append_left (by rw [length_delimit]; omega), getElem?_delimit_two_mul_length]
    change (((preloadSimTM tm).tr .skipFrameEven c1.inputSymbol c1.workTapeSymbols).apply c1) = _
    simp only [preloadSimTM, tr_ofTr, hin, stayAction, Action.apply, Option.toList_none,
      List.append_nil, SignType.coe_zero, add_zero, c1]
    ext1
    · rfl
    · apply Fin.ext; exact moveInputPos_one_val (by dsimp only; omega)
    · rfl
    · rfl
    · rfl
  have h2 := preload_copyCat tm w τ τ.length le_rfl
  have h2b : (preloadSimTM tm).step^[2 * w.length + τ.length + 2] ((preloadSimTM tm).initCfg y) =
      ⟨some .rewindCat, ⟨y.length + 1, by omega⟩,
        fun idx => if idx = Fin.last k then catalyticTape τ else fun _ => none,
        fun idx => if idx = Fin.last k then (τ.length : ℤ) - 1 else 0, []⟩ := by
    rw [show 2 * w.length + τ.length + 2 = (τ.length + (2 * w.length + 1)) + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_add_apply, h1b, h2, step_of_state rfl]
    set c2 : Cfg (k + 1) Bool (PreloadState State) y :=
      ⟨some .copyCat, ⟨2 * w.length + 2 + τ.length, by omega⟩,
        fun idx => if idx = Fin.last k then catalyticTape (τ.take τ.length) else fun _ => none,
        fun idx => if idx = Fin.last k then (τ.length : ℤ) else 0, []⟩
    have hin : c2.inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inr (by dsimp only [c2]; omega))
    change (((preloadSimTM tm).tr .copyCat c2.inputSymbol c2.workTapeSymbols).apply c2) = _
    rw [hin]
    simp only [preloadSimTM, tr_ofTr, catAction, Action.apply, Option.toList_none,
      List.append_nil, moveInputPos_zero, List.take_length, c2]
    ext1
    · rfl
    · apply Fin.ext; dsimp only; omega
    · funext idx z
      refine Fin.lastCases ?_ (fun i => ?_) idx <;>
        simp [Fin.lastCases_last, Fin.lastCases_castSucc]
    · funext idx
      refine Fin.lastCases ?_ (fun i => ?_) idx
      · simp only [Fin.lastCases_last, ↓reduceIte, SignType.coe_neg, SignType.coe_one]; omega
      · simp only [Fin.lastCases_castSucc, Fin.castSucc_ne_last, ↓reduceIte, SignType.coe_zero,
          add_zero]
    · rfl
  have h3 := preload_rewindCat tm w τ τ.length le_rfl
  have h3b : (preloadSimTM tm).step^[2 * w.length + 2 * τ.length + 3]
      ((preloadSimTM tm).initCfg y) =
      ⟨some .rewindInput, ⟨y.length, by omega⟩,
        fun idx => if idx = Fin.last k then catalyticTape τ else fun _ => none,
        fun _ => 0, []⟩ := by
    rw [show 2 * w.length + 2 * τ.length + 3 =
        (τ.length + (2 * w.length + τ.length + 2)) + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_add_apply, h2b, h3, step_of_state rfl]
    set c3 : Cfg (k + 1) Bool (PreloadState State) y :=
      ⟨some .rewindCat, ⟨y.length + 1, by omega⟩,
        fun idx => if idx = Fin.last k then catalyticTape τ else fun _ => none,
        fun idx => if idx = Fin.last k then (τ.length : ℤ) - 1 - τ.length else 0, []⟩
    have hws : c3.workTapeSymbols (Fin.last k) = none := by
      simp [c3, Cfg.workTapeSymbols, catalyticTape]
    change (((preloadSimTM tm).tr .rewindCat c3.inputSymbol c3.workTapeSymbols).apply c3) = _
    simp only [preloadSimTM, tr_ofTr, hws, catAction, Action.apply, Option.toList_none,
      List.append_nil, c3]
    ext1
    · rfl
    · apply Fin.ext; exact moveInputPos_neg_one_val (by dsimp only; omega)
    · funext idx z
      refine Fin.lastCases ?_ (fun i => ?_) idx <;>
        simp [Fin.lastCases_last, Fin.lastCases_castSucc]
    · funext idx
      refine Fin.lastCases ?_ (fun i => ?_) idx
      · simp only [Fin.lastCases_last, ↓reduceIte, SignType.coe_one]; omega
      · simp only [Fin.lastCases_castSucc, Fin.castSucc_ne_last, ↓reduceIte, SignType.coe_zero,
          add_zero]
    · rfl
  have h4 := preload_rewindInput tm w τ y.length le_rfl
  have h4b : (preloadSimTM tm).step^[4 * w.length + 3 * τ.length + 5]
      ((preloadSimTM tm).initCfg y) =
      ⟨some (.stepRightCheck tm.q₀), ⟨1, by omega⟩,
        fun idx => if idx = Fin.last k then catalyticTape τ else fun _ => none,
        fun _ => 0, []⟩ := by
    rw [show 4 * w.length + 3 * τ.length + 5 =
        (y.length + (2 * w.length + 2 * τ.length + 3)) + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_add_apply, h3b, h4, step_of_state rfl]
    set c4 : Cfg (k + 1) Bool (PreloadState State) y :=
      ⟨some .rewindInput, ⟨y.length - y.length, by omega⟩,
        fun idx => if idx = Fin.last k then catalyticTape τ else fun _ => none,
        fun _ => 0, []⟩
    have hin : c4.inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inl (Nat.sub_self _))
    change (((preloadSimTM tm).tr .rewindInput c4.inputSymbol c4.workTapeSymbols).apply c4) = _
    simp only [preloadSimTM, tr_ofTr, hin, stayAction, Action.apply, Option.toList_none,
      List.append_nil, SignType.coe_zero, add_zero, c4]
    ext1
    · rfl
    · apply Fin.ext; rw [moveInputPos_one_val (by dsimp only; omega)]; simp
    · rfl
    · rfl
    · rfl
  rw [show 4 * w.length + 3 * τ.length + 6 = (4 * w.length + 3 * τ.length + 5) + 1 by omega,
    Function.iterate_succ_apply', h4b, step_of_state rfl]
  rcases eq_or_ne w.length 0 with hw0 | hwne
  · have hnil : w = [] := List.length_eq_zero_iff.mp hw0
    subst hnil
    set c5 : Cfg (k + 1) Bool (PreloadState State) y :=
      ⟨some (.stepRightCheck tm.q₀), ⟨1, by omega⟩,
        fun idx => if idx = Fin.last k then catalyticTape τ else fun _ => none,
        fun _ => 0, []⟩
    have hin : c5.inputSymbol = some false := by
      have ha := inputSymbolInner (cfg := c5) 0 rfl (by omega)
      rw [ha, ← List.getElem?_eq_getElem (by omega),
        List.getElem?_append_left (by rw [length_delimit]; omega)]
      exact getElem?_delimit_two_mul_length []
    change SimRel _ (((preloadSimTM tm).tr (.stepRightCheck tm.q₀)
      c5.inputSymbol c5.workTapeSymbols).apply c5)
    simp only [preloadSimTM, tr_ofTr, hin, stayAction, Action.apply, Option.toList_none,
      List.append_nil, SignType.coe_zero, add_zero, moveInputPos_zero, c5]
    refine ⟨rfl, rfl, rfl, fun h => absurd h (by simp [catalyticInit]),
      fun ⟨_, h⟩ => absurd h (by simp [catalyticInit]), fun _ => ⟨rfl, rfl⟩⟩
  · have hwpos : 0 < w.length := Nat.pos_of_ne_zero hwne
    set c5 : Cfg (k + 1) Bool (PreloadState State) y :=
      ⟨some (.stepRightCheck tm.q₀), ⟨1, by omega⟩,
        fun idx => if idx = Fin.last k then catalyticTape τ else fun _ => none,
        fun _ => 0, []⟩
    have hin : c5.inputSymbol = some true := by
      have ha := inputSymbolInner (cfg := c5) 0 rfl (by omega)
      rw [ha, ← List.getElem?_eq_getElem (by omega),
        List.getElem?_append_left (by rw [length_delimit]; omega)]
      exact getElem?_delimit_two_mul hwpos
    change SimRel _ (((preloadSimTM tm).tr (.stepRightCheck tm.q₀)
      c5.inputSymbol c5.workTapeSymbols).apply c5)
    simp only [preloadSimTM, tr_ofTr, hin, stayAction, Action.apply, Option.toList_none,
      List.append_nil, SignType.coe_zero, add_zero, c5]
    refine ⟨rfl, rfl, rfl, fun h => absurd h (by simp [catalyticInit]),
      fun _ => ⟨rfl, ?_⟩, fun h => by
        have h1 : (catalyticInit tm w τ).inputPos.val = 1 := rfl
        omega⟩
    have h1 : (catalyticInit tm w τ).inputPos.val = 1 := rfl
    rw [h1]
    exact moveInputPos_one_val (by dsimp only; omega)

private theorem simRel_stepRightCheck {k : ℕ} {State : Type} {w τ : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State) (q : State)
    (cfg : Cfg (k + 1) Bool State w)
    (scfg : Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ))
    (hwt : scfg.workTapes = cfg.workTapes) (hwp : scfg.workTapePos = cfg.workTapePos)
    (hout : scfg.output = cfg.output) (hst : cfg.state = some q)
    (hsst : scfg.state = some (.stepRightCheck q))
    (i : ℕ) (hi : i ≤ w.length) (hcp : cfg.inputPos.val = i + 1)
    (hsp : scfg.inputPos.val = 2 * i + 1) :
    SimRel cfg ((preloadSimTM tm).step scfg) := by
  have hylen : (delimit w ++ τ).length = 2 * w.length + 1 + τ.length := by
    rw [List.length_append, length_delimit]
  rw [step_of_state hsst]
  dsimp only [SimRel]
  rw [hst]
  by_cases hlt : i < w.length
  · have hin : scfg.inputSymbol = some true := by
      rw [inputSymbolInner (2 * i) (by omega) (by omega), ← List.getElem?_eq_getElem (by omega),
        List.getElem?_append_left (by rw [length_delimit]; omega)]
      exact getElem?_delimit_two_mul hlt
    simp only [preloadSimTM, tr_ofTr, hin, stayAction, Action.apply, Option.toList_none,
      List.append_nil, SignType.coe_zero, add_zero]
    refine ⟨hwt, hwp, hout, fun h => by omega, fun _ => ⟨trivial, ?_⟩, fun h => by omega⟩
    rw [moveInputPos_one_val (by omega)]; omega
  · have heq : i = w.length := by omega
    subst heq
    have hin : scfg.inputSymbol = some false := by
      rw [inputSymbolInner (2 * w.length) (by omega) (by omega),
        ← List.getElem?_eq_getElem (by omega),
        List.getElem?_append_left (by rw [length_delimit]; omega)]
      exact getElem?_delimit_two_mul_length w
    simp only [preloadSimTM, tr_ofTr, hin, stayAction, Action.apply, Option.toList_none,
      List.append_nil, SignType.coe_zero, add_zero, moveInputPos_zero]
    exact ⟨hwt, hwp, hout, fun h => by omega, fun ⟨_, h⟩ => by omega, fun _ => ⟨trivial, hsp⟩⟩

private theorem simRel_checkLeft {k : ℕ} {State : Type} {w τ : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State) (q : State)
    (cfg : Cfg (k + 1) Bool State w)
    (scfg : Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ))
    (hwt : scfg.workTapes = cfg.workTapes) (hwp : scfg.workTapePos = cfg.workTapePos)
    (hout : scfg.output = cfg.output) (hst : cfg.state = some q)
    (hsst : scfg.state = some (.checkLeft q))
    (hcp : cfg.inputPos.val ≤ w.length) (hsp : scfg.inputPos.val = 2 * cfg.inputPos.val) :
    SimRel cfg ((preloadSimTM tm).step scfg) := by
  have hylen : (delimit w ++ τ).length = 2 * w.length + 1 + τ.length := by
    rw [List.length_append, length_delimit]
  rw [step_of_state hsst]
  dsimp only [SimRel]
  rw [hst]
  rcases eq_or_ne cfg.inputPos.val 0 with h0 | hpos
  · have hin : scfg.inputSymbol = none := inputSymbol_eq_none_of_boundary (Or.inl (by omega))
    simp only [preloadSimTM, tr_ofTr, hin, stayAction, Action.apply, Option.toList_none,
      List.append_nil, SignType.coe_zero, add_zero, moveInputPos_zero]
    exact ⟨hwt, hwp, hout, fun _ => ⟨trivial, by omega⟩, fun ⟨h, _⟩ => by omega, fun h => by omega⟩
  · have hlt : 2 * cfg.inputPos.val - 1 < (delimit w ++ τ).length := by omega
    have hin : scfg.inputSymbol = some (delimit w ++ τ)[2 * cfg.inputPos.val - 1] :=
      inputSymbolInner (2 * cfg.inputPos.val - 1) (by omega) hlt
    simp only [preloadSimTM, tr_ofTr, hin, stayAction, Action.apply, Option.toList_none,
      List.append_nil, SignType.coe_zero, add_zero, moveInputPos_zero]
    exact ⟨hwt, hwp, hout, fun h => by omega, fun _ => ⟨trivial, hsp⟩, fun h => by omega⟩

private theorem simRel_step {k : ℕ} {State : Type} {w τ : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State)
    {cfg : Cfg (k + 1) Bool State w}
    {scfg : Cfg (k + 1) Bool (PreloadState State) (delimit w ++ τ)}
    (hrel : SimRel cfg scfg) :
    ∃ d ≤ 3, SimRel (tm.step cfg) ((preloadSimTM tm).step^[d] scfg) := by
  have hylen : (delimit w ++ τ).length = 2 * w.length + 1 + τ.length := by
    rw [List.length_append, length_delimit]
  obtain ⟨hwt, hwp, hout, hst_rel⟩ := hrel
  cases hq : cfg.state with
  | none =>
    rw [hq] at hst_rel
    refine ⟨0, by decide, ?_⟩
    rw [step_of_halt hq]
    exact ⟨hwt, hwp, hout, by rw [hq]; exact hst_rel⟩
  | some q =>
    rw [hq] at hst_rel
    obtain ⟨hL, hM, hR⟩ := hst_rel
    have hws : scfg.workTapeSymbols = cfg.workTapeSymbols := by
      funext i; simp [Cfg.workTapeSymbols, hwt, hwp]
    by_cases hp0 : cfg.inputPos.val = 0
    · obtain ⟨hsst, hsp⟩ := hL hp0
      have hin0 : cfg.inputSymbol = none := inputSymbol_eq_none_of_boundary (Or.inl hp0)
      set act := tm.tr q none cfg.workTapeSymbols with hact_def
      have hcfg_step : tm.step cfg = act.apply cfg := by
        rw [step_of_state hq, hin0]
      cases hnext : act.state with
      | none =>
        refine ⟨1, by decide, ?_⟩
        rw [Function.iterate_one, step_of_state hsst, hcfg_step]
        dsimp only [preloadSimTM]; rw [tr_ofTr, hws]; dsimp only
        rw [← hact_def, hnext]
        simp only [SimRel, Action.apply, hnext, hwt, hwp, hout]
        exact ⟨trivial, trivial, trivial, trivial⟩
      | some q' =>
        cases hdir : act.inputTape with
        | pos =>
          refine ⟨2, by decide, ?_⟩
          rw [Function.iterate_succ_apply', Function.iterate_one, step_of_state hsst]
          dsimp only [preloadSimTM]; rw [tr_ofTr, hws]; dsimp only
          rw [← hact_def, hnext, hdir]; dsimp only
          refine simRel_stepRightCheck tm q' (tm.step cfg) _
            (by rw [hcfg_step]; simp only [Action.apply_workTapes, hwt, hwp])
            (by rw [hcfg_step]; simp only [Action.apply_workTapePos, hwp])
            (by rw [hcfg_step]; simp only [Action.apply_output, hout])
            (by rw [hcfg_step]; exact hnext)
            rfl 0 (Nat.zero_le _)
            (by rw [hcfg_step, Action.apply_inputPos, hdir, moveInputPos_pos_val (by omega), hp0])
            (by rw [Action.apply_inputPos, moveInputPos_one_val (by omega), hsp])
        | zero =>
          refine ⟨1, by decide, ?_⟩
          rw [Function.iterate_one, step_of_state hsst, hcfg_step]
          dsimp only [preloadSimTM]; rw [tr_ofTr, hws]; dsimp only [SimRel, Action.apply]
          rw [← hact_def, hnext, hdir]; dsimp only
          simp only [moveInputPos_zero, moveInputPos_signZero, hwt, hwp, hout]
          exact ⟨trivial, trivial, trivial, fun _ => ⟨trivial, hsp⟩,
            fun ⟨h, _⟩ => by omega, fun h => by omega⟩
        | neg =>
          refine ⟨1, by decide, ?_⟩
          rw [Function.iterate_one, step_of_state hsst, hcfg_step]
          have hmv : moveInputPos cfg.inputPos .neg = 0 := by
            have : cfg.inputPos = 0 := Fin.ext hp0; rw [this]; exact moveInputPos_leftBoundary
          dsimp only [preloadSimTM]; rw [tr_ofTr, hws]; dsimp only [SimRel, Action.apply]
          rw [← hact_def, hnext, hdir]; dsimp only
          simp only [moveInputPos_zero, hmv, Fin.val_zero, hwt, hwp, hout]
          exact ⟨trivial, trivial, trivial, fun _ => ⟨trivial, hsp⟩,
            fun ⟨h, _⟩ => by omega, fun h => by omega⟩
    · by_cases hpmid : cfg.inputPos.val ≤ w.length
      · have hpos : 0 < cfg.inputPos.val := Nat.pos_of_ne_zero hp0
        obtain ⟨hsst, hsp⟩ := hM ⟨hpos, hpmid⟩
        have hlt_w : cfg.inputPos.val - 1 < w.length := by omega
        have hin_eq : scfg.inputSymbol = cfg.inputSymbol := by
          rw [inputSymbolInner (cfg := cfg) (cfg.inputPos.val - 1) (by omega) hlt_w,
            inputSymbolInner (cfg := scfg) (2 * (cfg.inputPos.val - 1) + 1) (by omega) (by omega),
            ← List.getElem?_eq_getElem (by omega),
            List.getElem?_append_left (by rw [length_delimit]; omega),
            getElem?_delimit_two_mul_add_one hlt_w, List.getElem?_eq_getElem hlt_w]
        set act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols with hact_def
        have hcfg_step : tm.step cfg = act.apply cfg := step_of_state hq
        cases hnext : act.state with
        | none =>
          refine ⟨1, by decide, ?_⟩
          rw [Function.iterate_one, step_of_state hsst, hcfg_step]
          dsimp only [preloadSimTM]; rw [tr_ofTr, hin_eq, hws]; dsimp only
          rw [← hact_def, hnext]
          simp only [SimRel, Action.apply, hnext, hwt, hwp, hout]
          exact ⟨trivial, trivial, trivial, trivial⟩
        | some q' =>
          cases hdir : act.inputTape with
          | zero =>
            refine ⟨1, by decide, ?_⟩
            rw [Function.iterate_one, step_of_state hsst, hcfg_step]
            dsimp only [preloadSimTM]; rw [tr_ofTr, hin_eq, hws]; dsimp only [SimRel, Action.apply]
            rw [← hact_def, hnext, hdir]; dsimp only
            simp only [moveInputPos_zero, moveInputPos_signZero, hwt, hwp, hout]
            exact ⟨trivial, trivial, trivial, fun h => by omega,
              fun _ => ⟨trivial, hsp⟩, fun h => by omega⟩
          | pos =>
            refine ⟨2, by decide, ?_⟩
            rw [Function.iterate_succ_apply', Function.iterate_one, step_of_state hsst]
            dsimp only [preloadSimTM]; rw [tr_ofTr, hin_eq, hws]; dsimp only
            rw [← hact_def, hnext, hdir]; dsimp only
            refine simRel_stepRightCheck tm q' (tm.step cfg) _
              (by rw [hcfg_step]; simp only [Action.apply_workTapes, hwt, hwp])
              (by rw [hcfg_step]; simp only [Action.apply_workTapePos, hwp])
              (by rw [hcfg_step]; simp only [Action.apply_output, hout])
              (by rw [hcfg_step]; exact hnext)
              rfl cfg.inputPos.val hpmid
              (by
                rw [hcfg_step, Action.apply_inputPos, hdir]
                exact moveInputPos_pos_val (by omega))
              (by rw [Action.apply_inputPos, moveInputPos_one_val (by omega), hsp])
          | neg =>
            refine ⟨3, by decide, ?_⟩
            rw [show (3 : ℕ) = 2 + 1 by rfl, Function.iterate_succ_apply',
              Function.iterate_succ_apply', Function.iterate_one, step_of_state hsst]
            dsimp only [preloadSimTM]; rw [tr_ofTr, hin_eq, hws]; dsimp only
            rw [← hact_def, hnext, hdir]; dsimp only
            let a2 : Action (k + 1) Bool (PreloadState State) :=
              { inputTape := -1, workTapes := act.workTapes, output := act.output,
                state := some (.stepLeft2 q') }
            have hstep2 := step_of_state (tm := preloadSimTM tm) (cfg := a2.apply scfg)
              (q := .stepLeft2 q') rfl
            change SimRel (tm.step cfg) ((preloadSimTM tm).step ((preloadSimTM tm).step
              (a2.apply scfg)))
            rw [hstep2]
            simp only [preloadSimTM, tr_ofTr, stayAction, Action.apply, Option.toList_none,
              List.append_nil, SignType.coe_zero, add_zero, a2]
            refine simRel_checkLeft tm q' (tm.step cfg) _
              (by rw [hcfg_step]; simp only [Action.apply_workTapes, hwt, hwp])
              (by rw [hcfg_step]; simp only [Action.apply_workTapePos, hwp])
              (by rw [hcfg_step]; simp only [Action.apply_output, hout])
              (by rw [hcfg_step]; exact hnext)
              rfl
              (by rw [hcfg_step, Action.apply_inputPos, hdir, moveInputPos_neg_val hpos]; omega)
              (by
                rw [hcfg_step, Action.apply_inputPos, hdir, moveInputPos_neg_val hpos]
                have hmv1 : (moveInputPos scfg.inputPos (-1)).val = scfg.inputPos.val - 1 :=
                  moveInputPos_neg_one_val (p := scfg.inputPos) (by omega)
                rw [moveInputPos_neg_one_val (p := moveInputPos scfg.inputPos (-1)) (by omega),
                  hmv1, hsp]
                omega)
      · have hpr : cfg.inputPos.val = w.length + 1 := by have := cfg.inputPos.isLt; omega
        obtain ⟨hsst, hsp⟩ := hR hpr
        have hinR : cfg.inputSymbol = none := inputSymbol_eq_none_of_boundary (Or.inr hpr)
        set act := tm.tr q none cfg.workTapeSymbols with hact_def
        have hcfg_step : tm.step cfg = act.apply cfg := by rw [step_of_state hq, hinR]
        cases hnext : act.state with
        | none =>
          refine ⟨1, by decide, ?_⟩
          rw [Function.iterate_one, step_of_state hsst, hcfg_step]
          dsimp only [preloadSimTM]; rw [tr_ofTr, hws]; dsimp only
          rw [← hact_def, hnext]
          simp only [SimRel, Action.apply, hnext, hwt, hwp, hout]
          exact ⟨trivial, trivial, trivial, trivial⟩
        | some q' =>
          cases hdir : act.inputTape with
          | neg =>
            refine ⟨2, by decide, ?_⟩
            rw [Function.iterate_succ_apply', Function.iterate_one, step_of_state hsst]
            dsimp only [preloadSimTM]; rw [tr_ofTr, hws]; dsimp only
            rw [← hact_def, hnext, hdir]; dsimp only
            refine simRel_checkLeft tm q' (tm.step cfg) _
              (by rw [hcfg_step]; simp only [Action.apply_workTapes, hwt, hwp])
              (by rw [hcfg_step]; simp only [Action.apply_workTapePos, hwp])
              (by rw [hcfg_step]; simp only [Action.apply_output, hout])
              (by rw [hcfg_step]; exact hnext)
              rfl
              (by
                rw [hcfg_step, Action.apply_inputPos, hdir, moveInputPos_neg_val (by omega)]
                omega)
              (by
                rw [hcfg_step]
                simp only [Action.apply_inputPos, hdir,
                  moveInputPos_neg_val (p := cfg.inputPos) (by omega),
                  moveInputPos_neg_one_val (p := scfg.inputPos) (by omega)]
                omega)
          | zero =>
            refine ⟨1, by decide, ?_⟩
            rw [Function.iterate_one, step_of_state hsst, hcfg_step]
            dsimp only [preloadSimTM]; rw [tr_ofTr, hws]; dsimp only [SimRel, Action.apply]
            rw [← hact_def, hnext, hdir]; dsimp only
            simp only [moveInputPos_zero, moveInputPos_signZero, hwt, hwp, hout]
            exact ⟨trivial, trivial, trivial, fun h => by omega,
              fun ⟨_, h⟩ => by omega, fun _ => ⟨trivial, hsp⟩⟩
          | pos =>
            refine ⟨1, by decide, ?_⟩
            rw [Function.iterate_one, step_of_state hsst, hcfg_step]
            have hmv : moveInputPos cfg.inputPos .pos = ⟨w.length + 1, by omega⟩ := by
              have : cfg.inputPos = ⟨w.length + 1, by omega⟩ := Fin.ext hpr
              rw [this]; exact moveInputPos_rightBoundary
            dsimp only [preloadSimTM]; rw [tr_ofTr, hws]; dsimp only [SimRel, Action.apply]
            rw [← hact_def, hnext, hdir]; dsimp only
            simp only [moveInputPos_zero, hmv, hwt, hwp, hout]
            exact ⟨trivial, trivial, trivial, fun h => by omega,
              fun ⟨_, h⟩ => by omega, fun _ => ⟨trivial, hsp⟩⟩

private theorem simRel_iterate {k : ℕ} {State : Type} {w τ : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State) :
    ∀ T : ℕ, ∃ D ≤ 3 * T,
      SimRel (tm.step^[T] (catalyticInit tm w τ))
        ((preloadSimTM tm).step^[4 * w.length + 3 * τ.length + 6 + D]
          ((preloadSimTM tm).initCfg (delimit w ++ τ)))
  | 0 => ⟨0, le_rfl, preload_reaches_init tm w τ⟩
  | T + 1 => by
    obtain ⟨D, hD, hrel⟩ := simRel_iterate tm T
    obtain ⟨d, hd, hstep⟩ := simRel_step tm hrel
    refine ⟨D + d, by omega, ?_⟩
    rw [show 4 * w.length + 3 * τ.length + 6 + (D + d) =
        d + (4 * w.length + 3 * τ.length + 6 + D) by omega,
      Function.iterate_add_apply (preloadSimTM tm).step d _,
      Function.iterate_succ_apply' tm.step T]
    exact hstep

private theorem natPoly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-! ### Main theorem: `CL ⊆ ZPP` and corollaries -/

/-- **`CL ⊆ ZPP`** (Buhrman–Cleve–Koucký–Loff–Speelman, STOC 2014): every language
decidable in catalytic logarithmic space is decidable in zero-error probabilistic polynomial time
[BuhrmanCleveKouckyLoffSpeelman2014]. -/
theorem CL_subset_ZPP {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ ZPP enc := by
  classical
  rintro A ⟨d, p, k, State, hFin, tm, hdec⟩
  let _ : Fintype State := Fintype.ofFinite State
  obtain ⟨Q, hQ⟩ := exists_poly_bound_cleanCard k (Fintype.card State) d p
  let sim := preloadSimTM tm
  let eS : PreloadState State ↪ ℕ :=
    (Fintype.equivFin (PreloadState State)).toEmbedding.trans Fin.valEmbedding
  let descSim : Desc := desc eS eBit sim
  let V : α × List Bool → Option Bool := fun x =>
    runBool descSim (encProd enc encBits x) (Q.eval (encProd enc encBits x).length)
  have henc_poly : ComputableInPolyTime (fun x : α × List Bool => encProd enc encBits x)
      (encProd enc encBits) encBits :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  have hlen_poly : ComputableInPolyTime (fun x : α × List Bool => (encProd enc encBits x).length)
      (encProd enc encBits) encUnary :=
    ComputableInLogSpace.bitsLength.computableInPolyTime.comp henc_poly
  have hV_poly : ComputableInPolyTime V (encProd enc encBits) (encSilentOption encBool) := by
    dsimp only [V]
    exact computableInPolyTime_runBool
      (ComputableInPolyTime.const descSim)
      henc_poly
      ((ComputableInPolyTime.unary_eval Q).comp hlen_poly)
  refine ⟨p, V, hV_poly, fun a => ⟨?_, ?_⟩⟩
  · intro r b hb
    set τ := List.ofFn r
    have hτ : τ.length = p.eval (enc a).length := List.length_ofFn
    obtain ⟨_, _, T, hhalt, _, hout⟩ := hdec a τ hτ
    obtain ⟨D, _, hrel⟩ := simRel_iterate tm T (w := enc a) (τ := τ)
    have hsim_halt : (sim.step^[4 * (enc a).length + 3 * τ.length + 6 + D]
        (sim.initCfg (delimit (enc a) ++ τ))).state = none := by
      have := hrel.2.2.2; rw [hhalt] at this; exact this
    have hsim_out : (sim.step^[4 * (enc a).length + 3 * τ.length + 6 + D]
        (sim.initCfg (delimit (enc a) ++ τ))).output = [decide (a ∈ A)] := by
      rw [hrel.2.2.1, hout]
    rw [runBool_eq_some_iff, universal_desc, Prod.mk.injEq, Option.isNone_iff_eq_none] at hb
    obtain ⟨hb_out, hb_halt⟩ := hb
    set tRun := Q.eval (encProd enc encBits (a, τ)).length
    set tEnd := 4 * (enc a).length + 3 * τ.length + 6 + D
    have hcfg_eq : sim.step^[tRun] (sim.initCfg (delimit (enc a) ++ τ)) =
        sim.step^[tEnd] (sim.initCfg (delimit (enc a) ++ τ)) :=
      (le_total tRun tEnd).elim
        (fun h => (step_iterate_eq_of_halted sim h hb_halt).symm)
        (fun h => step_iterate_eq_of_halted sim h hsim_halt)
    have hb_out' :
        (sim.step^[tRun] (sim.initCfg (delimit (enc a) ++ τ))).output.map eBit = [eBit b] := hb_out
    rw [hcfg_eq, hsim_out, List.map_singleton, List.singleton_inj] at hb_out'
    have hbeq : b = decide (a ∈ A) := (eBit.injective hb_out').symm
    rw [hbeq, decide_eq_true_iff]
  · set n := (enc a).length
    set c := p.eval n
    set s := d * (Nat.log2 n + 1)
    have hmarkov := catalytic_markov_fast_count tm (enc a) s c
      (fun r => (hdec a (List.ofFn r) List.length_ofFn).1)
      (fun r => (hdec a (List.ofFn r) List.length_ofFn).2.1)
      (fun r => let ⟨T, hT, hrest, _⟩ := (hdec a (List.ofFn r) List.length_ofFn).2.2
        ⟨T, hT, hrest⟩)
    refine hmarkov.trans (Nat.mul_le_mul_left 2 (card_le_card fun r hr => ?_))
    rw [mem_filter] at hr ⊢
    obtain ⟨_, T, hTlt, hThalt⟩ := hr
    set τ := List.ofFn r
    have hτ : τ.length = c := List.length_ofFn
    obtain ⟨_, _, T₀, hT₀halt, _, hT₀out⟩ := hdec a τ hτ
    have hTout : (tm.step^[T] (catalyticInit tm (enc a) τ)).output = [decide (a ∈ A)] := by
      have heq : tm.step^[T] (catalyticInit tm (enc a) τ) =
          tm.step^[T₀] (catalyticInit tm (enc a) τ) :=
        (le_total T T₀).elim
          (fun h => (step_iterate_eq_of_halted tm h hThalt).symm)
          (fun h => step_iterate_eq_of_halted tm h hT₀halt)
      rw [heq, hT₀out]
    obtain ⟨D, hDle, hrel⟩ := simRel_iterate tm T (w := enc a) (τ := τ)
    set tEnd := 4 * n + 3 * c + 6 + D
    have hsim_halt : (sim.step^[tEnd] (sim.initCfg (delimit (enc a) ++ τ))).state = none := by
      have := hrel.2.2.2; rw [hThalt] at this; simpa only [hτ] using this
    have hsim_out : (sim.step^[tEnd] (sim.initCfg (delimit (enc a) ++ τ))).output =
        [decide (a ∈ A)] := by
      have := hrel.2.2.1; rw [hTout] at this; simpa only [hτ] using this
    have hn_le : n ≤ (encProd enc encBits (a, τ)).length := by
      change n ≤ (delimit (enc a) ++ τ).length
      rw [List.length_append, length_delimit]; omega
    have hbudget : tEnd ≤ Q.eval (encProd enc encBits (a, τ)).length := by
      have hTlt' : T < 2 * cleanCard k (Fintype.card State) n s c := hTlt
      have h1 : tEnd ≤ 4 * n + 3 * c + 6 + 3 * (2 * cleanCard k (Fintype.card State) n s c) := by
        omega
      exact (h1.trans (hQ n)).trans (natPoly_eval_mono Q hn_le)
    refine ⟨Finset.mem_univ r, ?_⟩
    rw [Option.isSome_iff_exists]
    refine ⟨decide (a ∈ A), ?_⟩
    dsimp only [V]
    rw [runBool_eq_some_iff, universal_desc, Prod.mk.injEq, Option.isNone_iff_eq_none]
    change (sim.step^[Q.eval (encProd enc encBits (a, τ)).length]
      (sim.initCfg (delimit (enc a) ++ τ))).output.map eBit = [eBit (decide (a ∈ A))] ∧
      (sim.step^[Q.eval (encProd enc encBits (a, τ)).length]
        (sim.initCfg (delimit (enc a) ++ τ))).state = none
    rw [step_iterate_eq_of_halted sim hbudget hsim_halt, hsim_out, hsim_halt]
    exact ⟨rfl, rfl⟩

/-- **`CL ⊆ RP`**. -/
theorem CL_subset_RP {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ RP enc :=
  CL_subset_ZPP.trans ZPP_subset_RP

/-- **`CL ⊆ coRP`**. -/
theorem CL_subset_coRP {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ coRP enc :=
  CL_subset_ZPP.trans ZPP_subset_coRP

/-- **`CL ⊆ NP ∩ coNP`**. -/
theorem CL_subset_NP_inter_coNP {α : Type} {enc : α ↪ List Bool} :
    CL enc ⊆ NP enc ∩ coNP enc :=
  CL_subset_ZPP.trans ZPP_subset_NP_inter_coNP

/-- **`CL ⊆ BPP`**. -/
theorem CL_subset_BPP {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ BPP enc :=
  CL_subset_RP.trans RP_subset_BPP

/-- **`CL ⊆ P/poly`**. -/
theorem CL_subset_PPolyOn {α : Type} {enc : α ↪ List Bool} :
    CL enc ⊆ Cslib.Circuits.Boolean.PPolyOn enc :=
  fun _ hA => Cslib.Circuits.Boolean.BPP_subset_PPolyOn (CL_subset_BPP hA)

/-- **`CL ⊆ PSPACE`**. -/
theorem CL_subset_PSPACE {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ PSPACE enc :=
  fun _ hA => NP_subset_PSPACE (CL_subset_NP_inter_coNP hA).1

end Cslib.Complexity.CatalyticStep
