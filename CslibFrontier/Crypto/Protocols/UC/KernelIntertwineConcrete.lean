/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete approximate state-kernel intertwining, UC bounds, and sharpness

`CslibFrontier.Crypto.Protocols.UC.KernelIntertwine` proves exact (`0`-error) state-kernel
intertwining over an invariant `Inv`, and
`CslibFrontier.Crypto.Protocols.UC.MachineClosenessConcrete` proves concrete `q * ε` closeness
along a deterministic state projection `rep : M₁.State → M₂.State`. This module unifies and
generalizes both to **heterogeneous-state approximate `δ`-close kernels**
`K : M₁.State → PMF M₂.State` along a preserved invariant `Inv : M₁.State → Prop`:

* **Approximate `δ`-kernel intertwining (`Machine.closeTo_closeEval_runFrom_kernel`,
  `Machine.closeTo_eval_run_kernel`):** if `M₁.init.eval.bind K` is `ε₀`-close to `M₂.init.eval`,
  `Inv` holds on `M₁.init.eval.support` and is preserved by `M₁.handle`, and every `M₁` activation
  followed by `K` is `δ`-close to `K` followed by `M₂` along `Inv`, then every program making at
  most `N` external queries (`ProbOracleComp.IsQueryBounded`) achieves concrete `CloseTo` distance
  `ε₀ + N * δ` (private random samples cost `0`).
* **Concrete `Game.IndistinguishableWithin` and UC emulation transfers:** exact `0`-error kernels
  lift to `Game.IndistinguishableWithin` over arbitrary `{Resource : Type*}` and arbitrary `Within`
  without query bounds (`kernel_exact_indistinguishableWithin`,
  `kernel_ucDummy_exact_indistinguishableWithin`) and to `EmulatesDummyWithin` with `0` error
  (`emulatesDummyWithin_of_kernel_eq`), while approximate `δ`-close kernels lift to
  `kernel_indistinguishableWithin` (`ε₀ κ + q * δ κ`), `kernel_ucDummy_indistinguishableWithin`
  under `ucWithinCalls`, `kernel_ucGame_indistinguishableWithin` under `ucAbsorbBound`, and
  `emulatesDummyWithin_of_kernel_closeTo`.
* **Sharpness separations:** `kernelAmpLeft` (`State := Unit`) and `kernelAmpRight L`
  (`State := Fin (2 ^ L)`) share an exact `0`-close initial kernel `kernelAmpKernel L` and
  `(1 / 2 ^ L)`-close step kernel, yet the `q`-query distinguisher `kernelAmpDist q` attains exact
  advantage `1 - (1 - 1 / 2 ^ L) ^ q` (`advantage_kernelAmp_eq`), refuting sub-linear in `q`
  bounds via `Game.IndistinguishableWithin.not_of_lt`. Two `1`-query separations
  (`advantage_kernelMismatch_eq_one`, `advantage_kernelInitMismatch_eq_one`) show that neither
  initial alignment nor step alignment can be dropped.

## Model and scope

All UC transfers operate in `cslib-frontier`'s statistical, unbounded-local-computation,
call-bounded, static-corruption, pull-only UC port model (#6043, #11047). Machine-level query
bounds use `ProbOracleComp.IsQueryBounded` (charging `1` per external query and `0` per private
sample), while UC environment bounds use `ucWithinCalls` (`OracleComp.IsQueryBounded`, charging `1`
per external query and `1` per private sample) and `EmulatesDummyWithin`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.kernelMachineGame`: concrete `Game` adapter for running a distinguisher
  against a closed machine family.
* `Cslib.Crypto.Protocols.UC.kernelAmpLeft`, `Cslib.Crypto.Protocols.UC.kernelAmpRight`,
  `Cslib.Crypto.Protocols.UC.kernelAmpKernel`, `Cslib.Crypto.Protocols.UC.kernelAmpDist`:
  heterogeneous-state amplification witness and `q`-query distinguisher.
* `Cslib.Crypto.Protocols.UC.kernelMismatchRight`,
  `Cslib.Crypto.Protocols.UC.kernelInitMismatchRight`: `1`-query kernel-mismatch witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.closeTo_closeEval_runFrom_kernel`,
  `Cslib.Crypto.Protocols.UC.Machine.closeTo_eval_run_kernel`: invariant-guarded approximate
  `δ`-kernel intertwining bounds `N * δ` and `ε₀ + N * δ`.
* `Cslib.Crypto.Protocols.UC.kernel_exact_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.kernel_indistinguishableWithin`: exact (`0`-error, arbitrary `Within`)
  and approximate (`ε₀ κ + q * δ κ`) machine `Game.IndistinguishableWithin` transfers.
* `Cslib.Crypto.Protocols.UC.closeTo_closeEval_corruptRouter_kernel`: static-corruption routing
  preserves `δ`-approximate kernel intertwining.
* `Cslib.Crypto.Protocols.UC.kernel_ucDummy_exact_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.kernel_ucDummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.kernel_ucGame_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.emulatesDummyWithin_of_kernel_eq`,
  `Cslib.Crypto.Protocols.UC.emulatesDummyWithin_of_kernel_closeTo`: concrete UC `Game` and
  `EmulatesDummyWithin` kernel transfers.
* `Cslib.Crypto.Protocols.UC.advantage_kernelAmp_eq`,
  `Cslib.Crypto.Protocols.UC.advantage_kernelMismatch_eq_one`,
  `Cslib.Crypto.Protocols.UC.advantage_kernelInitMismatch_eq_one`: exact sharpness separations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework whose
  machines and static-corruption routing this library models. The approximate kernel bounds and
  sharpness witnesses here are original library infrastructure.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Approximate `δ`-kernel intertwining for closed machines -/

namespace Machine

variable {ιE : Type} {E : ιE → Type} {α : Type}

private theorem handler_coin_kernel (M₁ M₂ : Machine OracleSpec.empty E)
    (K : M₁.State → PMF M₂.State) (k : ℕ) (s₁ : M₁.State) :
    (closeEval ((M₁.handler (.inl k)).run s₁)).bind (fun y => (K y.2).map (y.1, ·)) =
      (K s₁).bind fun s₂ => closeEval ((M₂.handler (.inl k)).run s₂) := by
  simp only [closeEval_handler_coin M₁, closeEval_handler_coin M₂, pmf_norm]
  pmf_swap

private theorem runFrom_bind_step (M₁ M₂ : Machine OracleSpec.empty E)
    (Inv : M₁.State → Prop) (K : M₁.State → PMF M₂.State) {δ : ℝ≥0∞}
    (step : ∀ (q : ιE) (s₁ : M₁.State), Inv s₁ →
      CloseTo
        ((closeEval ((M₁.handle q).run s₁)).bind fun y => (K y.2).map (y.1, ·))
        ((K s₁).bind fun s₂ => closeEval ((M₂.handle q).run s₂)) δ)
    (keep : ∀ (q : ιE) (s₁ : M₁.State), Inv s₁ →
      ∀ y ∈ (closeEval ((M₁.handle q).run s₁)).support, Inv y.2)
    (q : ℕ ⊕ ιE) (cont : probOracleSpec E q → ProbOracleComp E α)
    {n : ℕ} (s₁ : M₁.State) (hs : Inv s₁)
    (ih : ∀ a (s₁' : M₁.State), Inv s₁' →
      CloseTo
        ((closeEval (M₁.runFrom (cont a) s₁')).bind fun y => (K y.2).map (y.1, ·))
        ((K s₁').bind fun s₂ => closeEval (M₂.runFrom (cont a) s₂))
        (n * δ)) :
    CloseTo
      ((closeEval (M₁.runFrom (OracleComp.query q >>= cont) s₁)).bind
        fun y => (K y.2).map (y.1, ·))
      ((K s₁).bind fun s₂ => closeEval (M₂.runFrom (OracleComp.query q >>= cont) s₂))
      ((n + Sum.elim (fun _ => 0) (fun _ => 1) q : ℕ) * δ) := by
  simp only [runFrom_bind, runFrom_call, closeEval_bind, PMF.bind_bind]
  rcases q with k | e
  · change CloseTo
      ((closeEval ((M₁.handler (.inl k)).run s₁)).bind fun y =>
        (closeEval (M₁.runFrom (cont y.1) y.2)).bind fun z => (K z.2).map (z.1, ·))
      ((K s₁).bind fun s₂ =>
        (closeEval ((M₂.handler (.inl k)).run s₂)).bind fun y =>
          closeEval (M₂.runFrom (cont y.1) y.2))
      ((n + 0 : ℕ) * δ)
    have hinv : ∀ y ∈ (closeEval ((M₁.handler (.inl k)).run s₁)).support, Inv y.2 := by
      intro y hy
      supp_cases hy [closeEval_handler_coin M₁]
      exact hs
    have h₁ : CloseTo
        ((closeEval ((M₁.handler (.inl k)).run s₁)).bind fun y =>
          (closeEval (M₁.runFrom (cont y.1) y.2)).bind fun z => (K z.2).map (z.1, ·))
        ((closeEval ((M₁.handler (.inl k)).run s₁)).bind fun y =>
          (K y.2).bind fun s₂ => closeEval (M₂.runFrom (cont y.1) s₂))
        (n * δ) :=
      CloseTo.bind_right _ fun y hy => ih y.1 y.2 (hinv y hy)
    have h₂ :
        ((closeEval ((M₁.handler (.inl k)).run s₁)).bind fun y =>
          (K y.2).bind fun s₂ => closeEval (M₂.runFrom (cont y.1) s₂)) =
        ((K s₁).bind fun s₂ =>
          (closeEval ((M₂.handler (.inl k)).run s₂)).bind fun y =>
            closeEval (M₂.runFrom (cont y.1) y.2)) := by
      rw [← PMF.bind_bind]
      have hcomm := congrArg (·.bind fun y => closeEval (M₂.runFrom (cont y.1) y.2))
        (handler_coin_kernel M₁ M₂ K k s₁)
      simpa only [PMF.bind_bind, PMF.bind_map, Function.comp_def] using hcomm
    rw [h₂] at h₁
    simpa only [Nat.add_zero] using h₁
  · change CloseTo
      ((closeEval ((M₁.handle e).run s₁)).bind fun y =>
        (closeEval (M₁.runFrom (cont y.1) y.2)).bind fun z => (K z.2).map (z.1, ·))
      ((K s₁).bind fun s₂ =>
        (closeEval ((M₂.handle e).run s₂)).bind fun y =>
          closeEval (M₂.runFrom (cont y.1) y.2))
      ((n + 1 : ℕ) * δ)
    have h₁ : CloseTo
        ((closeEval ((M₁.handle e).run s₁)).bind fun y =>
          (closeEval (M₁.runFrom (cont y.1) y.2)).bind fun z => (K z.2).map (z.1, ·))
        (((closeEval ((M₁.handle e).run s₁)).bind fun y => (K y.2).map (y.1, ·)).bind
          fun y => closeEval (M₂.runFrom (cont y.1) y.2))
        (n * δ) := by
      simpa only [PMF.bind_bind, PMF.bind_map, Function.comp_def] using
        CloseTo.bind_right (closeEval ((M₁.handle e).run s₁)) fun y hy =>
          ih y.1 y.2 (keep e s₁ hs y hy)
    have h₂ : CloseTo
        (((closeEval ((M₁.handle e).run s₁)).bind fun y => (K y.2).map (y.1, ·)).bind
          fun y => closeEval (M₂.runFrom (cont y.1) y.2))
        ((K s₁).bind fun s₂ =>
          (closeEval ((M₂.handle e).run s₂)).bind fun y =>
            closeEval (M₂.runFrom (cont y.1) y.2))
        δ := by
      have hb := (step e s₁ hs).bind_left fun y => closeEval (M₂.runFrom (cont y.1) y.2)
      rw [← PMF.bind_bind]
      exact hb
    refine (h₁.trans h₂).mono (le_of_eq ?_)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- **Approximate `δ`-kernel intertwining for `Machine.runFrom`.** Let `K` send each state of `M₁`
to a distribution over states of `M₂`, and suppose `Inv : M₁.State → Prop` is preserved by every
activation of `M₁` (`keep`). If on every state `s₁` satisfying `Inv`, running an activation of `M₁`
then sampling from `K` is `δ`-close to sampling `s₂ ← K s₁` then running the activation of `M₂`
(`step`), then for any `N`-query-bounded program `prog` (`ProbOracleComp.IsQueryBounded`), the
same holds for `runFrom prog` within statistical distance `N * δ`. Private random samples of `prog`
incur zero error. -/
theorem closeTo_closeEval_runFrom_kernel (M₁ M₂ : Machine OracleSpec.empty E)
    (Inv : M₁.State → Prop) (K : M₁.State → PMF M₂.State) {δ : ℝ≥0∞}
    (step : ∀ (q : ιE) (s₁ : M₁.State), Inv s₁ →
      CloseTo
        ((closeEval ((M₁.handle q).run s₁)).bind fun y => (K y.2).map (y.1, ·))
        ((K s₁).bind fun s₂ => closeEval ((M₂.handle q).run s₂)) δ)
    (keep : ∀ (q : ιE) (s₁ : M₁.State), Inv s₁ →
      ∀ y ∈ (closeEval ((M₁.handle q).run s₁)).support, Inv y.2)
    {prog : ProbOracleComp E α} {N : ℕ} (hN : prog.IsQueryBounded N)
    (s₁ : M₁.State) (hs : Inv s₁) :
    CloseTo
      ((closeEval (M₁.runFrom prog s₁)).bind fun y => (K y.2).map (y.1, ·))
      ((K s₁).bind fun s₂ => closeEval (M₂.runFrom prog s₂))
      (N * δ) := by
  induction hN generalizing s₁ with
  | pure a n =>
    simp only [runFrom_pure, closeEval_pure, PMF.pure_bind]
    exact (CloseTo.refl _).mono zero_le
  | liftBind q cont n _ ih =>
    exact runFrom_bind_step M₁ M₂ Inv K step keep q cont s₁ hs fun a s₁' hs' => ih a s₁' hs'

/-- **Approximate `δ`-kernel intertwining for `Machine.run`.** If in addition `M₁.init.eval.bind K`
is `ε₀`-close to `M₂.init.eval` (`hinit`) and every supported initial state of `M₁` satisfies `Inv`
(`hinitInv`), then any `N`-query-bounded program has `ε₀ + N * δ`-close outcome distributions on
`M₁` and `M₂`. -/
theorem closeTo_eval_run_kernel (M₁ M₂ : Machine OracleSpec.empty E)
    (Inv : M₁.State → Prop) (K : M₁.State → PMF M₂.State) {ε₀ δ : ℝ≥0∞}
    (hinit : CloseTo (M₁.init.eval.bind K) M₂.init.eval ε₀)
    (hinitInv : ∀ s₁ ∈ M₁.init.eval.support, Inv s₁)
    (step : ∀ (q : ιE) (s₁ : M₁.State), Inv s₁ →
      CloseTo
        ((closeEval ((M₁.handle q).run s₁)).bind fun y => (K y.2).map (y.1, ·))
        ((K s₁).bind fun s₂ => closeEval ((M₂.handle q).run s₂)) δ)
    (keep : ∀ (q : ιE) (s₁ : M₁.State), Inv s₁ →
      ∀ y ∈ (closeEval ((M₁.handle q).run s₁)).support, Inv y.2)
    {prog : ProbOracleComp E α} {N : ℕ} (hN : prog.IsQueryBounded N) :
    CloseTo (M₁.run prog).eval (M₂.run prog).eval (ε₀ + N * δ) := by
  rw [eval_run_eq_bind_closeEval, eval_run_eq_bind_closeEval, add_comm]
  have hm : ∀ s₁,
      ((closeEval (M₁.runFrom prog s₁)).bind fun y => (K y.2).map (y.1, ·)).map Prod.fst =
        (closeEval (M₁.runFrom prog s₁)).map Prod.fst := fun s₁ => by
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_const]
  have h₁ : CloseTo
      (M₁.init.eval.bind fun s₁ => (closeEval (M₁.runFrom prog s₁)).map Prod.fst)
      ((M₁.init.eval.bind K).bind fun s₂ => (closeEval (M₂.runFrom prog s₂)).map Prod.fst)
      (N * δ) := by
    rw [PMF.bind_bind]
    refine CloseTo.bind_right M₁.init.eval fun s₁ hs₁ => ?_
    have hrun := (closeTo_closeEval_runFrom_kernel M₁ M₂ Inv K step keep hN s₁
      (hinitInv s₁ hs₁)).map Prod.fst
    rw [hm s₁, PMF.map_bind] at hrun
    exact hrun
  have h₂ := hinit.bind_left fun s₂ => (closeEval (M₂.runFrom prog s₂)).map Prod.fst
  exact h₁.trans h₂

end Machine

/-! ### Concrete `Game.IndistinguishableWithin` and UC emulation transfers -/

/-- Concrete distinguishing game running distinguisher `D κ` against closed machine `M κ`. -/
@[expose] noncomputable def kernelMachineGame {ιE : Type} {E : ιE → Type}
    (M : ℕ → Machine OracleSpec.empty E) (D : ℕ → ProbOracleComp E Bool) (κ : ℕ) : Game :=
  ((M κ).run (D κ)).eval

/-- **Exact (`0`-error) kernel intertwining as `Game.IndistinguishableWithin`:** over arbitrary
`{Resource : Type*}` and arbitrary admissibility predicate `Within`, two closed machine families
related by an exact state kernel `K` on an invariant `Inv` have advantage `0` for every
distinguisher with no query bound. -/
theorem kernel_exact_indistinguishableWithin {ιE : Type} {E : ιE → Type}
    (M₁ M₂ : ℕ → Machine OracleSpec.empty E)
    (Inv : ∀ κ, (M₁ κ).State → Prop) (K : ∀ κ, (M₁ κ).State → PMF (M₂ κ).State)
    (init : ∀ κ, (M₂ κ).init.eval = (M₁ κ).init.eval.bind (K κ))
    (hinitInv : ∀ κ, ∀ s₁ ∈ (M₁ κ).init.eval.support, Inv κ s₁)
    (step : ∀ κ (q : ιE) (s₁ : (M₁ κ).State), Inv κ s₁ →
      ((K κ s₁).bind fun s₂ => Machine.closeEval (((M₂ κ).handle q).run s₂)) =
        (Machine.closeEval (((M₁ κ).handle q).run s₁)).bind fun y => (K κ y.2).map (y.1, ·))
    (keep : ∀ κ (q : ιE) (s₁ : (M₁ κ).State), Inv κ s₁ →
      ∀ y ∈ (Machine.closeEval (((M₁ κ).handle q).run s₁)).support, Inv κ y.2)
    {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ProbOracleComp E Bool) → Prop) :
    Game.IndistinguishableWithin (kernelMachineGame M₁) (kernelMachineGame M₂)
      Within (fun _ _ => 0) := fun κ _ D _ => by
  rw [kernelMachineGame, kernelMachineGame,
    (Machine.eval_run_eq_of_kernel (M₂ κ) (M₁ κ) (Inv κ) (K κ)
      (step κ) (keep κ) (init κ) (hinitInv κ) (D κ)).symm]
  simp

/-- **Approximate `δ`-kernel intertwining as `Game.IndistinguishableWithin`:** for Boolean
distinguishers making at most `q` external queries (`ProbOracleComp.IsQueryBounded`),
`Machine.closeTo_eval_run_kernel` yields concrete advantage bound `ε₀ κ + q * δ κ`. -/
theorem kernel_indistinguishableWithin {ιE : Type} {E : ιE → Type}
    (M₁ M₂ : ℕ → Machine OracleSpec.empty E)
    (Inv : ∀ κ, (M₁ κ).State → Prop) (K : ∀ κ, (M₁ κ).State → PMF (M₂ κ).State)
    {ε₀ δ : ℕ → ℝ≥0}
    (hinit : ∀ κ, CloseTo ((M₁ κ).init.eval.bind (K κ)) (M₂ κ).init.eval (ε₀ κ))
    (hinitInv : ∀ κ, ∀ s₁ ∈ (M₁ κ).init.eval.support, Inv κ s₁)
    (step : ∀ κ (q : ιE) (s₁ : (M₁ κ).State), Inv κ s₁ →
      CloseTo
        ((Machine.closeEval (((M₁ κ).handle q).run s₁)).bind fun y => (K κ y.2).map (y.1, ·))
        ((K κ s₁).bind fun s₂ => Machine.closeEval (((M₂ κ).handle q).run s₂)) (δ κ))
    (keep : ∀ κ (q : ιE) (s₁ : (M₁ κ).State), Inv κ s₁ →
      ∀ y ∈ (Machine.closeEval (((M₁ κ).handle q).run s₁)).support, Inv κ y.2) :
    Game.IndistinguishableWithin (kernelMachineGame M₁) (kernelMachineGame M₂)
      (fun κ q (D : ℕ → ProbOracleComp E Bool) => (D κ).IsQueryBounded q)
      (fun κ q => ε₀ κ + q * δ κ) := fun κ q D hD => by
  have h := Machine.closeTo_eval_run_kernel (M₁ κ) (M₂ κ) (Inv κ) (K κ) (hinit κ)
    (hinitInv κ) (step κ) (keep κ) hD
  rw [kernelMachineGame, kernelMachineGame]
  exact Game.closeTo_iff_advantage_le.mp (by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using h)

section Protocols

variable {n : ℕ} {In Out NetQ NetR : Type}

private theorem closeEval_corruptRouter_inl_mem (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    {i : Fin n} (hi : i ∈ C) (x : In) (s : P.State) :
    Machine.closeEval (((corruptRouter C P).handle (.inl (i, x))).run s) =
      PMF.pure (none, s) := by
  dsimp only [corruptRouter]
  simp only [hi, ↓reduceIte]
  exact Machine.closeEval_pure _

private theorem keep_corruptRouter_of_keep (C : Finset (Fin n))
    (P₁ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (Inv : P₁.State → Prop)
    (keep : ∀ q (s₁ : P₁.State), Inv s₁ →
      ∀ y ∈ (Machine.closeEval ((P₁.handle q).run s₁)).support, Inv y.2)
    (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ) (s₁ : P₁.State) (hs : Inv s₁)
    {y : protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) q × P₁.State}
    (hy : y ∈ (Machine.closeEval (((corruptRouter C P₁).handle q).run s₁)).support) :
    Inv y.2 := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | q⟩
  · by_cases hi : i ∈ C
    · rw [closeEval_corruptRouter_inl_mem C P₁ hi] at hy
      erw [PMF.mem_support_pure_iff] at hy
      cases hy
      exact hs
    · erw [corruptRouter_handle_inl_of_notMem C P₁ hi] at hy
      exact keep (.inl (i, x)) s₁ hs ⟨y.1, y.2⟩ hy
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptRouter_inr_inl_mem C P₁ hi, PMF.mem_support_map_iff] at hy
      rcases hy with ⟨r, hr, rfl⟩
      exact keep _ s₁ hs r hr
    · erw [closeEval_corruptRouter_inr_inl_notMem C P₁ hi, PMF.mem_support_pure_iff] at hy
      cases hy
      exact hs
  · erw [closeEval_corruptRouter_inr_inr C P₁ q, PMF.mem_support_map_iff] at hy
    rcases hy with ⟨r, hr, rfl⟩
    exact keep _ s₁ hs r hr

/-- Static-corruption routing `corruptRouter C` preserves approximate `δ`-kernel intertwining. -/
theorem closeTo_closeEval_corruptRouter_kernel (C : Finset (Fin n))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (Inv : P₁.State → Prop) (K : P₁.State → PMF P₂.State) {δ : ℝ≥0∞}
    (step : ∀ q (s₁ : P₁.State), Inv s₁ →
      CloseTo
        ((Machine.closeEval ((P₁.handle q).run s₁)).bind fun y => (K y.2).map (y.1, ·))
        ((K s₁).bind fun s₂ => Machine.closeEval ((P₂.handle q).run s₂)) δ)
    (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ) (s₁ : P₁.State) (hs : Inv s₁) :
    CloseTo
      ((Machine.closeEval (((corruptRouter C P₁).handle q).run s₁)).bind
        fun y => (K y.2).map (y.1, ·))
      ((K s₁).bind fun s₂ => Machine.closeEval (((corruptRouter C P₂).handle q).run s₂)) δ := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | q⟩
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptRouter_inl_mem C P₁ hi, PMF.pure_bind]
      have hR : ((K s₁).bind fun s₂ =>
          Machine.closeEval (((corruptRouter C P₂).handle (.inl (i, x))).run s₂)) =
          (K s₁).map (none, ·) := by
        simp only [closeEval_corruptRouter_inl_mem C P₂ hi]
        rfl
      erw [hR]
      exact (CloseTo.refl _).mono zero_le
    · erw [corruptRouter_handle_inl_of_notMem C P₁ hi,
        corruptRouter_handle_inl_of_notMem C P₂ hi]
      exact step _ s₁ hs
  · by_cases hi : i ∈ C
    · have h := (step (.inl (i, x)) s₁ hs).map fun p => (Sum.inl (β := NetR) p.1, p.2)
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h
      erw [closeEval_corruptRouter_inr_inl_mem C P₁ hi, PMF.bind_map]
      have hR : ((K s₁).bind fun s₂ =>
          Machine.closeEval (((corruptRouter C P₂).handle (.inr (.inl (i, x)))).run s₂)) =
          (K s₁).bind fun s₂ =>
            (Machine.closeEval ((P₂.handle (.inl (i, x))).run s₂)).map
              fun p => (Sum.inl (β := NetR) p.1, p.2) := by
        simp only [closeEval_corruptRouter_inr_inl_mem C P₂ hi]
        rfl
      erw [hR]
      exact h
    · erw [closeEval_corruptRouter_inr_inl_notMem C P₁ hi, PMF.pure_bind]
      have hR : ((K s₁).bind fun s₂ =>
          Machine.closeEval (((corruptRouter C P₂).handle (.inr (.inl (i, x)))).run s₂)) =
          (K s₁).map (Sum.inl none, ·) := by
        simp only [closeEval_corruptRouter_inr_inl_notMem C P₂ hi]
        rfl
      erw [hR]
      exact (CloseTo.refl _).mono zero_le
  · have h := (step (.inr q) s₁ hs).map fun p => (Sum.inr (α := Option Out) p.1, p.2)
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h
    erw [closeEval_corruptRouter_inr_inr C P₁ q, PMF.bind_map]
    have hR : ((K s₁).bind fun s₂ =>
        Machine.closeEval (((corruptRouter C P₂).handle (.inr (.inr q))).run s₂)) =
        (K s₁).bind fun s₂ =>
          (Machine.closeEval ((P₂.handle (.inr q)).run s₂)).map
            fun p => (Sum.inr (α := Option Out) p.1, p.2) := by
      simp only [closeEval_corruptRouter_inr_inr C P₂ q]
      rfl
    erw [hR]
    exact h

private theorem eq_of_closeTo_zero {α : Type*} {μ ν : PMF α} (h : CloseTo μ ν 0) : μ = ν :=
  PMF.ext fun a => le_antisymm
    (by simpa only [PMF.toOuterMeasure_apply_singleton, add_zero] using h {a})
    (by simpa only [PMF.toOuterMeasure_apply_singleton, add_zero] using h.symm {a})

private theorem eq_closeEval_corruptRouter_kernel (C : Finset (Fin n))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (Inv : P₁.State → Prop) (K : P₁.State → PMF P₂.State)
    (step : ∀ q (s₁ : P₁.State), Inv s₁ →
      ((K s₁).bind fun s₂ => Machine.closeEval ((P₂.handle q).run s₂)) =
        (Machine.closeEval ((P₁.handle q).run s₁)).bind fun y => (K y.2).map (y.1, ·))
    (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ) (s₁ : P₁.State) (hs : Inv s₁) :
    ((K s₁).bind fun s₂ => Machine.closeEval (((corruptRouter C P₂).handle q).run s₂)) =
      (Machine.closeEval (((corruptRouter C P₁).handle q).run s₁)).bind
        fun y => (K y.2).map (y.1, ·) :=
  (eq_of_closeTo_zero <|
    closeTo_closeEval_corruptRouter_kernel C P₁ P₂ Inv K
      (fun q' s' hs' => by rw [step q' s' hs']; exact CloseTo.refl _) q s₁ hs).symm

/-- **Exact (`0`-error) UC dummy-adversary `Game.IndistinguishableWithin` transfer:** protocols
related by an exact state kernel on an invariant `Inv` are `0`-indistinguishable in `ucDummyGame`
against arbitrary `{Resource : Type*}` and arbitrary `Within`, with no query bound. -/
theorem kernel_ucDummy_exact_indistinguishableWithin {π₁ π₂ : Protocol n In Out NetQ NetR}
    (Inv : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → Prop)
    (K : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → PMF (π₂ κ C).State)
    (init : ∀ κ C, (π₂ κ C).init.eval = (π₁ κ C).init.eval.bind (K κ C))
    (hinitInv : ∀ κ C, ∀ s₁ ∈ (π₁ κ C).init.eval.support, Inv κ C s₁)
    (step : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      ((K κ C s₁).bind fun s₂ => Machine.closeEval (((π₂ κ C).handle q).run s₂)) =
        (Machine.closeEval (((π₁ κ C).handle q).run s₁)).bind fun y => (K κ C y.2).map (y.1, ·))
    (keep : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      ∀ y ∈ (Machine.closeEval (((π₁ κ C).handle q).run s₁)).support, Inv κ C y.2)
    {Resource : Type*}
    (Within : ℕ → Resource →
      UCTest n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) → Prop) :
    Game.IndistinguishableWithin (ucDummyGame π₁) (ucDummyGame π₂)
      Within (fun _ _ => 0) := fun κ _ test _ => by
  have heq := Machine.eval_run_eq_of_kernel
    (corruptRouter test.corrupted (π₂ κ test.corrupted))
    (corruptRouter test.corrupted (π₁ κ test.corrupted))
    (Inv κ test.corrupted) (K κ test.corrupted)
    (eq_closeEval_corruptRouter_kernel test.corrupted (π₁ κ test.corrupted) (π₂ κ test.corrupted)
      (Inv κ test.corrupted) (K κ test.corrupted) (step κ test.corrupted))
    (fun q s₁ hs y hy => keep_corruptRouter_of_keep test.corrupted (π₁ κ test.corrupted)
      (Inv κ test.corrupted) (keep κ test.corrupted) q s₁ hs hy)
    (init κ test.corrupted) (hinitInv κ test.corrupted) (test.env κ test.aux)
  rw [ucDummyGame, ucDummyGame, ucGame, ucGame, exec_dummyAdversary, exec_dummyAdversary, heq]
  simp

/-- **Exact (`0`-error) UC `EmulatesDummyWithin` realization from a state kernel:** the dummy
adversary serves as its own `1`-call simulator with error `0`. -/
theorem emulatesDummyWithin_of_kernel_eq {π₁ π₂ : Protocol n In Out NetQ NetR}
    (Inv : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → Prop)
    (K : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → PMF (π₂ κ C).State)
    (init : ∀ κ C, (π₂ κ C).init.eval = (π₁ κ C).init.eval.bind (K κ C))
    (hinitInv : ∀ κ C, ∀ s₁ ∈ (π₁ κ C).init.eval.support, Inv κ C s₁)
    (step : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      ((K κ C s₁).bind fun s₂ => Machine.closeEval (((π₂ κ C).handle q).run s₂)) =
        (Machine.closeEval (((π₁ κ C).handle q).run s₁)).bind fun y => (K κ C y.2).map (y.1, ·))
    (keep : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      ∀ y ∈ (Machine.closeEval (((π₁ κ C).handle q).run s₁)).support, Inv κ C y.2) :
    EmulatesDummyWithin π₁ π₂ 1 (fun _ _ => 0) :=
  ⟨dummyAdversary n _ _, dummyAdversary_polyBounded n _ _, fun C Z _ _ κ z =>
    kernel_ucDummy_exact_indistinguishableWithin Inv K init hinitInv step keep
      (fun _ (_ : Unit) _ => True) κ () ⟨C, Z, z⟩ trivial⟩

/-- **Concrete `ucWithinCalls` UC dummy-adversary kernel transfer:** protocols with `ε₀ κ`-close
initial states and `δ κ`-close activations along invariant `Inv` and kernel `K` achieve
`ε₀ κ + qZ * δ κ` advantage under `ucWithinCalls`. -/
theorem kernel_ucDummy_indistinguishableWithin {π₁ π₂ : Protocol n In Out NetQ NetR}
    (Inv : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → Prop)
    (K : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → PMF (π₂ κ C).State)
    {ε₀ δ : ℕ → ℝ≥0}
    (hinit : ∀ κ C, CloseTo ((π₁ κ C).init.eval.bind (K κ C)) (π₂ κ C).init.eval (ε₀ κ))
    (hinitInv : ∀ κ C, ∀ s₁ ∈ (π₁ κ C).init.eval.support, Inv κ C s₁)
    (step : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      CloseTo
        ((Machine.closeEval (((π₁ κ C).handle q).run s₁)).bind fun y => (K κ C y.2).map (y.1, ·))
        ((K κ C s₁).bind fun s₂ => Machine.closeEval (((π₂ κ C).handle q).run s₂)) (δ κ))
    (keep : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      ∀ y ∈ (Machine.closeEval (((π₁ κ C).handle q).run s₁)).support, Inv κ C y.2) :
    Game.IndistinguishableWithin (ucDummyGame π₁) (ucDummyGame π₂)
      ucWithinCalls (fun κ qZ => ε₀ κ + qZ * δ κ) := fun κ qZ test hZ => by
  have hN : ProbOracleComp.IsQueryBounded (test.env κ test.aux) qZ :=
    hZ.of_le fun q => by cases q <;> simp
  rw [ucDummyGame, ucDummyGame, ucGame, ucGame, exec_dummyAdversary, exec_dummyAdversary]
  exact kernel_indistinguishableWithin
    (fun κ' => corruptRouter test.corrupted (π₁ κ' test.corrupted))
    (fun κ' => corruptRouter test.corrupted (π₂ κ' test.corrupted))
    (fun κ' => Inv κ' test.corrupted) (fun κ' => K κ' test.corrupted)
    (fun κ' => hinit κ' test.corrupted) (fun κ' => hinitInv κ' test.corrupted)
    (fun κ' => closeTo_closeEval_corruptRouter_kernel test.corrupted
      (π₁ κ' test.corrupted) (π₂ κ' test.corrupted)
      (Inv κ' test.corrupted) (K κ' test.corrupted) (step κ' test.corrupted))
    (fun κ' q s₁ hs y hy => keep_corruptRouter_of_keep test.corrupted (π₁ κ' test.corrupted)
      (Inv κ' test.corrupted) (keep κ' test.corrupted) q s₁ hs hy)
    κ qZ (fun κ' => test.env κ' test.aux) hN

/-- **Concrete `ucWithinCalls` UC general-adversary kernel transfer:** for any adversary `A` with
per-activation call budget `qA κ`, `ucGame π₁ A` and `ucGame π₂ A` are indistinguishable within
`ε₀ κ + ucAbsorbBound qZ (qA κ) * δ κ` under `ucWithinCalls`. -/
theorem kernel_ucGame_indistinguishableWithin {π₁ π₂ : Protocol n In Out NetQ NetR}
    {AdvQ AdvR : Type}
    (Inv : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → Prop)
    (K : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → PMF (π₂ κ C).State)
    {ε₀ δ : ℕ → ℝ≥0}
    (hinit : ∀ κ C, CloseTo ((π₁ κ C).init.eval.bind (K κ C)) (π₂ κ C).init.eval (ε₀ κ))
    (hinitInv : ∀ κ C, ∀ s₁ ∈ (π₁ κ C).init.eval.support, Inv κ C s₁)
    (step : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      CloseTo
        ((Machine.closeEval (((π₁ κ C).handle q).run s₁)).bind fun y => (K κ C y.2).map (y.1, ·))
        ((K κ C s₁).bind fun s₂ => Machine.closeEval (((π₂ κ C).handle q).run s₂)) (δ κ))
    (keep : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      ∀ y ∈ (Machine.closeEval (((π₁ κ C).handle q).run s₁)).support, Inv κ C y.2)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) {qA : ℕ → ℕ}
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    Game.IndistinguishableWithin (ucGame π₁ A) (ucGame π₂ A)
      ucWithinCalls (fun κ qZ => ε₀ κ + ucAbsorbBound qZ (qA κ) * δ κ) := by
  intro κ qZ test hZ
  have hreal := kernel_ucDummy_indistinguishableWithin Inv K hinit hinitInv step keep κ
    (ucAbsorbBound qZ (qA κ)) ⟨test.corrupted, absorbAdversary test.corrupted A test.env, test.aux⟩
    (Machine.isQueryBounded_link
      (Machine.isBounded_liftRight (partySpec n In Out) (hA κ test.corrupted)) hZ)
  dsimp only [ucDummyGame, ucGame] at hreal
  rw [ucGame, ucGame, exec_eq_exec_dummy π₁, exec_eq_exec_dummy π₂]
  exact hreal

/-- **Concrete `EmulatesDummyWithin` from approximate `δ`-kernel intertwining:** in the statistical,
call-bounded port model (#6043, #11047), `π₁` realizes `π₂` with `dummyAdversary` (`1` call) and
concrete distinguishing loss `ε₀ κ + pZ.eval κ * δ κ`. -/
theorem emulatesDummyWithin_of_kernel_closeTo {π₁ π₂ : Protocol n In Out NetQ NetR}
    (Inv : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → Prop)
    (K : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → PMF (π₂ κ C).State)
    {ε₀ δ : ℕ → ℝ≥0}
    (hinit : ∀ κ C, CloseTo ((π₁ κ C).init.eval.bind (K κ C)) (π₂ κ C).init.eval (ε₀ κ))
    (hinitInv : ∀ κ C, ∀ s₁ ∈ (π₁ κ C).init.eval.support, Inv κ C s₁)
    (step : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      CloseTo
        ((Machine.closeEval (((π₁ κ C).handle q).run s₁)).bind fun y => (K κ C y.2).map (y.1, ·))
        ((K κ C s₁).bind fun s₂ => Machine.closeEval (((π₂ κ C).handle q).run s₂)) (δ κ))
    (keep : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      ∀ y ∈ (Machine.closeEval (((π₁ κ C).handle q).run s₁)).support, Inv κ C y.2) :
    EmulatesDummyWithin π₁ π₂ 1 (fun pZ κ => ε₀ κ + pZ.eval κ * δ κ) :=
  ⟨dummyAdversary n _ _, dummyAdversary_polyBounded n _ _, fun C Z pZ hZ κ z =>
    kernel_ucDummy_indistinguishableWithin Inv K hinit hinitInv step keep κ (pZ.eval κ) ⟨C, Z, z⟩
      (hZ κ z)⟩

end Protocols

/-! ### Minimal-query concrete sharpness separations -/

section Sharpness

private instance (L : ℕ) : NeZero (2 ^ L) := ⟨pow_ne_zero L (by decide)⟩

/-- Deterministic single-state machine (`State := Unit`) returning `false` on every query. -/
@[expose] def kernelAmpLeft : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Unit
  init := pure ()
  handle _ s := pure (false, s)

/-- Heterogeneous-state probabilistic machine (`State := Fin (2 ^ L)`) that pre-samples a fresh
uniform state at initialization and on every query, outputting `decide (s.val = 0)`. -/
@[expose] noncomputable def kernelAmpRight (L : ℕ) :
    Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Fin (2 ^ L)
  init := ProbComp.uniform (Fin (2 ^ L))
  handle _ s := do
    let next ← ProbOracleComp.sample (ProbComp.uniform (Fin (2 ^ L)))
    return (decide (s.val = 0), next)

/-- Uniform heterogeneous state kernel mapping `Unit` to `PMF.uniformOfFintype (Fin (2 ^ L))`. -/
@[expose] noncomputable def kernelAmpKernel (L : ℕ) : Unit → PMF (Fin (2 ^ L)) :=
  fun _ => PMF.uniformOfFintype (Fin (2 ^ L))

/-- Explicit `q`-query distinguisher taking the logical OR of `q` oracle replies. -/
@[expose] def kernelAmpDist : ℕ → ProbOracleComp (fun _ : Unit => Bool) Bool
  | 0 => pure false
  | q + 1 => do
    let b ← ProbOracleComp.query ()
    let rest ← kernelAmpDist q
    return (b || rest)

/-- `kernelAmpDist q` makes at most `q` external queries on every path. -/
theorem kernelAmpDist_isQueryBounded (q : ℕ) : (kernelAmpDist q).IsQueryBounded q := by
  induction q with
  | zero => exact OracleComp.IsCostBounded.pure false 0
  | succ q ih =>
    simpa only [kernelAmpDist, bind_pure_comp, Nat.add_comm 1 q] using
      (ProbOracleComp.IsQueryBounded.query ()).bind fun b =>
        (OracleComp.isCostBounded_map_iff (b || ·) (kernelAmpDist q) q).mpr ih

/-- Initial distributions of `kernelAmpLeft` and `kernelAmpRight L` align with zero error under
`kernelAmpKernel L`. -/
theorem kernelAmp_init_eq (L : ℕ) :
    kernelAmpLeft.init.eval.bind (kernelAmpKernel L) = (kernelAmpRight L).init.eval := by
  simp only [kernelAmpLeft, kernelAmpRight, kernelAmpKernel, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.pure_bind]

private theorem eval_decide_eq_zero_true (L : ℕ) :
    ((PMF.uniformOfFintype (Fin (2 ^ L))).map fun s : Fin (2 ^ L) => decide (s.val = 0)) true =
      ((1 : ℝ≥0) / (2 : ℝ≥0) ^ L : ℝ≥0) := by
  rw [PMF.map_apply]
  trans ∑' s : Fin (2 ^ L), if s = 0 then ((2 : ℝ≥0∞) ^ L)⁻¹ else 0
  · refine tsum_congr fun s => ?_
    by_cases hs : s = 0
    · subst hs; simp [PMF.uniformOfFintype_apply]
    · have hne : s.val ≠ 0 := Fin.val_ne_of_ne hs
      simp [hs, hne]
  · rw [tsum_ite_eq, one_div, ENNReal.coe_inv (pow_ne_zero L (by norm_num)),
      ENNReal.coe_pow, ENNReal.coe_ofNat]

private theorem closeEval_kernelAmpLeft_handle (s₁ : Unit) :
    Machine.closeEval ((kernelAmpLeft.handle ()).run s₁) = PMF.pure (false, s₁) := rfl

private theorem closeEval_kernelAmpRight_handle (L : ℕ) (s₂ : Fin (2 ^ L)) :
    Machine.closeEval (((kernelAmpRight L).handle ()).run s₂) =
      (PMF.uniformOfFintype (Fin (2 ^ L))).map fun next => (decide (s₂.val = 0), next) := by
  dsimp only [kernelAmpRight]
  simp only [StateT.run, Machine.closeEval_sample, ProbComp.eval_uniform, bind_pure_comp,
    Machine.closeEval_map]

/-- Each step of `kernelAmpLeft` and `kernelAmpRight L` satisfies `δ`-kernel closeness with
`δ = 1 / 2 ^ L`. -/
theorem closeTo_kernelAmp_step (L : ℕ) (s₁ : Unit) :
    CloseTo
      ((Machine.closeEval ((kernelAmpLeft.handle ()).run s₁)).bind
        fun y => (kernelAmpKernel L y.2).map (y.1, ·))
      ((kernelAmpKernel L s₁).bind fun s₂ =>
        Machine.closeEval (((kernelAmpRight L).handle ()).run s₂))
      (((1 : ℝ≥0) / (2 : ℝ≥0) ^ L : ℝ≥0) : ℝ≥0∞) := by
  have hL :
      ((Machine.closeEval ((kernelAmpLeft.handle ()).run s₁)).bind
        fun y => (kernelAmpKernel L y.2).map (y.1, ·)) =
      (PMF.pure false).bind fun b => (PMF.uniformOfFintype (Fin (2 ^ L))).map (b, ·) := by
    rw [closeEval_kernelAmpLeft_handle]
    erw [PMF.pure_bind]
    simp only [kernelAmpKernel, PMF.pure_bind]
  have hR :
      ((kernelAmpKernel L s₁).bind fun s₂ =>
        Machine.closeEval (((kernelAmpRight L).handle ()).run s₂)) =
      ((PMF.uniformOfFintype (Fin (2 ^ L))).map fun s => decide (s.val = 0)).bind
        fun b => (PMF.uniformOfFintype (Fin (2 ^ L))).map (b, ·) := by
    dsimp only [kernelAmpKernel]
    have hstep : ∀ s₂ : Fin (2 ^ L),
        Machine.closeEval (((kernelAmpRight L).handle ()).run s₂) =
          (PMF.uniformOfFintype (Fin (2 ^ L))).map fun next => (decide (s₂.val = 0), next) :=
      closeEval_kernelAmpRight_handle L
    erw [PMF.bind_congr_on_support _ _ _ fun s₂ _ => hstep s₂]
    simp only [PMF.bind_map]
    pmf_swap
  erw [hL, hR]
  refine CloseTo.bind_left ?_ _
  refine CloseTo.symm (closeTo_pure_iff.mpr ?_)
  have hcompl : ({false}ᶜ : Set Bool) = {true} := by ext b; cases b <;> simp
  rw [hcompl, PMF.toOuterMeasure_apply_singleton, eval_decide_eq_zero_true]

private theorem eval_runFrom_kernelAmpDist_succ
    (M : Machine OracleSpec.empty (fun _ : Unit => Bool)) (q : ℕ) (s : M.State) :
    (Machine.closeEval (M.runFrom (kernelAmpDist (q + 1)) s)).map Prod.fst =
      (Machine.closeEval ((M.handle ()).run s)).bind fun x =>
        ((Machine.closeEval (M.runFrom (kernelAmpDist q) x.2)).map Prod.fst).map (x.1 || ·) := by
  dsimp only [kernelAmpDist]
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  simp only [bind_pure_comp, Machine.runFrom_map, Machine.closeEval_bind, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun x _ => ?_
  rw [Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  rfl

/-- Running `kernelAmpDist q` against `kernelAmpLeft` always returns `false`. -/
theorem eval_kernelAmpLeft_eq_pure_false (q : ℕ) :
    (kernelAmpLeft.run (kernelAmpDist q)).eval = PMF.pure false := by
  have hrun : ∀ s : Unit,
      (Machine.closeEval (kernelAmpLeft.runFrom (kernelAmpDist q) s)).map Prod.fst =
        PMF.pure false := by
    induction q with
    | zero =>
      intro s
      dsimp only [kernelAmpDist]
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    | succ q ih =>
      intro s
      rw [eval_runFrom_kernelAmpDist_succ kernelAmpLeft q s, closeEval_kernelAmpLeft_handle]
      erw [PMF.pure_bind]
      rw [ih s, PMF.pure_map, Bool.false_or]
  rw [Machine.eval_run_eq_bind_closeEval]
  change (ProbComp.eval (pure ())).bind _ = _
  rw [ProbComp.eval_pure]
  erw [PMF.pure_bind]
  exact hrun ()

/-- Running `kernelAmpDist q` against `kernelAmpRight L` returns `false` with exact probability
`(1 - 1 / 2 ^ L) ^ q`. -/
theorem eval_kernelAmpRight_apply_false (L q : ℕ) :
    ((kernelAmpRight L).run (kernelAmpDist q)).eval false =
      (((1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ L) ^ q : ℝ≥0) : ℝ≥0∞) := by
  induction q with
  | zero =>
    rw [Machine.eval_run_eq_bind_closeEval]
    have hz : ∀ s : Fin (2 ^ L),
        (Machine.closeEval ((kernelAmpRight L).runFrom (kernelAmpDist 0) s)).map Prod.fst =
          PMF.pure false := fun s => by
      dsimp only [kernelAmpDist]
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    erw [Probability.PMF.bind_congr_on_support _ _ _ fun s _ => hz s]
    dsimp only [kernelAmpRight]
    rw [PMF.bind_const, PMF.pure_apply]
    simp
  | succ q ih =>
    have hL :
        ((kernelAmpRight L).run (kernelAmpDist (q + 1))).eval =
          ((PMF.uniformOfFintype (Fin (2 ^ L))).map fun s => decide (s.val = 0)).bind
            fun b => ((kernelAmpRight L).run (kernelAmpDist q)).eval.map (b || ·) := by
      rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
      have hstep : ∀ s : Fin (2 ^ L),
          (Machine.closeEval ((kernelAmpRight L).runFrom (kernelAmpDist (q + 1)) s)).map
              Prod.fst =
            (PMF.uniformOfFintype (Fin (2 ^ L))).bind fun next =>
              ((Machine.closeEval ((kernelAmpRight L).runFrom (kernelAmpDist q) next)).map
                Prod.fst).map (decide (s.val = 0) || ·) := fun s => by
        rw [eval_runFrom_kernelAmpDist_succ (kernelAmpRight L) q s,
          closeEval_kernelAmpRight_handle L s]
        erw [PMF.bind_map]
        rfl
      erw [Probability.PMF.bind_congr_on_support _ _ _ fun s _ => hstep s]
      dsimp only [kernelAmpRight]
      simp only [ProbComp.eval_uniform, PMF.bind_map, PMF.map_bind]
      pmf_swap
    have hfalse :
        ((kernelAmpRight L).run (kernelAmpDist (q + 1))).eval false =
          ((PMF.uniformOfFintype (Fin (2 ^ L))).map fun s => decide (s.val = 0)) false *
            ((kernelAmpRight L).run (kernelAmpDist q)).eval false := by
      rw [hL, PMF.bind_apply, tsum_bool]
      have htrue :
          (((kernelAmpRight L).run (kernelAmpDist q)).eval.map (true || ·)) false = 0 := by
        rw [PMF.map_apply]
        simp
      have hfalseMap :
          (((kernelAmpRight L).run (kernelAmpDist q)).eval.map (false || ·)) false =
            ((kernelAmpRight L).run (kernelAmpDist q)).eval false := by
        rw [show (false || ·) = _root_.id from funext fun b => Bool.false_or b, PMF.map_id]
      rw [htrue, mul_zero, add_zero, hfalseMap]
    have hp :
        ((PMF.uniformOfFintype (Fin (2 ^ L))).map fun s => decide (s.val = 0)) false =
          (((1 : ℝ≥0) - 1 / (2 : ℝ≥0) ^ L : ℝ≥0) : ℝ≥0∞) := by
      have hsum := Cslib.Probability.PMF.apply_true_add_apply_false
        ((PMF.uniformOfFintype (Fin (2 ^ L))).map fun s : Fin (2 ^ L) => decide (s.val = 0))
      rw [eval_decide_eq_zero_true L] at hsum
      rw [ENNReal.coe_sub, ENNReal.coe_one]
      exact (ENNReal.eq_sub_of_add_eq (by simp) (by rwa [add_comm] at hsum))
    rw [hfalse, hp, ih, ← ENNReal.coe_mul, ← pow_succ']

/-- **Per-step `q * δ` amplification sharpness:** `kernelAmpDist q` distinguishes `kernelAmpLeft`
and `kernelAmpRight L` in `q` queries with exact advantage `1 - (1 - 1 / 2 ^ L) ^ q`. -/
theorem advantage_kernelAmp_eq (L q : ℕ) :
    Game.advantage (kernelMachineGame (fun _ => kernelAmpLeft) (fun _ => kernelAmpDist q) L)
      (kernelMachineGame kernelAmpRight (fun _ => kernelAmpDist q) L) =
      1 - (1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ L) ^ q := by
  have h1 : kernelMachineGame (fun _ => kernelAmpLeft) (fun _ => kernelAmpDist q) L =
      PMF.pure false := by
    simp only [kernelMachineGame, eval_kernelAmpLeft_eq_pure_false]
  have hsum := Cslib.Probability.PMF.apply_true_add_apply_false
    ((kernelAmpRight L).run (kernelAmpDist q)).eval
  rw [eval_kernelAmpRight_apply_false L q] at hsum
  have htrue : ((kernelAmpRight L).run (kernelAmpDist q)).eval true =
      (((1 - ((1 : ℝ≥0) - 1 / (2 : ℝ≥0) ^ L) ^ q : ℝ≥0)) : ℝ≥0∞) := by
    rw [ENNReal.coe_sub, ENNReal.coe_one]
    exact ENNReal.eq_sub_of_add_eq (by simp) hsum
  have hsucc : Game.succProbability
      (kernelMachineGame kernelAmpRight (fun _ => kernelAmpDist q) L) =
      1 - ((1 : ℝ≥0) - 1 / (2 : ℝ≥0) ^ L) ^ q := by
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal]
    exact htrue
  rw [h1, ← hsucc]
  simp [Game.advantage]

/-- Counterexample machine for `1`-query step-kernel mismatch: matches `kernelAmpLeft` on `init`
with `PMF.pure false`, but outputs `true` on query `()`. -/
@[expose] def kernelMismatchRight : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Bool
  init := pure false
  handle _ _ := pure (true, false)

/-- `kernelMismatchRight` and `kernelAmpLeft` agree exactly on `init` under
`fun _ => PMF.pure false`. -/
theorem kernelMismatch_init_eq :
    kernelAmpLeft.init.eval.bind (fun _ => PMF.pure false) = kernelMismatchRight.init.eval := by
  simp [kernelAmpLeft, kernelMismatchRight]

private theorem eval_kernelAmpDist_one_eq_pure_true
    (M : Machine OracleSpec.empty (fun _ : Unit => Bool)) {s₀ s₁ : M.State}
    (hinit : M.init.eval = PMF.pure s₀)
    (hstep : Machine.closeEval ((M.handle ()).run s₀) = PMF.pure (true, s₁)) :
    (M.run (kernelAmpDist 1)).eval = PMF.pure true := by
  rw [Machine.eval_run_eq_bind_closeEval, hinit]
  erw [PMF.pure_bind, eval_runFrom_kernelAmpDist_succ M 0 s₀, hstep, PMF.pure_bind]
  dsimp only [kernelAmpDist]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
  rfl

/-- Running `kernelAmpDist 1` against `kernelMismatchRight` returns `true` with probability `1`.
-/
theorem eval_kernelMismatchRight_eq_pure_true :
    (kernelMismatchRight.run (kernelAmpDist 1)).eval = PMF.pure true :=
  eval_kernelAmpDist_one_eq_pure_true kernelMismatchRight
    (ProbComp.eval_pure false) (Machine.closeEval_pure (true, false))

/-- **`1`-query `= 1` step-mismatch sharpness:** when initial alignment holds (`0` error) but
step alignment fails, `kernelAmpDist 1` achieves exact distinguishing advantage `1`. -/
theorem advantage_kernelMismatch_eq_one (κ : ℕ) :
    Game.advantage (kernelMachineGame (fun _ => kernelAmpLeft) (fun _ => kernelAmpDist 1) κ)
      (kernelMachineGame (fun _ => kernelMismatchRight) (fun _ => kernelAmpDist 1) κ) = 1 := by
  simp [kernelMachineGame, eval_kernelAmpLeft_eq_pure_false, eval_kernelMismatchRight_eq_pure_true,
    Game.advantage, Game.succProbability]

/-- Counterexample machine for `1`-query initial-state mismatch: satisfies exact `0`-error step
intertwining with `kernelAmpLeft` along `K := fun _ => PMF.pure false`, but initializes at
`true` instead of `false`. -/
@[expose] def kernelInitMismatchRight : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Bool
  init := pure true
  handle _ s := pure (s, s)

/-- On `fun _ => PMF.pure false`, step alignment between `kernelAmpLeft` and
`kernelInitMismatchRight` holds with zero error. -/
theorem kernelInitMismatch_step_eq (s₁ : Unit) :
    ((Machine.closeEval ((kernelAmpLeft.handle ()).run s₁)).bind
        fun y => (PMF.pure false).map (y.1, ·)) =
      (PMF.pure false).bind fun s₂ =>
        Machine.closeEval ((kernelInitMismatchRight.handle ()).run s₂) := by
  change (Machine.closeEval (pure (false, s₁))).bind _ =
    (PMF.pure false).bind fun s₂ => Machine.closeEval (pure (s₂, s₂))
  rw [Machine.closeEval_pure, PMF.pure_bind, Machine.closeEval_pure]
  erw [PMF.pure_bind, PMF.pure_map]

/-- Running `kernelAmpDist 1` against `kernelInitMismatchRight` returns `true` with probability `1`.
-/
theorem eval_kernelInitMismatchRight_eq_pure_true :
    (kernelInitMismatchRight.run (kernelAmpDist 1)).eval = PMF.pure true :=
  eval_kernelAmpDist_one_eq_pure_true kernelInitMismatchRight
    (ProbComp.eval_pure true) (Machine.closeEval_pure (true, true))

/-- **`1`-query `= 1` init-mismatch sharpness:** even when step alignment holds with `0` error, a
mismatched initial kernel gives `1`-query distinguishing advantage `1`. -/
theorem advantage_kernelInitMismatch_eq_one (κ : ℕ) :
    Game.advantage (kernelMachineGame (fun _ => kernelAmpLeft) (fun _ => kernelAmpDist 1) κ)
      (kernelMachineGame (fun _ => kernelInitMismatchRight) (fun _ => kernelAmpDist 1) κ) =
      1 := by
  simp [kernelMachineGame, eval_kernelAmpLeft_eq_pure_false,
    eval_kernelInitMismatchRight_eq_pure_true, Game.advantage, Game.succProbability]

end Sharpness

end Cslib.Crypto.Protocols.UC
