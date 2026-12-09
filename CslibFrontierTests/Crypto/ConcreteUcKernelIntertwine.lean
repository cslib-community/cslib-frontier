/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.NormNum

/-!
# Tests for concrete approximate state-kernel intertwining

Non-vacuous witnesses exercising all public declarations of
`CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete`:

1. **Invariant-guarded approximate kernel intertwining:** `lazyInvLeft` (`State := Option Bool`)
   with preserved invariant `Inv s₁ := s₁ = some false` vs `eagerCoinRight` (`State := Bool`)
   with a uniform `1 / 2 ^ (κ + 1)` flip exercises `Machine.closeTo_closeEval_runFrom_kernel`,
   `Machine.closeTo_eval_run_kernel`, and `kernel_indistinguishableWithin` (positive upper bound
   `q * (1 / 2 ^ (κ + 1))`).
2. **Exact (`0`-error) unbounded kernel intertwining:** heterogeneous pre-sampling vs lazy-coin
   machine and `Protocol` pairs (`State := Unit` vs `State := Bool`) exercise
   `kernel_exact_indistinguishableWithin`, `kernel_ucDummy_exact_indistinguishableWithin`, and
   `emulatesDummyWithin_of_kernel_eq` over arbitrary `{Resource : Type*}` and arbitrary `Within`.
3. **Approximate UC protocol transfers and non-vacuous execution:** `ampProtoLeft` vs
   `ampProtoRight` (`Protocol 2 Unit Bool Unit Unit`) exercise
   `closeTo_closeEval_corruptRouter_kernel`, `kernel_ucDummy_indistinguishableWithin`,
   `kernel_ucGame_indistinguishableWithin`, and `emulatesDummyWithin_of_kernel_closeTo`, with a
   concrete `1`-query environment achieving exact advantage `1 / 2 ^ κ`.
4. **Sharpness separations (`Game.IndistinguishableWithin.not_of_lt`):** refutes any bound below
   `1 - (1 - 1 / 2 ^ L) ^ q` at `(L, q)` (including constant-factor `1 * δ` at `L = 1, q = 2`,
   advantage `3 / 4 > 1 / 2`, and `2 * δ` at `L = 2, q = 3`, advantage `37 / 64 > 1 / 2`), and
   refutes any `1`-query bound below `1` under either step mismatch or initial mismatch.

All checks are `private` declarations or `example`s; the module exports nothing.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcKernelIntertwine

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

private instance (L : ℕ) : NeZero (2 ^ L) := ⟨pow_ne_zero L (by decide)⟩

/-! ### 1. Invariant-guarded approximate kernel intertwining -/

private def lazyInvLeft : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Option Bool
  init := pure (some false)
  handle _
    | some b => pure (b, some false)
    | none => pure (true, none)

private noncomputable def eagerCoinRight (κ : ℕ) :
    Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Bool
  init := pure false
  handle _ b := do
    let r ← ProbOracleComp.sample (ProbComp.uniform (Fin (2 ^ (κ + 1))))
    return (b || decide (r.val = 0), false)

private def invOptBool : Option Bool → Prop
  | some false => True
  | _ => False

private noncomputable def optBoolKernel : Option Bool → PMF Bool
  | some b => PMF.pure b
  | none => PMF.pure true

private theorem lazyInv_init_closeTo (κ : ℕ) :
    CloseTo (lazyInvLeft.init.eval.bind optBoolKernel) (eagerCoinRight κ).init.eval 0 := by
  dsimp only [lazyInvLeft, eagerCoinRight]
  rw [ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_pure]
  simp only [optBoolKernel, CloseTo.refl]

private theorem lazyInv_keep :
    (∀ s₁ ∈ lazyInvLeft.init.eval.support, invOptBool s₁) ∧
      ∀ (q : Unit) (s₁ : Option Bool), invOptBool s₁ →
        ∀ y ∈ (Machine.closeEval ((lazyInvLeft.handle q).run s₁)).support, invOptBool y.2 := by
  refine ⟨fun s₁ hs₁ => ?_, fun _ s₁ hs₁ y hy => ?_⟩
  · dsimp only [lazyInvLeft] at hs₁
    rw [ProbComp.eval_pure] at hs₁
    erw [PMF.mem_support_pure_iff] at hs₁
    subst hs₁
    trivial
  · rcases s₁ with _ | b
    · exact False.elim hs₁
    · change y ∈ (Machine.closeEval (pure (b, some false))).support at hy
      rw [Machine.closeEval_pure] at hy
      erw [PMF.mem_support_pure_iff] at hy
      cases hy
      trivial

private theorem closeTo_lazyInv_step (κ : ℕ) (q : Unit) (s₁ : Option Bool) (hs : invOptBool s₁) :
    CloseTo
      ((Machine.closeEval ((lazyInvLeft.handle q).run s₁)).bind
        fun y => (optBoolKernel y.2).map (y.1, ·))
      ((optBoolKernel s₁).bind fun s₂ =>
        Machine.closeEval (((eagerCoinRight κ).handle q).run s₂))
      (((1 : ℝ≥0) / (2 : ℝ≥0) ^ (κ + 1) : ℝ≥0) : ℝ≥0∞) := by
  rcases s₁ with _ | b
  · exact False.elim hs
  · cases b
    · have hL :
          ((Machine.closeEval ((lazyInvLeft.handle q).run (some false))).bind
            fun y => (optBoolKernel y.2).map (y.1, ·)) =
            PMF.pure (false, false) := by
        change (Machine.closeEval (pure (false, some false))).bind _ = _
        rw [Machine.closeEval_pure]
        erw [PMF.pure_bind]
        simp [optBoolKernel]
      have hR :
          ((optBoolKernel (some false)).bind fun s₂ =>
            Machine.closeEval (((eagerCoinRight κ).handle q).run s₂)) =
            ((PMF.uniformOfFintype (Fin (2 ^ (κ + 1)))).map fun r => decide (r.val = 0)).map
              (·, false) := by
        dsimp only [optBoolKernel, eagerCoinRight]
        simp only [PMF.pure_bind, StateT.run, Machine.closeEval_sample, ProbComp.eval_uniform,
          bind_pure_comp, Machine.closeEval_map, Bool.false_or]
        rw [PMF.map_comp]
        rfl
      erw [hL, hR]
      have hbad :
          ((PMF.uniformOfFintype (Fin (2 ^ (κ + 1)))).map fun r : Fin (2 ^ (κ + 1)) =>
              decide (r.val = 0)) true =
            ((1 : ℝ≥0) / (2 : ℝ≥0) ^ (κ + 1) : ℝ≥0) := by
        rw [PMF.map_apply]
        trans ∑' r : Fin (2 ^ (κ + 1)), if r = 0 then ((2 : ℝ≥0∞) ^ (κ + 1))⁻¹ else 0
        · refine tsum_congr fun r => ?_
          by_cases hr : r = 0
          · subst hr; simp [PMF.uniformOfFintype_apply]
          · have hne : r.val ≠ 0 := Fin.val_ne_of_ne hr
            simp [hr, hne]
        · rw [tsum_ite_eq, one_div, ENNReal.coe_inv (pow_ne_zero (κ + 1) (by norm_num)),
            ENNReal.coe_pow, ENNReal.coe_ofNat]
      have hclose :
          CloseTo
            ((PMF.uniformOfFintype (Fin (2 ^ (κ + 1)))).map fun r : Fin (2 ^ (κ + 1)) =>
              decide (r.val = 0))
            (PMF.pure false)
            (((1 : ℝ≥0) / (2 : ℝ≥0) ^ (κ + 1) : ℝ≥0) : ℝ≥0∞) := by
        refine closeTo_pure_iff.mpr ?_
        have hcompl : ({false}ᶜ : Set Bool) = {true} := by ext x; cases x <;> simp
        rw [hcompl, PMF.toOuterMeasure_apply_singleton, hbad]
      simpa only [PMF.pure_map] using CloseTo.symm (hclose.map (·, false))
    · exact False.elim hs

example (κ q : ℕ) (prog : ProbOracleComp (fun _ : Unit => Bool) Bool)
    (hprog : prog.IsQueryBounded q) :
    CloseTo
        ((Machine.closeEval (lazyInvLeft.runFrom prog (some false))).bind
          fun y => (optBoolKernel y.2).map (y.1, ·))
        ((optBoolKernel (some false)).bind fun s₂ =>
          Machine.closeEval ((eagerCoinRight κ).runFrom prog s₂))
        (q * (((1 : ℝ≥0) / (2 : ℝ≥0) ^ (κ + 1) : ℝ≥0) : ℝ≥0∞)) ∧
      CloseTo (lazyInvLeft.run prog).eval ((eagerCoinRight κ).run prog).eval
        (0 + q * (((1 : ℝ≥0) / (2 : ℝ≥0) ^ (κ + 1) : ℝ≥0) : ℝ≥0∞)) ∧
      Game.IndistinguishableWithin
        (kernelMachineGame fun _ => lazyInvLeft) (kernelMachineGame eagerCoinRight)
        (fun κ' n (D : ℕ → ProbOracleComp (fun _ : Unit => Bool) Bool) =>
          (D κ').IsQueryBounded n)
        (fun κ' n => 0 + n * ((1 : ℝ≥0) / (2 : ℝ≥0) ^ (κ' + 1))) :=
  ⟨Machine.closeTo_closeEval_runFrom_kernel lazyInvLeft (eagerCoinRight κ) invOptBool
      optBoolKernel (closeTo_lazyInv_step κ) lazyInv_keep.2 hprog (some false) trivial,
    Machine.closeTo_eval_run_kernel lazyInvLeft (eagerCoinRight κ) invOptBool optBoolKernel
      (lazyInv_init_closeTo κ) lazyInv_keep.1 (closeTo_lazyInv_step κ)
      lazyInv_keep.2 hprog,
    kernel_indistinguishableWithin (fun _ => lazyInvLeft) eagerCoinRight
      (fun _ => invOptBool) (fun _ => optBoolKernel) lazyInv_init_closeTo
      (fun _ => lazyInv_keep.1) closeTo_lazyInv_step
      (fun _ => lazyInv_keep.2)⟩

/-! ### 2. Exact (`0`-error) unbounded kernel intertwining -/

private noncomputable def exactLazyCoin : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Unit
  init := pure ()
  handle _ s := do
    let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
    return (b, s)

private noncomputable def exactEagerCoin : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Bool
  init := ProbComp.uniform Bool
  handle _ b := do
    let next ← ProbOracleComp.sample (ProbComp.uniform Bool)
    return (b, next)

private noncomputable def exactCoinKernel : Unit → PMF Bool :=
  fun _ => PMF.uniformOfFintype Bool

private theorem exactCoin_init :
    exactEagerCoin.init.eval = exactLazyCoin.init.eval.bind exactCoinKernel := by
  simp [exactEagerCoin, exactLazyCoin, exactCoinKernel]

private theorem exactCoin_step (q : Unit) (s₁ : Unit) (_ : True) :
    (exactCoinKernel s₁).bind (fun s₂ => Machine.closeEval ((exactEagerCoin.handle q).run s₂)) =
      (Machine.closeEval ((exactLazyCoin.handle q).run s₁)).bind
        fun y => (exactCoinKernel y.2).map (y.1, ·) := by
  dsimp only [exactCoinKernel, exactEagerCoin, exactLazyCoin]
  have hL : ∀ s₂ : Bool,
      Machine.closeEval (StateT.run (fun b => do
        let next ← ProbOracleComp.sample (ProbComp.uniform Bool)
        pure (b, next)) s₂) =
        (PMF.uniformOfFintype Bool).map (s₂, ·) := fun s₂ => by
    simp only [StateT.run, Machine.closeEval_sample, ProbComp.eval_uniform, bind_pure_comp,
      Machine.closeEval_map]
  have hR :
      Machine.closeEval (StateT.run (fun s => do
        let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
        pure (b, s)) s₁) =
        (PMF.uniformOfFintype Bool).map (·, s₁) := by
    simp only [StateT.run, Machine.closeEval_sample, ProbComp.eval_uniform, bind_pure_comp,
      Machine.closeEval_map]
  erw [Probability.PMF.bind_congr_on_support _ _ _ fun s₂ _ => hL s₂, hR]
  simp only [PMF.bind_map]
  pmf_swap

example {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ProbOracleComp (fun _ : Unit => Bool) Bool) → Prop) :
    Game.IndistinguishableWithin
      (kernelMachineGame fun _ => exactLazyCoin)
      (kernelMachineGame fun _ => exactEagerCoin)
      Within (fun _ _ => 0) :=
  kernel_exact_indistinguishableWithin (fun _ => exactLazyCoin) (fun _ => exactEagerCoin)
    (fun _ _ => True) (fun _ => exactCoinKernel) (fun _ => exactCoin_init)
    (fun _ _ _ => trivial) (fun _ => exactCoin_step) (fun _ _ _ _ _ _ => trivial) Within

private noncomputable abbrev exactCoinProto
    (M : Machine OracleSpec.empty (fun _ : Unit => Bool)) :
    Protocol 2 Unit Bool Unit Unit :=
  fun _ _ => {
    State := M.State
    init := M.init
    handle
      | .inl (i, _) => fun s =>
        if i = 0 then do
          let r ← M.handle () s
          return (some r.1, r.2)
        else
          return (none, s)
      | .inr _ => fun s => pure ((), s)
  }

private theorem exactCoinProto_step (q : (Fin 2 × Unit) ⊕ Unit) (s₁ : Unit) (_ : True) :
    (exactCoinKernel s₁).bind (fun s₂ =>
        Machine.closeEval (((exactCoinProto exactEagerCoin 0 ∅).handle q).run s₂)) =
      (Machine.closeEval (((exactCoinProto exactLazyCoin 0 ∅).handle q).run s₁)).bind
        fun y => (exactCoinKernel y.2).map (y.1, ·) := by
  rcases q with ⟨i, x⟩ | _
  · by_cases hi : i = 0
    · subst hi
      simp only [exactCoinProto, ↓reduceIte]
      have hL : ∀ s₂ : Bool,
          Machine.closeEval (StateT.run (fun s => do
            let r ← exactEagerCoin.handle () s
            pure (some r.1, r.2)) s₂) =
            (Machine.closeEval ((exactEagerCoin.handle ()).run s₂)).map
              fun p => (some p.1, p.2) := fun s₂ => by
        simp only [StateT.run, bind_pure_comp, Machine.closeEval_map]
      have hR :
          Machine.closeEval (StateT.run (fun s => do
            let r ← exactLazyCoin.handle () s
            pure (some r.1, r.2)) s₁) =
            (Machine.closeEval ((exactLazyCoin.handle ()).run s₁)).map
              fun p => (some p.1, p.2) := by
        simp only [StateT.run, bind_pure_comp, Machine.closeEval_map]
      erw [Probability.PMF.bind_congr_on_support _ _ _ fun s₂ _ => hL s₂, hR, PMF.bind_map]
      have h := congrArg (PMF.map fun p => (some p.1, p.2)) (exactCoin_step () s₁ trivial)
      dsimp only [exactEagerCoin, exactLazyCoin] at h ⊢
      rw [PMF.map_bind, PMF.map_bind] at h
      simpa only [PMF.map_comp, Function.comp_def] using h
    · simp only [exactCoinProto, hi, ↓reduceIte]
      change ((exactCoinKernel s₁).bind fun s₂ => Machine.closeEval (pure (none, s₂))) =
        (Machine.closeEval (pure (none, s₁))).bind fun y =>
          (exactCoinKernel y.2).map (y.1, ·)
      simp only [Machine.closeEval_pure, PMF.pure_bind]
      rfl
  · change ((exactCoinKernel s₁).bind fun s₂ => Machine.closeEval (pure ((), s₂))) =
      (Machine.closeEval (pure ((), s₁))).bind fun y =>
        (exactCoinKernel y.2).map (y.1, ·)
    simp only [Machine.closeEval_pure, PMF.pure_bind]
    rfl

private theorem exactCoinProto_init (κ : ℕ) (C : Finset (Fin 2)) :
    (exactCoinProto exactEagerCoin κ C).init.eval =
      (exactCoinProto exactLazyCoin κ C).init.eval.bind exactCoinKernel :=
  exactCoin_init

example {Resource : Type*}
    (Within : ℕ → Resource → UCTest 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit) →
      Prop) :
    Game.IndistinguishableWithin
        (ucDummyGame (exactCoinProto exactLazyCoin))
        (ucDummyGame (exactCoinProto exactEagerCoin))
        Within (fun _ _ => 0) ∧
      EmulatesDummyWithin
        (exactCoinProto exactLazyCoin) (exactCoinProto exactEagerCoin) 1 (fun _ _ => 0) :=
  ⟨kernel_ucDummy_exact_indistinguishableWithin
      (fun _ _ _ => True) (fun _ _ => exactCoinKernel) exactCoinProto_init
      (fun _ _ _ _ => trivial) (fun _ _ => exactCoinProto_step)
      (fun _ _ _ _ _ _ _ => trivial) Within,
    emulatesDummyWithin_of_kernel_eq
      (fun _ _ _ => True) (fun _ _ => exactCoinKernel) exactCoinProto_init
      (fun _ _ _ _ => trivial) (fun _ _ => exactCoinProto_step)
      (fun _ _ _ _ _ _ _ => trivial)⟩

/-! ### 3. Approximate UC protocol transfer and non-vacuous execution -/

private noncomputable abbrev ampProto
    (M : ℕ → Machine OracleSpec.empty (fun _ : Unit => Bool)) :
    Protocol 2 Unit Bool Unit Unit :=
  fun κ _ => {
    State := (M κ).State
    init := (M κ).init
    handle
      | .inl (i, _) => fun s =>
        if i = 0 then do
          let r ← (M κ).handle () s
          return (some r.1, r.2)
        else
          return (none, s)
      | .inr _ => fun s => pure ((), s)
  }

private theorem ampProto_step (κ : ℕ) (C : Finset (Fin 2)) (q : (Fin 2 × Unit) ⊕ Unit)
    (s₁ : Unit) (_ : True) :
    CloseTo
      ((Machine.closeEval (((ampProto (fun _ => kernelAmpLeft) κ C).handle q).run s₁)).bind
        fun y => (kernelAmpKernel κ y.2).map (y.1, ·))
      ((kernelAmpKernel κ s₁).bind fun s₂ =>
        Machine.closeEval (((ampProto kernelAmpRight κ C).handle q).run s₂))
      (((1 : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ≥0∞) := by
  rcases q with ⟨i, x⟩ | _
  · by_cases hi : i = 0
    · subst hi
      simp only [ampProto, ↓reduceIte]
      have hL :
          Machine.closeEval (StateT.run (fun s => do
            let r ← kernelAmpLeft.handle () s
            pure (some r.1, r.2)) s₁) =
            (Machine.closeEval ((kernelAmpLeft.handle ()).run s₁)).map
              fun p => (some p.1, p.2) := by
        simp only [StateT.run, bind_pure_comp, Machine.closeEval_map]
      have hR : ∀ s₂ : (kernelAmpRight κ).State,
          Machine.closeEval (StateT.run (fun s => do
            let r ← (kernelAmpRight κ).handle () s
            pure (some r.1, r.2)) s₂) =
            (Machine.closeEval (((kernelAmpRight κ).handle ()).run s₂)).map
              fun p => (some p.1, p.2) := fun s₂ => by
        simp only [StateT.run, bind_pure_comp, Machine.closeEval_map]
      erw [hL, Probability.PMF.bind_congr_on_support _ _ _ fun s₂ _ => hR s₂, PMF.bind_map]
      have h := (closeTo_kernelAmp_step κ s₁).map fun p => ((some p.1 : Option Bool), p.2)
      dsimp only [kernelAmpRight, kernelAmpLeft] at h ⊢
      rw [PMF.map_bind, PMF.map_bind] at h
      simp only [PMF.map_comp, Function.comp_def] at h
      exact h
    · simp only [ampProto, hi, ↓reduceIte]
      change CloseTo
        ((Machine.closeEval (pure (none, s₁))).bind fun y => (kernelAmpKernel κ y.2).map (y.1, ·))
        ((kernelAmpKernel κ s₁).bind fun s₂ => Machine.closeEval (pure (none, s₂)))
        (((1 : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ≥0∞)
      simp only [Machine.closeEval_pure, PMF.pure_bind]
      exact (CloseTo.refl _).mono zero_le
  · change CloseTo
      ((Machine.closeEval (pure ((), s₁))).bind fun y => (kernelAmpKernel κ y.2).map (y.1, ·))
      ((kernelAmpKernel κ s₁).bind fun s₂ => Machine.closeEval (pure ((), s₂)))
      (((1 : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ≥0∞)
    simp only [Machine.closeEval_pure, PMF.pure_bind]
    exact (CloseTo.refl _).mono zero_le

private theorem ampProto_init (κ : ℕ) (C : Finset (Fin 2)) :
    CloseTo
      (((ampProto (fun _ => kernelAmpLeft) κ C).init.eval).bind (kernelAmpKernel κ))
      (ampProto kernelAmpRight κ C).init.eval 0 := by
  erw [kernelAmp_init_eq κ]
  exact CloseTo.refl _

example (C : Finset (Fin 2)) (q : (Fin 2 × Unit) ⊕ RoutedNetQ 2 Unit Unit) (s₁ : Unit) :
    CloseTo
      ((Machine.closeEval (((corruptRouter C
          (ampProto (fun _ => kernelAmpLeft) 1 C)).handle q).run s₁)).bind
        fun y => (kernelAmpKernel 1 y.2).map (y.1, ·))
      ((kernelAmpKernel 1 s₁).bind fun s₂ =>
        Machine.closeEval (((corruptRouter C (ampProto kernelAmpRight 1 C)).handle q).run s₂))
      (((1 : ℝ≥0) / (2 : ℝ≥0) ^ 1 : ℝ≥0) : ℝ≥0∞) :=
  closeTo_closeEval_corruptRouter_kernel C
    (ampProto (fun _ => kernelAmpLeft) 1 C) (ampProto kernelAmpRight 1 C)
    (fun _ => True) (kernelAmpKernel 1) (ampProto_step 1 C) q s₁ trivial

example :
    Game.IndistinguishableWithin
      (ucDummyGame (ampProto fun _ => kernelAmpLeft))
      (ucDummyGame (ampProto kernelAmpRight))
      ucWithinCalls (fun κ qZ => 0 + qZ * ((1 : ℝ≥0) / (2 : ℝ≥0) ^ κ)) :=
  kernel_ucDummy_indistinguishableWithin
    (π₁ := ampProto fun _ => kernelAmpLeft) (π₂ := ampProto kernelAmpRight)
    (fun _ _ _ => True) (fun κ _ => kernelAmpKernel κ)
    ampProto_init (fun _ _ _ _ => trivial) ampProto_step (fun _ _ _ _ _ _ _ => trivial)

example (A : ExecAdversary 2 Unit Bool Unit Unit Unit Unit) {qA : ℕ → ℕ}
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    Game.IndistinguishableWithin
      (ucGame (ampProto fun _ => kernelAmpLeft) A)
      (ucGame (ampProto kernelAmpRight) A)
      ucWithinCalls (fun κ qZ => 0 + ucAbsorbBound qZ (qA κ) * ((1 : ℝ≥0) / (2 : ℝ≥0) ^ κ)) :=
  kernel_ucGame_indistinguishableWithin
    (π₁ := ampProto fun _ => kernelAmpLeft) (π₂ := ampProto kernelAmpRight)
    (fun _ _ _ => True) (fun κ _ => kernelAmpKernel κ)
    ampProto_init (fun _ _ _ _ => trivial) ampProto_step (fun _ _ _ _ _ _ _ => trivial) A hA

example :
    EmulatesDummyWithin (ampProto fun _ => kernelAmpLeft) (ampProto kernelAmpRight) 1
      (fun pZ κ => 0 + pZ.eval κ * ((1 : ℝ≥0) / (2 : ℝ≥0) ^ κ)) :=
  emulatesDummyWithin_of_kernel_closeTo
    (π₁ := ampProto fun _ => kernelAmpLeft) (π₂ := ampProto kernelAmpRight)
    (fun _ _ _ => True) (fun κ _ => kernelAmpKernel κ)
    ampProto_init (fun _ _ _ _ => trivial) ampProto_step (fun _ _ _ _ _ _ _ => trivial)

private def ampParty0Env :
    Environment 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit) :=
  fun _ _ => do
    let r ← queryParty 0 ()
    return r.getD false

example :
    Game.advantage
      (ucDummyGame (ampProto fun _ => kernelAmpLeft) ⟨{1}, ampParty0Env, []⟩ 1)
      (ucDummyGame (ampProto kernelAmpRight) ⟨{1}, ampParty0Env, []⟩ 1) = (1 / 2 : ℝ≥0) := by
  have heval (M : ℕ → Machine OracleSpec.empty (fun _ : Unit => Bool)) :
      ucDummyGame (ampProto M) ⟨{1}, ampParty0Env, []⟩ 1 =
        ((M 1).run (kernelAmpDist 1)).eval := by
    rw [ucDummyGame, ucGame, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval,
      Machine.eval_run_eq_bind_closeEval]
    change (M 1).init.eval.bind (fun s =>
        PMF.map Prod.fst (Machine.closeEval
          ((corruptRouter {1} (ampProto M 1 {1})).runFrom (ampParty0Env 1 []) s))) =
      (M 1).init.eval.bind (fun s =>
        PMF.map Prod.fst (Machine.closeEval ((M 1).runFrom (kernelAmpDist 1) s)))
    refine Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    have hlink :
        (corruptRouter {1} (ampProto M 1 {1})).runFrom (ampParty0Env 1 []) s =
          ((M 1).handle ()).run s := by
      dsimp only [ampParty0Env, queryParty]
      erw [Machine.runFrom_bind, Machine.runFrom_query]
      simp only [Machine.runFrom_pure]
      erw [corruptRouter_handle_inl_of_notMem _ _
        (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))]
      change Bind.bind (do
          let r ← (M 1).handle () s
          pure (some r.1, r.2))
        (fun x => pure (x.1.getD false, x.2)) = ((M 1).handle ()).run s
      rw [bind_assoc]
      simp only [pure_bind, Option.getD_some, Prod.mk.eta, bind_pure]
      rfl
    have hdist :
        (M 1).runFrom (kernelAmpDist 1) s = ((M 1).handle ()).run s := by
      dsimp only [kernelAmpDist]
      rw [Machine.runFrom_bind, Machine.runFrom_query]
      simp only [pure_bind, Machine.runFrom_pure, Bool.or_false, Prod.mk.eta, bind_pure]
    rw [hlink, hdist]
    rfl
  rw [heval (fun _ => kernelAmpLeft), heval kernelAmpRight]
  have hval : (1 : ℝ≥0) - (1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ 1) ^ 1 = 1 / 2 := by
    rw [pow_one, show (1 : ℝ≥0) - 1 / (2 : ℝ≥0) ^ 1 = 1 / 2 from tsub_eq_of_eq_add (by norm_num),
      show (1 : ℝ≥0) - 1 / 2 = 1 / 2 from tsub_eq_of_eq_add (by norm_num)]
  simpa only [kernelMachineGame, hval] using advantage_kernelAmp_eq 1 1

example :
    (kernelAmpLeft.run (kernelAmpDist 2)).eval = PMF.pure false ∧
      ((kernelAmpRight 1).run (kernelAmpDist 2)).eval false = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨eval_kernelAmpLeft_eq_pure_false 2, ?_⟩
  rw [eval_kernelAmpRight_apply_false 1 2,
    show (1 : ℝ≥0) - 1 / (2 : ℝ≥0) ^ 1 = 1 / 2 from tsub_eq_of_eq_add (by norm_num)]
  norm_num

/-! ### 4. Sharpness separations via `Game.IndistinguishableWithin.not_of_lt` -/

/-- General amplification sharpness: no `Game.IndistinguishableWithin` bound strictly below
`1 - (1 - 1 / 2 ^ L) ^ q` holds for `kernelAmpLeft` vs `kernelAmpRight` at `(L, q)`. -/
example (L q : ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hε : ε L q < 1 - (1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ L) ^ q) :
    ¬ Game.IndistinguishableWithin
      (kernelMachineGame fun _ => kernelAmpLeft)
      (kernelMachineGame kernelAmpRight)
      (fun κ n (D : ℕ → ProbOracleComp (fun _ : Unit => Bool) Bool) => (D κ).IsQueryBounded n)
      ε :=
  Game.IndistinguishableWithin.not_of_lt L q (fun _ => kernelAmpDist q)
    (kernelAmpDist_isQueryBounded q)
    (lt_of_lt_of_eq hε (advantage_kernelAmp_eq L q).symm)

/-- Constant-factor sharpness (`L = 1, q = 2`): at `δ = 1 / 2`, two queries achieve advantage
`3 / 4 > 1 / 2`, refuting `1 * δ` (no `q`-amplification). -/
example :
    ¬ Game.IndistinguishableWithin
      (kernelMachineGame fun _ => kernelAmpLeft)
      (kernelMachineGame kernelAmpRight)
      (fun κ n (D : ℕ → ProbOracleComp (fun _ : Unit => Bool) Bool) => (D κ).IsQueryBounded n)
      (fun κ _ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ κ) :=
  Game.IndistinguishableWithin.not_of_lt 1 2 (fun _ => kernelAmpDist 2)
    (kernelAmpDist_isQueryBounded 2)
    (lt_of_lt_of_eq (by
      rw [show (1 : ℝ≥0) - 1 / (2 : ℝ≥0) ^ 1 = 1 / 2 from tsub_eq_of_eq_add (by norm_num),
        show (1 : ℝ≥0) - (1 / 2 : ℝ≥0) ^ 2 = 3 / 4 from tsub_eq_of_eq_add (by norm_num)]
      norm_num) (advantage_kernelAmp_eq 1 2).symm)

/-- Sub-`q` amplification sharpness (`L = 2, q = 3`): at `δ = 1 / 4`, three queries achieve
advantage `37 / 64 > 1 / 2 = 2 * δ`. -/
example :
    ¬ Game.IndistinguishableWithin
      (kernelMachineGame fun _ => kernelAmpLeft)
      (kernelMachineGame kernelAmpRight)
      (fun κ n (D : ℕ → ProbOracleComp (fun _ : Unit => Bool) Bool) => (D κ).IsQueryBounded n)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.IndistinguishableWithin.not_of_lt 2 3 (fun _ => kernelAmpDist 3)
    (kernelAmpDist_isQueryBounded 3)
    (lt_of_lt_of_eq (by
      rw [show (1 : ℝ≥0) - 1 / (2 : ℝ≥0) ^ 2 = 3 / 4 from tsub_eq_of_eq_add (by norm_num),
        show (1 : ℝ≥0) - (3 / 4 : ℝ≥0) ^ 3 = 37 / 64 from tsub_eq_of_eq_add (by norm_num)]
      norm_num) (advantage_kernelAmp_eq 2 3).symm)

/-- Consistency check: at `(L, q) = (1, 2)`, the upper bound `2 * (1 / 2) = 1` strictly covers
the exact achieved advantage `3 / 4`. -/
example :
    Game.advantage (kernelMachineGame (fun _ => kernelAmpLeft) (fun _ => kernelAmpDist 2) 1)
        (kernelMachineGame kernelAmpRight (fun _ => kernelAmpDist 2) 1) ≤
      (2 : ℝ≥0) * ((1 : ℝ≥0) / (2 : ℝ≥0) ^ 1) := by
  rw [advantage_kernelAmp_eq 1 2]
  norm_num

/-- `1`-query step-mismatch sharpness: `kernelMismatch_init_eq` gives `0` initial error, yet
`kernelAmpDist 1` refutes any bound below `1` (`eval_kernelMismatchRight_eq_pure_true`). -/
example (κ : ℕ) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ 1 < 1) :
    ¬ Game.IndistinguishableWithin
      (kernelMachineGame fun _ => kernelAmpLeft)
      (kernelMachineGame fun _ => kernelMismatchRight)
      (fun κ' n (D : ℕ → ProbOracleComp (fun _ : Unit => Bool) Bool) => (D κ').IsQueryBounded n)
      ε := by
  have _ := kernelMismatch_init_eq
  have _ := eval_kernelMismatchRight_eq_pure_true
  exact Game.IndistinguishableWithin.not_of_lt κ 1 (fun _ => kernelAmpDist 1)
    (kernelAmpDist_isQueryBounded 1)
    (lt_of_lt_of_eq hε (advantage_kernelMismatch_eq_one κ).symm)

/-- `1`-query init-mismatch sharpness: `kernelInitMismatch_step_eq` gives `0` step error, yet
`kernelAmpDist 1` refutes any bound below `1` (`eval_kernelInitMismatchRight_eq_pure_true`). -/
example (κ : ℕ) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ 1 < 1) :
    ¬ Game.IndistinguishableWithin
      (kernelMachineGame fun _ => kernelAmpLeft)
      (kernelMachineGame fun _ => kernelInitMismatchRight)
      (fun κ' n (D : ℕ → ProbOracleComp (fun _ : Unit => Bool) Bool) => (D κ').IsQueryBounded n)
      ε := by
  have _ := kernelInitMismatch_step_eq ()
  have _ := eval_kernelInitMismatchRight_eq_pure_true
  exact Game.IndistinguishableWithin.not_of_lt κ 1 (fun _ => kernelAmpDist 1)
    (kernelAmpDist_isQueryBounded 1)
    (lt_of_lt_of_eq hε (advantage_kernelInitMismatch_eq_one κ).symm)

end CslibFrontierTests.Crypto.ConcreteUcKernelIntertwine
