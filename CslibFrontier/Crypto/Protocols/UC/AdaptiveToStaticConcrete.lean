/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStatic
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticSeparation
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete `Game.IndistinguishableWithin` adaptive-to-static UC transfers and separation sharpness

Original library infrastructure equipping static-from-adaptive UC emulation
(`CslibFrontier.Crypto.Protocols.UC.AdaptiveToStatic`) and the erasing static-vs-adaptive
separation (`CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticSeparation`) with direct concrete
`Game.IndistinguishableWithin` transfers, `composeAdaptive_indistinguishableWithin` composition,
and sharp query-budget bounds over `AdaptiveTest` (`AdaptiveConcrete.lean`).

## Model and scope

* All definitions and theorems live in `cslib-frontier`'s statistical, unbounded-local-computation,
  snapshot, call-bounded, fixed-`n`-party adaptive UC port model (`CorruptionMode` and
  `PartyMemory`; #6043, #11047). They do not formalize [Canetti2020]'s PPT ITM runtime model or
  §7.1.1's write-once storage restriction, and `.static` mode inside `adaptiveRouter` still returns
  corruption reports for already-corrupted parties `i ∈ A.initial κ`.
* `AdaptiveEnvWithin` (`OracleComp.IsQueryBounded`) and `Machine.IsBounded` charge `1` per
  **external oracle query and private random sample**, whereas `AdaptiveEnvWithinExternal`
  (`ProbOracleComp.IsQueryBounded`) charges `1` per **external oracle query only** (private random
  samples are free).
* `ucAdaptiveGame` and `ucAdaptiveDummyGame` provide concrete `Game` adapters definitionally equal
  to `AdaptiveConcrete.adaptiveWorld`, aligning naming with `ConcreteCalls.ucGame` and
  `ConcreteCalls.ucDummyGame`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ucAdaptiveGame`, `Cslib.Crypto.Protocols.UC.ucAdaptiveDummyGame`:
  concrete `Game` adapters for `adaptiveExec` and `adaptiveDummyAdversary`.
* `Cslib.Crypto.Protocols.UC.clampStatusPostTest`, `Cslib.Crypto.Protocols.UC.clampStatusCheckTest`:
  `.status`-checking tests constructed in the concrete adaptive-to-static reduction.
* `Cslib.Crypto.Protocols.UC.AdaptiveEnvWithinExternal`: external-query-only budget predicate on
  `AdaptiveTest`.
* `Cslib.Crypto.Protocols.UC.sepStaticDummySim`: `0`-call static simulator for `staticVsAdaptReal`
  against `staticVsAdaptIdeal`.
* `Cslib.Crypto.Protocols.UC.sepAdaptTest`, `Cslib.Crypto.Protocols.UC.sepAdaptActivateCorruptTest`,
  `Cslib.Crypto.Protocols.UC.sepAdaptImmediateCorruptTest`: concrete separating tests for
  `staticVsAdaptReal` vs `staticVsAdaptIdeal`.

## Main results

* `Cslib.Crypto.Protocols.UC.isBounded_clampStatic`: pointwise per-activation call-budget
  preservation for `AdaptiveAdversary.clampStatic` at fixed `κ` and `qA`.
* `Cslib.Crypto.Protocols.UC.ucAdaptiveGame_static_eq_adaptive_clampStatic`: `Game` equivalence
  between `.static` execution and clamped `.adaptive` execution across all `AdaptiveTest`s.
* `Cslib.Crypto.Protocols.UC.static_indistinguishableWithin_of_adaptive_within`,
  `Cslib.Crypto.Protocols.UC.static_indistinguishableWithin_of_adaptive`: concrete `.adaptive` to
  `.static` `Game.IndistinguishableWithin` transfers over arbitrary `{Resource : Type*}` and
  under `AdaptiveEnvWithin` (`qZ ↦ qZ + 1`), preserving explicit simulator budgets `qS`.
* `Cslib.Crypto.Protocols.UC.static_of_adaptive_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.static_composeAdaptive_indistinguishableWithin`: concrete `.static`
  black-box realization and single-session `composeAdaptive` composition from `.adaptive`
  dummy-adversary realizations.
* `Cslib.Crypto.Protocols.UC.sepAdapt_static_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.sepAdapt_static_indistinguishableWithin`: unconditional `0`-error
  `.static` bounds for `staticVsAdaptReal` vs `staticVsAdaptIdeal` over arbitrary
  `{Resource : Type*}` and `Within`.
* `Cslib.Crypto.Protocols.UC.sepAdapt_adaptive_oneQuery_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.sepAdapt_twoCall_advantage_sum_eq_one`,
  `Cslib.Crypto.Protocols.UC.sepAdapt_adaptive_advantage_eq_half`: sharp query/call-budget
  threshold (`0` error against `≤ 1` external query, `1` combined deterministic advantage at `≤ 2`
  total calls, and exact `1 / 2` single-distinguisher advantage for `sepAdaptTest` at `2` external
  queries / `3` total calls).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4.3, 7.1, 7.1.1, and 7.2
  (J. ACM 67(5), Art. 28, 2020; ePrint 2000/067 of Feb 11, 2020).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open OracleComp (sumHandler)
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample
  mem_support_closeEval_pure mem_support_closeEval_bind mem_support_closeEval_map
  closeEval_bind_le mem_support_closeEval_runFrom_invariant)
open scoped ENNReal NNReal

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
  {NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ : Type}
  {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ Viewρ : Type}

/-! ### Concrete adaptive game adapters and pointwise `.clampStatic` properties -/

/-- `Game` adapter for an adaptive UC execution `adaptiveExec mode P A`, definitionally equal to
`adaptiveWorld mode P A`. -/
@[expose] noncomputable def ucAdaptiveGame (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (test : AdaptiveTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (adaptiveExec mode P A test.env κ test.aux).eval

/-- `Game` adapter for an adaptive UC execution against `adaptiveDummyAdversary C₀`. -/
@[expose] noncomputable def ucAdaptiveDummyGame (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View) (C₀ : ℕ → Finset (Fin n)) :
    AdaptiveTest n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View) → ℕ → Game :=
  ucAdaptiveGame mode P (adaptiveDummyAdversary C₀ NetQ NetR)

/-- Pointwise per-activation call-budget preservation for `AdaptiveAdversary.clampStatic` at a fixed
security parameter `κ` and call budget `qA` (without requiring a global `Polynomial` bound). -/
theorem isBounded_clampStatic
    {A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR} {κ qA : ℕ}
    (hA : (A.machine κ).IsBounded qA) :
    (A.clampStatic.machine κ).IsBounded qA :=
  ⟨hA.1, fun q s => OracleComp.IsCostBounded.interpret (fun
    | .inr (.corrupt i) => by
      dsimp only [sumHandler, Sum.elim_inr]
      split_ifs
      exacts [OracleComp.IsCostBounded.query _, OracleComp.IsCostBounded.pure _ 1]
    | .inl _ | .inr (.party _ _) | .inr (.net _) => .query _) (hA.2 q s)⟩

/-- Static-mode `ucAdaptiveGame` agrees across all `AdaptiveTest`s with `.adaptive`-mode execution
of the clamped adversary `A.clampStatic`. -/
theorem ucAdaptiveGame_static_eq_adaptive_clampStatic
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) :
    ucAdaptiveGame .static P A = ucAdaptiveGame .adaptive P A.clampStatic := by
  funext test κ
  exact congrArg ProbComp.eval
    (adaptiveExec_static_eq_adaptive_clampStatic P A test.env κ test.aux)

/-! ### Status-check distinguisher tests and concrete `.adaptive` → `.static` transfers -/

/-- Post-execution `.status`-check test: runs `test.env κ test.aux`, queries `.status`, and accepts
iff the output equals `target` and the final corruption set equals `C₀`. -/
@[expose] def clampStatusPostTest (C₀ : Finset (Fin n))
    (test : AdaptiveTest n In Out AdvQ AdvR) (κ : ℕ) (target : Bool) :
    AdaptiveTest n In Out AdvQ AdvR where
  env _ _ := do
    let b ← test.env κ test.aux
    let C : Finset (Fin n) ←
      ProbOracleComp.query (spec := adaptiveExecSpec n In Out AdvQ AdvR) (.inl .status)
    pure ((b == target) && decide (C = C₀))
  aux := test.aux

/-- Initial `.status`-check test: queries `.status` and accepts iff the initial corruption set
equals `C₀`. -/
@[expose] def clampStatusCheckTest (C₀ : Finset (Fin n))
    (aux : List Bool) : AdaptiveTest n In Out AdvQ AdvR where
  env _ _ := do
    let C : Finset (Fin n) ←
      ProbOracleComp.query (spec := adaptiveExecSpec n In Out AdvQ AdvR) (.inl .status)
    pure (decide (C = C₀))
  aux := aux

/-- Appending one `.status` query increases the `AdaptiveEnvWithin` call budget by `1`. -/
theorem adaptiveEnvWithin_clampStatusPostTest (C₀ : Finset (Fin n))
    {test : AdaptiveTest n In Out AdvQ AdvR} {κ qZ : ℕ}
    (hZ : AdaptiveEnvWithin κ qZ test) (target : Bool) :
    AdaptiveEnvWithin κ (qZ + 1) (clampStatusPostTest C₀ test κ target) :=
  hZ.bind fun _ => (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    .pure _ 0

/-- `clampStatusCheckTest` fits in any `qZ + 1` budget under `AdaptiveEnvWithin`. -/
theorem adaptiveEnvWithin_clampStatusCheckTest (C₀ : Finset (Fin n))
    (aux : List Bool) (κ qZ : ℕ) :
    AdaptiveEnvWithin κ (qZ + 1)
      (clampStatusCheckTest C₀ aux : AdaptiveTest n In Out AdvQ AdvR) :=
  ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => .pure _ 0).mono
    (by omega)

private noncomputable def execState (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    {α : Type} (program : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α) (κ : ℕ) :
    PMF (α × ((A.machine κ).State × AdaptiveRouterState (P.machine κ).State View n)) :=
  closeEval (ProbOracleComp.sample (adaptiveExecMachine mode P A κ).init >>=
    fun s => (adaptiveExecMachine mode P A κ).runFrom program s)

private def clampRouterHandler (C₀ : Finset (Fin n)) :
    AdaptiveNetQ n In NetQ →
      ProbOracleComp (adaptiveProtocolSpec n In Out NetQ NetR View) (AdaptiveNetR Out NetR View)
  | .party i x =>
      ProbOracleComp.query (spec := adaptiveProtocolSpec n In Out NetQ NetR View)
        (.inr (.party i x))
  | .corrupt i =>
      if i ∈ C₀ then
        ProbOracleComp.query (spec := adaptiveProtocolSpec n In Out NetQ NetR View)
          (.inr (.corrupt i))
      else pure (.corrupt none)
  | .net nq =>
      ProbOracleComp.query (spec := adaptiveProtocolSpec n In Out NetQ NetR View) (.inr (.net nq))

private theorem liftAdaptiveNet_clampNetProgram (C₀ : Finset (Fin n)) {α : Type}
    (netProg : ProbOracleComp (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)) α) :
    liftAdaptiveNet (n := n) (In := In) (Out := Out) (clampNetProgram C₀ netProg) =
      OracleComp.interpret
        (sumHandler
          (fun k => OracleComp.query
            (spec := probOracleSpec (adaptiveProtocolSpec n In Out NetQ NetR View)) (.inl k))
          (clampRouterHandler C₀))
        netProg := by
  dsimp only [liftAdaptiveNet, Machine.liftRightProgram, clampNetProgram]
  erw [OracleComp.interpret_interpret]
  refine congrArg₂ OracleComp.interpret (funext fun
    | .inl _ => rfl
    | .inr (.party _ _) | .inr (.net _) => ProbOracleComp.interpret_query _ _ _
    | .inr (.corrupt i) => by
      dsimp only [sumHandler, clampRouterHandler]
      split_ifs
      exacts [ProbOracleComp.interpret_query _ _ _, rfl]) rfl

private theorem eval_adaptiveExec_eq_execState_map (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode P A Z κ z).eval = (execState mode P A (Z κ z) κ).map Prod.fst := by
  change closeEval _ = (closeEval _).map Prod.fst
  erw [closeEval_bind, closeEval_bind, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun _ => closeEval_map _ _)

private theorem eval_adaptiveExec_status_post (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR)
    (C₀ : Finset (Fin n)) (target : Bool) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode P A (clampStatusPostTest C₀ ⟨Z, z⟩ κ target).env κ z).eval =
      (execState mode P A (Z κ z) κ).map fun x =>
        (x.1 == target) && decide (x.2.2.corrupted = C₀) := by
  change closeEval _ = (closeEval _).map _
  have hrun (s : (adaptiveExecMachine mode P A κ).State) :
      Prod.fst <$> (adaptiveExecMachine mode P A κ).runFrom
          ((clampStatusPostTest C₀ ⟨Z, z⟩ κ target).env κ z) s =
        (fun x => (x.1 == target) && decide (x.2.2.corrupted = C₀)) <$>
          (adaptiveExecMachine mode P A κ).runFrom (Z κ z) s := by
    rcases s with ⟨sA, rs⟩
    dsimp only [clampStatusPostTest]
    erw [Machine.runFrom_bind, map_bind, map_eq_pure_bind]
    refine bind_congr fun ⟨b, sA', rs'⟩ => ?_
    erw [Machine.runFrom_bind, Machine.runFrom_query, adaptiveExecMachine_handle_inl_status,
      pure_bind, Machine.runFrom_pure]
    rfl
  erw [closeEval_bind, closeEval_bind, PMF.map_bind]
  exact congrArg _ (funext fun s => (congrArg closeEval (hrun s)).trans (closeEval_map _ _))

private theorem corrupted_rel_router {α : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C₀ : Finset (Fin n))
    (netProg : ProbOracleComp (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)) α)
    (InvC : Fin n → Prop) (R : Finset (Fin n) → Finset (Fin n) → Prop)
    (hR_refl : ∀ C, R C C) (hR_trans : ∀ {a b c}, R a b → R b c → R a c)
    (hinv : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q => match q with | .inr (.corrupt i) => InvC i | _ => True)
      (liftAdaptiveNet (n := n) (In := In) (Out := Out) netProg))
    (hcor : ∀ C i, InvC i → R C (if i ∈ C then C else insert i C))
    (rs : AdaptiveRouterState (P.machine κ).State View n)
    {x : α × AdaptiveRouterState (P.machine κ).State View n}
    (hx : x ∈ (closeEval ((adaptiveRouter .adaptive P κ C₀).runFrom
      (liftAdaptiveNet netProg) rs)).support) :
    R rs.corrupted x.2.corrupted := by
  refine mem_support_closeEval_runFrom_invariant (adaptiveRouter .adaptive P κ C₀)
    (fun q => match q with | .inr (.corrupt i) => InvC i | _ => True)
    (fun s₁ s₂ => R s₁.corrupted s₂.corrupted)
    (fun _ => hR_refl _) hR_trans (liftAdaptiveNet netProg) hinv rs hx
    fun q s' y hq hy => ?_
  dsimp only [adaptiveRouter, StateT.run] at s' y hy ⊢
  rcases q with (⟨i, u⟩ | _) | (⟨i, u⟩ | i | nq)
  · by_cases hi : i ∈ s'.corrupted <;> simp only [hi, ↓reduceIte] at hy
    · exact (mem_support_closeEval_pure.mp hy) ▸ hR_refl _
    · obtain ⟨_, _, hy'⟩ := mem_support_closeEval_bind.mp hy
      exact (mem_support_closeEval_pure.mp hy') ▸ hR_refl _
  · exact (mem_support_closeEval_pure.mp hy) ▸ hR_refl _
  · by_cases hi : i ∈ s'.corrupted <;> simp only [hi, ↓reduceIte] at hy
    · obtain ⟨_, _, hy'⟩ := mem_support_closeEval_bind.mp hy
      exact (mem_support_closeEval_pure.mp hy') ▸ hR_refl _
    · exact (mem_support_closeEval_pure.mp hy) ▸ hR_refl _
  · obtain rfl := mem_support_closeEval_pure.mp hy
    by_cases hi : i ∈ s'.corrupted <;> simpa [hi] using hcor s'.corrupted i hq
  · obtain ⟨_, _, hy'⟩ := mem_support_closeEval_bind.mp hy
    exact (mem_support_closeEval_pure.mp hy') ▸ hR_refl _

private theorem corrupted_rel_execMachine {α : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (κ : ℕ)
    (program : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α)
    (InvC : Fin n → Prop) (R : Finset (Fin n) → Finset (Fin n) → Prop)
    (hR_refl : ∀ C, R C C) (hR_trans : ∀ {a b c}, R a b → R b c → R a c)
    (hadv : ∀ a sA', OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q => match q with | .inr (.corrupt i) => InvC i | _ => True)
      (liftAdaptiveNet (n := n) (In := In) (Out := Out) (((A.machine κ).handle a).run sA')))
    (hcor : ∀ C i, InvC i → R C (if i ∈ C then C else insert i C))
    (sA : (A.machine κ).State) (rs : AdaptiveRouterState (P.machine κ).State View n)
    {x : α × ((A.machine κ).State × AdaptiveRouterState (P.machine κ).State View n)}
    (hx : x ∈
      (closeEval ((adaptiveExecMachine .adaptive P A κ).runFrom program (sA, rs))).support) :
    R rs.corrupted x.2.2.corrupted := by
  refine mem_support_closeEval_runFrom_invariant (adaptiveExecMachine .adaptive P A κ)
    (fun _ => True) (fun s₁ s₂ => R s₁.2.corrupted s₂.2.corrupted)
    (fun _ => hR_refl _) hR_trans program
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) (sA, rs) hx
    fun q ⟨sA', rs'⟩ y _ hy => ?_
  rcases q with (⟨i, u⟩ | _) | a
  · erw [adaptiveExecMachine_handle_inl_party] at hy
    split_ifs at hy
    · exact (mem_support_closeEval_pure.mp hy) ▸ hR_refl _
    · obtain ⟨_, _, hy'⟩ := mem_support_closeEval_bind.mp hy
      exact (mem_support_closeEval_pure.mp hy') ▸ hR_refl _
  · erw [adaptiveExecMachine_handle_inl_status] at hy
    exact (mem_support_closeEval_pure.mp hy) ▸ hR_refl _
  · change y ∈ (closeEval ((fun (p : (AdvR × (A.machine κ).State) × _) => (p.1.1, (p.1.2, p.2))) <$>
        (adaptiveRouter .adaptive P κ (A.initial κ)).runFrom
          (liftAdaptiveNet (((A.machine κ).handle a).run sA')) rs')).support at hy
    rcases mem_support_closeEval_map.mp hy with ⟨⟨⟨r, sA''⟩, rs''⟩, hz, rfl⟩
    exact corrupted_rel_router P κ (A.initial κ) _ InvC R hR_refl hR_trans (hadv a sA') hcor rs'
      (x := ((r, sA''), rs'')) hz

private theorem corrupted_eq_execState_noNewCorrupt
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (hno : A.NoNewCorrupt)
    {α : Type} (program : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α) (κ : ℕ)
    {x : α × ((A.machine κ).State × AdaptiveRouterState (P.machine κ).State View n)}
    (hx : x ∈ (execState .adaptive P A program κ).support) :
    x.2.2.corrupted = A.initial κ := by
  have hsat (C₀ : Finset (Fin n)) {β : Type}
      {prog : ProbOracleComp (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)) β}
      (h : NoNewCorruptProgram C₀ prog) :
      OracleComp.QueriesSatisfy
        (Sum.elim (fun _ => True) fun q => match q with | .inr (.corrupt i) => i ∈ C₀ | _ => True)
        (liftAdaptiveNet (n := n) (In := In) (Out := Out) prog) := by
    induction prog using OracleComp.induction with
    | pure _ => exact .pure _
    | query_bind q _ ih =>
      simp only [PFunctor.FreeM.bind_eq_bind] at h ⊢
      have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp h
      dsimp only [liftAdaptiveNet]
      rcases q with k | q
      · rw [Machine.liftRightProgram_bind, liftAdaptiveNet_unifFin]
        exact .bind (.query trivial) fun a => ih a (hq.2 a)
      · rw [Machine.liftRightProgram_bind]; erw [Machine.liftRightProgram_query]
        refine .bind (.query ?_) fun a => ih a (hq.2 a)
        cases q <;> exact hq.1
  simp only [execState] at hx
  erw [sample_adaptiveExecMachine_init] at hx
  rcases mem_support_closeEval_bind.mp hx with ⟨_, _, hx⟩
  rcases mem_support_closeEval_bind.mp hx with ⟨sA, _, hx⟩
  exact corrupted_rel_execMachine P A κ program (· ∈ A.initial κ)
    (fun C₁ C₂ => C₁ = A.initial κ → C₂ = A.initial κ)
    (fun _ h => h) (fun h₁ h₂ hc => h₂ (h₁ hc))
    (fun a sA' => hsat (A.initial κ) (hno κ a sA'))
    (fun C i hi hC => by subst C; simp [hi]) sA _ hx rfl

private theorem closeEval_router_adaptive_le_clamp {α β : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C₀ : Finset (Fin n))
    (netProg : ProbOracleComp (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)) α)
    (rs : AdaptiveRouterState (P.machine κ).State View n) (hrs : rs.corrupted = C₀)
    (f g : α × AdaptiveRouterState (P.machine κ).State View n → ProbOracleComp OracleSpec.empty β)
    (y : β)
    (hfg : ∀ (a : α) (rs₁ : AdaptiveRouterState (P.machine κ).State View n),
      rs₁.corrupted = C₀ → closeEval (f (a, rs₁)) y ≤ closeEval (g (a, rs₁)) y)
    (hzero : ∀ (a : α) (rs₁ : AdaptiveRouterState (P.machine κ).State View n),
      ¬ (rs₁.corrupted ⊆ C₀) → closeEval (f (a, rs₁)) y = 0) :
    closeEval ((adaptiveRouter .adaptive P κ C₀).runFrom (liftAdaptiveNet netProg) rs >>= f) y ≤
      closeEval ((adaptiveRouter .adaptive P κ C₀).runFrom
        (liftAdaptiveNet (clampNetProgram C₀ netProg)) rs >>= g) y := by
  rw [liftAdaptiveNet_clampNetProgram]
  refine Machine.closeEval_runFrom_interpret_le_intertwine
    (adaptiveRouter .adaptive P κ C₀) (adaptiveRouter .adaptive P κ C₀)
    (fun q => ProbOracleComp.query (spec := adaptiveProtocolSpec n In Out NetQ NetR View) (.inr q))
    (clampRouterHandler C₀)
    (fun _ => True) (fun rs₁ rs₂ => rs₁ = rs₂ ∧ rs₁.corrupted = C₀)
    (fun rs₁ => ¬ rs₁.corrupted ⊆ C₀) netProg
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) rs rs ⟨rfl, hrs⟩
    f g y (fun a rs₁ _ hR => hR.1 ▸ hfg a rs₁ hR.2) hzero
    (fun q s₁' z _ hT hz hsub => hT ((corrupted_subset_of_mem_support_router P κ C₀
      (ProbOracleComp.query q) s₁' (x := z) (by
        erw [liftAdaptiveNet, Machine.liftRightProgram_query]; exact hz)).trans hsub))
    fun q rs₁ _ k₁ k₂ _ ⟨hEq, hrs₁⟩ hcont htrap => ?_
  subst hEq
  dsimp only [clampRouterHandler]
  rcases q with ⟨i, u⟩ | i | nq
  · erw [Machine.runFrom_query]
    dsimp only [adaptiveRouter, StateT.run]
    by_cases hi : i ∈ rs₁.corrupted <;> simp only [hi, ↓reduceIte]
    · erw [bind_assoc, bind_assoc]
      refine closeEval_bind_le _ _ _ y fun ⟨out, s'⟩ => ?_
      erw [pure_bind, pure_bind]
      exact hcont (.party out) _ _ ⟨rfl, hrs₁⟩
    · erw [pure_bind, pure_bind]
      exact hcont (.party none) _ _ ⟨rfl, hrs₁⟩
  · by_cases hi : i ∈ C₀ <;> simp only [hi, ↓reduceIte]
    · have hi' : i ∈ rs₁.corrupted := hrs₁ ▸ hi
      erw [Machine.runFrom_query]
      dsimp only [adaptiveRouter, StateT.run]
      simp only [hi', ↓reduceIte]
      erw [pure_bind]
      exact hcont (.corrupt (some (P.corruptionReport κ i rs₁))) _ _ ⟨rfl, hrs₁⟩
    · have hi' : i ∉ rs₁.corrupted := hrs₁ ▸ hi
      erw [Machine.runFrom_query, Machine.runFrom_pure]
      dsimp only [adaptiveRouter, StateT.run] at rs₁ htrap ⊢
      simp only [hi', ↓reduceIte]
      erw [pure_bind, pure_bind]
      rw [htrap _ _ fun hsub => hi (hsub (Finset.mem_insert_self i rs₁.corrupted))]
      exact zero_le
  · erw [Machine.runFrom_query]
    dsimp only [adaptiveRouter, StateT.run]
    erw [bind_assoc, bind_assoc]
    refine closeEval_bind_le _ _ _ y fun ⟨r, s'⟩ => ?_
    erw [pure_bind, pure_bind]
    exact hcont (.net r) _ _ ⟨rfl, hrs₁⟩

private theorem execState_adaptive_le_clampStatic {α : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (program : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α) (κ : ℕ)
    (y : α × ((A.machine κ).State × AdaptiveRouterState (P.machine κ).State View n))
    (hy : y.2.2.corrupted = A.initial κ) :
    execState .adaptive P A program κ y ≤ execState .adaptive P A.clampStatic program κ y := by
  have hrun (sA : (A.machine κ).State)
      (rs : AdaptiveRouterState (P.machine κ).State View n) (hrs : rs.corrupted = A.initial κ) :
      closeEval ((adaptiveExecMachine .adaptive P A κ).runFrom program (sA, rs)) y ≤
        closeEval ((adaptiveExecMachine .adaptive P A.clampStatic κ).runFrom program (sA, rs))
          y := by
    rw [← bind_pure ((adaptiveExecMachine .adaptive P A κ).runFrom program (sA, rs)),
      ← bind_pure ((adaptiveExecMachine .adaptive P A.clampStatic κ).runFrom program (sA, rs))]
    refine Machine.closeEval_runFrom_le_intertwine
      (adaptiveExecMachine .adaptive P A κ) (adaptiveExecMachine .adaptive P A.clampStatic κ)
      (fun _ => True) (fun x₁ x₂ => x₁ = x₂ ∧ x₁.2.corrupted = A.initial κ)
      (fun x₁ => ¬ x₁.2.corrupted ⊆ A.initial κ) program
      (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
      (sA, rs) (sA, rs) ⟨rfl, hrs⟩ pure pure y (fun _ _ _ hR => hR.1 ▸ le_rfl)
      (fun _ _ hT => closeEval_pure _ ▸ PMF.pure_apply_of_ne _ _ fun heq =>
        hT ((congrArg (fun z => z.2.2.corrupted) heq).symm.trans hy ▸ Finset.Subset.rfl))
      (fun q ⟨sA', rs'⟩ z _ hT hz hsub => hT ((corrupted_rel_execMachine P A κ
        (ProbOracleComp.query q) (fun _ => True) (· ⊆ ·) (fun _ => Finset.Subset.rfl)
        Finset.Subset.trans
        (fun _ _ => OracleComp.QueriesSatisfy.of_forall
          (fun r => by rcases r with _ | (_ | _ | _) <;> trivial) _)
        (fun C i _ => by split_ifs <;> simp [Finset.subset_insert]) sA' rs'
        (by erw [Machine.runFrom_query]; exact hz)).trans hsub))
      fun q ⟨sA₁, rs₁⟩ _ k₁ k₂ _ ⟨hEq, hrs₁⟩ hcont htrap => ?_
    cases hEq; rcases q with (⟨i, u⟩ | _) | a
    · erw [adaptiveExecMachine_handle_inl_party]
      by_cases hi : i ∈ rs₁.corrupted <;> simp only [hi, ↓reduceIte]
      · erw [pure_bind, pure_bind]; exact hcont none _ _ ⟨rfl, hrs₁⟩
      · erw [bind_assoc, bind_assoc]
        refine closeEval_bind_le _ _ _ y fun ⟨out, s'⟩ => ?_
        erw [pure_bind, pure_bind]; exact hcont out _ _ ⟨rfl, hrs₁⟩
    · erw [adaptiveExecMachine_handle_inl_status, pure_bind, pure_bind]
      exact hcont rs₁.corrupted _ _ ⟨rfl, hrs₁⟩
    · change closeEval (((fun (p : (AdvR × (A.machine κ).State) × _) => (p.1.1, (p.1.2, p.2))) <$>
          (adaptiveRouter .adaptive P κ (A.initial κ)).runFrom
            (liftAdaptiveNet (((A.machine κ).handle a).run sA₁)) rs₁) >>= k₁) y ≤
        closeEval (((fun (p : (AdvR × (A.machine κ).State) × _) => (p.1.1, (p.1.2, p.2))) <$>
          (adaptiveRouter .adaptive P κ (A.initial κ)).runFrom
            (liftAdaptiveNet (clampNetProgram (A.initial κ) (((A.machine κ).handle a).run sA₁)))
            rs₁) >>= k₂) y
      erw [bind_map_left, bind_map_left]
      exact closeEval_router_adaptive_le_clamp P κ (A.initial κ)
        (((A.machine κ).handle a).run sA₁) rs₁ hrs₁ _ _ y
        (fun res rs' hrs' => hcont res.1 (res.2, rs') (res.2, rs') ⟨rfl, hrs'⟩)
        fun res rs' hnot => htrap res.1 (res.2, rs') hnot
  simp only [execState]
  erw [sample_adaptiveExecMachine_init, sample_adaptiveExecMachine_init]
  exact closeEval_bind_le _ _ _ y fun _ => closeEval_bind_le _ _ _ y fun sA => hrun sA _ rfl

private theorem apply_true_status_post_le
    (Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂)
    (S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (target : Bool) :
    (adaptiveExec .adaptive Q S (clampStatusPostTest (S.initial κ) ⟨Z, z⟩ κ target).env κ z).eval
        true ≤
      (adaptiveExec .adaptive Q S.clampStatic Z κ z).eval target := by
  erw [eval_adaptiveExec_status_post, eval_adaptiveExec_eq_execState_map,
    PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun x => ?_
  by_cases h1 : x.1 = target <;> by_cases h2 : x.2.2.corrupted = S.initial κ
  · simp only [h1, h2, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]
    exact execState_adaptive_le_clampStatic Q S (Z κ z) κ x h2
  all_goals simp [h1, h2, Ne.symm]

private theorem apply_true_status_post_eq_noNewCorrupt
    (P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR) (hno : A.NoNewCorrupt)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (target : Bool) :
    (adaptiveExec .adaptive P A (clampStatusPostTest (A.initial κ) ⟨Z, z⟩ κ target).env κ z).eval
        true =
      (adaptiveExec .adaptive P A Z κ z).eval target := by
  erw [eval_adaptiveExec_status_post, eval_adaptiveExec_eq_execState_map,
    PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  rcases eq_or_ne (execState .adaptive P A (Z κ z) κ x) 0 with h0 | hne
  · simp [h0]
  · have hx : x ∈ (execState .adaptive P A (Z κ z) κ).support := by
      erw [PMF.mem_support_iff]; exact hne
    cases target <;> cases x.1 <;>
      simp [corrupted_eq_execState_noNewCorrupt P A hno (Z κ z) κ hx]

private theorem eval_clampStatusCheck_eq_pure
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (C₀ : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive P A (clampStatusCheckTest C₀ z).env κ z).eval =
      PMF.pure (decide (A.initial κ = C₀)) := by
  have hstep (sA : (A.machine κ).State) (rs : AdaptiveRouterState (P.machine κ).State View n) :
      Prod.fst <$> (adaptiveExecMachine .adaptive P A κ).runFrom
          ((clampStatusCheckTest C₀ z).env κ z) (sA, rs) =
        pure (decide (rs.corrupted = C₀)) := by
    dsimp only [clampStatusCheckTest]
    erw [Machine.runFrom_bind, Machine.runFrom_query, adaptiveExecMachine_handle_inl_status,
      pure_bind, Machine.runFrom_pure]
    rfl
  change closeEval (_ >>= _) = _
  erw [sample_adaptiveExecMachine_init, closeEval_bind]
  drop_uniform with s₀
  rw [closeEval_bind]
  drop_uniform with sA
  exact (congrArg closeEval (hstep _ _)).trans (closeEval_pure _)

private theorem static_advantage_le_of_clampStatus
    (P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂)
    (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
    (S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) {ν : ℝ≥0}
    (hpost : ∀ target : Bool,
      adaptiveAdvantage .adaptive P Q A.clampStatic S
        (clampStatusPostTest (A.initial κ) ⟨Z, z⟩ κ target).env κ z ≤ ν)
    (hcheck : adaptiveAdvantage .adaptive P Q A.clampStatic S
      (clampStatusCheckTest (A.initial κ) z).env κ z ≤ ν) :
    adaptiveAdvantage .static P Q A S.clampStatic Z κ z ≤ ν := by
  rw [adaptiveAdvantage, adaptiveExec_static_eq_adaptive_clampStatic,
    adaptiveExec_static_eq_adaptive_of_noCorrupt Q S.clampStatic S.noNewCorrupt_clampStatic]
  by_cases hinit : S.initial κ = A.initial κ
  · have hbound (target : Bool) :
        ((adaptiveExec .adaptive P A.clampStatic Z κ z).eval target).toReal -
          ((adaptiveExec .adaptive Q S.clampStatic Z κ z).eval target).toReal ≤ (ν : ℝ) := by
      have hQS : (adaptiveExec .adaptive Q S
            (clampStatusPostTest (A.initial κ) ⟨Z, z⟩ κ target).env κ z).eval true ≤
          (adaptiveExec .adaptive Q S.clampStatic Z κ z).eval target := by
        simpa only [hinit] using apply_true_status_post_le Q S Z κ z target
      have hadv_real := NNReal.coe_le_coe.mpr (hpost target)
      rw [adaptiveAdvantage, Game.coe_advantage, Game.coe_succProbability,
        Game.coe_succProbability] at hadv_real
      erw [apply_true_status_post_eq_noNewCorrupt P A.clampStatic
        A.noNewCorrupt_clampStatic Z κ z target] at hadv_real
      linarith [(abs_sub_le_iff.mp hadv_real).1,
        ENNReal.toReal_mono (PMF.apply_ne_top _ _) hQS]
    have hsum (p : PMF Bool) : (p true).toReal + (p false).toReal = 1 := by
      simpa only [Fintype.sum_bool] using Probability.PMF.sum_toReal p
    rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability,
      Game.coe_succProbability, abs_sub_le_iff]
    exact ⟨hbound true, by
      linarith [hbound false, hsum (adaptiveExec .adaptive P A.clampStatic Z κ z).eval,
        hsum (adaptiveExec .adaptive Q S.clampStatic Z κ z).eval]⟩
  · rw [adaptiveAdvantage, eval_clampStatusCheck_eq_pure, eval_clampStatusCheck_eq_pure] at hcheck
    exact (Game.advantage_le_one _ _).trans
      (by simpa [AdaptiveAdversary.clampStatic, hinit, Game.succProbability] using hcheck)

private theorem static_indistinguishableWithin_of_clampStatic {Resource : Type*}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
    (S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR)
    {Within : ℕ → Resource → AdaptiveTest n In Out AdvQ AdvR → Prop}
    (mapRes : ℕ → Resource → Resource) {ε : ℕ → Resource → ℝ≥0}
    (hpost : ∀ κ r test target, Within κ r test →
      Within κ (mapRes κ r) (clampStatusPostTest (A.initial κ) test κ target))
    (hcheck : ∀ κ r test, Within κ r test →
      Within κ (mapRes κ r) (clampStatusCheckTest (A.initial κ) test.aux))
    (hAdapt : Game.IndistinguishableWithin
      (ucAdaptiveGame .adaptive P A.clampStatic) (ucAdaptiveGame .adaptive Q S) Within ε) :
    Game.IndistinguishableWithin (ucAdaptiveGame .static P A)
      (ucAdaptiveGame .static Q S.clampStatic) Within (fun κ r => ε κ (mapRes κ r)) := by
  intro κ r test hW
  rcases test with ⟨Z, z⟩
  exact static_advantage_le_of_clampStatus P Q A S Z κ z
    (fun target => hAdapt κ (mapRes κ r) _ (hpost κ r ⟨Z, z⟩ target hW))
    (hAdapt κ (mapRes κ r) _ (hcheck κ r ⟨Z, z⟩ hW))

/-- **General `{Resource : Type*}` concrete adaptive-to-static UC transfer:** any concrete
`.adaptive` realization of `(P, Q)` against `NoNewCorrupt`, `qA`-bounded adversaries yields a
`NoNewCorrupt`, `qS`-bounded `.static` simulator (namely `S.clampStatic`) under any resource
predicate `Within` closed under appending a `.status` check via `mapRes`. -/
theorem static_indistinguishableWithin_of_adaptive_within {Resource : Type*}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {Within : ℕ → Resource → AdaptiveTest n In Out AdvQ AdvR → Prop}
    (mapRes : ℕ → Resource → Resource)
    {qA qS : ℕ → ℕ} {ε : ℕ → Resource → ℝ≥0}
    (hpost : ∀ (C₀ : Finset (Fin n)) κ r test target, Within κ r test →
      Within κ (mapRes κ r)
        { env := fun _ _ => do
            let b ← test.env κ test.aux
            let C : Finset (Fin n) ← ProbOracleComp.query
              (spec := adaptiveExecSpec n In Out AdvQ AdvR) (.inl .status)
            pure (b == target && decide (C = C₀))
          aux := test.aux })
    (hcheck : ∀ (C₀ : Finset (Fin n)) κ r test, Within κ r test →
      Within κ (mapRes κ r)
        { env := fun _ _ => do
            let C : Finset (Fin n) ← ProbOracleComp.query
              (spec := adaptiveExecSpec n In Out AdvQ AdvR) (.inl .status)
            pure (decide (C = C₀))
          aux := test.aux })
    (hAdapt : ∀ B : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR,
      B.NoNewCorrupt → (∀ κ, (B.machine κ).IsBounded (qA κ)) →
      ∃ S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
        (∀ κ, (S.machine κ).IsBounded (qS κ)) ∧
          Game.IndistinguishableWithin (ucAdaptiveGame .adaptive P B)
            (ucAdaptiveGame .adaptive Q S) Within ε)
    (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ)) :
    ∃ S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
      S.NoNewCorrupt ∧ (∀ κ, (S.machine κ).IsBounded (qS κ)) ∧
        Game.IndistinguishableWithin (ucAdaptiveGame .static P A)
          (ucAdaptiveGame .static Q S) Within (fun κ r => ε κ (mapRes κ r)) := by
  obtain ⟨S, hS, hInd⟩ := hAdapt A.clampStatic A.noNewCorrupt_clampStatic
    fun κ => isBounded_clampStatic (hA κ)
  exact ⟨S.clampStatic, S.noNewCorrupt_clampStatic, fun κ => isBounded_clampStatic (hS κ),
    static_indistinguishableWithin_of_clampStatic A S mapRes
      (fun κ => hpost (A.initial κ) κ) (fun κ => hcheck (A.initial κ) κ) hInd⟩

/-- **Concrete adaptive-to-static UC transfer under `AdaptiveEnvWithin`:** any concrete `.adaptive`
realization of `(P, Q)` against `NoNewCorrupt`, `qA`-bounded adversaries yields a `NoNewCorrupt`,
`qS`-bounded `.static` simulator with shifted environment call budget `fun κ qZ => ε κ (qZ + 1)`
(sanity bridge inside the snapshot router; distinct from ordinary static `UC.Emulates`). -/
theorem static_indistinguishableWithin_of_adaptive
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {qA qS : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hAdapt : ∀ B : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR,
      B.NoNewCorrupt → (∀ κ, (B.machine κ).IsBounded (qA κ)) →
      ∃ S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
        (∀ κ, (S.machine κ).IsBounded (qS κ)) ∧
          Game.IndistinguishableWithin (ucAdaptiveGame .adaptive P B)
            (ucAdaptiveGame .adaptive Q S) AdaptiveEnvWithin ε)
    (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ)) :
    ∃ S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
      S.NoNewCorrupt ∧ (∀ κ, (S.machine κ).IsBounded (qS κ)) ∧
        Game.IndistinguishableWithin (ucAdaptiveGame .static P A)
          (ucAdaptiveGame .static Q S) AdaptiveEnvWithin (fun κ qZ => ε κ (qZ + 1)) :=
  static_indistinguishableWithin_of_adaptive_within (fun _ qZ => qZ + 1)
    (fun C₀ _ _ _ target hZ => adaptiveEnvWithin_clampStatusPostTest C₀ hZ target)
    (fun C₀ κ qZ test _ => adaptiveEnvWithin_clampStatusCheckTest C₀ test.aux κ qZ)
    hAdapt A hA

/-- **Concrete `.static` black-box realization from an `.adaptive` dummy-adversary realization:**
given an `.adaptive` dummy simulator `S_D` of call budget `qD κ`, every `qA`-bounded adversary `A`
admits the explicit clamped simulator `(compAdaptiveSim S_D A.clampStatic).clampStatic` of call
budget `ucCompSimBound (qD κ) (qA κ)` and `.static` error
`fun κ qZ => ε κ (ucAbsorbBound (qZ + 1) (qA κ))`. -/
theorem static_of_adaptive_dummy_indistinguishableWithin
    {π : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {φ : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {S_D : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁)}
    (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hReal : Game.IndistinguishableWithin (ucAdaptiveDummyGame .adaptive π A.initial)
      (ucAdaptiveGame .adaptive φ S_D) AdaptiveEnvWithin ε) :
    let S_out := (compAdaptiveSim S_D A.clampStatic).clampStatic
    S_out.NoNewCorrupt ∧ (∀ κ, (S_out.machine κ).IsBounded (ucCompSimBound (qD κ) (qA κ))) ∧
      Game.IndistinguishableWithin (ucAdaptiveGame .static π A)
        (ucAdaptiveGame .static φ S_out) AdaptiveEnvWithin
        (fun κ qZ => ε κ (ucAbsorbBound (qZ + 1) (qA κ))) := by
  have ⟨hSB, hInd⟩ := compAdaptiveSim_indistinguishableWithin A.clampStatic hSD
    (fun κ => isBounded_clampStatic (hA κ)) hReal
  refine ⟨(compAdaptiveSim S_D A.clampStatic).noNewCorrupt_clampStatic,
    fun κ => isBounded_clampStatic (hSB κ), ?_⟩
  exact static_indistinguishableWithin_of_clampStatic A (compAdaptiveSim S_D A.clampStatic)
    (fun _ qZ => qZ + 1)
    (fun κ _ _ target hZ => adaptiveEnvWithin_clampStatusPostTest (A.initial κ) hZ target)
    (fun κ qZ test _ => adaptiveEnvWithin_clampStatusCheckTest (A.initial κ) test.aux κ qZ)
    hInd

/-- **Concrete `.static` single-session composition from an `.adaptive` dummy-adversary
realization:** composes `composeAdaptive_indistinguishableWithin` (`AdaptiveConcrete.lean`) on
`A.clampStatic` with adaptive-to-static transfer, yielding explicit clamped composed simulator
`(compAdaptiveSim (adaptiveHybridSim .adaptive A.initial S_D) A.clampStatic).clampStatic` with
call budget `ucCompSimBound (qD κ + 1) (qA κ)` and error
`fun κ qZ => ε κ (absorbAdaptiveCheckBound (ucAbsorbBound (qZ + 1) (qA κ)) (qρ κ))`. -/
theorem static_composeAdaptive_indistinguishableWithin
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)}
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁) AdvQ AdvR)
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hReal : Game.IndistinguishableWithin (ucAdaptiveDummyGame .adaptive π A.initial)
      (ucAdaptiveGame .adaptive φ S_D) AdaptiveEnvWithin ε) :
    let S_out :=
      (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial S_D) A.clampStatic).clampStatic
    S_out.NoNewCorrupt ∧ (∀ κ, (S_out.machine κ).IsBounded (ucCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin (ucAdaptiveGame .static (composeAdaptive ρ π) A)
        (ucAdaptiveGame .static (composeAdaptive ρ φ) S_out) AdaptiveEnvWithin
        (fun κ qZ => ε κ (absorbAdaptiveCheckBound (ucAbsorbBound (qZ + 1) (qA κ)) (qρ κ))) := by
  have ⟨hSB, hInd⟩ := composeAdaptive_indistinguishableWithin A.clampStatic
    hρ_view hπ_view hφ_view hρ hSD (fun κ => isBounded_clampStatic (hA κ)) hReal
  refine ⟨(compAdaptiveSim (adaptiveHybridSim .adaptive A.initial S_D)
      A.clampStatic).noNewCorrupt_clampStatic, fun κ => isBounded_clampStatic (hSB κ), ?_⟩
  exact static_indistinguishableWithin_of_clampStatic A
    (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial S_D) A.clampStatic)
    (fun _ qZ => qZ + 1)
    (fun κ _ _ target hZ => adaptiveEnvWithin_clampStatusPostTest (A.initial κ) hZ target)
    (fun κ qZ test _ => adaptiveEnvWithin_clampStatusCheckTest (A.initial κ) test.aux κ qZ)
    hInd

/-! ### Concrete static-vs-adaptive separation and query/call-budget sharpness -/

/-- Explicit `0`-call static dummy simulator for `staticVsAdaptIdeal` mimicking `staticVsAdaptReal`
in `.static` mode (`adaptiveExec .static`). -/
@[expose] def sepStaticDummySim (C₀ : ℕ → Finset (Fin 1)) :
    AdaptiveAdversary 1 Unit Unit Unit Unit Bool
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool) where
  initial := C₀
  machine κ := {
    State := Bool
    init := pure false
    handle
      | .party _ _, flag =>
        pure (.party none, if (0 : Fin 1) ∈ C₀ κ then true else flag)
      | .corrupt _, flag =>
        if (0 : Fin 1) ∈ C₀ κ then
          pure (.corrupt (some { current := flag, history := none }), flag)
        else pure (.corrupt none, flag)
      | .net _, flag => pure (.net (), flag) }

/-- `sepStaticDummySim C₀` makes zero oracle calls or private samples per activation. -/
theorem isBounded_sepStaticDummySim (C₀ : ℕ → Finset (Fin 1)) (κ : ℕ) :
    ((sepStaticDummySim C₀).machine κ).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure false 0, fun q _ => ?_⟩
  cases q with
  | party _ _ | net _ => exact OracleComp.IsCostBounded.pure _ 0
  | corrupt _ =>
    dsimp only [sepStaticDummySim]
    split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem sepStatic_step_eq (C₀ : ℕ → Finset (Fin 1)) (κ : ℕ)
    (q : AdaptivePartyQ 1 Unit ⊕ AdaptiveNetQ 1 Unit Unit)
    (rs₁ : AdaptiveRouterState Bool Bool 1) (flag : Bool)
    (rs₂ : AdaptiveRouterState Unit Bool 1)
    (hc1 : rs₁.corrupted = C₀ κ) (hc2 : rs₂.corrupted = C₀ κ)
    (hfl : (0 : Fin 1) ∈ C₀ κ → rs₁.inner = flag) :
    ∃ r rs₁' flag' rs₂',
      ((adaptiveRouter .static staticVsAdaptReal κ (C₀ κ)).handle q).run rs₁ = pure (r, rs₁') ∧
      ((adaptiveExecMachine .static staticVsAdaptIdeal (sepStaticDummySim C₀) κ).handle q).run
        (flag, rs₂) = pure (r, (flag', rs₂')) ∧
      rs₁'.corrupted = C₀ κ ∧ rs₂'.corrupted = C₀ κ ∧
      ((0 : Fin 1) ∈ C₀ κ → rs₁'.inner = flag') := by
  rcases q with (⟨i, _⟩ | _) | a
  · obtain rfl := Fin.eq_zero i
    by_cases h0 : (0 : Fin 1) ∈ C₀ κ
    · exact ⟨none, rs₁, flag, rs₂,
        by simp [adaptiveRouter, StateT.run, hc1, h0],
        by erw [adaptiveExecMachine_handle_inl_party]; simp [hc2, h0]; rfl, hc1, hc2, hfl⟩
    · refine ⟨none, staticVsAdaptReal.recordSnapshot κ true rs₁.corrupted rs₁.trace,
        flag, staticVsAdaptIdeal.recordSnapshot κ () rs₂.corrupted rs₂.trace, ?_, ?_,
        hc1, hc2, fun hc => absurd hc h0⟩
      · simp [adaptiveRouter, staticVsAdaptReal, StateT.run, hc1, h0]
      · erw [adaptiveExecMachine_handle_inl_party]; simp [hc2, h0, staticVsAdaptIdeal]; rfl
  · exact ⟨C₀ κ, rs₁, flag, rs₂,
      by simp [adaptiveRouter, StateT.run, hc1],
      by erw [adaptiveExecMachine_handle_inl_status]; simp [hc2]; rfl, hc1, hc2, hfl⟩
  · have hcomp (r : AdaptiveNetR Unit Unit Bool) (f' : Bool)
        (h : ((sepStaticDummySim C₀).machine κ).handle a flag = pure (r, f')) :
        ((adaptiveExecMachine .static staticVsAdaptIdeal (sepStaticDummySim C₀) κ).handle
          (.inr a)).run (flag, rs₂) = pure (r, (f', rs₂)) := by
      dsimp only [adaptiveExecMachine, liftAdaptiveAdversary, Machine.comp, Machine.liftRight,
        StateT.run]
      erw [h, Machine.liftRightProgram_pure, Machine.runFrom_pure, map_pure]; rfl
    cases a with
    | party i _ =>
      obtain rfl := Fin.eq_zero i
      by_cases h0 : (0 : Fin 1) ∈ C₀ κ
      · exact ⟨.party none, staticVsAdaptReal.recordSnapshot κ true rs₁.corrupted rs₁.trace,
          true, rs₂,
          by simp [adaptiveRouter, staticVsAdaptReal, StateT.run, hc1, h0],
          hcomp (.party none) true (by simp [sepStaticDummySim, h0]), hc1, hc2, fun _ => rfl⟩
      · exact ⟨.party none, rs₁, flag, rs₂,
          by simp [adaptiveRouter, StateT.run, hc1, h0],
          hcomp (.party none) flag (by simp [sepStaticDummySim, h0]), hc1, hc2,
          fun hc => absurd hc h0⟩
    | corrupt i =>
      obtain rfl := Fin.eq_zero i
      by_cases h0 : (0 : Fin 1) ∈ C₀ κ
      · refine ⟨.corrupt (some { current := flag, history := none }), rs₁, flag, rs₂, ?_, ?_,
          hc1, hc2, hfl⟩
        · simp [adaptiveRouter, staticVsAdaptReal, AdaptiveProtocol.corruptionReport,
            StateT.run, hc1, h0, hfl h0]
        · exact hcomp (.corrupt (some { current := flag, history := none })) flag
            (by simp [sepStaticDummySim, h0])
      · exact ⟨.corrupt none, rs₁, flag, rs₂,
          by simp [adaptiveRouter, StateT.run, hc1, h0],
          hcomp (.corrupt none) flag (by simp [sepStaticDummySim, h0]), hc1, hc2, hfl⟩
    | net _ =>
      exact ⟨.net (), staticVsAdaptReal.recordSnapshot κ rs₁.inner rs₁.corrupted rs₁.trace,
        flag, rs₂,
        by simp [adaptiveRouter, staticVsAdaptReal, StateT.run],
        hcomp (.net ()) flag rfl, hc1, hc2, hfl⟩

private theorem adaptiveExec_static_sepAdapt_dummy_eq (C₀ : ℕ → Finset (Fin 1))
    (Z : AdaptiveEnvironment 1 Unit Unit (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool))
    (κ : ℕ) (z : List Bool) :
    adaptiveExec .static staticVsAdaptReal (adaptiveDummyAdversary C₀ Unit Unit) Z κ z =
      adaptiveExec .static staticVsAdaptIdeal (sepStaticDummySim C₀) Z κ z := by
  rw [adaptiveExec_dummyAdversary]
  simp only [adaptiveExec, Machine.run, Machine.link]
  refine congrArg Machine.closeProgram ?_
  have hinit1 : (adaptiveRouter .static staticVsAdaptReal κ (C₀ κ)).init =
      pure { inner := false, corrupted := C₀ κ, trace := fun _ => [false] } := by
    simp [adaptiveRouter, staticVsAdaptReal, AdaptiveProtocol.applyInitialCorruptions]
  have hinit2 : (adaptiveExecMachine .static staticVsAdaptIdeal (sepStaticDummySim C₀) κ).init =
      pure (false, { inner := (), corrupted := C₀ κ, trace := fun _ => [false] }) := by
    simp [adaptiveExecMachine, liftAdaptiveAdversary, Machine.comp, Machine.liftRight,
      adaptiveRouter, staticVsAdaptIdeal, sepStaticDummySim,
      AdaptiveProtocol.applyInitialCorruptions]
  erw [hinit1, hinit2, ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind,
    map_eq_pure_bind, map_eq_pure_bind]
  refine Machine.runFrom_intertwine (adaptiveRouter .static staticVsAdaptReal κ (C₀ κ))
    (adaptiveExecMachine .static staticVsAdaptIdeal (sepStaticDummySim C₀) κ) (fun _ => True)
    (fun rs₁ x₂ => rs₁.corrupted = C₀ κ ∧ x₂.2.corrupted = C₀ κ ∧
      ((0 : Fin 1) ∈ C₀ κ → rs₁.inner = x₂.1))
    (Z κ z) (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    { inner := false, corrupted := C₀ κ, trace := fun _ => [false] }
    (false, { inner := (), corrupted := C₀ κ, trace := fun _ => [false] })
    ⟨rfl, rfl, fun _ => rfl⟩ (fun x => pure x.1) (fun x => pure x.1)
    (fun _ _ _ _ => rfl) fun q rs₁ ⟨flag, rs₂⟩ k₁ k₂ _ ⟨hc1, hc2, hfl⟩ hcont => ?_
  obtain ⟨r, rs₁', flag', rs₂', h1, h2, hc1', hc2', hfl'⟩ :=
    sepStatic_step_eq C₀ κ q rs₁ flag rs₂ hc1 hc2 hfl
  erw [h1, h2, pure_bind, pure_bind]
  exact hcont r rs₁' (flag', rs₂') ⟨hc1', hc2', hfl'⟩

/-- **Unconditional `0`-error `.static` dummy-adversary security of `staticVsAdaptReal` vs
`staticVsAdaptIdeal`:** holds over arbitrary `{Resource : Type*}` and arbitrary `Within` with
`0`-call simulator `sepStaticDummySim C₀`. -/
theorem sepAdapt_static_dummy_indistinguishableWithin {Resource : Type*}
    (Within : ℕ → Resource → AdaptiveTest 1 Unit Unit
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool) → Prop)
    (C₀ : ℕ → Finset (Fin 1)) :
    Game.IndistinguishableWithin (ucAdaptiveDummyGame .static staticVsAdaptReal C₀)
      (ucAdaptiveGame .static staticVsAdaptIdeal (sepStaticDummySim C₀)) Within
      (fun _ _ => 0) := fun κ _ test _ => by
  simp only [ucAdaptiveDummyGame, ucAdaptiveGame, adaptiveExec_static_sepAdapt_dummy_eq,
    Game.advantage_self, le_rfl]

/-- **Unconditional `0`-error `.static` general-adversary security of `staticVsAdaptReal` vs
`staticVsAdaptIdeal`:** holds over arbitrary `{Resource : Type*}`, arbitrary `Within`, and every
adversary `A` using `compAdaptiveSim (sepStaticDummySim A.initial) A` (which preserves `A`'s
budget `qA κ` since `sepStaticDummySim` makes `0` calls). -/
theorem sepAdapt_static_indistinguishableWithin {Resource : Type*}
    (Within : ℕ → Resource → AdaptiveTest 1 Unit Unit AdvQ AdvR → Prop)
    (A : AdaptiveAdversary 1 Unit Unit Unit Unit Bool AdvQ AdvR) :
    Game.IndistinguishableWithin (ucAdaptiveGame .static staticVsAdaptReal A)
      (ucAdaptiveGame .static staticVsAdaptIdeal (compAdaptiveSim (sepStaticDummySim A.initial) A))
      Within (fun _ _ => 0) := fun κ _ test _ => by
  dsimp only [ucAdaptiveGame]
  rw [adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_static_sepAdapt_dummy_eq,
    ← adaptiveExec_compAdaptiveSim]
  exact (Game.advantage_self _).le

/-- External-query-only budget predicate on `AdaptiveTest`: at security parameter `κ`,
`test.env κ test.aux` makes at most `q` external oracle queries (`ProbOracleComp.IsQueryBounded`;
private random samples are free, in contrast to `AdaptiveEnvWithin`). -/
@[expose] def AdaptiveEnvWithinExternal (κ q : ℕ) (test : AdaptiveTest n In Out AdvQ AdvR) :
    Prop :=
  ProbOracleComp.IsQueryBounded (test.env κ test.aux) q

/-- Any total-call bound `AdaptiveEnvWithin κ q test` implies the same external-query bound
`AdaptiveEnvWithinExternal κ q test`. -/
theorem adaptiveEnvWithin_to_external {test : AdaptiveTest n In Out AdvQ AdvR} {κ q : ℕ}
    (h : AdaptiveEnvWithin κ q test) : AdaptiveEnvWithinExternal κ q test :=
  h.of_le fun | .inl _ => zero_le_one | .inr _ => le_rfl

/-- Concrete `AdaptiveTest` wrapping the `3`-call separating environment `sepAdaptEnv`. -/
@[expose] def sepAdaptTest (z : List Bool) :
    AdaptiveTest 1 Unit Unit (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool) :=
  ⟨sepAdaptEnv, z⟩

/-- `sepAdaptTest z` makes at most `3` total calls (`AdaptiveEnvWithin κ 3`). -/
theorem adaptiveEnvWithin_sepAdaptTest (κ : ℕ) (z : List Bool) :
    AdaptiveEnvWithin κ 3 (sepAdaptTest z) := by
  simpa only [AdaptiveEnvWithin, sepAdaptTest, Polynomial.eval_C] using
    sepAdaptEnv_polyBounded κ z

/-- `sepAdaptTest z` makes at most `2` external oracle queries (`AdaptiveEnvWithinExternal κ 2`,
since the fair coin `ProbComp.unifFin 1` is free in `ProbOracleComp.IsQueryBounded`). -/
theorem adaptiveEnvWithinExternal_sepAdaptTest (κ : ℕ) (z : List Bool) :
    AdaptiveEnvWithinExternal κ 2 (sepAdaptTest z) := by
  dsimp only [AdaptiveEnvWithinExternal, sepAdaptTest, sepAdaptEnv]
  refine ((ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin 1)).bind (m := 2)
    fun u => ?_).mono (by omega)
  split_ifs
  · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  · exact ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)

/-- **Exact `1 / 2` adaptive distinguishing advantage** of `sepAdaptTest z` in `ucAdaptiveGame`
against **every** simulator `S`. -/
theorem sepAdapt_adaptive_advantage_eq_half
    (S : AdaptiveAdversary 1 Unit Unit Unit Unit Bool
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool))
    (κ : ℕ) (z : List Bool) :
    Game.advantage
        (ucAdaptiveDummyGame .adaptive staticVsAdaptReal (fun _ => ∅) (sepAdaptTest z) κ)
        (ucAdaptiveGame .adaptive staticVsAdaptIdeal S (sepAdaptTest z) κ) =
      (1 / 2 : ℝ≥0) :=
  adaptiveAdvantage_sepAdapt_eq_half S κ z

private theorem runFrom_zeroQuery_eq_of_machines {ιE α : Type} {E : ιE → Type}
    (M₁ M₂ : Machine OracleSpec.empty E)
    {prog : ProbOracleComp E α} (h0 : ProbOracleComp.IsQueryBounded prog 0)
    (s₁ : M₁.State) (s₂ : M₂.State) :
    Prod.fst <$> M₁.runFrom prog s₁ = Prod.fst <$> M₂.runFrom prog s₂ := by
  induction prog using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at h0 ⊢
    obtain ⟨hq, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h0
    rcases q with k | q
    · erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query_inl,
        Machine.runFrom_query_inl, bind_map_left, bind_map_left, map_bind, map_bind]
      exact bind_congr fun a => ih a (hcont a)
    · exfalso; simp only [Sum.elim_inr] at hq; omega

private theorem sepAdapt_adaptive_step_eq (C₀ : ℕ → Finset (Fin 1)) (κ : ℕ)
    (q : AdaptivePartyQ 1 Unit ⊕ AdaptiveNetQ 1 Unit Unit) :
    let rsR : AdaptiveRouterState Bool Bool 1 :=
      { inner := false, corrupted := C₀ κ, trace := fun _ => [false] }
    let rsI : AdaptiveRouterState Unit Bool 1 :=
      { inner := (), corrupted := C₀ κ, trace := fun _ => [false] }
    ∃ r rsR' rsI',
      ((adaptiveRouter .adaptive staticVsAdaptReal κ (C₀ κ)).handle q).run rsR = pure (r, rsR') ∧
      ((adaptiveRouter .adaptive staticVsAdaptIdeal κ (C₀ κ)).handle q).run rsI =
        pure (r, rsI') := by
  intro rsR rsI
  rcases q with (⟨i, ⟨⟩⟩ | _) | (⟨i, ⟨⟩⟩ | i | ⟨⟩)
  · obtain rfl := Fin.eq_zero i
    by_cases hc : (0 : Fin 1) ∈ C₀ κ
    · exact ⟨none, rsR, rsI,
        by simp [adaptiveRouter, StateT.run, rsR, hc],
        by simp [adaptiveRouter, StateT.run, rsI, hc]⟩
    · exact ⟨none, staticVsAdaptReal.recordSnapshot κ true (C₀ κ) rsR.trace,
        staticVsAdaptIdeal.recordSnapshot κ () (C₀ κ) rsI.trace,
        by simp [adaptiveRouter, staticVsAdaptReal, StateT.run, rsR, hc],
        by simp [adaptiveRouter, staticVsAdaptIdeal, StateT.run, rsI, hc]⟩
  · exact ⟨C₀ κ, rsR, rsI,
      by simp [adaptiveRouter, StateT.run, rsR],
      by simp [adaptiveRouter, StateT.run, rsI]⟩
  · obtain rfl := Fin.eq_zero i
    by_cases hc : (0 : Fin 1) ∈ C₀ κ
    · exact ⟨.party none, staticVsAdaptReal.recordSnapshot κ true (C₀ κ) rsR.trace,
        staticVsAdaptIdeal.recordSnapshot κ () (C₀ κ) rsI.trace,
        by simp [adaptiveRouter, staticVsAdaptReal, StateT.run, rsR, hc],
        by simp [adaptiveRouter, staticVsAdaptIdeal, StateT.run, rsI, hc]⟩
    · exact ⟨.party none, rsR, rsI,
        by simp [adaptiveRouter, StateT.run, rsR, hc],
        by simp [adaptiveRouter, StateT.run, rsI, hc]⟩
  · obtain rfl := Fin.eq_zero i
    refine ⟨.corrupt (some { current := false, history := none }),
      if (0 : Fin 1) ∈ C₀ κ then rsR else { rsR with corrupted := insert 0 (C₀ κ) },
      if (0 : Fin 1) ∈ C₀ κ then rsI else { rsI with corrupted := insert 0 (C₀ κ) }, ?_, ?_⟩
    · by_cases hc : (0 : Fin 1) ∈ C₀ κ <;>
        simp [adaptiveRouter, staticVsAdaptReal, AdaptiveProtocol.corruptionReport, StateT.run,
          rsR, hc]
    · by_cases hc : (0 : Fin 1) ∈ C₀ κ <;>
        simp [adaptiveRouter, staticVsAdaptIdeal, AdaptiveProtocol.corruptionReport, StateT.run,
          rsI, hc]
  · exact ⟨.net (), staticVsAdaptReal.recordSnapshot κ false (C₀ κ) rsR.trace,
      staticVsAdaptIdeal.recordSnapshot κ () (C₀ κ) rsI.trace,
      by simp [adaptiveRouter, staticVsAdaptReal, StateT.run, rsR],
      by simp [adaptiveRouter, staticVsAdaptIdeal, StateT.run, rsI]⟩

/-- **One-query exact indistinguishability:** against ANY `1`-external-query environment `Z`
(even with unbounded private random samples), `(staticVsAdaptReal, adaptiveDummyAdversary C₀)`
and `(staticVsAdaptIdeal, adaptiveDummyAdversary C₀)` produce identical output distributions in
`.adaptive` mode for every `C₀`. -/
theorem sepAdapt_adaptive_exec_oneQuery_eq (C₀ : ℕ → Finset (Fin 1))
    {Z : AdaptiveEnvironment 1 Unit Unit (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)}
    {κ : ℕ} {z : List Bool} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    (adaptiveExec .adaptive staticVsAdaptReal (adaptiveDummyAdversary C₀ Unit Unit) Z κ z).eval =
      (adaptiveExec .adaptive staticVsAdaptIdeal (adaptiveDummyAdversary C₀ Unit Unit)
        Z κ z).eval := by
  rw [adaptiveExec_dummyAdversary, adaptiveExec_dummyAdversary]
  simp only [Machine.run, Machine.link]
  refine congrArg (fun p => ProbComp.eval (Machine.closeProgram p)) ?_
  have hr : (adaptiveRouter .adaptive staticVsAdaptReal κ (C₀ κ)).init =
      pure { inner := false, corrupted := C₀ κ, trace := fun _ => [false] } := by
    simp [adaptiveRouter, staticVsAdaptReal, AdaptiveProtocol.applyInitialCorruptions]
  have hi : (adaptiveRouter .adaptive staticVsAdaptIdeal κ (C₀ κ)).init =
      pure { inner := (), corrupted := C₀ κ, trace := fun _ => [false] } := by
    simp [adaptiveRouter, staticVsAdaptIdeal, AdaptiveProtocol.applyInitialCorruptions]
  erw [hr, hi, ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind]
  suffices h : ∀ {α : Type} (p : ProbOracleComp
      (adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) α),
      ProbOracleComp.IsQueryBounded p 1 →
      Prod.fst <$> (adaptiveRouter .adaptive staticVsAdaptReal κ (C₀ κ)).runFrom p
        { inner := false, corrupted := C₀ κ, trace := fun _ => [false] } =
        Prod.fst <$> (adaptiveRouter .adaptive staticVsAdaptIdeal κ (C₀ κ)).runFrom p
          { inner := (), corrupted := C₀ κ, trace := fun _ => [false] } from
    h (Z κ z) hZ
  intro α p hp
  induction p using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hp ⊢
    obtain ⟨hq, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    rcases q with k | q
    · erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query_inl,
        Machine.runFrom_query_inl, bind_map_left, bind_map_left, map_bind, map_bind]
      exact bind_congr fun a => ih a (hcont a)
    · have h0 : ∀ r, ProbOracleComp.IsQueryBounded (cont r) 0 := fun r => by
        simpa [Sum.elim_inr] using hcont r
      erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_query,
        map_bind, map_bind]
      obtain ⟨r, rsR', rsI', hrStep, hiStep⟩ := sepAdapt_adaptive_step_eq C₀ κ q
      erw [hrStep, hiStep, pure_bind, pure_bind]
      exact runFrom_zeroQuery_eq_of_machines _ _ (h0 r) _ _

/-- **Query-budget threshold (`≤ 1` query = `0` error):** against any `≤ 1`-external-query test
(including every `AdaptiveEnvWithin κ 1` test via `adaptiveEnvWithin_to_external`),
`staticVsAdaptReal` and `staticVsAdaptIdeal` are `0`-indistinguishable in `.adaptive` mode. -/
theorem sepAdapt_adaptive_oneQuery_indistinguishableWithin (C₀ : ℕ → Finset (Fin 1)) :
    Game.IndistinguishableWithin
      (ucAdaptiveDummyGame .adaptive staticVsAdaptReal C₀)
      (ucAdaptiveDummyGame .adaptive staticVsAdaptIdeal C₀)
      (fun κ q test => q ≤ 1 ∧ AdaptiveEnvWithinExternal κ q test) (fun _ _ => 0) :=
  fun _ _ test ⟨hq, hZ⟩ => by
    simp only [ucAdaptiveDummyGame, ucAdaptiveGame,
      sepAdapt_adaptive_exec_oneQuery_eq C₀ (hZ.mono hq), Game.advantage_self, le_rfl]

/-- Deterministic `2`-call separating branch `u = 0`: activates party `0`, corrupts party `0`, and
returns `current`. -/
@[expose] def sepAdaptActivateCorruptTest (z : List Bool) :
    AdaptiveTest 1 Unit Unit (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool) where
  env _ _ := do
    let _ ← ProbOracleComp.query
      (spec := adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit)
        (AdaptiveNetR Unit Unit Bool)) (.inl (.party 0 ()))
    let rep ← ProbOracleComp.query
      (spec := adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit)
        (AdaptiveNetR Unit Unit Bool)) (.inr (.corrupt 0))
    pure (match rep with | .corrupt (some r) => r.current | _ => false)
  aux := z

/-- Deterministic `1`-call separating branch `u = 1`: corrupts party `0` immediately and returns
`!current`. -/
@[expose] def sepAdaptImmediateCorruptTest (z : List Bool) :
    AdaptiveTest 1 Unit Unit (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool) where
  env _ _ := do
    let rep ← ProbOracleComp.query
      (spec := adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit)
        (AdaptiveNetR Unit Unit Bool)) (.inr (.corrupt 0))
    pure (!(match rep with | .corrupt (some r) => r.current | _ => false))
  aux := z

/-- `sepAdaptActivateCorruptTest z` uses at most `2` calls under `AdaptiveEnvWithin`. -/
theorem adaptiveEnvWithin_sepAdaptActivateCorruptTest (κ : ℕ) (z : List Bool) :
    AdaptiveEnvWithin κ 2 (sepAdaptActivateCorruptTest z) :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => .pure _ 0

/-- `sepAdaptImmediateCorruptTest z` uses at most `1` call under `AdaptiveEnvWithin`
(hence `≤ 2`). -/
theorem adaptiveEnvWithin_sepAdaptImmediateCorruptTest (κ : ℕ) (z : List Bool) :
    AdaptiveEnvWithin κ 1 (sepAdaptImmediateCorruptTest z) :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => .pure _ 0

private theorem eval_run_sepAdaptEnv
    (M : Machine OracleSpec.empty
      (adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)))
    (κ : ℕ) (z : List Bool) :
    (M.run (sepAdaptEnv κ z)).eval true =
      (2 : ℝ≥0∞)⁻¹ * (M.run ((sepAdaptActivateCorruptTest z).env κ z)).eval true +
        (2 : ℝ≥0∞)⁻¹ * (M.run ((sepAdaptImmediateCorruptTest z).env κ z)).eval true := by
  let p0 : ProbOracleComp
      (adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool))
      Bool := (sepAdaptActivateCorruptTest z).env κ z
  let p1 : ProbOracleComp
      (adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool))
      Bool := (sepAdaptImmediateCorruptTest z).env κ z
  have hsplit : (M.run (sepAdaptEnv κ z)).eval =
      (Probability.PMF.uniformOfFintype (Fin 2)).bind fun u : Fin 2 =>
        if u = 0 then (M.run p0).eval else (M.run p1).eval := by
    simp only [Machine.run, Machine.link]
    change closeEval (ProbOracleComp.sample M.init >>= fun s =>
      Prod.fst <$> M.runFrom (sepAdaptEnv κ z) s) = _
    have hcomm : (ProbOracleComp.sample M.init >>= fun s =>
        Prod.fst <$> M.runFrom (sepAdaptEnv κ z) s) =
        ProbOracleComp.sample M.init >>= fun s => ProbOracleComp.sample (ProbComp.unifFin 1) >>=
          fun u => Prod.fst <$> M.runFrom (if u = 0 then p0 else p1) s := by
      refine bind_congr fun s => ?_
      dsimp only [sepAdaptEnv, p0, p1, sepAdaptActivateCorruptTest, sepAdaptImmediateCorruptTest]
      erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind]
      rfl
    rw [hcomm, closeEval_bind]
    simp_rw [closeEval_bind, closeEval_sample (ProbComp.unifFin 1), ProbComp.eval_unifFin]
    pmf_hoist (Probability.PMF.uniformOfFintype (Fin 2))
    refine congrArg _ (funext fun u => ?_)
    split_ifs <;> rw [← closeEval_bind] <;> rfl
  rw [hsplit, PMF.bind_apply]
  simp only [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
    Fin.isValue, tsum_fintype, Fin.sum_univ_two, ↓reduceIte, one_ne_zero, p0, p1]

/-- **Sharp `2`-call deterministic separation (`sum = 1`):** for **every** simulator `S`, the
adaptive distinguishing advantages of `sepAdaptActivateCorruptTest` (`2` calls) and
`sepAdaptImmediateCorruptTest` (`1` call) sum to exact `1`, forcing maximum error at least `1 / 2`
already at `AdaptiveEnvWithin κ 2`. -/
theorem sepAdapt_twoCall_advantage_sum_eq_one
    (S : AdaptiveAdversary 1 Unit Unit Unit Unit Bool
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool))
    (κ : ℕ) (z : List Bool) :
    Game.advantage
        (ucAdaptiveDummyGame .adaptive staticVsAdaptReal (fun _ => ∅)
          (sepAdaptActivateCorruptTest z) κ)
        (ucAdaptiveGame .adaptive staticVsAdaptIdeal S (sepAdaptActivateCorruptTest z) κ) +
      Game.advantage
        (ucAdaptiveDummyGame .adaptive staticVsAdaptReal (fun _ => ∅)
          (sepAdaptImmediateCorruptTest z) κ)
        (ucAdaptiveGame .adaptive staticVsAdaptIdeal S (sepAdaptImmediateCorruptTest z) κ) = 1 := by
  have hRealMix := congrArg (fun p : PMF Bool => p true) (eval_adaptiveExec_sepAdapt_real κ z)
  have hRealEq := eval_run_sepAdaptEnv
    (adaptiveRouter .adaptive staticVsAdaptReal κ ((fun _ => ∅) κ)) κ z
  have hDummy (Z' : AdaptiveEnvironment 1 Unit Unit
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) :
      ((adaptiveRouter .adaptive staticVsAdaptReal κ ((fun _ => ∅) κ)).run (Z' κ z)).eval true =
        (adaptiveExec .adaptive staticVsAdaptReal
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) Z' κ z).eval true :=
    congrArg (fun p : PMF Bool => p true) (congrArg ProbComp.eval
      (adaptiveExec_dummyAdversary .adaptive staticVsAdaptReal (fun _ => ∅) Z' κ z).symm)
  rw [hDummy sepAdaptEnv, hDummy (sepAdaptActivateCorruptTest z).env,
    hDummy (sepAdaptImmediateCorruptTest z).env] at hRealEq
  rw [hRealEq, PMF.pure_apply] at hRealMix
  simp only [↓reduceIte] at hRealMix
  let r0 := (adaptiveExec .adaptive staticVsAdaptReal
    (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (sepAdaptActivateCorruptTest z).env κ z).eval
  let r1 := (adaptiveExec .adaptive staticVsAdaptReal
    (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (sepAdaptImmediateCorruptTest z).env κ z).eval
  have hr0_le : (r0 true).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (r0.coe_le_one true)).trans_eq ENNReal.toReal_one
  have hr1_le : (r1 true).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (r1.coe_le_one true)).trans_eq ENNReal.toReal_one
  have hRealReal : (2⁻¹ : ℝ) * (r0 true).toReal + (2⁻¹ : ℝ) * (r1 true).toReal = 1 := by
    ennreal_to_real at hRealMix
    simpa [r0, r1] using hRealMix
  have hr0 : (r0 true).toReal = 1 := by linarith
  have hr1 : (r1 true).toReal = 1 := by linarith
  have hIdealEq := eval_run_sepAdaptEnv
    (adaptiveExecMachine .adaptive staticVsAdaptIdeal S κ) κ z
  have hIdealMix := (eval_adaptiveExec_sepAdapt_ideal_eq_half S κ z).symm.trans hIdealEq
  let i0 := (adaptiveExec .adaptive staticVsAdaptIdeal S
    (sepAdaptActivateCorruptTest z).env κ z).eval
  let i1 := (adaptiveExec .adaptive staticVsAdaptIdeal S
    (sepAdaptImmediateCorruptTest z).env κ z).eval
  have hIdealReal : (i0 true).toReal + (i1 true).toReal = 1 := by
    ennreal_to_real at hIdealMix
    have h' : (2⁻¹ : ℝ) = 2⁻¹ * (i0 true).toReal + 2⁻¹ * (i1 true).toReal := by
      simpa [i0, i1, adaptiveExec] using hIdealMix
    linarith
  have hi0_le : (i0 true).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (i0.coe_le_one true)).trans_eq ENNReal.toReal_one
  have hi1_le : (i1 true).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (i1.coe_le_one true)).trans_eq ENNReal.toReal_one
  apply NNReal.eq
  rw [NNReal.coe_add, NNReal.coe_one]
  change |((r0 true).toReal - (i0 true).toReal)| + |((r1 true).toReal - (i1 true).toReal)| = 1
  rw [hr0, hr1, abs_of_nonneg (sub_nonneg.mpr hi0_le), abs_of_nonneg (sub_nonneg.mpr hi1_le)]
  linarith

end Cslib.Crypto.Protocols.UC

end
