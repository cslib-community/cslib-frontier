/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Security
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bool

/-!
# Concrete `Game.IndistinguishableWithin` security, composition, and completeness for UC OTP

Library infrastructure expressing concrete call-bounded security, heterogeneous `(fke, fauth)`
composition, honest-run completeness, and message-domain separation for the one-time-pad secure
channel construction `padHybridProtocol`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel/Security.lean`) over
`Cslib.Crypto.Game.IndistinguishableWithin` and `CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`.

## Model and scope

* All theorems operate in `cslib-frontier`'s statistical, unbounded-local-computation,
  fixed-two-party, static-corruption, pull-only UC port model (#6043, #11047), inheriting all scope
  notes from `CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel.lean` and
  `CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean`.
* Pointwise concrete call budgets (`padSimWith_isBounded`, `padSubProtocols_isBounded`) and
  dummy-adversary heterogeneous composition (`padCompose_dummy_indistinguishableWithin`) work for
  arbitrary non-polynomial schedules `q : ℕ → ℕ` (counting both external oracle queries and
  private random samples under `Machine.IsBounded` / `ucWithinCalls`); `padComposeSim_isBounded`
  and `padCompose_indistinguishableWithin` generalize `qπ`, `qKey`, `qCt`, and `qA` to `ℕ → ℕ`
  while keeping `pD : Polynomial ℕ` for `(S j).PolyBounded pD` on base `355127fe966b` (where
  `hetMultiHybridSim` is non-`@[expose]`).
* Standalone realizations (`padHybrid_indistinguishableWithin`,
  `fke_closeTo_indistinguishableWithin`) quantify over arbitrary universe-polymorphic
  `{Resource : Type*}` and `{Within}` (including query-unbounded environments) and arbitrary static
  corruption sets `C : Finset (Fin 2)`.
* Modular `(fke, fauth)` concrete composition replaces both subroutines by concrete realizations
  `π 0` and `π 1` with additive concrete error `ε 0 + ε 1` under `ucWithinCalls` (no `Negligible`
  premises, arbitrary concrete error surfaces and arbitrary environment budgets `qZ`).
* Honest-run completeness (`succProbability_padHybrid_honestDeliver_eq_one`) and exact `= 1`
  message-domain / length mismatch separation (`advantage_padHybrid_domainMismatch_eq_one`) hold
  on `padHybridProtocol P` itself (against every simulator `S` for domain mismatch). Additional
  negative toy-variant fixtures (malleable-channel tampering and fixed-key OTP) are checked in
  the standalone test module `ConcreteUcOTPSecureChannel`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.padComposeHopBound`: explicit concrete single-hop call budget for
  replacing `(fke, fauth)` inside `padProtocol`.
* `Cslib.Crypto.Protocols.UC.padHonestDeliverEnv`: `6`-query honest-delivery environment.

## Main results

* `Cslib.Crypto.Protocols.UC.padSimWith_isBounded`,
  `Cslib.Crypto.Protocols.UC.padSubProtocols_isBounded`,
  `Cslib.Crypto.Protocols.UC.padComposeSim_isBounded`: pointwise concrete call budgets.
* `Cslib.Crypto.Protocols.UC.padHybrid_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.padHybrid_realizesWithin`,
  `Cslib.Crypto.Protocols.UC.fke_closeTo_indistinguishableWithin`: concrete realizations and
  key-distribution closeness transfer.
* `Cslib.Crypto.Protocols.UC.padCompose_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.padCompose_indistinguishableWithin`: concrete heterogeneous
  `(fke, fauth)` composition under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.succProbability_padHybrid_honestDeliver_eq_one`: general honest-run
  completeness for every `PadScheme` and valid message.
* `Cslib.Crypto.Protocols.UC.advantage_padHybrid_domainMismatch_eq_one`: exact `= 1` message-domain
  mismatch separation for `padHybridProtocol P`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: framework and realization notions.
* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002: secure channels from key exchange and authenticated communication.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal ENNReal

/-! ### 1. Pointwise concrete call budgets -/

/-- Pointwise concrete call budget for `padSimWith P gen`: at any single `κ` where `gen κ` uses at
most `q` calls (not required to be polynomial in `κ`), every activation of `padSimWith P gen κ C`
makes at most `q + 6` calls. -/
theorem padSimWith_isBounded (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) {κ q : ℕ}
    (hgen : (gen κ).IsQueryBounded q) (C : Finset (Fin 2)) :
    (padSimWith P gen κ C).IsBounded (q + 6) := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun req s => ?_⟩
  rcases req with _ | ⟨⟩ | ⟨j, a⟩
  · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _
  · have hct : ∀ b : Bool, (if b then gen κ else pure []).IsQueryBounded q := fun b => by
      cases b <;> [exact OracleComp.IsCostBounded.pure _ _; exact hgen]
    have hstep : ∀ s' : PadSimState, (s'.stepSub P C j a).IsQueryBounded 0 :=
      fun _ => by rw [PadSimState.stepSub_eq_pure]; exact OracleComp.IsCostBounded.pure _ _
    refine OracleComp.IsCostBounded.mono ?_ (show 1 + (2 + (q + (0 + (3 + 0)))) ≤ q + 6 by omega)
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _)).bind fun _ =>
        (isQueryBounded_padFetch _).bind fun _ =>
          (Machine.isQueryBounded_sample (hct _)).bind fun _ =>
            (Machine.isQueryBounded_sample (hstep _)).bind fun y =>
              ((isQueryBounded_queryNetAll (y.2.flush P κ C)).mono
                (PadSimState.length_flush_le P κ C _)).bind fun _ =>
                  OracleComp.IsCostBounded.pure _ 0

/-- Pointwise concrete call budget for the `(fke, fauth)` ideal subroutine family: `qKey` on
session `0` (`fke`) and `0` on session `1` (`fauth`). -/
theorem padSubProtocols_isBounded (P : PadScheme) {κ qKey : ℕ}
    (hkey : (P.keyGen κ).IsQueryBounded qKey) (C : Finset (Fin 2)) (j : Fin 2) :
    (padSubProtocols P j κ C).IsBounded (if j = 0 then qKey else 0) := by
  fin_cases j
  · refine ⟨?_, fun q _ => by rcases q with ⟨i, _⟩ | q <;> exact OracleComp.IsCostBounded.pure _ _⟩
    by_cases hC : C = ∅
    · simp only [padSubProtocols, padSubFuncs, IdealFunctionality.toProtocol, fke, hC, ↓reduceIte]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hkey
    · simp only [padSubProtocols, padSubFuncs, IdealFunctionality.toProtocol, fke, hC, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ _
  · exact ⟨OracleComp.IsCostBounded.pure _ _,
      fun q _ => by rcases q with ⟨i, x⟩ | q <;> exact OracleComp.IsCostBounded.pure _ _⟩

/-! ### 2. `{Resource : Type*}`-polymorphic concrete UC realization and key-closeness transfer -/

/-- Unconditional concrete general-adversary `Game.IndistinguishableWithin` realization of `fsmt`
by `padHybridProtocol P` with simulator `compSim (padSim P) A` and exact `0` error across all
corruption sets, arbitrary `{Resource : Type*}`, and arbitrary `{Within}`. -/
theorem padHybrid_indistinguishableWithin (P : PadScheme) {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 SmtInput (List Bool) Q R → Prop} :
    Game.IndistinguishableWithin
      (ucGame (padHybridProtocol P) A)
      (ucGame (fsmt P.msgDom).toProtocol (compSim (padSim P) A))
      Within (fun _ _ => 0) := fun κ _ test _ => by
  have heq : (exec (padHybridProtocol P) A test.corrupted test.env κ test.aux).eval =
      (exec (fsmt P.msgDom).toProtocol (compSim (padSim P) A)
        test.corrupted test.env κ test.aux).eval :=
    (congrArg ProbComp.eval (exec_eq_exec_dummy _ A test.corrupted test.env κ test.aux)).trans
      ((eval_exec_pad_eq P test.corrupted (absorbAdversary test.corrupted A test.env) κ
        test.aux).trans
        (congrArg ProbComp.eval
          (exec_compSim _ (padSim P) A test.corrupted test.env κ test.aux)).symm)
  rw [ucGame, ucGame, heq, Game.advantage_self]

/-- Concrete polynomial-budget UC realization `RealizesWithin` of `fsmt P.msgDom` by
`padHybridProtocol P` with explicit simulator overhead `compSimPoly (p + 6)` and exact `0` error.
-/
theorem padHybrid_realizesWithin (P : PadScheme) (p : Polynomial ℕ)
    (hct : ∀ κ, (P.ctGen κ).IsQueryBounded (p.eval κ)) :
    RealizesWithin (padHybridProtocol P) (fsmt P.msgDom) (compSimPoly (p + 6))
      (fun _ _ _ => 0) := by
  have h : EmulatesDummyWithin (padHybridProtocol P) (fsmt P.msgDom).toProtocol
      (p + 6) (fun _ _ => 0) :=
    ⟨padSim P, padSim_polyBounded P p hct, fun C Z _ _ κ z => by
      change Game.advantage
        (exec (padHybridProtocol P) (dummyAdversary 2 _ _) C Z κ z).eval
        (exec (fsmt P.msgDom).toProtocol (padSim P) C Z κ z).eval ≤ 0
      rw [eval_exec_pad_eq, Game.advantage_self]⟩
  exact h.emulatesWithin

/-- Replacing the key sampler of `fke` by a `CloseTo`-close sampler `keyGen₁` preserves the dummy
game within the same concrete statistical error `ε κ`, across all static corruption sets `C`,
arbitrary `{Resource : Type*}`, and arbitrary `{Within}`. -/
theorem fke_closeTo_indistinguishableWithin {keyGen₁ keyGen₂ : ℕ → ProbComp (List Bool)}
    {dom : ℕ → List Bool → Bool} {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, Probability.CloseTo (keyGen₁ κ).eval (keyGen₂ κ).eval (ε κ))
    {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest 2 Unit (List Bool) (RoutedNetQ 2 Unit KeBackdoor)
        (RoutedNetR (List Bool) (Bool × Bool)) → Prop} :
    Game.IndistinguishableWithin
      (ucDummyGame (fke keyGen₁ dom).toProtocol)
      (ucDummyGame (fke keyGen₂ dom).toProtocol)
      Within (fun κ _ => ε κ) := by
  intro κ _ test _
  change Game.advantage
    (exec (fke keyGen₁ dom).toProtocol (dummyAdversary 2 _ _) test.corrupted test.env κ
      test.aux).eval
    (exec (fke keyGen₂ dom).toProtocol (dummyAdversary 2 _ _) test.corrupted test.env κ
      test.aux).eval ≤ ε κ
  rw [exec_dummyAdversary, exec_dummyAdversary,
    Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  by_cases hC : test.corrupted = ∅
  · have hinit (kg : ℕ → ProbComp (List Bool)) :
        (corruptRouter test.corrupted ((fke kg dom).toProtocol κ test.corrupted)).init.eval =
          (kg κ).eval.map fun k =>
            (({ secParam := κ, external := false, key := some k } : KeState) :
              (corruptRouter test.corrupted ((fke kg dom).toProtocol κ test.corrupted)).State) := by
      change ((if test.corrupted = ∅ then
        (fun k => ({ secParam := κ, external := false, key := some k } : KeState)) <$> kg κ
        else pure _).eval) = _
      simp [hC, ProbComp.eval_map]
    have hbm (kg : ℕ → ProbComp (List Bool)) :
        (corruptRouter test.corrupted ((fke kg dom).toProtocol κ test.corrupted)).init.eval.bind
          (fun s => (Machine.closeEval ((corruptRouter test.corrupted
            ((fke kg dom).toProtocol κ test.corrupted)).runFrom (test.env κ test.aux) s)).map
            Prod.fst) =
        (kg κ).eval.bind fun k =>
          (Machine.closeEval ((corruptRouter test.corrupted
            ((fke keyGen₁ dom).toProtocol κ test.corrupted)).runFrom
            (test.env κ test.aux) { secParam := κ, external := false, key := some k })).map
            Prod.fst := by
      erw [hinit kg, PMF.bind_map]
      rfl
    change Game.advantage
      ((corruptRouter test.corrupted ((fke keyGen₁ dom).toProtocol κ test.corrupted)).init.eval.bind
        (fun s => (Machine.closeEval ((corruptRouter test.corrupted
          ((fke keyGen₁ dom).toProtocol κ test.corrupted)).runFrom (test.env κ test.aux) s)).map
          Prod.fst))
      ((corruptRouter test.corrupted ((fke keyGen₂ dom).toProtocol κ test.corrupted)).init.eval.bind
        (fun s => (Machine.closeEval ((corruptRouter test.corrupted
          ((fke keyGen₂ dom).toProtocol κ test.corrupted)).runFrom (test.env κ test.aux) s)).map
          Prod.fst)) ≤ ε κ
    rw [hbm keyGen₁, hbm keyGen₂]
    exact Game.advantage_bind_le_of_closeTo (hclose κ) fun k =>
      (Machine.closeEval ((corruptRouter test.corrupted
        ((fke keyGen₁ dom).toProtocol κ test.corrupted)).runFrom
        (test.env κ test.aux) { secParam := κ, external := false, key := some k })).map Prod.fst
  · have heq : corruptRouter test.corrupted ((fke keyGen₁ dom).toProtocol κ test.corrupted) =
        corruptRouter test.corrupted ((fke keyGen₂ dom).toProtocol κ test.corrupted) := by
      dsimp only [corruptRouter, IdealFunctionality.toProtocol, fke]
      simp only [hC, ↓reduceIte]
    rw [heq, Game.advantage_self]
    exact bot_le

/-! ### 3. Concrete modular `(fke, fauth)` heterogeneous composition -/

/-- Explicit concrete single-hop call budget for replacing both `fke` (session `0`) and `fauth`
(session `1`) inside `padProtocol`:
`ucAbsorbBound (ucAbsorbBound qZ 2) (2 * (qπ + ((qD + 1) * (qKey + 1) + qKey)))`. -/
@[expose] def padComposeHopBound (qZ qπ qKey qD : ℕ) : ℕ :=
  ucAbsorbBound (ucAbsorbBound qZ 2) (2 * (qπ + ((qD + 1) * (qKey + 1) + qKey)))

/-- Pointwise concrete call budget for the composed `(fke, fauth)`-to-`fsmt` simulator
`compSim (padSim P) (hetMultiHybridSim S)` for arbitrary `qCt : ℕ → ℕ` and `(S j).PolyBounded pD`
(on base `355127fe966b`, `hetMultiHybridSim` is non-`@[expose]`, so `.IsBounded` for
`hetMultiHybridSim S` goes through `hetMultiHybridSim_polyBounded`). -/
theorem padComposeSim_isBounded (P : PadScheme) {NQ NR : Fin 2 → Type}
    {S : (j : Fin 2) →
      Adversary 2 (RoutedNetQ 2 (padSubIn j) (NQ j)) (RoutedNetR (padSubOut j) (NR j))
        (RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (RoutedNetR (padSubOut j) (padSubBackR j))}
    {qCt : ℕ → ℕ} {pD : Polynomial ℕ}
    (hct : ∀ κ, (P.ctGen κ).IsQueryBounded (qCt κ))
    (hS : ∀ j, (S j).PolyBounded pD) (κ : ℕ) (C : Finset (Fin 2)) :
    ((compSim (padSim P) (hetMultiHybridSim S)) κ C).IsBounded
      (ucCompSimBound (qCt κ + 6) (2 * pD.eval κ + 1)) := by
  have hM := hetMultiHybridSim_polyBounded (In := SmtInput) (Out := List Bool)
    (NetQ := Unit) (NetR := Unit) hS κ C
  have hev : (Polynomial.C 2 * pD + 1).eval κ = 2 * pD.eval κ + 1 := by simp
  rw [hev] at hM
  exact hM.comp (padSimWith_isBounded P P.ctGen (hct κ) C)

/-- Concrete dummy-adversary heterogeneous `(fke, fauth)` composition for `padProtocol P`:
replacing `fke` (session `0`) and `fauth` (session `1`) by concrete realizations `(π 0, S 0, ε 0)`
and `(π 1, S 1, ε 1)` under `ucWithinCalls` realizes `fsmt P.msgDom` with composed simulator
`compSim (padSim P) (hetMultiHybridSim S)` and exact concrete error
`ε 0 κ hop + ε 1 κ hop` for arbitrary schedules `qπ qKey qD : ℕ → ℕ` and environment budget `qZ`.
-/
theorem padCompose_dummy_indistinguishableWithin (P : PadScheme) {NQ NR : Fin 2 → Type}
    {π : (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j) (NQ j) (NR j)}
    {S : (j : Fin 2) →
      Adversary 2 (RoutedNetQ 2 (padSubIn j) (NQ j)) (RoutedNetR (padSubOut j) (NR j))
        (RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (RoutedNetR (padSubOut j) (padSubBackR j))}
    {qπ qKey qD : ℕ → ℕ} {ε : Fin 2 → ℕ → ℕ → ℝ≥0}
    (hπ : ∀ j κ C, (π j κ C).IsBounded (qπ κ))
    (hkey : ∀ κ, (P.keyGen κ).IsQueryBounded (qKey κ))
    (hS : ∀ j κ C, (S j κ C).IsBounded (qD κ))
    (hReal : ∀ j, Game.IndistinguishableWithin
      (ucDummyGame (π j)) (ucGame (padSubProtocols P j) (S j)) ucWithinCalls (ε j)) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeHetFamily (padProtocol P) π))
      (ucGame (fsmt P.msgDom).toProtocol (compSim (padSim P) (hetMultiHybridSim S)))
      ucWithinCalls
      (fun κ qZ =>
        ε 0 κ (padComposeHopBound qZ (qπ κ) (qKey κ) (qD κ)) +
          ε 1 κ (padComposeHopBound qZ (qπ κ) (qKey κ) (qD κ))) := by
  intro κ qZ test hZ
  let hop := padComposeHopBound qZ (qπ κ) (qKey κ) (qD κ)
  let Zfix : Environment 2 SmtInput (List Bool)
      (RoutedNetQ 2 SmtInput (HetMultiNetQ 2 Unit fun j => RoutedNetQ 2 (padSubIn j) (NQ j)))
      (RoutedNetR (List Bool) (Unit ⊕ ((j : Fin 2) × RoutedNetR (padSubOut j) (NR j)))) :=
    fun _ _ => test.env κ test.aux
  let πfix : (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j) (NQ j) (NR j) := fun j _ => π j κ
  let φfix : (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j) (padSubBackQ j) (padSubBackR j) :=
    fun j _ => padSubProtocols P j κ
  let Sfix : (j : Fin 2) →
      Adversary 2 (RoutedNetQ 2 (padSubIn j) (NQ j)) (RoutedNetR (padSubOut j) (NR j))
        (RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (RoutedNetR (padSubOut j) (padSubBackR j)) :=
    fun j _ => S j κ
  let hopEnv := hetSessionHopEnv test.corrupted (padProtocol P) πfix φfix Sfix Zfix
  have hhop (j₀ : Fin 2) : ucWithinCalls κ hop ⟨test.corrupted, hopEnv j₀, test.aux⟩ := by
    have hb := hetSessionHopEnv_polyBounded test.corrupted (padProtocol_polyBounded P)
      (pπ := Polynomial.C (qπ κ)) (pφ := Polynomial.C (qKey κ)) (pD := Polynomial.C (qD κ))
      (pZ := Polynomial.C qZ)
      (fun j _ C' => by simpa only [πfix, Polynomial.eval_C] using hπ j κ C')
      (fun j _ C' => (padSubProtocols_isBounded P (hkey κ) C' j).mono (by split_ifs <;> simp))
      (fun j _ C' => by simpa only [Sfix, Polynomial.eval_C] using hS j κ C')
      (fun _ _ => by simpa only [ucWithinCalls, Polynomial.eval_C] using hZ) j₀ κ test.aux
    exact hb.mono (le_of_eq (by
      simp [hop, padComposeHopBound, ucAbsorbBound, sessionHopPoly, sessionUnitPoly, absorbPoly]))
  have htele := advantage_composeHetFamily_le_sum (padProtocol P) πfix φfix Sfix
    test.corrupted Zfix κ test.aux
  have hlhs :
      advantage (composeHetFamily (padProtocol P) πfix) (composeHetFamily (padProtocol P) φfix)
        (dummyAdversary 2 _ _) (hetMultiHybridSim Sfix) test.corrupted Zfix κ test.aux =
      advantage (composeHetFamily (padProtocol P) π)
        (composeHetFamily (padProtocol P) (padSubProtocols P))
        (dummyAdversary 2 _ _) (hetMultiHybridSim S) test.corrupted Zfix κ test.aux := by
    rw [advantage, advantage, eval_exec_composeHetFamily_hetMultiHybridSim,
      eval_exec_composeHetFamily_hetMultiHybridSim]
    rfl
  have h1 : advantage (composeHetFamily (padProtocol P) π)
      (composeHetFamily (padProtocol P) (padSubProtocols P))
      (dummyAdversary 2 _ _) (hetMultiHybridSim S) test.corrupted Zfix κ test.aux ≤
      ε 0 κ hop + ε 1 κ hop := by
    rw [hlhs] at htele
    refine htele.trans ?_
    rw [Fin.sum_univ_two]
    exact add_le_add (hReal 0 κ hop ⟨test.corrupted, hopEnv 0, test.aux⟩ (hhop 0))
      (hReal 1 κ hop ⟨test.corrupted, hopEnv 1, test.aux⟩ (hhop 1))
  have h2 : advantage (composeHetFamily (padProtocol P) (padSubProtocols P))
      (fsmt P.msgDom).toProtocol (hetMultiHybridSim S)
      (compSim (padSim P) (hetMultiHybridSim S)) test.corrupted Zfix κ test.aux ≤ 0 :=
    padHybrid_indistinguishableWithin P (hetMultiHybridSim S)
      (Within := fun _ _ _ => True) κ () ⟨test.corrupted, Zfix, test.aux⟩ trivial
  exact (advantage_triangle (composeHetFamily (padProtocol P) π)
    (composeHetFamily (padProtocol P) (padSubProtocols P))
    (fsmt P.msgDom).toProtocol (dummyAdversary 2 _ _) (hetMultiHybridSim S)
    (compSim (padSim P) (hetMultiHybridSim S)) test.corrupted Zfix κ test.aux).trans
    ((add_le_add h1 h2).trans (by rw [add_zero]))

/-- General-adversary concrete heterogeneous `(fke, fauth)` composition for `padProtocol P`: any
adversary `A` of concrete call budget `qA κ` compiles via `compSim` to a simulator of explicit
budget `ucCompSimBound (ucCompSimBound (qCt κ + 6) (2 * pD.eval κ + 1)) (qA κ)` and absorbed
concrete error under `ucWithinCalls`, for arbitrary `qπ qKey qCt qA : ℕ → ℕ` and
`(S j).PolyBounded pD`. -/
theorem padCompose_indistinguishableWithin (P : PadScheme) {NQ NR : Fin 2 → Type} {Q R : Type}
    {π : (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j) (NQ j) (NR j)}
    {S : (j : Fin 2) →
      Adversary 2 (RoutedNetQ 2 (padSubIn j) (NQ j)) (RoutedNetR (padSubOut j) (NR j))
        (RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (RoutedNetR (padSubOut j) (padSubBackR j))}
    {pD : Polynomial ℕ} {qπ qKey qCt qA : ℕ → ℕ} {ε : Fin 2 → ℕ → ℕ → ℝ≥0}
    (hπ : ∀ j κ C, (π j κ C).IsBounded (qπ κ))
    (hkey : ∀ κ, (P.keyGen κ).IsQueryBounded (qKey κ))
    (hct : ∀ κ, (P.ctGen κ).IsQueryBounded (qCt κ))
    (hS : ∀ j, (S j).PolyBounded pD)
    (hReal : ∀ j, Game.IndistinguishableWithin
      (ucDummyGame (π j)) (ucGame (padSubProtocols P j) (S j)) ucWithinCalls (ε j))
    (A : ExecAdversary 2 SmtInput (List Bool)
      (HetMultiNetQ 2 Unit fun j => RoutedNetQ 2 (padSubIn j) (NQ j))
      (Unit ⊕ ((j : Fin 2) × RoutedNetR (padSubOut j) (NR j))) Q R)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    (∀ κ C, ((compSim (compSim (padSim P) (hetMultiHybridSim S)) A) κ C).IsBounded
        (ucCompSimBound (ucCompSimBound (qCt κ + 6) (2 * pD.eval κ + 1)) (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (composeHetFamily (padProtocol P) π) A)
        (ucGame (fsmt P.msgDom).toProtocol
          (compSim (compSim (padSim P) (hetMultiHybridSim S)) A))
        ucWithinCalls
        (fun κ qZ =>
          ε 0 κ (padComposeHopBound (ucAbsorbBound qZ (qA κ)) (qπ κ) (qKey κ) (pD.eval κ)) +
            ε 1 κ (padComposeHopBound (ucAbsorbBound qZ (qA κ)) (qπ κ) (qKey κ) (pD.eval κ))) :=
  compSim_indistinguishableWithin (padComposeSim_isBounded P hct hS)
    (padCompose_dummy_indistinguishableWithin P hπ hkey (fun j κ C => hS j κ C) hReal) A hA

/-! ### 4. Honest-run completeness and message-domain mismatch (`= 1` separation) -/

/-- `6`-query honest-delivery environment for `padHybridProtocol`: submits `m` at sender `0`,
delivers key `0`, activates sender `0`, delivers key `1`, releases the ciphertext on `fauth`,
polls receiver `1`, and checks whether `some m` was received. -/
@[expose] def padHonestDeliverEnv (m : List Bool) :
    Environment 2 SmtInput (List Bool) PadRealQ PadRealR := fun _ _ => do
  let _ ← queryParty (0 : Fin 2) (.send m)
  let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 0))))
  let _ ← queryParty (0 : Fin 2) .recv
  let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 1))))
  let _ ← queryAdv (.inr (.sub 1 (.inr .release)))
  let out ← queryParty (1 : Fin 2) .recv
  pure (decide (out = some m))

/-- `padHonestDeliverEnv m` makes at most `6` calls under `ucWithinCalls`. -/
theorem padHonestDeliverEnv_withinCalls (m : List Bool) (C : Finset (Fin 2)) (z : List Bool)
    (κ : ℕ) : ucWithinCalls κ 6 ⟨C, padHonestDeliverEnv m, z⟩ := by
  exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)

private theorem closeEval_padIdeal_stepIn (P : PadScheme) (κ : ℕ) {i : Fin 2}
    (hi : i ∉ (∅ : Finset (Fin 2))) (x : SmtInput) {s : PadSimState} {f : SmtState}
    {k : Option (List Bool) →
      ProbOracleComp (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) Bool} :
    Machine.closeEval ((padIdealMachine P P.ctGen κ ∅).runFrom (queryParty i x >>= k) (s, f)) =
      Machine.closeEval ((padIdealMachine P P.ctGen κ ∅).runFrom
        (k (SmtState.input P.msgDom i x f).1) (s, (SmtState.input P.msgDom i x f).2)) := by
  erw [Machine.runFrom_bind, Machine.runFrom_query,
    padIdealMachine_handle_inl_of_notMem P P.ctGen κ ∅ hi x s f, pure_bind]

private theorem closeEval_padIdeal_stepNet (P : PadScheme) (κ : ℕ) (j : Fin 2)
    (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) {s : PadSimState} {f : SmtState}
    {k : PadRealR → ProbOracleComp (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) Bool} :
    Machine.closeEval ((padIdealMachine P P.ctGen κ ∅).runFrom
        (queryAdv (.inr (.sub j a)) >>= k) (s, f)) =
      (if padDraws ∅ (s, f) then P.ctGen κ else pure []).eval.bind fun c =>
        Machine.closeEval ((padIdealMachine P P.ctGen κ ∅).runFrom
          (k (.inr (.inr ⟨j, (padIdealNet P κ ∅ c j a (s, f)).1⟩)))
          (padIdealNet P κ ∅ c j a (s, f)).2) := by
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    padIdealMachine_handle_net P P.ctGen κ ∅ j a s f, PMF.bind_map]
  rfl

private theorem padIdealMachine_init_eval (P : PadScheme) (κ : ℕ) :
    (padIdealMachine P P.ctGen κ ∅).init.eval =
      PMF.pure (PadSimState.initial κ ∅, ({ secParam := κ } : SmtState)) := by
  change ProbComp.eval ((pure ({ secParam := κ } : SmtState) : ProbComp SmtState) >>= fun sP =>
    (pure (PadSimState.initial κ ∅) : ProbComp PadSimState) >>= fun sA => pure (sA, sP)) = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]

/-- **General honest-run completeness:** for every `PadScheme` `P`, security parameter `κ`, and
valid message `m` (`P.msgDom κ m = true`), `padHonestDeliverEnv m` delivers `some m` to receiver
`1` with probability `1`. -/
theorem succProbability_padHybrid_honestDeliver_eq_one (P : PadScheme) (κ : ℕ) (m : List Bool)
    (hm : P.msgDom κ m = true) (z : List Bool) :
    Game.succProbability (ucDummyGame (padHybridProtocol P) ⟨∅, padHonestDeliverEnv m, z⟩ κ) =
      1 := by
  have hrun : (exec (padHybridProtocol P) (dummyAdversary 2 _ _)
      ∅ (padHonestDeliverEnv m) κ z).eval = PMF.pure true := by
    rw [eval_exec_pad_eq]
    change Machine.closeEval
      ((padIdealMachine P P.ctGen κ ∅).link (padHonestDeliverEnv m κ z)) = PMF.pure true
    simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample,
      Machine.closeEval_map, padIdealMachine_init_eval, padHonestDeliverEnv]
    erw [PMF.pure_bind]
    let st2 : PadSimState × SmtState := ⟨{ auth := { secParam := κ }, ke :=
      { secParam := κ, external := false, key := some [], req0 := true, out0 := true } },
      { secParam := κ, msg := some m, armed := true }⟩
    let st3 : PadSimState × SmtState := ⟨st2.1, { st2.2 with live := true }⟩
    erw [closeEval_padIdeal_stepIn P κ (by simp),
      show (PadSimState.initial κ ∅, (SmtState.input P.msgDom 0 (.send m) { secParam := κ }).2) =
        (PadSimState.initial κ ∅, { secParam := κ, msg := some m }) by simp [SmtState.input, hm],
      closeEval_padIdeal_stepNet P κ,
      show padDraws ∅ (PadSimState.initial κ ∅, { secParam := κ, msg := some m }) = false by
        simp [padDraws, PadSimState.observe, PadSimState.needsCt, SmtState.backdoor]]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
    erw [show (padIdealNet P κ ∅ [] 0 (.inr (.deliver 0))
        (PadSimState.initial κ ∅, { secParam := κ, msg := some m })).2 = st2 by
        simp [st2, padIdealNet, PadSimState.initial, PadSimState.observe, padFetchP,
          PadSimState.needsCt, PadSimState.materialise, PadSimState.stepSubP, PadSimState.flush,
          PadSimState.due, keRouted, smtRouted, routedPure, KeState.backdoor, KeState.setOut,
          SmtState.backdoor],
      closeEval_padIdeal_stepIn P κ (by simp),
      show (st2.1, (SmtState.input P.msgDom 0 .recv st2.2).2) = st3 by
        simp [st2, st3, SmtState.input],
      closeEval_padIdeal_stepNet P κ,
      show padDraws ∅ st3 = true by
        simp [st2, st3, padDraws, PadSimState.observe, PadSimState.needsCt, SmtState.backdoor]]
    simp only [↓reduceIte, PMF.map_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_).trans (PMF.bind_const _ _)
    let st4 : PadSimState × SmtState :=
      ({ auth := { secParam := κ, slot := { msg := some c } },
         ke := { st2.1.ke with out1 := true } }, st3.2)
    let st5 : PadSimState × SmtState :=
      ({ st4.1 with auth := { secParam := κ, slot := { msg := some c, released := true } } },
       { st3.2 with delivered := true })
    erw [show (padIdealNet P κ ∅ c 0 (.inr (.deliver 1)) st3).2 = st4 by
        simp [st2, st3, st4, padIdealNet, PadSimState.observe, padFetchP, PadSimState.needsCt,
          PadSimState.materialise, PadSimState.putCt, PadSimState.stepSubP, PadSimState.flush,
          PadSimState.due, AuthSlot.submit, keRouted, smtRouted, routedPure, KeState.backdoor,
          KeState.setOut, SmtState.backdoor, P.ctGen_dom κ c hc],
      closeEval_padIdeal_stepNet P κ,
      show padDraws ∅ st4 = false by
        simp [st2, st3, st4, padDraws, PadSimState.observe, PadSimState.needsCt, SmtState.backdoor]]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
    erw [show (padIdealNet P κ ∅ [] 1 (.inr .release) st4).2 = st5 by
        simp [st2, st3, st4, st5, padIdealNet, PadSimState.observe, padFetchP, PadSimState.needsCt,
          PadSimState.materialise, PadSimState.stepSubP, PadSimState.flush, PadSimState.due,
          AuthSlot.release, authRouted, smtRouted, routedPure, AuthState.backdoor,
          SmtState.backdoor],
      closeEval_padIdeal_stepIn P κ (by simp),
      show (SmtState.input P.msgDom 1 .recv st5.2).1 = some m by
        simp [st2, st3, st5, SmtState.input],
      Machine.runFrom_pure, Machine.closeEval_pure]
    simp [PMF.pure_map]
  rw [ucDummyGame, ucGame, hrun, Game.succProbability, PMF.pure_apply]
  simp

private theorem fsmt_empty_adv_preserves_msg (dom : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR) (κ : ℕ)
    (a : AdvQ) (sS : (S κ ∅).State) (f : SmtState) :
    ∀ y ∈ (Machine.closeEval
      (((execMachine (fsmt dom).toProtocol S κ ∅).handle (.inr a)).run (sS, f))).support,
      y.2.2.msg = f.msg ∧ y.2.2.secParam = f.secParam := by
  intro y hy
  erw [execMachine_handle_inr, Machine.closeEval_map, PMF.mem_support_map_iff] at hy
  rcases hy with ⟨⟨⟨_, _⟩, f'⟩, hf', rfl⟩
  let R := corruptRouter ∅ ((fsmt dom).toProtocol κ ∅)
  have hinv : ∀ {β : Type}
      (prog : ProbOracleComp (netSpec (RoutedNetQ 2 SmtInput SmtBackdoor)
        (RoutedNetR (List Bool) SmtStatus)) β) (s : SmtState),
      (s.msg = f.msg ∧ s.secParam = f.secParam) →
      ∀ z ∈ (Machine.closeEval (R.runFrom (liftNet prog) s)).support,
        z.2.msg = f.msg ∧ z.2.secParam = f.secParam := by
    intro β prog
    induction prog using ProbOracleComp.induction with
    | pure x =>
      intro s hs z hz
      erw [liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.mem_support_pure_iff] at hz
      exact hz ▸ hs
    | sample_bind k cont ih =>
      intro s hs z hz
      erw [liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
        Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
        Machine.closeEval_map, Machine.closeEval_sample, PMF.mem_support_bind_iff] at hz
      rcases hz with ⟨⟨i, s₁⟩, hi, hcont⟩
      rw [PMF.mem_support_map_iff] at hi
      rcases hi with ⟨i₀, _, hiEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hiEq
      exact ih i₀ s hs z hcont
    | query_bind q cont ih =>
      intro s hs z hz
      erw [liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
        Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
        PMF.mem_support_bind_iff] at hz
      rcases hz with ⟨⟨r, s₁⟩, hq, hcont⟩
      have hs₁ : s₁.msg = f.msg ∧ s₁.secParam = f.secParam := by
        rcases q with ⟨i, x⟩ | b
        · have hstep : (R.handle (.inr (.inl (i, x)))).run s = pure (.inl none, s) := by
            dsimp only [R]
            rw [corruptRouter_handle_inr_inl_of_notMem _ _ (by simp)]
            rfl
          erw [hstep, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hq
          exact (Prod.mk.inj hq).2 ▸ hs
        · have hback : (R.handle (.inr (.inr b))).run s =
              pure (.inr (SmtState.backdoor b s).1, (SmtState.backdoor b s).2) := by
            dsimp only [R]
            rw [corruptRouter_handle_inr_inr]
            rfl
          erw [hback, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hq
          have hbd : (SmtState.backdoor b s).2.msg = s.msg ∧
              (SmtState.backdoor b s).2.secParam = s.secParam := by
            cases b <;> [exact ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩;
              cases hlive : s.live <;> simp [SmtState.backdoor, hlive]]
          exact (Prod.mk.inj hq).2 ▸ ⟨hbd.1.trans hs.1, hbd.2.trans hs.2⟩
      exact ih r s₁ hs₁ z hcont
  exact hinv (((S κ ∅).handle a).run sS) f ⟨rfl, rfl⟩ _ hf'

private theorem fsmt_empty_exec_adv_inv (dom : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR) (κ : ℕ)
    (Inv : Option (List Bool) → Prop)
    (k : AdvR → ProbOracleComp (execSpec 2 SmtInput (List Bool) AdvQ AdvR) Bool)
    (hk : ∀ r sS f, f.secParam = κ → Inv f.msg →
      ∀ y ∈ (Machine.closeEval
        ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom (k r) (sS, f))).support, y.1 = false)
    (a : AdvQ) (sS : (S κ ∅).State) (f : SmtState) (hκ : f.secParam = κ) (hinv : Inv f.msg) :
    ∀ y ∈ (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
      (queryAdv a >>= k) (sS, f))).support, y.1 = false := by
  intro y hy
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    PMF.mem_support_bind_iff] at hy
  rcases hy with ⟨⟨r, sS', f'⟩, hq, hcont⟩
  have hp := fsmt_empty_adv_preserves_msg dom S κ a sS f _ hq
  exact hk r sS' f' (hp.2.trans hκ) (hp.1.symm ▸ hinv) y hcont

private theorem fsmt_empty_exec_sender_inv (dom : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR) (κ : ℕ)
    (Inv : Option (List Bool) → Prop)
    (k : ProbOracleComp (execSpec 2 SmtInput (List Bool) AdvQ AdvR) Bool)
    (hk : ∀ sS f, f.secParam = κ → Inv f.msg →
      ∀ y ∈ (Machine.closeEval
        ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom k (sS, f))).support, y.1 = false)
    (x : SmtInput)
    (hstep : ∀ f : SmtState, f.secParam = κ → Inv f.msg → Inv (SmtState.input dom 0 x f).2.msg)
    (sS : (S κ ∅).State) (f : SmtState) (hκ : f.secParam = κ) (hinv : Inv f.msg) :
    ∀ y ∈ (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
      (queryParty 0 x >>= fun _ => k) (sS, f))).support, y.1 = false := by
  intro y hy
  erw [Machine.runFrom_bind, Machine.runFrom_query,
    execMachine_handle_inl_of_notMem _ _ _ _ (by simp)] at hy
  change y ∈ (Machine.closeEval
    ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom k
      (sS, (SmtState.input dom 0 x f).2))).support at hy
  have hsec : (SmtState.input dom 0 x f).2.secParam = κ := by
    rcases f with ⟨κf, fm, fa, fl, fr, fd⟩
    dsimp only at hκ
    subst hκ
    cases x with
    | recv => cases fm <;> cases fa <;> rfl
    | send m =>
      cases fm <;> cases fa <;> by_cases hd : dom κf m = true <;> simp [SmtState.input, hd]
  exact hk sS _ hsec (hstep f hκ hinv) y hy

/-- **Message-domain / length mismatch separation (`= 1`):** if `P` admits `m` (`P.msgDom κ m =
true`) while `dom'` rejects `m` (`dom' κ m = false`, e.g. off-by-one message length), then
`padHonestDeliverEnv m` distinguishes `padHybridProtocol P` from `fsmt dom'` with exact advantage
`1` against **every** simulator `S`. Composes directly with
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_padHybrid_domainMismatch_eq_one (P : PadScheme)
    (dom' : ℕ → List Bool → Bool) (κ : ℕ) (m : List Bool)
    (hm : P.msgDom κ m = true) (hrej : dom' κ m = false)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus PadRealQ PadRealR)
    (z : List Bool) :
    Game.advantage
      (ucDummyGame (padHybridProtocol P) ⟨∅, padHonestDeliverEnv m, z⟩ κ)
      (ucGame (fsmt dom').toProtocol S ⟨∅, padHonestDeliverEnv m, z⟩ κ) = 1 := by
  have hrun : ∀ sS : (S κ ∅).State, ∀ y ∈ (Machine.closeEval
      ((execMachine (fsmt dom').toProtocol S κ ∅).runFrom
        (padHonestDeliverEnv m κ z) (sS, { secParam := κ }))).support, y.1 = false := by
    let Inv : Option (List Bool) → Prop := fun o => o = none
    have h6 : ∀ sS f, f.secParam = κ → Inv f.msg →
        ∀ y ∈ (Machine.closeEval ((execMachine (fsmt dom').toProtocol S κ ∅).runFrom
          (do let out ← queryParty (1 : Fin 2) .recv; pure (decide (out = some m)))
          (sS, f))).support, y.1 = false := fun sS f _ hinv y hy => by
      dsimp only [Inv] at hinv
      erw [Machine.runFrom_bind, Machine.runFrom_query,
        execMachine_handle_inl_of_notMem _ _ _ _ (by simp)] at hy
      change y ∈ (Machine.closeEval
        ((execMachine (fsmt dom').toProtocol S κ ∅).runFrom
          (pure (decide ((SmtState.input dom' 1 .recv f).1 = some m)))
          (sS, (SmtState.input dom' 1 .recv f).2))).support at hy
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hy
      subst hy
      simp only [SmtState.input, decide_eq_false_iff_not]
      split_ifs <;> simp [hinv]
    have h5 := fsmt_empty_exec_adv_inv dom' S κ Inv (fun _ => _) (fun _ => h6)
      (.inr (.sub 1 (.inr .release)))
    have h4 := fsmt_empty_exec_adv_inv dom' S κ Inv (fun _ => _) (fun _ => h5)
      (.inr (.sub 0 (.inr (.deliver 1))))
    have h3 := fsmt_empty_exec_sender_inv dom' S κ Inv _ h4 .recv (fun f _ hinv => by
      simp only [Inv, SmtState.input, ↓reduceIte]
      split_ifs <;> exact hinv)
    have h2 := fsmt_empty_exec_adv_inv dom' S κ Inv (fun _ => _) (fun _ => h3)
      (.inr (.sub 0 (.inr (.deliver 0))))
    have h1 := fsmt_empty_exec_sender_inv dom' S κ Inv _ h2 (.send m) (fun f hκ hinv => by
      simp only [Inv, SmtState.input, ↓reduceIte, hκ, hrej, Bool.and_false, Bool.false_eq_true]
      split_ifs <;> exact hinv)
    exact fun sS y hy => h1 sS { secParam := κ } rfl rfl y hy
  have hideal : (exec (fsmt dom').toProtocol S ∅ (padHonestDeliverEnv m) κ z).eval =
      PMF.pure false := by
    refine Probability.PMF.ext_bool ?_
    have hnot : true ∉ (exec (fsmt dom').toProtocol S ∅ (padHonestDeliverEnv m) κ z).eval.support :=
      fun ht => by
        rw [exec, Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff] at ht
        rcases ht with ⟨⟨sS, f₀⟩, hinit, hmem⟩
        have h2 := (mem_support_execMachine_init hinit).2
        change f₀ ∈ (pure ({ secParam := κ } : SmtState) : ProbComp SmtState).eval.support at h2
        rw [ProbComp.eval_pure] at h2
        have hf0 : f₀ = { secParam := κ } := (PMF.mem_support_pure_iff _ _).mp h2
        rw [PMF.mem_support_map_iff] at hmem
        rcases hmem with ⟨y, hy, hy1⟩
        exact Bool.noConfusion (hy1.symm.trans (hrun sS y (hf0 ▸ hy)))
    rw [PMF.mem_support_iff, not_not] at hnot
    simp [hnot, PMF.pure_apply]
  have hsuc : Game.succProbability
      (ucDummyGame (padHybridProtocol P) ⟨∅, padHonestDeliverEnv m, z⟩ κ) = 1 :=
    succProbability_padHybrid_honestDeliver_eq_one P κ m hm z
  have hzero : Game.succProbability
      (ucGame (fsmt dom').toProtocol S ⟨∅, padHonestDeliverEnv m, z⟩ κ) = 0 := by
    rw [ucGame, hideal, Game.succProbability, PMF.pure_apply]
    simp
  rw [Game.advantage, hsuc, hzero]
  simp

end Cslib.Crypto.Protocols.UC
