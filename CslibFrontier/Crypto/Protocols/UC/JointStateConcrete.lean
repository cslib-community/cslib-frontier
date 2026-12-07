/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.JointState

/-!
# Concrete-security (`Game.IndistinguishableWithin`) joint-state UC composition

This module recasts Universal Composition with Joint State (JUC,
`CslibFrontier.Crypto.Protocols.UC.JointState`) in terms of `Game.IndistinguishableWithin` with
arbitrary non-polynomial call-budget schedules (`ℕ → ℕ`, `ℕ → ℕ → ℕ`) and tight factor-`1` error
bounds.

In particular, substituting a concrete realization `ρHat` of the lazy multi-session extension
`F.multiSessionProtocol (Fin m)` (or `(F.multiSession (Fin m)).toProtocol`) with single joint-proof
error `ε_joint` into `ρ.toJoint` yields concrete `Game.IndistinguishableWithin` emulation of
`composeMulti ρ F.toProtocol` with error **`1 * ε_joint`** evaluated at the absorbed call budget,
avoiding the `m * ε` hybrid blowup of independent single-session instantiations.

## Model and scope

All theorems are steps toward Theorem 1 of [CanettiRabin2003] in the **statistical, call-bounded
port model** (#6043, #11047):
* Participants have unbounded local computation; computational polynomial-time execution and runtime
  UC bounds remain open in #6043 and #11047.
* Corruptions are static (`C : Finset (Fin n)`), protocols have a fixed party count `n` and fixed
  session count `m`, and communication is pull-only without automatic session-ID adversary
  notifications (`JointState` module documentation).
* `ucWithinCalls` (`OracleComp.IsQueryBounded`) and `Machine.IsBounded` charge `1` per **external
  oracle query and private random sample** (unlike `ProbOracleComp.IsQueryBounded`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.ucCompSimBound`: explicit black-box simulator call overhead
  `qA * (qD + 1) + qD` matching `compSim_polyBounded`.

## Main results

* `Cslib.Crypto.Protocols.UC.toJoint_isBounded_at`,
  `Cslib.Crypto.Protocols.UC.jointDemux_hybridSim_isBounded_at`: pointwise-at-`κ` concrete
  call-budget preservation for `toJoint` and `jointDemux ∘ hybridSim` (alongside
  `jointDemux_isBounded_at` and `jointMux_isBounded_at` in `JointState`).
* `Cslib.Crypto.Protocols.UC.toJoint_multiSession_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.multiSession_toJoint_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.toJoint_multiSessionProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.multiSessionProtocol_toJoint_indistinguishableWithin`: concrete
  `0`-error JUC relabelling step theorems via `jointDemux` and `jointMux` over arbitrary
  `{Resource, Within}`.
* `Cslib.Crypto.Protocols.UC.compose_toJoint_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.compose_toJoint_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.compose_toJoint_multiSession_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.compose_toJoint_of_emulates_indistinguishableWithin`: tight factor-`1`
  concrete JUC multi-session composition theorems without an `m`-factor loss.
* `Cslib.Crypto.Protocols.UC.compose_toJoint_to_emulatesWithin`,
  `Cslib.Crypto.Protocols.UC.compose_toJoint_to_emulates`: compatibility bridges with
  `EmulatesWithin` and `Emulates`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

variable {m n : ℕ}
variable {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR AdvQ AdvR : Type}

/-! ### Concrete UC call-budget and adversary transformation helpers -/

/-- Explicit black-box simulator call overhead `qA * (qD + 1) + qD` matching
`compSim_polyBounded`. -/
@[expose] def ucCompSimBound (qD qA : ℕ) : ℕ :=
  qA * (qD + 1) + qD

private def ucAbsorbTest (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) :
    UCTest n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) :=
  ⟨test.corrupted, absorbAdversary test.corrupted A test.env, test.aux⟩

private def ucAbsorbHybridTest
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (test : UCTest n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))) :
    UCTest n SubIn SubOut (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR) :=
  ⟨test.corrupted, absorbHybrid test.corrupted ρ test.env, test.aux⟩

/-- Pointwise-at-`κ` concrete call-budget preservation for `ρ.toJoint`. -/
theorem toJoint_isBounded_at {κ qρ : ℕ}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    (hρ : ∀ C, (ρ κ C).IsBounded qρ) :
    ∀ C, (ρ.toJoint κ C).IsBounded qρ := fun C => by
  let ρ_fix : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut := fun _ => ρ κ
  have hρ_fix : ρ_fix.PolyBounded (Polynomial.C qρ) := fun _ C' => by
    simpa only [Polynomial.eval_C] using hρ C'
  have hbound := toJoint_polyBounded hρ_fix κ C
  simpa only [Polynomial.eval_C, MultiHybridProtocol.toJoint, ρ_fix] using hbound

private theorem ucAbsorbAdversary_withinCalls_at {κ qA qZ : ℕ}
    {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {test : UCTest n In Out AdvQ AdvR}
    (hA : ∀ C, (A κ C).IsBounded qA) (hZ : ucWithinCalls κ qZ test) :
    ucWithinCalls κ (ucAbsorbBound qZ qA) (ucAbsorbTest A test) := by
  let A_fix : ExecAdversary n In Out NetQ NetR AdvQ AdvR := fun _ => A κ
  let Z_fix : Environment n In Out AdvQ AdvR := fun _ _ => test.env κ test.aux
  have hA_fix : A_fix.PolyBounded (Polynomial.C qA) := fun _ C' => by
    simpa only [Polynomial.eval_C] using hA C'
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  have hbound := absorbAdversary_polyBounded test.corrupted hA_fix hZ_fix κ test.aux
  dsimp only [ucWithinCalls, ucAbsorbTest]
  simp only [ucAbsorbBound, eval_absorbPoly, Polynomial.eval_C] at hbound ⊢
  exact hbound

private theorem ucAbsorbHybrid_withinCalls_at {κ qρ qZ : ℕ}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {test : UCTest n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))}
    (hρ : ∀ C, (ρ κ C).IsBounded qρ) (hZ : ucWithinCalls κ qZ test) :
    ucWithinCalls κ (ucAbsorbBound qZ qρ) (ucAbsorbHybridTest ρ test) := by
  let ρ_fix : HybridProtocol n In Out NetQ NetR SubIn SubOut := fun _ => ρ κ
  let Z_fix : Environment n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)) := fun _ _ => test.env κ test.aux
  have hρ_fix : ρ_fix.PolyBounded (Polynomial.C qρ) := fun _ C' => by
    simpa only [Polynomial.eval_C] using hρ C'
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  have hbound := absorbHybrid_polyBounded test.corrupted hρ_fix hZ_fix κ test.aux
  dsimp only [ucWithinCalls, ucAbsorbHybridTest]
  simp only [ucAbsorbBound, eval_absorbPoly, Polynomial.eval_C] at hbound ⊢
  exact hbound

private theorem ucHybridSim_isBounded_at {κ qS : ℕ}
    {S : Adversary n (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n SubIn BackQ) (RoutedNetR SubOut BackR)}
    (hS : ∀ C, (S κ C).IsBounded qS) :
    ∀ C, ((hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S) κ C).IsBounded
      (qS + 1) := fun C => by
  let S_fix : Adversary n (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n SubIn BackQ) (RoutedNetR SubOut BackR) := fun _ => S κ
  have hS_fix : S_fix.PolyBounded (Polynomial.C qS) := fun _ C' => by
    simpa only [Polynomial.eval_C] using hS C'
  have hbound := hybridSim_polyBounded (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
    hS_fix κ C
  simpa only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C, hybridSim, S_fix] using
    hbound

private theorem ucCompSim_isBounded_at {κ qD qA : ℕ}
    {S_D : Adversary n NQ NR BackQ BackR}
    {A : Adversary n AdvQ AdvR NQ NR}
    (hS : ∀ C, (S_D κ C).IsBounded qD) (hA : ∀ C, (A κ C).IsBounded qA) :
    ∀ C, ((compSim S_D A) κ C).IsBounded (ucCompSimBound qD qA) := fun C => by
  let S_fix : Adversary n NQ NR BackQ BackR := fun _ => S_D κ
  let A_fix : Adversary n AdvQ AdvR NQ NR := fun _ => A κ
  have hS_fix : S_fix.PolyBounded (Polynomial.C qD) := fun _ C' => by
    simpa only [Polynomial.eval_C] using hS C'
  have hA_fix : A_fix.PolyBounded (Polynomial.C qA) := fun _ C' => by
    simpa only [Polynomial.eval_C] using hA C'
  have hbound := compSim_polyBounded hS_fix hA_fix κ C
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
    ucCompSimBound, compSim, S_fix, A_fix] using hbound

/-- Pointwise-at-`κ` concrete call-budget preservation for `jointDemux (hybridSim S_D)`. -/
theorem jointDemux_hybridSim_isBounded_at {κ qD : ℕ}
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    (hSD : ∀ C, (S_D κ C).IsBounded qD) :
    ∀ C,
      ((jointDemux (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (hybridSim S_D)) κ C).IsBounded (qD + 1) :=
  jointDemux_isBounded_at (ucHybridSim_isBounded_at hSD)

/-! ### Concrete `Game.IndistinguishableWithin` JUC relabelling step theorems -/

/-- **Concrete forward JUC step (`0` error):** for every adversary `A` and arbitrary resource
predicate `Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop`, `compose ρ.toJoint
(F.multiSession (Fin m)).toProtocol` is concretely indistinguishable from
`composeMulti ρ F.toProtocol` under `jointDemux A` with exact error `0` (fixed `m`, fixed `n`,
static corruption, pull-only execution; step toward [CanettiRabin2003] Theorem 1). -/
theorem toJoint_multiSession_indistinguishableWithin
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (A : ExecAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR)
    {Resource : Type*} (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame (UC.compose ρ.toJoint (F.multiSession (Fin m)).toProtocol) A)
      (ucGame (UC.composeMulti ρ F.toProtocol) (jointDemux A))
      Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    simp only [ucGame, exec_compose_toJoint_multiSession, Game.advantage_self, le_rfl]

/-- **Concrete reverse JUC step (`0` error):** for every adversary `A` and arbitrary `Within`,
`composeMulti ρ F.toProtocol` is concretely indistinguishable from
`compose ρ.toJoint (F.multiSession (Fin m)).toProtocol` under `jointMux A` with exact error `0`. -/
theorem multiSession_toJoint_indistinguishableWithin
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (A : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR)
    {Resource : Type*} (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame (UC.composeMulti ρ F.toProtocol) A)
      (ucGame (UC.compose ρ.toJoint (F.multiSession (Fin m)).toProtocol) (jointMux A))
      Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    simp only [ucGame, exec_composeMulti_toJoint, Game.advantage_self, le_rfl]

/-- **Concrete forward JUC step (`F.multiSessionProtocol`, `0` error):** counterpart of
`toJoint_multiSession_indistinguishableWithin` for `F.multiSessionProtocol (Fin m)`. -/
theorem toJoint_multiSessionProtocol_indistinguishableWithin
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (A : ExecAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR)
    {Resource : Type*} (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame (UC.compose ρ.toJoint (F.multiSessionProtocol (Fin m))) A)
      (ucGame (UC.composeMulti ρ F.toProtocol) (jointDemux A))
      Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    simp only [ucGame, exec_compose_toJoint_multiSessionProtocol, Game.advantage_self, le_rfl]

/-- **Concrete reverse JUC step (`F.multiSessionProtocol`, `0` error):** counterpart of
`multiSession_toJoint_indistinguishableWithin` for `F.multiSessionProtocol (Fin m)`. -/
theorem multiSessionProtocol_toJoint_indistinguishableWithin
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (A : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR)
    {Resource : Type*} (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame (UC.composeMulti ρ F.toProtocol) A)
      (ucGame (UC.compose ρ.toJoint (F.multiSessionProtocol (Fin m))) (jointMux A))
      Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    simp only [ucGame, exec_composeMulti_toJoint_multiSessionProtocol, Game.advantage_self, le_rfl]

/-! ### Tight factor-`1` concrete JUC multi-session composition theorems -/

/-- **Tight factor-`1` concrete JUC composition (dummy adversary, `multiSessionProtocol`):**
in the statistical, call-bounded, fixed-`n`-party, fixed-`m`-session, static-corruption, pull-only
UC model (#6043, #11047; step toward Theorem 1 of [CanettiRabin2003]), given any concrete
dummy-adversary realization `ρHat` of `F.multiSessionProtocol (Fin m)` with simulator `S_D` and
joint concrete error `ε_joint` under `ucWithinCalls`, substituting `ρHat` into `ρ.toJoint` yields
`Game.IndistinguishableWithin` against `composeMulti ρ F.toProtocol` with simulator
`jointDemux (hybridSim S_D)` and **tight factor-`1` error**
`fun κ qZ => ε_joint κ (ucAbsorbBound qZ (qρ κ))` (no `m` factor!). -/
theorem compose_toJoint_dummy_indistinguishableWithin
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    {qρ : ℕ → ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hReal : Game.IndistinguishableWithin
      (ucDummyGame ρHat) (ucGame (F.multiSessionProtocol (Fin m)) S_D) ucWithinCalls ε_joint) :
    let S_j : Adversary n
        (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))
        (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut BackR)) :=
      jointDemux (hybridSim S_D)
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose ρ.toJoint ρHat))
      (ucGame (UC.composeMulti ρ F.toProtocol) S_j)
      ucWithinCalls (fun κ qZ => ε_joint κ (ucAbsorbBound qZ (qρ κ))) := by
  intro S_j κ qZ test hZ
  have hAbs : ucWithinCalls κ (ucAbsorbBound qZ (qρ κ)) (ucAbsorbHybridTest ρ.toJoint test) :=
    ucAbsorbHybrid_withinCalls_at (fun C => toJoint_isBounded_at (hρ κ) C) hZ
  have hbound := hReal κ (ucAbsorbBound qZ (qρ κ)) (ucAbsorbHybridTest ρ.toJoint test) hAbs
  have heq : (exec (UC.composeMulti ρ F.toProtocol) (jointDemux (hybridSim S_D))
      test.corrupted test.env κ test.aux).eval =
      (exec (UC.compose ρ.toJoint (F.multiSessionProtocol (Fin m))) (hybridSim S_D)
        test.corrupted test.env κ test.aux).eval :=
    (exec_compose_toJoint_multiSessionProtocol ρ F (hybridSim S_D) test.corrupted test.env
      κ test.aux).symm
  dsimp only [ucDummyGame, ucGame, ucAbsorbHybridTest, S_j] at hbound ⊢
  rw [heq]
  change advantage (UC.compose ρ.toJoint ρHat)
      (UC.compose ρ.toJoint (F.multiSessionProtocol (Fin m)))
      (dummyAdversary n _ _) (hybridSim S_D) test.corrupted test.env κ test.aux ≤ _
  rw [advantage_compose]
  exact hbound

/-- **Tight factor-`1` concrete JUC composition (arbitrary adversary, `multiSessionProtocol`):**
in the statistical, call-bounded, fixed-`n`-party, fixed-`m`-session, static-corruption, pull-only
UC model (#6043, #11047; step toward Theorem 1 of [CanettiRabin2003]), for any adversary `A` of
concrete call budget `qA : ℕ → ℕ` and any dummy simulator budget `qD : ℕ → ℕ`, composing the JUC
dummy simulator with `compSim _ A` yields simulator budget `ucCompSimBound (qD κ + 1) (qA κ)`
and **tight factor-`1` error** `ε_joint κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))`. -/
theorem compose_toJoint_indistinguishableWithin
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    {qρ qD qA : ℕ → ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin
      (ucDummyGame ρHat) (ucGame (F.multiSessionProtocol (Fin m)) S_D) ucWithinCalls ε_joint)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := compSim (jointDemux (hybridSim S_D)) A
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.compose ρ.toJoint ρHat) A)
        (ucGame (UC.composeMulti ρ F.toProtocol) S_out)
        ucWithinCalls
        (fun κ qZ => ε_joint κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) := by
  intro S_out
  have hS_dum : ∀ κ C, ((jointDemux (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (hybridSim S_D)) κ C).IsBounded (qD κ + 1) :=
    fun κ => jointDemux_hybridSim_isBounded_at (hSD κ)
  have hInd_dum := compose_toJoint_dummy_indistinguishableWithin hρ hReal
  refine ⟨fun κ => ucCompSim_isBounded_at (hS_dum κ) (hA κ), fun κ qZ test hZ => ?_⟩
  have hAbs : ucWithinCalls κ (ucAbsorbBound qZ (qA κ)) (ucAbsorbTest A test) :=
    ucAbsorbAdversary_withinCalls_at (hA κ) hZ
  have hbound := hInd_dum κ (ucAbsorbBound qZ (qA κ)) (ucAbsorbTest A test) hAbs
  dsimp only [ucGame, ucDummyGame, ucAbsorbTest, S_out] at hbound ⊢
  change advantage (UC.compose ρ.toJoint ρHat) (UC.composeMulti ρ F.toProtocol)
      A (compSim (jointDemux (hybridSim S_D)) A) test.corrupted test.env κ test.aux ≤ _
  rw [advantage_compSim]
  exact hbound

/-- **Tight factor-`1` concrete JUC composition against `(F.multiSession (Fin m)).toProtocol`:**
in the statistical, call-bounded, fixed-`n`-party, fixed-`m`-session, static-corruption, pull-only
UC model (#6043, #11047; step toward Theorem 1 of [CanettiRabin2003]), substituting any concrete
realization `ρHat` of `(F.multiSession (Fin m)).toProtocol` with simulator budget `qD : ℕ → ℕ` into
`ρ.toJoint` yields tight factor-`1` emulation of `composeMulti ρ F.toProtocol`. -/
theorem compose_toJoint_multiSession_indistinguishableWithin
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    {qρ qD qA : ℕ → ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin
      (ucDummyGame ρHat) (ucGame (F.multiSession (Fin m)).toProtocol S_D)
      ucWithinCalls ε_joint)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := compSim (jointDemux (hybridSim S_D)) A
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.compose ρ.toJoint ρHat) A)
        (ucGame (UC.composeMulti ρ F.toProtocol) S_out)
        ucWithinCalls
        (fun κ qZ => ε_joint κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) := by
  have hReal' : Game.IndistinguishableWithin
      (ucDummyGame ρHat) (ucGame (F.multiSessionProtocol (Fin m)) S_D)
      ucWithinCalls ε_joint := fun κ qZ test hZ => by
    simpa only [ucGame, exec_multiSessionProtocol_eq] using hReal κ qZ test hZ
  exact compose_toJoint_indistinguishableWithin hρ hSD hReal' A hA

/-- **General-to-general concrete JUC multi-session composition:** in the statistical, call-bounded,
fixed-`n`-party, fixed-`m`-session, static-corruption, pull-only UC model (#6043, #11047; step
toward Theorem 1 of [CanettiRabin2003]), starting from any general adversary concrete emulation
guarantee for `ρHat` realizing `F.multiSessionProtocol (Fin m)` with simulator overhead
`g : ℕ → ℕ → ℕ`, specializing `A_sub` to `dummyAdversary` yields concrete JUC emulation for every
concrete adversary `A` against `composeMulti ρ F.toProtocol` with overhead
`ucCompSimBound (g κ 1 + 1) (qA κ)` and tight factor-`1` error at `qA = 1`. -/
theorem compose_toJoint_of_emulates_indistinguishableWithin
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    {qρ : ℕ → ℕ} {g : ℕ → ℕ → ℕ} {ε_joint : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hReal : ∀ (SubAdvQ SubAdvR : Type)
        (A_sub : ExecAdversary n (SubSessionInput (Fin m) SubIn) SubOut NQ NR SubAdvQ SubAdvR)
        (qA_sub : ℕ → ℕ), (∀ κ C, (A_sub κ C).IsBounded (qA_sub κ)) →
        ∃ S_sub : ExecAdversary n (SubSessionInput (Fin m) SubIn) SubOut
            (SubSessionBackdoor (Fin m) BackQ) BackR SubAdvQ SubAdvR,
          (∀ κ C, (S_sub κ C).IsBounded (g κ (qA_sub κ))) ∧
            Game.IndistinguishableWithin (ucGame ρHat A_sub)
              (ucGame (F.multiSessionProtocol (Fin m)) S_sub) ucWithinCalls (ε_joint qA_sub))
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∃ S_out : ExecAdversary n In Out
        (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
        (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR,
      (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (g κ 1 + 1) (qA κ))) ∧
        Game.IndistinguishableWithin
          (ucGame (UC.compose ρ.toJoint ρHat) A)
          (ucGame (UC.composeMulti ρ F.toProtocol) S_out)
          ucWithinCalls
          (fun κ qZ =>
            ε_joint (fun _ => 1) κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) := by
  have hDum : ∀ κ C, ((dummyAdversary n (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (RoutedNetR SubOut NR)) κ C).IsBounded 1 := fun κ C => by
    simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded n _ _ κ C
  obtain ⟨S_D, hSD, hInd⟩ := hReal _ _ (dummyAdversary n _ _) (fun _ => 1) hDum
  have hRes := compose_toJoint_indistinguishableWithin hρ hSD hInd A hA
  exact ⟨compSim (jointDemux (hybridSim S_D)) A, hRes.1, hRes.2⟩

/-! ### Compatibility bridges with `JointState.lean` -/

/-- Lifting a concrete factor-`1` JUC dummy-adversary realization with polynomial budgets `pρ`, `pD`
back to `JointState.lean`'s `EmulatesWithin (compose ρ.toJoint ρHat) (composeMulti ρ F.toProtocol)`.
-/
theorem compose_toJoint_to_emulatesWithin
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    {pρ pD : Polynomial ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hSD : S_D.PolyBounded pD)
    (hReal : Game.IndistinguishableWithin
      (ucDummyGame ρHat) (ucGame (F.multiSessionProtocol (Fin m)) S_D) ucWithinCalls ε_joint) :
    EmulatesWithin (UC.compose ρ.toJoint ρHat) (UC.composeMulti ρ F.toProtocol)
      (compSimPoly (pD + 1))
      (fun pA pZ κ => ε_joint κ ((absorbPoly (absorbPoly pZ pA) pρ).eval κ)) := by
  intro AdvQ AdvR A pA hA
  have hRes := compose_toJoint_indistinguishableWithin
    (fun κ C => hρ κ C) (fun κ C => hSD κ C) hReal A (fun κ C => hA κ C)
  refine ⟨compSim (jointDemux (hybridSim S_D)) A, pA * (pD + 1 + 1) + (pD + 1),
    fun κ C => ?_, simPolyBound_compSim (pD + 1) pA, fun C Z pZ hZ κ z => ?_⟩
  · simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, ucCompSimBound] using
      hRes.1 κ C
  · simpa only [ucGame, advantage, eval_absorbPoly, ucAbsorbBound] using
      hRes.2 κ (pZ.eval κ) ⟨C, Z, z⟩ (by exact hZ κ z)

/-- Concrete factor-`1` JUC realization with polynomial budgets and negligible loss along polynomial
schedules implies asymptotic `Emulates (compose ρ.toJoint ρHat) (composeMulti ρ F.toProtocol)`. -/
theorem compose_toJoint_to_emulates
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    {pρ pD : Polynomial ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hSD : S_D.PolyBounded pD)
    (hReal : Game.IndistinguishableWithin
      (ucDummyGame ρHat) (ucGame (F.multiSessionProtocol (Fin m)) S_D) ucWithinCalls ε_joint)
    (hNeg : ∀ pZ : Polynomial ℕ, Negligible (fun κ => ε_joint κ (pZ.eval κ))) :
    Emulates (UC.compose ρ.toJoint ρHat) (UC.composeMulti ρ F.toProtocol) :=
  (compose_toJoint_to_emulatesWithin hρ hSD hReal).emulates fun pA pZ =>
    hNeg (absorbPoly (absorbPoly pZ pA) pρ)

end Cslib.Crypto.Protocols.UC
