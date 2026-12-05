/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.JointState

/-!
# Concrete-security (`Game.IndistinguishableWithin`) joint-state UC composition

This module recasts Universal Composition with Joint State (JUC,
`CslibFrontier.Crypto.Protocols.UC.JointState`) in terms of `Game.IndistinguishableWithin` with
explicit non-polynomial query budgets (`ℕ → ℕ`) and tight factor-`1` error bounds.

In particular, substituting a concrete realization `ρHat` of the lazy multi-session extension
`F.multiSessionProtocol (Fin m)` (or `(F.multiSession (Fin m)).toProtocol`) with single joint-proof
error `ε_joint` into `ρ.toJoint` yields concrete `Game.IndistinguishableWithin` emulation of
`composeMulti ρ F.toProtocol` with error **`1 * ε_joint`** evaluated at the absorbed query budget,
avoiding the `m * ε` hybrid blowup of independent single-session instantiations.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCTest`: concrete UC distinguisher bundle `(corrupted, env, aux)`.
* `Cslib.Crypto.Protocols.UC.ucWithinQueries`: concrete environment query-budget predicate.
* `Cslib.Crypto.Protocols.UC.ucGame`, `Cslib.Crypto.Protocols.UC.ucDummyGame`: `Game` adapters for
  standard UC execution.
* `Cslib.Crypto.Protocols.UC.ucAbsorbBound`, `Cslib.Crypto.Protocols.UC.ucCompSimBound`: explicit
  non-polynomial call-overhead helpers matching `absorbPoly` and `compSimPoly`.

## Main results

* `Cslib.Crypto.Protocols.UC.jointDemux_isBounded_const`,
  `Cslib.Crypto.Protocols.UC.jointDemux_isBounded_poly`,
  `Cslib.Crypto.Protocols.UC.jointMux_isBounded_const`,
  `Cslib.Crypto.Protocols.UC.jointMux_isBounded_poly`,
  `Cslib.Crypto.Protocols.UC.toJoint_isBounded_at`,
  `Cslib.Crypto.Protocols.UC.jointDemux_hybridSim_isBounded_const`,
  `Cslib.Crypto.Protocols.UC.jointDemux_hybridSim_isBounded_poly`: concrete call-budget
  preservation for JUC operators.
* `Cslib.Crypto.Protocols.UC.toJoint_multiSession_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.multiSession_toJoint_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.toJoint_multiSessionProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.multiSessionProtocol_toJoint_indistinguishableWithin`: concrete
  zero-error JUC relabelling step theorems via `jointDemux` and `jointMux`.
* `Cslib.Crypto.Protocols.UC.compose_toJoint_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.compose_toJoint_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.compose_toJoint_multiSession_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.compose_toJoint_of_emulates_indistinguishableWithin`: tight factor-`1`
  concrete JUC multi-session composition theorems without an `m`-factor loss.
* `Cslib.Crypto.Protocols.UC.compose_toJoint_to_emulatesWithin`,
  `Cslib.Crypto.Protocols.UC.compose_toJoint_to_emulates`,
  `Cslib.Crypto.Protocols.UC.realizesWithin_multiSession_to_concrete`: compatibility bridges with
  `EmulatesWithin`, `Emulates`, and `RealizesWithin.compose_toJoint`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

variable {m n : ℕ}
variable {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR AdvQ AdvR : Type}

/-! ### Concrete UC game adapters and query-budget transfer helpers -/

/-- A concrete UC distinguisher bundle fixing the static corruption set, environment, and auxiliary
input. -/
structure UCTest (n : ℕ) (In Out AdvQ AdvR : Type) : Type 1 where
  /-- Static corruption set `C`. -/
  corrupted : Finset (Fin n)
  /-- Interactive UC environment `Z`. -/
  env : Environment n In Out AdvQ AdvR
  /-- Auxiliary input string passed to `env`. -/
  aux : List Bool

/-- Concrete query-budget predicate on `UCTest`: at security parameter `κ`, `test.env κ test.aux`
makes at most `qZ` oracle calls. -/
@[expose] def ucWithinQueries (κ qZ : ℕ) (test : UCTest n In Out AdvQ AdvR) : Prop :=
  OracleComp.IsQueryBounded (test.env κ test.aux) qZ

/-- `Game` view of standard UC execution `exec π A`. -/
@[expose] noncomputable def ucGame (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (exec π A test.corrupted test.env κ test.aux).eval

/-- `Game` view of standard UC execution against `dummyAdversary`. -/
@[expose] noncomputable def ucDummyGame (π : Protocol n In Out NetQ NetR) :
    UCTest n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) → ℕ → Game :=
  ucGame π (dummyAdversary n _ _)

/-- Explicit absorbed-environment query budget `qA + 1 + qZ * (qA + 2)` matching
`eval_absorbPoly`. -/
@[expose] def ucAbsorbBound (qZ qA : ℕ) : ℕ :=
  qA + 1 + qZ * (qA + 2)

/-- Explicit black-box simulator query overhead `qA * (qD + 1) + qD` matching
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

/-- Concrete call-budget preservation for `jointDemux` under a constant per-activation call budget
`qA : ℕ`. -/
theorem jointDemux_isBounded_const {qA : ℕ}
    {A : ExecAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR}
    (hA : ∀ κ C, (A κ C).IsBounded qA) :
    ∀ κ C, ((jointDemux A) κ C).IsBounded qA := fun κ C => by
  have hA' : A.PolyBounded (Polynomial.C qA) := fun κ' C' => by
    rw [Polynomial.eval_C]
    exact hA κ' C'
  have hbound := jointDemux_polyBounded hA' κ C
  rw [Polynomial.eval_C] at hbound
  exact hbound

/-- Concrete call-budget preservation for `jointDemux` under any polynomial call budget `pA`. -/
theorem jointDemux_isBounded_poly {pA : Polynomial ℕ}
    {A : ExecAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR}
    (hA : ∀ κ C, (A κ C).IsBounded (pA.eval κ)) :
    ∀ κ C, ((jointDemux A) κ C).IsBounded (pA.eval κ) :=
  jointDemux_polyBounded hA

/-- Concrete call-budget preservation for `jointMux` under a constant per-activation call budget
`qA : ℕ`. -/
theorem jointMux_isBounded_const {qA : ℕ}
    {A : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR}
    (hA : ∀ κ C, (A κ C).IsBounded qA) :
    ∀ κ C, ((jointMux A) κ C).IsBounded qA := fun κ C => by
  have hA' : A.PolyBounded (Polynomial.C qA) := fun κ' C' => by
    rw [Polynomial.eval_C]
    exact hA κ' C'
  have hbound := jointMux_polyBounded hA' κ C
  rw [Polynomial.eval_C] at hbound
  exact hbound

/-- Concrete call-budget preservation for `jointMux` under any polynomial call budget `pA`. -/
theorem jointMux_isBounded_poly {pA : Polynomial ℕ}
    {A : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR}
    (hA : ∀ κ C, (A κ C).IsBounded (pA.eval κ)) :
    ∀ κ C, ((jointMux A) κ C).IsBounded (pA.eval κ) :=
  jointMux_polyBounded hA

/-- Concrete call-budget preservation for `ρ.toJoint` at every `κ`. -/
theorem toJoint_isBounded_at {κ qρ : ℕ}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    (hρ : ∀ C, (ρ κ C).IsBounded qρ) :
    ∀ C, (ρ.toJoint κ C).IsBounded qρ := fun C => by
  let ρ_fix : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut := fun _ => ρ κ
  have hρ_fix : ρ_fix.PolyBounded (Polynomial.C qρ) := fun _ C' => by
    simpa only [Polynomial.eval_C] using hρ C'
  have hbound := toJoint_polyBounded hρ_fix κ C
  simpa only [Polynomial.eval_C, MultiHybridProtocol.toJoint, ρ_fix] using hbound

private theorem ucAbsorbAdversary_withinQueries_at {κ qA qZ : ℕ}
    {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {test : UCTest n In Out AdvQ AdvR}
    (hA : ∀ C, (A κ C).IsBounded qA) (hZ : ucWithinQueries κ qZ test) :
    ucWithinQueries κ (ucAbsorbBound qZ qA) (ucAbsorbTest A test) := by
  let A_fix : ExecAdversary n In Out NetQ NetR AdvQ AdvR := fun _ => A κ
  let Z_fix : Environment n In Out AdvQ AdvR := fun _ _ => test.env κ test.aux
  have hA_fix : A_fix.PolyBounded (Polynomial.C qA) := fun _ C' => by
    simpa only [Polynomial.eval_C] using hA C'
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  have hbound := absorbAdversary_polyBounded test.corrupted hA_fix hZ_fix κ test.aux
  dsimp only [ucWithinQueries, ucAbsorbTest]
  simp only [eval_absorbPoly, Polynomial.eval_C] at hbound
  exact hbound

private theorem ucAbsorbHybrid_withinQueries_at {κ qρ qZ : ℕ}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {test : UCTest n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))}
    (hρ : ∀ C, (ρ κ C).IsBounded qρ) (hZ : ucWithinQueries κ qZ test) :
    ucWithinQueries κ (ucAbsorbBound qZ qρ) (ucAbsorbHybridTest ρ test) := by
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
  dsimp only [ucWithinQueries, ucAbsorbHybridTest]
  simp only [eval_absorbPoly, Polynomial.eval_C] at hbound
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

/-! ### Concrete `Game.IndistinguishableWithin` JUC relabelling step theorems -/

/-- **Concrete forward JUC step (`0` error):** for any adversary `A` of constant concrete budget
`qA : ℕ`, `jointDemux A` preserves `qA` identically and makes
`compose ρ.toJoint (F.multiSession (Fin m)).toProtocol` concretely indistinguishable from
`composeMulti ρ F.toProtocol` with exact error `0` against any query-bounded `UCTest`. -/
theorem toJoint_multiSession_indistinguishableWithin
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (A : ExecAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR)
    (qA : ℕ) (hA : ∀ κ C, (A κ C).IsBounded qA) :
    (∀ κ C, ((jointDemux A) κ C).IsBounded qA) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.compose ρ.toJoint (F.multiSession (Fin m)).toProtocol) A)
        (ucGame (UC.composeMulti ρ F.toProtocol) (jointDemux A))
        ucWithinQueries (fun _ _ => 0) :=
  ⟨jointDemux_isBounded_const hA, fun κ _ test _ => by
    simp only [ucGame, exec_compose_toJoint_multiSession, Game.advantage_self, le_rfl]⟩

/-- **Concrete reverse JUC step (`0` error):** for any adversary `A` of constant concrete budget
`qA : ℕ`, `jointMux A` preserves `qA` identically and makes `composeMulti ρ F.toProtocol`
concretely indistinguishable from `compose ρ.toJoint (F.multiSession (Fin m)).toProtocol` with exact
error `0`. -/
theorem multiSession_toJoint_indistinguishableWithin
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (A : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR)
    (qA : ℕ) (hA : ∀ κ C, (A κ C).IsBounded qA) :
    (∀ κ C, ((jointMux A) κ C).IsBounded qA) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.composeMulti ρ F.toProtocol) A)
        (ucGame (UC.compose ρ.toJoint (F.multiSession (Fin m)).toProtocol) (jointMux A))
        ucWithinQueries (fun _ _ => 0) :=
  ⟨jointMux_isBounded_const hA, fun κ _ test _ => by
    simp only [ucGame, exec_composeMulti_toJoint, Game.advantage_self, le_rfl]⟩

/-- **Concrete forward JUC step (`F.multiSessionProtocol`, `0` error):** exact counterpart of
`toJoint_multiSession_indistinguishableWithin` for the budget-preserving extension
`F.multiSessionProtocol (Fin m)`. -/
theorem toJoint_multiSessionProtocol_indistinguishableWithin
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (A : ExecAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR)
    (qA : ℕ) (hA : ∀ κ C, (A κ C).IsBounded qA) :
    (∀ κ C, ((jointDemux A) κ C).IsBounded qA) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.compose ρ.toJoint (F.multiSessionProtocol (Fin m))) A)
        (ucGame (UC.composeMulti ρ F.toProtocol) (jointDemux A))
        ucWithinQueries (fun _ _ => 0) :=
  ⟨jointDemux_isBounded_const hA, fun κ _ test _ => by
    simp only [ucGame, exec_compose_toJoint_multiSessionProtocol, Game.advantage_self, le_rfl]⟩

/-- **Concrete reverse JUC step (`F.multiSessionProtocol`, `0` error):** exact counterpart of
`multiSession_toJoint_indistinguishableWithin` for `F.multiSessionProtocol (Fin m)`. -/
theorem multiSessionProtocol_toJoint_indistinguishableWithin
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (A : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR)
    (qA : ℕ) (hA : ∀ κ C, (A κ C).IsBounded qA) :
    (∀ κ C, ((jointMux A) κ C).IsBounded qA) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.composeMulti ρ F.toProtocol) A)
        (ucGame (UC.compose ρ.toJoint (F.multiSessionProtocol (Fin m))) (jointMux A))
        ucWithinQueries (fun _ _ => 0) :=
  ⟨jointMux_isBounded_const hA, fun κ _ test _ => by
    simp only [ucGame, exec_composeMulti_toJoint_multiSessionProtocol, Game.advantage_self, le_rfl]⟩

/-! ### Tight factor-`1` concrete JUC multi-session composition theorems -/

/-- **Tight factor-`1` concrete JUC composition (dummy adversary, `multiSessionProtocol`):**
given any concrete dummy-adversary realization `ρHat` of `F.multiSessionProtocol (Fin m)` with
simulator `S_D` and joint concrete error `ε_joint`, substituting `ρHat` into `ρ.toJoint` yields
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
      (ucDummyGame ρHat) (ucGame (F.multiSessionProtocol (Fin m)) S_D) ucWithinQueries ε_joint) :
    let S_j : Adversary n
        (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))
        (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut BackR)) :=
      jointDemux (hybridSim S_D)
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose ρ.toJoint ρHat))
      (ucGame (UC.composeMulti ρ F.toProtocol) S_j)
      ucWithinQueries (fun κ qZ => ε_joint κ (ucAbsorbBound qZ (qρ κ))) := by
  intro S_j κ qZ test hZ
  have hAbs : ucWithinQueries κ (ucAbsorbBound qZ (qρ κ)) (ucAbsorbHybridTest ρ.toJoint test) :=
    ucAbsorbHybrid_withinQueries_at (fun C => toJoint_isBounded_at (hρ κ) C) hZ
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

/-- Budget preservation for `jointDemux (hybridSim S_D)` under a constant dummy simulator budget
`qD : ℕ`. -/
theorem jointDemux_hybridSim_isBounded_const
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    {qD : ℕ} (hSD : ∀ κ C, (S_D κ C).IsBounded qD) :
    ∀ κ C,
      ((jointDemux (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (hybridSim S_D)) κ C).IsBounded (qD + 1) :=
  jointDemux_isBounded_const (fun κ => ucHybridSim_isBounded_at (hSD κ))

/-- Budget preservation for `jointDemux (hybridSim S_D)` under any polynomial dummy simulator
budget `pD`. -/
theorem jointDemux_hybridSim_isBounded_poly
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    {pD : Polynomial ℕ} (hSD : S_D.PolyBounded pD) :
    ∀ κ C,
      ((jointDemux (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (hybridSim S_D)) κ C).IsBounded ((pD + 1).eval κ) :=
  jointDemux_polyBounded (hybridSim_polyBounded hSD)

/-- **Tight factor-`1` concrete JUC composition (arbitrary adversary, `multiSessionProtocol`):**
for any concrete adversary `A` of call budget `qA : ℕ → ℕ` and constant dummy simulator budget
`qD : ℕ`, composing the JUC dummy simulator with `compSim _ A` gives explicit simulator budget
`ucCompSimBound (qD + 1) (qA κ)` and **tight factor-`1` error**
`ε_joint κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))`. -/
theorem compose_toJoint_indistinguishableWithin
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    {qρ qA : ℕ → ℕ} {qD : ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hSD : ∀ κ C, (S_D κ C).IsBounded qD)
    (hReal : Game.IndistinguishableWithin
      (ucDummyGame ρHat) (ucGame (F.multiSessionProtocol (Fin m)) S_D) ucWithinQueries ε_joint)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := compSim (jointDemux (hybridSim S_D)) A
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (qD + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.compose ρ.toJoint ρHat) A)
        (ucGame (UC.composeMulti ρ F.toProtocol) S_out)
        ucWithinQueries
        (fun κ qZ => ε_joint κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) := by
  intro S_out
  have hS_dum := jointDemux_hybridSim_isBounded_const (In := In) (Out := Out)
    (NetQ := NetQ) (NetR := NetR) hSD
  have hInd_dum := compose_toJoint_dummy_indistinguishableWithin hρ hReal
  refine ⟨fun κ => ucCompSim_isBounded_at (hS_dum κ) (hA κ), fun κ qZ test hZ => ?_⟩
  have hAbs : ucWithinQueries κ (ucAbsorbBound qZ (qA κ)) (ucAbsorbTest A test) :=
    ucAbsorbAdversary_withinQueries_at (hA κ) hZ
  have hbound := hInd_dum κ (ucAbsorbBound qZ (qA κ)) (ucAbsorbTest A test) hAbs
  dsimp only [ucGame, ucDummyGame, ucAbsorbTest, S_out] at hbound ⊢
  change advantage (UC.compose ρ.toJoint ρHat) (UC.composeMulti ρ F.toProtocol)
      A (compSim (jointDemux (hybridSim S_D)) A) test.corrupted test.env κ test.aux ≤ _
  rw [advantage_compSim]
  exact hbound

/-- **Tight factor-`1` concrete JUC composition against `(F.multiSession (Fin m)).toProtocol`:**
substituting any concrete realization `ρHat` of `(F.multiSession (Fin m)).toProtocol` into
`ρ.toJoint` yields tight factor-`1` emulation of `composeMulti ρ F.toProtocol`. -/
theorem compose_toJoint_multiSession_indistinguishableWithin
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    {S_D : Adversary n
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
      (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (RoutedNetR SubOut BackR)}
    {qρ qA : ℕ → ℕ} {qD : ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hSD : ∀ κ C, (S_D κ C).IsBounded qD)
    (hReal : Game.IndistinguishableWithin
      (ucDummyGame ρHat) (ucGame (F.multiSession (Fin m)).toProtocol S_D)
      ucWithinQueries ε_joint)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := compSim (jointDemux (hybridSim S_D)) A
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (qD + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.compose ρ.toJoint ρHat) A)
        (ucGame (UC.composeMulti ρ F.toProtocol) S_out)
        ucWithinQueries
        (fun κ qZ => ε_joint κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) := by
  have hReal' : Game.IndistinguishableWithin
      (ucDummyGame ρHat) (ucGame (F.multiSessionProtocol (Fin m)) S_D)
      ucWithinQueries ε_joint := fun κ qZ test hZ => by
    simpa only [ucGame, exec_multiSessionProtocol_eq] using hReal κ qZ test hZ
  exact compose_toJoint_indistinguishableWithin hρ hSD hReal' A hA

/-- **General-to-general concrete JUC multi-session composition:** starting from any general
adversary concrete emulation guarantee for `ρHat` realizing `F.multiSessionProtocol (Fin m)`
(with constant dummy simulator budget `g 1` on `dummyAdversary`), specializing `A_sub` to
`dummyAdversary` yields concrete JUC emulation for every concrete adversary `A` against
`composeMulti ρ F.toProtocol` with tight factor-`1` error at `qA = 1`. -/
theorem compose_toJoint_of_emulates_indistinguishableWithin
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    {qρ : ℕ → ℕ} {g : ℕ → ℕ} {ε_joint : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hReal : ∀ (SubAdvQ SubAdvR : Type)
        (A_sub : ExecAdversary n (SubSessionInput (Fin m) SubIn) SubOut NQ NR SubAdvQ SubAdvR)
        (qA_sub : ℕ → ℕ), (∀ κ C, (A_sub κ C).IsBounded (qA_sub κ)) →
        ∃ S_sub : ExecAdversary n (SubSessionInput (Fin m) SubIn) SubOut
            (SubSessionBackdoor (Fin m) BackQ) BackR SubAdvQ SubAdvR,
          (∀ κ C, (S_sub κ C).IsBounded (g (qA_sub κ))) ∧
            Game.IndistinguishableWithin (ucGame ρHat A_sub)
              (ucGame (F.multiSessionProtocol (Fin m)) S_sub) ucWithinQueries (ε_joint qA_sub))
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∃ S_out : ExecAdversary n In Out
        (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
        (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR,
      (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (g 1 + 1) (qA κ))) ∧
        Game.IndistinguishableWithin
          (ucGame (UC.compose ρ.toJoint ρHat) A)
          (ucGame (UC.composeMulti ρ F.toProtocol) S_out)
          ucWithinQueries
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
      (ucDummyGame ρHat) (ucGame (F.multiSessionProtocol (Fin m)) S_D) ucWithinQueries ε_joint) :
    EmulatesWithin (UC.compose ρ.toJoint ρHat) (UC.composeMulti ρ F.toProtocol)
      (compSimPoly (pD + 1))
      (fun pA pZ κ => ε_joint κ ((absorbPoly (absorbPoly pZ pA) pρ).eval κ)) := by
  intro AdvQ AdvR A pA hA
  have hS_dum := jointDemux_hybridSim_isBounded_poly (In := In) (Out := Out)
    (NetQ := NetQ) (NetR := NetR) hSD
  have hInd_dum := compose_toJoint_dummy_indistinguishableWithin (fun κ C => hρ κ C) hReal
  refine ⟨compSim (jointDemux (hybridSim S_D)) A, pA * (pD + 1 + 1) + (pD + 1),
    fun κ C => ?_, simPolyBound_compSim (pD + 1) pA, fun C Z pZ hZ κ z => ?_⟩
  · have hbound := ucCompSim_isBounded_at (hS_dum κ) (hA κ) C
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, ucCompSimBound] using
      hbound
  · have hAbs : ucWithinQueries κ (ucAbsorbBound (pZ.eval κ) (pA.eval κ))
        (ucAbsorbTest A ⟨C, Z, z⟩) :=
      ucAbsorbAdversary_withinQueries_at (hA κ) (by exact hZ κ z)
    have hbound := hInd_dum κ (ucAbsorbBound (pZ.eval κ) (pA.eval κ)) (ucAbsorbTest A ⟨C, Z, z⟩)
      hAbs
    dsimp only [ucGame, ucDummyGame, ucAbsorbTest] at hbound
    change advantage (UC.compose ρ.toJoint ρHat) (UC.composeMulti ρ F.toProtocol)
        A (compSim (jointDemux (hybridSim S_D)) A) C Z κ z ≤ _
    rw [advantage_compSim]
    simpa only [advantage, eval_absorbPoly, ucAbsorbBound] using hbound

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
      (ucDummyGame ρHat) (ucGame (F.multiSessionProtocol (Fin m)) S_D) ucWithinQueries ε_joint)
    (hNeg : ∀ pZ : Polynomial ℕ, Negligible (fun κ => ε_joint κ (pZ.eval κ))) :
    Emulates (UC.compose ρ.toJoint ρHat) (UC.composeMulti ρ F.toProtocol) :=
  (compose_toJoint_to_emulatesWithin hρ hSD hReal).emulates fun pA pZ =>
    hNeg (absorbPoly (absorbPoly pZ pA) pρ)

/-- Bridge helper from `RealizesWithin ρHat (F.multiSession (Fin m)) g ε` (`JointState.lean`)
directly to a concrete `Game.IndistinguishableWithin` JUC composition bound against
`composeMulti ρ F.toProtocol` for every adversary `A` of concrete query budget `qA : ℕ → ℕ`. -/
theorem realizesWithin_multiSession_to_concrete
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    {pρ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hReal : RealizesWithin ρHat (F.multiSession (Fin m)) g ε)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∃ S_out : ExecAdversary n In Out
        (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
        (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR,
      (∀ κ C, (S_out κ C).IsBounded
        ((κ + qA κ) + ucCompSimBound (g.eval (κ + qA κ + 1) + 1) (κ + qA κ))) ∧
        Game.IndistinguishableWithin
          (ucGame (UC.compose ρ.toJoint ρHat) A)
          (ucGame (UC.composeMulti ρ F.toProtocol) S_out)
          ucWithinQueries
          (fun κ qZ =>
            ε 1 (absorbPoly (absorbPoly (Polynomial.C qZ) (Polynomial.C (qA κ))) pρ) κ) := by
  have hRw := RealizesWithin.compose_toJoint hρ hReal
  refine ⟨fun κ C =>
      (hRw AdvQ AdvR (fun _ => A κ) (Polynomial.C (qA κ))
        (fun _ C' => by simpa only [Polynomial.eval_C] using hA κ C')).choose κ C,
    fun κ C => ?_, fun κ qZ test hZ => ?_⟩
  · have hspec := (hRw AdvQ AdvR (fun _ => A κ) (Polynomial.C (qA κ))
      (fun _ C' => by simpa only [Polynomial.eval_C] using hA κ C')).choose_spec
    obtain ⟨pS, hSB, hSim, _⟩ := hspec
    have hle : pS.eval κ ≤
        (κ + qA κ) + ucCompSimBound (g.eval (κ + qA κ + 1) + 1) (κ + qA κ) := by
      have hSim' := hSim κ
      simp only [eval_compSimPoly, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C] at hSim'
      simpa only [ucCompSimBound] using hSim'
    exact (hSB κ C).mono hle
  · have hspec := (hRw AdvQ AdvR (fun _ => A κ) (Polynomial.C (qA κ))
      (fun _ C' => by simpa only [Polynomial.eval_C] using hA κ C')).choose_spec
    obtain ⟨_, _, _, hadv⟩ := hspec
    let Z_fix : Environment n In Out AdvQ AdvR := fun _ _ => test.env κ test.aux
    have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
      rw [Polynomial.eval_C]
      exact hZ
    exact hadv test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

end Cslib.Crypto.Protocols.UC
