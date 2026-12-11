/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Composition

/-!
# Shared concrete-security adapters, call budgets, and plain-UC transfers

Shared distinguisher bundle (`UCTest`), `Game` execution adapters (`ucGame`, `ucDummyGame`),
environment call-budget predicate (`ucWithinCalls`), absorbed/simulator concrete call budgets
(`ucAbsorbBound`, `ucCompSimBound`), and plain-UC concrete `Game.IndistinguishableWithin`
transfers (`compSim_indistinguishableWithin`, `compose_dummy_indistinguishableWithin`) reused across
`CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete` and
`CslibFrontier.Crypto.Protocols.UC.JointStateConcrete`.

The transfers come in two layers. The `_of_transfer` lemmas move a dummy-adversary statement along
an absorbed test (`ucAbsorbTest`, `ucAbsorbHybridTest`) for an arbitrary admission predicate and
resource type, and say nothing about simulator budgets, so they also serve clients whose admission
is not a call budget (for example an honest-party condition on the corruption set). The
`ucWithinCalls` lemmas instantiate them with the absorbed call budget `ucAbsorbBound` and add the
simulator budget certificate `ucCompSimBound`.

Both `ucWithinCalls` (`OracleComp.IsQueryBounded`) and `Machine.IsBounded` count **external oracle
queries and private random samples** on every execution path (unlike
`ProbOracleComp.IsQueryBounded`, which counts external queries only). All concrete `Game` transfers
built on top hold in the statistical, unbounded-local-computation, fixed-`n`-party,
static-corruption, pull-only UC port model (#6043, #11047).

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCTest`: concrete UC distinguisher bundle `(corrupted, env, aux)`.
* `Cslib.Crypto.Protocols.UC.ucWithinCalls`: concrete total-call budget predicate on `UCTest`.
* `Cslib.Crypto.Protocols.UC.ucGame`, `Cslib.Crypto.Protocols.UC.ucDummyGame`: `Game` adapters for
  standard UC execution.
* `Cslib.Crypto.Protocols.UC.ucAbsorbBound`: explicit non-polynomial absorbed-environment call
  overhead `qA + 1 + qZ * (qA + 2)` matching `eval_absorbPoly`.
* `Cslib.Crypto.Protocols.UC.ucCompSimBound`: explicit non-polynomial black-box simulator call
  overhead `qA * (qD + 1) + qD` matching `compSim_polyBounded`.
* `Cslib.Crypto.Protocols.UC.ucSessionUnitBound`: explicit non-polynomial per-session call budget
  `qπ + ((qD + 1) * (qφ + 1) + qφ)` dominating a real and a simulated ideal session.
* `Cslib.Crypto.Protocols.UC.ucAbsorbTest`, `Cslib.Crypto.Protocols.UC.ucAbsorbHybridTest`: the
  test with an adversary, respectively a hybrid protocol, absorbed into its environment.
* `Cslib.Crypto.Protocols.UC.askOnceEnv`: the environment that calls party `0` once and outputs
  its Boolean answer, shared by the sharpness witnesses of the concrete composition theorems.

## Main results

* `Cslib.Crypto.Protocols.UC.ucWithinCalls_ucAbsorbTest`,
  `Cslib.Crypto.Protocols.UC.ucWithinCalls_ucAbsorbHybridTest`: an absorbed `qZ`-call test is a
  `ucAbsorbBound qZ q`-call test, for the call budget `q` of the absorbed machine.
* `Cslib.Crypto.Protocols.UC.compSim_indistinguishableWithin_of_transfer`,
  `Cslib.Crypto.Protocols.UC.compose_dummy_indistinguishableWithin_of_transfer`,
  `Cslib.Crypto.Protocols.UC.compose_indistinguishableWithin_of_transfer`: dummy-to-general and
  single-session composition transfers for an arbitrary admission predicate.
* `Cslib.Crypto.Protocols.UC.compSim_indistinguishableWithin_of_dummy`,
  `Cslib.Crypto.Protocols.UC.compSim_indistinguishableWithin`: concrete black-box
  dummy-to-general compilers for plain UC under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.compose_dummy_indistinguishableWithin`: concrete single-session
  dummy-adversary UC composition under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.compSim_trans_indistinguishableWithin`: two dummy-adversary
  realizations chain for every adversary, with the second error charged at the budget of the
  intermediate simulator.
* `Cslib.Crypto.Protocols.UC.eval_exec_askOnceEnv_eq_dummy`: against `askOnceEnv` with no
  corruption, every adversary gives the same output distribution as the dummy adversary.
* `Cslib.Crypto.Protocols.UC.emulatesDummyWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.emulatesDummyWithin_of_game`: general single-session bridges between
  `EmulatesDummyWithin` and dummy-adversary `Game.IndistinguishableWithin` under `ucWithinCalls`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

/-- A concrete UC distinguisher bundle fixing the static corruption set `C`, interactive
environment `env`, and auxiliary input `aux`. -/
structure UCTest (n : ℕ) (In Out AdvQ AdvR : Type) : Type 1 where
  /-- Static corruption set `C`. -/
  corrupted : Finset (Fin n)
  /-- Interactive UC environment `Z`. -/
  env : Environment n In Out AdvQ AdvR
  /-- Auxiliary input string passed to `env`. -/
  aux : List Bool

/-- Concrete total-call budget predicate on `UCTest`: at security parameter `κ`,
`test.env κ test.aux` satisfies `OracleComp.IsQueryBounded · qZ`, which charges `1` per external
oracle query and `1` per private random sample (unlike `ProbOracleComp.IsQueryBounded`). -/
@[expose] def ucWithinCalls {n : ℕ} {In Out AdvQ AdvR : Type}
    (κ qZ : ℕ) (test : UCTest n In Out AdvQ AdvR) : Prop :=
  OracleComp.IsQueryBounded (test.env κ test.aux) qZ

/-- `Game` view of standard UC execution `exec π A`. -/
@[expose] noncomputable def ucGame {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (exec π A test.corrupted test.env κ test.aux).eval

/-- `Game` view of standard UC execution against `dummyAdversary`. -/
@[expose] noncomputable def ucDummyGame {n : ℕ} {In Out NetQ NetR : Type}
    (π : Protocol n In Out NetQ NetR) :
    UCTest n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) → ℕ → Game :=
  ucGame π (dummyAdversary n _ _)

/-- Explicit non-polynomial absorbed-environment call budget `qA + 1 + qZ * (qA + 2)` matching
`(absorbPoly pZ pA).eval κ` (`eval_absorbPoly`). -/
@[expose] def ucAbsorbBound (qZ qA : ℕ) : ℕ :=
  qA + 1 + qZ * (qA + 2)

/-- Explicit black-box simulator call overhead `qA * (qD + 1) + qD` matching
`compSim_polyBounded`. -/
@[expose] def ucCompSimBound (qD qA : ℕ) : ℕ :=
  qA * (qD + 1) + qD

/-- The dummy-adversary test that runs `test` with the adversary `A` absorbed into its environment
(`absorbAdversary`), at the same corruption set and auxiliary input. `advantage_compSim` reduces
the advantage of `test` against `A` and `compSim S_D A` to the advantage of this test against the
dummy adversary and `S_D`. -/
@[expose] def ucAbsorbTest {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) :
    UCTest n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) :=
  ⟨test.corrupted, absorbAdversary test.corrupted A test.env, test.aux⟩

/-- The subroutine-level test that runs `test` with the hybrid protocol `ρ` absorbed into its
environment (`absorbHybrid`), at the same corruption set and auxiliary input. `advantage_compose`
reduces the dummy-adversary advantage of `test` on `UC.compose ρ _` to the advantage of this test
on the subroutine. -/
@[expose] def ucAbsorbHybridTest {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (test : UCTest n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))) :
    UCTest n SubIn SubOut (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR) :=
  ⟨test.corrupted, absorbHybrid test.corrupted ρ test.env, test.aux⟩

/-- Absorbing an adversary whose machine at the test's corruption set has call budget `qA` turns
a `qZ`-call test into a `ucAbsorbBound qZ qA`-call test. -/
theorem ucWithinCalls_ucAbsorbTest {n κ qA qZ : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type}
    {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {test : UCTest n In Out AdvQ AdvR}
    (hA : (A κ test.corrupted).IsBounded qA) (hZ : ucWithinCalls κ qZ test) :
    ucWithinCalls κ (ucAbsorbBound qZ qA) (ucAbsorbTest A test) :=
  Machine.isQueryBounded_link (Machine.isBounded_liftRight (partySpec n In Out) hA) hZ

/-- Absorbing a hybrid protocol whose machine at the test's corruption set has call budget `qρ`
turns a `qZ`-call test into a `ucAbsorbBound qZ qρ`-call test on the subroutine. -/
theorem ucWithinCalls_ucAbsorbHybridTest {n κ qρ qZ : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {test : UCTest n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))}
    (hρ : (ρ κ test.corrupted).IsBounded qρ) (hZ : ucWithinCalls κ qZ test) :
    ucWithinCalls κ (ucAbsorbBound qZ qρ) (ucAbsorbHybridTest ρ test) :=
  Machine.isQueryBounded_link
    (isBounded_routeCorrupt test.corrupted (isBounded_hybridWrap hρ)) hZ

/-! ### Transfers for an arbitrary admission predicate -/

/-- **Dummy-to-general transfer for an arbitrary admission predicate.** If every test admitted by
`WithinOut` at resource `r` has its absorbed test `ucAbsorbTest A test` admitted by `WithinSub` at
`mapRes κ r`, then a dummy-adversary bound `ε` under `WithinSub` gives the bound
`ε κ (mapRes κ r)` for the adversary `A` and the simulator `compSim S_D A` under `WithinOut`.
Neither `A` nor `S_D` needs a call budget. -/
theorem compSim_indistinguishableWithin_of_transfer {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type} {ResourceOut ResourceSub : Type*}
    {π : Protocol n In Out NetQ₁ NetR₁}
    {φ : Protocol n In Out NetQ₂ NetR₂}
    {S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)}
    {WithinOut : ℕ → ResourceOut → UCTest n In Out AdvQ AdvR → Prop}
    {WithinSub : ℕ → ResourceSub →
      UCTest n In Out (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁) → Prop}
    {mapRes : ℕ → ResourceOut → ResourceSub} {ε : ℕ → ResourceSub → ℝ≥0}
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (htransfer : ∀ κ r test, WithinOut κ r test →
      WithinSub κ (mapRes κ r) (ucAbsorbTest A test))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) WithinSub ε) :
    Game.IndistinguishableWithin (ucGame π A) (ucGame φ (compSim S_D A)) WithinOut
      (fun κ r => ε κ (mapRes κ r)) :=
  (hReal.of_reduction (ucAbsorbTest A) mapRes (fun _ _ => 1) (fun _ _ => 0) htransfer
    fun κ _ test _ => by
      rw [one_mul, add_zero]
      exact (advantage_compSim π φ S_D A test.corrupted test.env κ test.aux).le).mono
    fun _ _ => by rw [one_mul, add_zero]

/-- **Single-session dummy-adversary composition for an arbitrary admission predicate.** If every
outer test admitted by `WithinOut` at resource `r` has its absorbed test
`ucAbsorbHybridTest ρ test` admitted by `WithinSub` at `mapRes κ r`, then a dummy-adversary bound
`ε` for the subroutine under `WithinSub` gives the bound `ε κ (mapRes κ r)` for
`UC.compose ρ π` against `UC.compose ρ φ` with simulator `hybridSim S_D` under `WithinOut`.
Neither `ρ` nor `S_D` needs a call budget. -/
theorem compose_dummy_indistinguishableWithin_of_transfer {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type} {ResourceOut ResourceSub : Type*}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {WithinOut : ℕ → ResourceOut → UCTest n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) → Prop}
    {WithinSub : ℕ → ResourceSub →
      UCTest n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) → Prop}
    {mapRes : ℕ → ResourceOut → ResourceSub} {ε : ℕ → ResourceSub → ℝ≥0}
    (htransfer : ∀ κ r test, WithinOut κ r test →
      WithinSub κ (mapRes κ r) (ucAbsorbHybridTest ρ test))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) WithinSub ε) :
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose ρ π))
      (ucGame (UC.compose ρ φ) (hybridSim S_D))
      WithinOut (fun κ r => ε κ (mapRes κ r)) :=
  (hReal.of_reduction (ucAbsorbHybridTest ρ) mapRes (fun _ _ => 1) (fun _ _ => 0) htransfer
    fun κ _ test _ => by
      rw [one_mul, add_zero]
      exact (advantage_compose ρ π φ S_D test.corrupted test.env κ test.aux).le).mono
    fun _ _ => by rw [one_mul, add_zero]

/-- **Single-session composition against any adversary, for an arbitrary admission predicate.**
The two transfers above in sequence: first absorb the adversary `A`, then the hybrid protocol
`ρ`. The simulator is `compSim (hybridSim S_D) A`. -/
theorem compose_indistinguishableWithin_of_transfer {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
    {ResourceOut ResourceSub : Type*}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {WithinOut : ℕ → ResourceOut → UCTest n In Out AdvQ AdvR → Prop}
    {WithinSub : ℕ → ResourceSub →
      UCTest n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) → Prop}
    {mapRes : ℕ → ResourceOut → ResourceSub} {ε : ℕ → ResourceSub → ℝ≥0}
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    (htransfer : ∀ κ r test, WithinOut κ r test →
      WithinSub κ (mapRes κ r) (ucAbsorbHybridTest ρ (ucAbsorbTest A test)))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) WithinSub ε) :
    Game.IndistinguishableWithin (ucGame (UC.compose ρ π) A)
      (ucGame (UC.compose ρ φ) (compSim (hybridSim S_D) A))
      WithinOut (fun κ r => ε κ (mapRes κ r)) :=
  compSim_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A htransfer
    (compose_dummy_indistinguishableWithin_of_transfer
      (WithinOut := fun κ r test => WithinSub κ (mapRes κ r) (ucAbsorbHybridTest ρ test))
      (fun _ _ _ h => h) hReal)

/-! ### Transfers under the call budget `ucWithinCalls` -/

/-- Concrete black-box dummy-to-general advantage transfer for plain UC without requiring a
simulator call bound: in the statistical, call-bounded port model (#6043, #11047), any concrete
dummy-adversary simulator `S_D` lifts via `compSim S_D A` to any adversary `A` of call budget
`qA κ`, with absorbed call budget `ucAbsorbBound qZ (qA κ)`. -/
theorem compSim_indistinguishableWithin_of_dummy {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type}
    {π : Protocol n In Out NetQ₁ NetR₁}
    {φ : Protocol n In Out NetQ₂ NetR₂}
    {S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)}
    {qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    Game.IndistinguishableWithin (ucGame π A) (ucGame φ (compSim S_D A))
      ucWithinCalls (fun κ qZ => ε κ (ucAbsorbBound qZ (qA κ))) :=
  compSim_indistinguishableWithin_of_transfer (mapRes := fun κ qZ => ucAbsorbBound qZ (qA κ)) A
    (fun κ _ test hZ => ucWithinCalls_ucAbsorbTest (hA κ test.corrupted) hZ) hReal

/-- Concrete black-box dummy-to-general plain-UC compiler: in the statistical, call-bounded
port model (#6043, #11047), any concrete dummy-adversary simulator `S_D` of call budget `qD κ`
compiles via `compSim S_D A` to a simulator of call budget `ucCompSimBound (qD κ) (qA κ)` for
every adversary `A` of call budget `qA κ`, with absorbed call budget `ucAbsorbBound qZ (qA κ)`.
-/
theorem compSim_indistinguishableWithin {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type}
    {π : Protocol n In Out NetQ₁ NetR₁}
    {φ : Protocol n In Out NetQ₂ NetR₂}
    {S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)}
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    (∀ κ C, ((compSim S_D A) κ C).IsBounded (ucCompSimBound (qD κ) (qA κ))) ∧
      Game.IndistinguishableWithin (ucGame π A) (ucGame φ (compSim S_D A))
        ucWithinCalls (fun κ qZ => ε κ (ucAbsorbBound qZ (qA κ))) :=
  ⟨fun κ C => (hA κ C).comp (hSD κ C), compSim_indistinguishableWithin_of_dummy hReal A hA⟩

/-- **Two dummy-adversary realizations chain for every adversary.** Given dummy-adversary bounds
`ε₁` for `π₁` against `π₂` with simulator `S₁₂` and `ε₂` for `π₂` against `π₃` with simulator
`S₂₃`, every adversary `A` of call budget `qA κ` against `π₁` is simulated against `π₃` by
`compSim S₂₃ (compSim S₁₂ A)`. The point of the statement is the bookkeeping that a direct use of
`Game.IndistinguishableWithin.trans` leaves to the caller: the second hop runs against the
intermediate simulator `compSim S₁₂ A`, so `ε₂` is charged at the absorbed budget of that
simulator, `ucAbsorbBound qZ (ucCompSimBound (qD₁ κ) (qA κ))`, and the final simulator has budget
`ucCompSimBound (qD₂ κ) (ucCompSimBound (qD₁ κ) (qA κ))`. Taking `A := S₁₂` in
`compSim_indistinguishableWithin` gives the dummy-adversary chain directly. -/
theorem compSim_trans_indistinguishableWithin {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ AdvQ AdvR : Type}
    {π₁ : Protocol n In Out NetQ₁ NetR₁} {π₂ : Protocol n In Out NetQ₂ NetR₂}
    {π₃ : Protocol n In Out NetQ₃ NetR₃}
    {S₁₂ : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)}
    {S₂₃ : Adversary n (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)
      (RoutedNetQ n In NetQ₃) (RoutedNetR Out NetR₃)}
    {qD₁ qD₂ qA : ℕ → ℕ} {ε₁ ε₂ : ℕ → ℕ → ℝ≥0}
    (hS₁ : ∀ κ C, (S₁₂ κ C).IsBounded (qD₁ κ))
    (h₁₂ : Game.IndistinguishableWithin (ucDummyGame π₁) (ucGame π₂ S₁₂) ucWithinCalls ε₁)
    (hS₂ : ∀ κ C, (S₂₃ κ C).IsBounded (qD₂ κ))
    (h₂₃ : Game.IndistinguishableWithin (ucDummyGame π₂) (ucGame π₃ S₂₃) ucWithinCalls ε₂)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    (∀ κ C, ((compSim S₂₃ (compSim S₁₂ A)) κ C).IsBounded
        (ucCompSimBound (qD₂ κ) (ucCompSimBound (qD₁ κ) (qA κ)))) ∧
      Game.IndistinguishableWithin (ucGame π₁ A) (ucGame π₃ (compSim S₂₃ (compSim S₁₂ A)))
        ucWithinCalls
        (fun κ qZ => ε₁ κ (ucAbsorbBound qZ (qA κ)) +
          ε₂ κ (ucAbsorbBound qZ (ucCompSimBound (qD₁ κ) (qA κ)))) :=
  have ⟨hB₁, hG₁⟩ := compSim_indistinguishableWithin hS₁ h₁₂ A hA
  have ⟨hB₂, hG₂⟩ := compSim_indistinguishableWithin hS₂ h₂₃ (compSim S₁₂ A) hB₁
  ⟨hB₂, hG₁.trans hG₂⟩

/-- Concrete single-session plain-UC composition for dummy-adversary realizations: in the
statistical, call-bounded port model (#6043, #11047), replacing subroutine `π` by `φ` inside a
concrete hybrid protocol `ρ` (per-activation call budget `qρ κ`) yields `hybridSim S_D` with
absorbed error `fun κ qZ => ε κ (ucAbsorbBound qZ (qρ κ))`. -/
theorem compose_dummy_indistinguishableWithin {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {qρ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε) :
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose ρ π))
      (ucGame (UC.compose ρ φ) (hybridSim S_D))
      ucWithinCalls (fun κ qZ => ε κ (ucAbsorbBound qZ (qρ κ))) :=
  compose_dummy_indistinguishableWithin_of_transfer
    (mapRes := fun κ qZ => ucAbsorbBound qZ (qρ κ))
    (fun κ _ test hZ => ucWithinCalls_ucAbsorbHybridTest (hρ κ test.corrupted) hZ) hReal

/-! ### A one-call test shared by sharpness witnesses -/

/-- The environment that calls party `0` of a one-party protocol with Boolean outputs once and
outputs its answer (`false` when the party gives none). It makes no adversary query. -/
@[expose] def askOnceEnv {AdvQ AdvR : Type} : Environment 1 Unit Bool AdvQ AdvR := fun _ _ =>
  (Option.getD · false) <$> ProbOracleComp.query (spec := execSpec 1 Unit Bool AdvQ AdvR)
    (Sum.inl ((0 : Fin 1), ()))

/-- `askOnceEnv` with no corruption is a one-call test. -/
theorem askOnceEnv_withinCalls {AdvQ AdvR : Type} (κ : ℕ) :
    ucWithinCalls κ 1 (⟨∅, askOnceEnv (AdvQ := AdvQ) (AdvR := AdvR), []⟩) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.query
      (spec := probOracleSpec (execSpec 1 Unit Bool AdvQ AdvR))
      (Sum.inr (Sum.inl ((0 : Fin 1), ()))))

/-- Against `askOnceEnv` with no corruption, the adversary only contributes its initial state,
which the environment never reads: every adversary `S` gives the same output distribution as the
dummy adversary, whatever the protocol and its network interface. -/
theorem eval_exec_askOnceEnv_eq_dummy {NetQ NetR AdvQ AdvR : Type}
    (π : Protocol 1 Unit Bool NetQ NetR)
    (S : ExecAdversary 1 Unit Bool NetQ NetR AdvQ AdvR) (κ : ℕ) :
    (exec π S ∅ askOnceEnv κ []).eval =
      (exec π (dummyAdversary 1 _ _) ∅ askOnceEnv κ []).eval := by
  rw [exec_eq_exec_dummy π S, exec_dummyAdversary, exec_dummyAdversary]
  have habs :
      absorbAdversary ∅ S askOnceEnv κ [] =
        ProbOracleComp.sample (S κ ∅).init >>= fun _ => askOnceEnv κ [] := by
    dsimp only [absorbAdversary, Machine.link, liftAdversary, askOnceEnv]
    refine congrArg (ProbOracleComp.sample (S κ ∅).init >>= ·) (funext fun sS => ?_)
    change Prod.fst <$> (Machine.liftRight (partySpec 1 Unit Bool) (S κ ∅)).runFrom
        ((Option.getD · false) <$>
          ProbOracleComp.query (spec := execSpec 1 Unit Bool AdvQ AdvR) (Sum.inl ((0 : Fin 1), ())))
        sS = _
    rw [Machine.runFrom_map, Machine.runFrom_query]
    change Prod.fst <$> (Prod.map (Option.getD · false) _root_.id <$>
        (StateT.lift (ProbOracleComp.query
          (spec := execSpec 1 Unit Bool _ _) (Sum.inl ((0 : Fin 1), ())))).run sS) = _
    rw [StateT.run_lift]
    simp [Functor.map_map, bind_pure_comp]
  rw [habs, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine congrArg (corruptRouter ∅ (π κ ∅)).init.eval.bind (funext fun s => ?_)
  rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom, ProbOracleComp.runWith_sample_bind,
    PMF.bind_const]

/-! ### Per-session budget and bridges with `EmulatesDummyWithin` -/

/-- Concrete per-session call budget `qπ + ((qD + 1) * (qφ + 1) + qφ)` dominating both a real
session (`qπ`) and a simulated ideal session (`(qD + 1) * (qφ + 1) + qφ`) of multi-session UC
hybrid arguments. -/
@[expose] def ucSessionUnitBound (qπ qφ qD : ℕ) : ℕ :=
  qπ + ((qD + 1) * (qφ + 1) + qφ)

/-- Every polynomial `EmulatesDummyWithin` witness yields a concrete `Game.IndistinguishableWithin`
dummy-adversary statement under `ucWithinCalls`. -/
theorem emulatesDummyWithin_to_game {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : EmulatesDummyWithin π φ pD ε) :
    ∃ S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
        (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂),
      (∀ κ C, (S_D κ C).IsBounded (pD.eval κ)) ∧
        Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls
          (fun κ qZ => ε (Polynomial.C qZ) κ) := by
  obtain ⟨S_D, hSD, hadv⟩ := h
  refine ⟨S_D, hSD, fun κ qZ test hZ => ?_⟩
  let Z_fix : Environment n In Out (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁) :=
    fun _ _ => test.env κ test.aux
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  exact hadv test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Lifting a concrete `Game.IndistinguishableWithin` dummy-adversary witness with polynomial
simulator budget `pD` back to `EmulatesDummyWithin`. -/
theorem emulatesDummyWithin_of_game {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {S_D : Adversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂)}
    {pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : S_D.PolyBounded pD)
    (hInd : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε) :
    EmulatesDummyWithin π φ pD (fun pZ κ => ε κ (pZ.eval κ)) :=
  ⟨S_D, hS, fun C Z pZ hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (by exact hZ κ z)⟩

end Cslib.Crypto.Protocols.UC
