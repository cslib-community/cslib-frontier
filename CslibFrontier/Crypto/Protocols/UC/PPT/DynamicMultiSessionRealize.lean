/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionRealize.WordState
public import CslibFrontier.Crypto.Protocols.UC.RuntimeCompositionConcrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap

/-!
# Strict-PPT concrete and asymptotic dynamic-SID UC composition

Library infrastructure (no cited theorem) toward `#1212`, `#5293`, and `#11047`: combines the
word-state lazy session-table certificates of
`CslibFrontier/Crypto/Protocols/UC/PPT/DynamicMultiSessionRealize/WordState.lean`
(`composeDynWord`, `dynHybridSimWord`, `isPPT_compSim_dynHybridSimWord`) with the uniform
randomized-hop reduction `dynUniformHopEnv` and the call-bounded concrete bounds of
`CslibFrontier/Crypto/Protocols/UC/DynamicMultiSessionConcrete.lean` to prove end-to-end
`Computational.ConcreteEmulates` and `Computational.EmulatesOn` composition theorems for
`composeDyn` and `composeDynWord`.

## Sampled telescoping and uniform-statistical shortcut

Because `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers `draw`
rather than fixed advice sequences `z : ℕ → List Bool`,
`advantage_sampled_composeDyn_eq_dyadicSize_mul` proves the exact `dyadicSize (b κ + 1)`
telescoping identity directly for `Computational.sampled` using `Game.advantage_hybrid_average`,
while `negligible_advantage_composeDynWord_of_isPPT` transfers the pointwise
`negligible_advantage_composeDyn_of_isPPT` headline directly to `composeDynWord` and
`dynHybridSimWord`.

For subroutines carrying an unconditional (environment-independent) statistical single-session
bound `ε κ`, `composeDyn_concreteEmulates_runtime_of_uniform`, `composeDyn_emulatesOn_of_uniform`,
and `composeDynWord_emulatesOn_of_uniform` bypass `dynUniformHopEnv` and require neither
subroutine/simulator call-budget schedules nor a global `IsReplyBounded` certificate on
`execMachine φ S · C` (only `Adversary.IsPPT` and `Machine.IsReplyBounded` on `S`, plus `ρ`'s call
bound).

## Model boundary

All theorems hold in this library's pull-based, fixed-`n`-party, depth-1 dynamic-SID,
static-corruption, uniform strict-PPT word-port UC model, with separate call-budget
(`PolyBounded` / `Machine.IsBounded`) and strict-PPT (`PPTCertificate`) premises. No equivalence
to Canetti's interactive Turing machine UC composition theorem ([Canetti2020], Theorem 22) is
claimed; unresolved scope is tracked under `#1212`, `#5293`, and `#11047`.

* **Profile restrictions (not unrestricted `Computational.Realizes`):** `dynComposeSource`
  restricts adversaries to `SteadyAdversaryAdmissible` (providing the state-independent
  per-activation `WordInterface.requestCost` bound needed to certify
  `compSim (dynHybridSimWord S) A`; unresolved scope tracked under `#5293`) plus `PolyBounded`, and
  restricts testers to `Computational.AdversaryCap` plus `PolyBounded`. Accordingly, the
  asymptotic theorems conclude `Computational.EmulatesOn` rather than unrestricted
  `Computational.Realizes` over `Computational.Profile.all`.
* **Target reply caps (`#10521`):** `dynComposeTarget` carries `Computational.AdversaryCap` and
  tester `PolyBounded`, not `Computational.ProtocolCap` / `Computational.ExecCap`. When both `ρ`
  and `φ` are globally `Machine.IsReplyBounded`, `composeDyn_emulatesOn_execCut` and
  `composeDynWord_emulatesOn_execCut` refine the target to `Computational.Profile.execCut`
  (unresolved scope on uncapped target profiles is tracked under `#10521`).
* **Runtime profile adversary budget:** `Computational.ConcreteProfile.ofRuntime` does not bound
  the adversary by `RuntimeBudget`, so `dynComposeRuntimeSource` fixes an explicit adversary
  call-budget schedule `qA : ℕ → ℕ` and reply-cap floor `minCap : ℕ → ℕ`. In the
  machine-polymorphic `composeDyn_concreteEmulates`, callers supplying time-based `tester`
  predicates must bound description size (unresolved scope tracked under `#5285`).
* **Inhabited outer network ports:** `WordPort.dynNet` requires a total `WordPort` on the outer
  network interface (hence inhabited `NetQ` and `NetR`, so `Empty` outer ports must be presented
  with a `Unit` port or a dedicated empty-outer encoding).
* **Uniform auxiliary input:** `Computational.Close` quantifies over uniform strict-PPT samplers
  (`IsPPTOn encUnary encBits`), not non-uniform advice sequences.

## Main definitions

* `Cslib.Crypto.Protocols.UC.dynComposeSource`,
  `Cslib.Crypto.Protocols.UC.dynComposeTarget`: asymptotic `Computational.Profile` pair for
  strict-PPT dynamic-SID composition on `dynOuterNetPort`.
* `Cslib.Crypto.Protocols.UC.dynComposeRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.dynComposeRuntimeTarget`: `RuntimeBudget`-indexed
  `Computational.ConcreteProfile` pair parameterized by an adversary call schedule and reply-cap
  floor.

## Main results

* `Cslib.Crypto.Protocols.UC.negligible_advantage_composeDynWord_of_isPPT`: pointwise asymptotic
  dynamic-SID composition for `composeDynWord` and `dynHybridSimWord`.
* `Cslib.Crypto.Protocols.UC.advantage_sampled_composeDyn_eq_dyadicSize_mul`: exact
  `dyadicSize (b κ + 1)` telescoping identity over any auxiliary-input sampler `draw`.
* `Cslib.Crypto.Protocols.UC.dynComposeSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.dynComposeSource_tests_dummy`: `dummyAdversary` eligibility and tester
  admission in `dynComposeSource`.
* `Cslib.Crypto.Protocols.UC.composeDyn_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.composeDyn_concreteEmulates`: machine-polymorphic concrete dynamic-SID
  composition using `dynHybridSimWord` and `dynUniformHopEnv`.
* `Cslib.Crypto.Protocols.UC.composeDyn_concreteWitness_runtime`,
  `Cslib.Crypto.Protocols.UC.composeDyn_concreteEmulates_runtime`,
  `Cslib.Crypto.Protocols.UC.composeDyn_concreteWitness_runtime_of_uniform`,
  `Cslib.Crypto.Protocols.UC.composeDyn_concreteEmulates_runtime_of_uniform`: `RuntimeBudget`
  concrete dynamic-SID composition from `ucWithinCalls` or uniform statistical single-session
  bounds, with strict-PPT `compSim (dynHybridSimWord S) A`.
* `Cslib.Crypto.Protocols.UC.composeDyn_dummyWitness`,
  `Cslib.Crypto.Protocols.UC.composeDyn_witness`,
  `Cslib.Crypto.Protocols.UC.composeDyn_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.composeDyn_emulatesOn_of_uniform`: asymptotic strict-PPT dynamic-SID
  composition for `composeDyn` from computational or uniform statistical single-session security.
* `Cslib.Crypto.Protocols.UC.emulatesOn_composeDynWord_iff`,
  `Cslib.Crypto.Protocols.UC.composeDynWord_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.composeDynWord_emulatesOn_of_uniform`: exact `EmulatesOn` transfer and
  composition theorems for the word-state protocol `composeDynWord`.
* `Cslib.Crypto.Protocols.UC.composeDyn_emulatesOn_trans`,
  `Cslib.Crypto.Protocols.UC.composeDynWord_emulatesOn_trans`,
  `Cslib.Crypto.Protocols.UC.composeDyn_emulatesOn_execCut`,
  `Cslib.Crypto.Protocols.UC.composeDynWord_emulatesOn_execCut`: transitive hybrid replacement and
  `Computational.Profile.execCut` target refinement.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 6.1 (Theorem 22 and
  Corollaries 23–24): context for multi-session universal composition; the theorems here are
  original library infrastructure in the pull-based strict-PPT word model.
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: parallel-package hybrid argument.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Pointwise word-state corollary and sampled telescoping identity -/

section Telescoping

variable {SID : Type} [DecidableEq SID] {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}

/-- Pointwise asymptotic computational dynamic-SID composition for `composeDynWord` and
`dynHybridSimWord`, transferred directly from `negligible_advantage_composeDyn_of_isPPT` via
`exec_composeDynWord` and `exec_dynHybridSimWord`. -/
theorem negligible_advantage_composeDynWord_of_isPPT
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID) (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    {z : ℕ → List Bool} {pρ pZ : Polynomial ℕ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq₁ : WordPort NQ₁ NR₁}
    (hρ_q : ρ.PolyBounded pρ) (hZ_q : Z.PolyBounded pZ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (dynOuterNetPort dSID party net subParty nq₁))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπ : π.IsPPT subParty nq₁)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hφS : SSP.Package.IsPPT (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hφSR : SSP.Package.IsReplyBounded (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hsingle : ∀ D : Environment n SubIn SubOut
        (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁),
      D.IsPPT subParty (WordPort.sum subParty nq₁) →
      Negligible (fun κ => advantage π φ (dummyAdversary n _ _) S C D κ (z κ))) :
    Negligible (fun κ =>
      advantage (composeDynWord ρ π) (composeDynWord ρ φ)
        (dummyAdversary n _ _) (dynHybridSimWord S) C Z κ (z κ)) := by
  simpa only [advantage, exec_composeDynWord, exec_dynHybridSimWord] using
    negligible_advantage_composeDyn_of_isPPT dSID C hρ_q hZ_q hparty hsubParty hZ hρ hρR
      hπ hπR hφS hφSR hsingle

/-- **Exact sampled telescoping identity for `dynUniformHopEnv`:** whenever
`absorbDynHybrid C ρ Z κ z` is `b κ`-query-bounded on every auxiliary word `z` in the support of
`(draw κ).eval`, the sampled distinguishing advantage between `composeDyn ρ π` (with
`dummyAdversary`) and `composeDyn ρ φ` (with `dynHybridSim S`) equals `dyadicSize (b κ + 1)` times
the sampled single-session advantage of `dynUniformHopEnv`. -/
theorem advantage_sampled_composeDyn_eq_dyadicSize_mul
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁) (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (b : ℕ → ℕ) (draw : Computational.Sampler) (κ : ℕ)
    (hb : ∀ z ∈ (draw κ).eval.support,
      OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) (b κ)) :
    Game.advantage
        (Computational.sampled (exec (composeDyn ρ π) (dummyAdversary n _ _) C Z) draw κ)
        (Computational.sampled (exec (composeDyn ρ φ) (dynHybridSim S) C Z) draw κ) =
      (Probability.dyadicSize (b κ + 1) : ℝ≥0) *
        Game.advantage
          (Computational.sampled
            (exec π (dummyAdversary n _ _) C (dynUniformHopEnv C ρ π φ S Z b)) draw κ)
          (Computational.sampled
            (exec φ S C (dynUniformHopEnv C ρ π φ S Z b)) draw κ) := by
  let R := corruptRouter C (π κ C)
  let I := execMachine φ S κ C
  let D (z : List Bool) := (SSP.allocMachine SID (b κ) _).link (absorbDynHybrid C ρ Z κ z)
  let fam (k : ℕ) := Game.hybridFamily (fun _ : Fin (b κ + 1) => R) (fun _ => I) k
  let H (k : ℕ) : Game := (draw κ).eval.bind fun z => ((SSP.parFin (fam k)).run (D z)).eval
  have : NeZero (Probability.dyadicSize (b κ + 1)) := ⟨(Probability.dyadicSize_pos _).ne'⟩
  have hreal : Computational.sampled (exec (composeDyn ρ π) (dummyAdversary n _ _) C Z) draw κ =
      H 0 :=
    Probability.PMF.bind_congr_on_support _ _ _ fun z hz => by
      dsimp only [fam]
      rw [Game.hybridFamily_zero, exec_composeDyn_dummy, dynSessionRouter,
        SSP.eval_run_parFinLazy_eq_parFin_alloc _ (b κ) (hb z hz)]
  have hideal : Computational.sampled (exec (composeDyn ρ φ) (dynHybridSim S) C Z) draw κ =
      H (b κ + 1) :=
    Probability.PMF.bind_congr_on_support _ _ _ fun z hz => by
      dsimp only [fam]
      rw [Game.hybridFamily_self]
      exact eval_exec_composeDyn_dynHybridSim_eq_parFin ρ φ S C Z κ z (hb z hz)
  have hmix : ∀ (M : Machine OracleSpec.empty
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
      (shift : ℕ),
      (∀ j : Fin (b κ + 1), Function.update (fam j.val) j M = fam (j.val + shift)) →
      (draw κ).eval.bind (fun z => (M.run (dynUniformHopEnv C ρ π φ S Z b κ z)).eval) =
        (PMF.uniformOfFintype (Fin (Probability.dyadicSize (b κ + 1)))).bind
          (fun i => if i.val < b κ + 1 then H (i.val + shift) else PMF.pure false) := by
    intro M shift hupd
    simp only [eval_run_dynUniformHopEnv_eq, ProbComp.eval_sampleDyadicIndex, PMF.bind_map,
      Function.comp_def]
    pmf_swap with i
    by_cases hi : i.val < b κ + 1
    · simp only [dite_eq_left hi, ite_eq_left hi, H, dynSessionHopEnv, and_self, ite_true,
        SSP.hybridDistinguisher]
      refine congrArg (PMF.bind _) (funext fun z => ?_)
      rw [← Machine.run_comp, SSP.eval_run_hybridReduction_comp]
      exact congrArg (fun f => ((SSP.parFin f).run (D z)).eval) (hupd ⟨i.val, hi⟩)
    · simp only [dite_eq_right hi, ite_eq_right hi, PMF.bind_const]
  have hUR : Computational.sampled
      (exec π (dummyAdversary n _ _) C (dynUniformHopEnv C ρ π φ S Z b)) draw κ =
      (PMF.uniformOfFintype (Fin (Probability.dyadicSize (b κ + 1)))).bind
        (fun i => if i.val < b κ + 1 then H i.val else PMF.pure false) := by
    simp only [Computational.sampled, exec_dummyAdversary]
    simpa only [Nat.add_zero] using hmix R 0 (fun j => Game.update_hybridFamily_real _ _ j)
  have hUI : Computational.sampled
      (exec φ S C (dynUniformHopEnv C ρ π φ S Z b)) draw κ =
      (PMF.uniformOfFintype (Fin (Probability.dyadicSize (b κ + 1)))).bind
        (fun i => if i.val < b κ + 1 then H (i.val + 1) else PMF.pure false) :=
    hmix I 1 (fun j => Game.update_hybridFamily_ideal _ _ j)
  rw [hreal, hideal, hUR, hUI]
  exact Game.advantage_hybrid_average H (b κ + 1) (Probability.dyadicSize (b κ + 1))
    (Probability.lt_dyadicSize _).le

end Telescoping

/-! ### 2. Asymptotic and runtime-budget profiles -/

section Profiles

variable {SID : Type} {encSID : SID ↪ List Bool} {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}

/-- Asymptotic source `Computational.Profile` for strict-PPT dynamic-SID composition: adversaries
are `SteadyAdversaryAdmissible` (on `dynOuterNetPort`) and polynomially call-bounded; testers carry
`Computational.AdversaryCap` and are polynomially call-bounded. -/
@[expose] noncomputable def dynComposeSource (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₁ : WordPort NQ₁ NR₁)
    (control : WordPort AdvQ AdvR) :
    Computational.Profile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR where
  network := dynOuterNetPort dSID party net subParty nq₁
  adversary A :=
    SteadyAdversaryAdmissible (dynOuterNetPort dSID party net subParty nq₁) control A ∧
      ∃ pA, A.PolyBounded pA
  tester A C Z :=
    Computational.AdversaryCap party (dynOuterNetPort dSID party net subParty nq₁) control A C Z ∧
      ∃ pZ, Z.PolyBounded pZ

/-- Asymptotic target `Computational.Profile` for strict-PPT dynamic-SID composition: strict-PPT
simulators on `dynOuterNetPort`, preserving `Computational.AdversaryCap` and tester `PolyBounded`
(without `Computational.ProtocolCap`; see `composeDyn_emulatesOn_execCut` for `Profile.execCut`
refinement when `ρ` and `φ` are globally reply-bounded). -/
@[expose] noncomputable def dynComposeTarget (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₂ : WordPort NQ₂ NR₂)
    (control : WordPort AdvQ AdvR) :
    Computational.Profile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR :=
  ((Computational.Profile.all (dynOuterNetPort dSID party net subParty nq₂)).withAdversaryCap
    party control).andTester (fun _ _ Z => ∃ pZ, Z.PolyBounded pZ)

/-- `RuntimeBudget`-indexed concrete source profile for dynamic-SID composition at a fixed
adversary call-budget schedule `qA` and outer execution reply-cap floor `minCap`. -/
@[expose] noncomputable def dynComposeRuntimeSource (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₁ : WordPort NQ₁ NR₁)
    (control : WordPort AdvQ AdvR) (qA minCap : ℕ → ℕ) :
    Computational.ConcreteProfile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime party control
    { network := dynOuterNetPort dSID party net subParty nq₁
      adversary := fun A =>
        SteadyAdversaryAdmissible (dynOuterNetPort dSID party net subParty nq₁) control A ∧
          ∀ κ C, (A κ C).IsBounded (qA κ)
      tester := fun _ _ _ => True }
    minCap

/-- `RuntimeBudget`-indexed concrete target profile for dynamic-SID composition admitting every
strict-PPT simulator on `dynOuterNetPort` above reply-cap floor `minCap`. -/
@[expose] noncomputable def dynComposeRuntimeTarget (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₂ : WordPort NQ₂ NR₂)
    (control : WordPort AdvQ AdvR) (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime party control
    (Computational.Profile.all (dynOuterNetPort dSID party net subParty nq₂)) minCap

/-- `dummyAdversary` is unconditionally eligible in `dynComposeSource` at control port
`dynOuterNetPort`. -/
theorem dynComposeSource_eligible_dummy (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₁ : WordPort NQ₁ NR₁) :
    let outer := dynOuterNetPort dSID party net subParty nq₁
    (dynComposeSource dSID party net subParty nq₁ outer).Eligible outer (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _,
    1, dummyAdversary_polyBounded n _ _⟩

/-- Every strict-PPT, polynomially call-bounded environment is admitted by `dynComposeSource`
against `dummyAdversary` for every static corruption set `C`. -/
theorem dynComposeSource_tests_dummy (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₁ : WordPort NQ₁ NR₁)
    (C : Finset (Fin n))
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    {pZ : Polynomial ℕ}
    (hZ : Z.IsPPT party (dynOuterNetPort dSID party net subParty nq₁))
    (hZ_q : Z.PolyBounded pZ) :
    let outer := dynOuterNetPort dSID party net subParty nq₁
    (dynComposeSource dSID party net subParty nq₁ outer).Tests party outer
      (dummyAdversary n _ _) C Z :=
  ⟨hZ, Computational.ReplyCap.of_global Z C
      ((Machine.isReplyBounded_id
        (WordInterface.net (dynOuterNetPort dSID party net subParty nq₁))).liftRight
        (iL := WordInterface.net party)),
    pZ, hZ_q⟩

end Profiles

/-! ### 3. Concrete dynamic-SID composition (`ConcreteWitness` / `ConcreteEmulates`) -/

section Concrete

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
  {nq₁ : WordPort NQ₁ NR₁} {nq₂ : WordPort NQ₂ NR₂} {control : WordPort AdvQ AdvR}
  {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
  {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
  {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
    (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}

/-- Machine-polymorphic concrete dynamic-SID composition witness (mirroring
`Computational.concreteOneChildWitness`): lifts a designated single-session dummy witness
`(S, Φ_child, ε_child)` to `composeDyn ρ π` vs `composeDyn ρ φ` with simulator
`compSim (dynHybridSimWord S) A` and error
`fun κ r => (dyadicSize (b κ r + 1) : ℝ≥0) * ε_child κ (Φ_absorb κ r)`. -/
theorem composeDyn_concreteWitness {Res₁ Res₂ ResChild₁ ResChild₂ : Type*}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁) (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    {p : Computational.ConcreteProfile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR Res₁}
    {t : Computational.ConcreteProfile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR Res₂}
    {px : Computational.ConcreteProfile n SubIn SubOut NQ₁ NR₁
      (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) ResChild₁}
    {pf : Computational.ConcreteProfile n SubIn SubOut NQ₂ NR₂
      (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) ResChild₂}
    {Φ_child : ℕ → ResChild₁ → ResChild₂} {ε_child : ℕ → ResChild₁ → ℝ≥0}
    (child : Computational.ConcreteWitness px pf π φ (dummyAdversary n _ _) S Φ_child ε_child)
    (A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    (b : ℕ → Res₁ → ℕ) (Φ_absorb : ℕ → Res₁ → ResChild₁) (Φ_out : ℕ → Res₁ → Res₂)
    (hsim : t.adversary (compSim (dynHybridSimWord S) A))
    (hb : ∀ κ r C Z draw, p.tester κ r A C Z draw →
      ∀ z ∈ (draw κ).eval.support,
        OracleComp.IsQueryBounded (absorbDynHybrid C ρ (absorbAdversary C A Z) κ z) (b κ r))
    (habsorb : ∀ κ r C Z draw, p.tester κ r A C Z draw →
      px.tester κ (Φ_absorb κ r) (dummyAdversary n _ _) C
        (dynUniformHopEnv C ρ π φ S (absorbAdversary C A Z) (fun κ' => b κ' r)) draw)
    (hcarry : ∀ κ r C Z draw, p.tester κ r A C Z draw →
      pf.tester κ (Φ_child κ (Φ_absorb κ r)) S C
        (dynUniformHopEnv C ρ π φ S (absorbAdversary C A Z) (fun κ' => b κ' r)) draw →
      t.tester κ (Φ_out κ r) (compSim (dynHybridSimWord S) A) C Z draw) :
    Computational.ConcreteWitness p t (composeDyn ρ π) (composeDyn ρ φ)
      A (compSim (dynHybridSimWord S) A) Φ_out
      (fun κ r => (Probability.dyadicSize (b κ r + 1) : ℝ≥0) * ε_child κ (Φ_absorb κ r)) := by
  refine ⟨hsim, fun κ r C Z draw h =>
      hcarry κ r C Z draw h (child.carry κ (Φ_absorb κ r) C _ draw (habsorb κ r C Z draw h)),
    fun κ r C Z draw h => ?_⟩
  have hL : Computational.sampled (exec (composeDyn ρ π) A C Z) draw κ =
      Computational.sampled
        (exec (composeDyn ρ π) (dummyAdversary n _ _) C (absorbAdversary C A Z)) draw κ :=
    congrArg (PMF.bind _) (funext fun z => by rw [exec_eq_exec_dummy])
  have hR : Computational.sampled (exec (composeDyn ρ φ) (compSim (dynHybridSimWord S) A) C Z)
      draw κ =
      Computational.sampled
        (exec (composeDyn ρ φ) (dynHybridSim S) C (absorbAdversary C A Z)) draw κ := by
    simp only [Computational.sampled, exec_compSim, exec_dynHybridSimWord]
  rw [hL, hR, advantage_sampled_composeDyn_eq_dyadicSize_mul ρ π φ S C (absorbAdversary C A Z)
    (fun κ' => b κ' r) draw κ (hb κ r C Z draw h)]
  exact mul_le_mul_of_nonneg_left
    (child.bound κ (Φ_absorb κ r) C _ draw (habsorb κ r C Z draw h)) zero_le

/-- Machine-polymorphic concrete dynamic-SID emulation lifting a single-session dummy witness
`(S, Φ_child, ε_child)` to `Computational.ConcreteEmulates` for `composeDyn ρ π` vs
`composeDyn ρ φ` across all `p`-admitted adversaries. -/
theorem composeDyn_concreteEmulates {Res₁ Res₂ ResChild₁ ResChild₂ : Type*}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁) (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    {p : Computational.ConcreteProfile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR Res₁}
    {t : Computational.ConcreteProfile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR Res₂}
    {px : Computational.ConcreteProfile n SubIn SubOut NQ₁ NR₁
      (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) ResChild₁}
    {pf : Computational.ConcreteProfile n SubIn SubOut NQ₂ NR₂
      (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) ResChild₂}
    {Φ_child : ℕ → ResChild₁ → ResChild₂} {ε_child : ℕ → ResChild₁ → ℝ≥0}
    (child : Computational.ConcreteWitness px pf π φ (dummyAdversary n _ _) S Φ_child ε_child)
    (b : ℕ → Res₁ → ℕ) (Φ_absorb : ℕ → Res₁ → ResChild₁) (Φ_out : ℕ → Res₁ → Res₂)
    (hsim : ∀ A, p.adversary A → t.adversary (compSim (dynHybridSimWord S) A))
    (hb : ∀ A, p.adversary A → ∀ κ r C Z draw, p.tester κ r A C Z draw →
      ∀ z ∈ (draw κ).eval.support,
        OracleComp.IsQueryBounded (absorbDynHybrid C ρ (absorbAdversary C A Z) κ z) (b κ r))
    (habsorb : ∀ A, p.adversary A → ∀ κ r C Z draw, p.tester κ r A C Z draw →
      px.tester κ (Φ_absorb κ r) (dummyAdversary n _ _) C
        (dynUniformHopEnv C ρ π φ S (absorbAdversary C A Z) (fun κ' => b κ' r)) draw)
    (hcarry : ∀ A, p.adversary A → ∀ κ r C Z draw, p.tester κ r A C Z draw →
      pf.tester κ (Φ_child κ (Φ_absorb κ r)) S C
        (dynUniformHopEnv C ρ π φ S (absorbAdversary C A Z) (fun κ' => b κ' r)) draw →
      t.tester κ (Φ_out κ r) (compSim (dynHybridSimWord S) A) C Z draw) :
    Computational.ConcreteEmulates p t (composeDyn ρ π) (composeDyn ρ φ) Φ_out
      (fun κ r => (Probability.dyadicSize (b κ r + 1) : ℝ≥0) * ε_child κ (Φ_absorb κ r)) :=
  fun A hA => ⟨compSim (dynHybridSimWord S) A,
    composeDyn_concreteWitness ρ π φ S child A b Φ_absorb Φ_out
      (hsim A hA) (hb A hA) (habsorb A hA) (hcarry A hA)⟩

private theorem advantage_composeDyn_le_of_uniform
    {ε : ℕ → ℝ≥0}
    (hstat : ∀ C D κ z, advantage π φ (dummyAdversary n _ _) S C D κ z ≤ ε κ)
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ b : ℕ) (z : List Bool)
    (hb : OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) b) :
    advantage (composeDyn ρ π) (composeDyn ρ φ) (dummyAdversary n _ _) (dynHybridSim S) C Z κ z ≤
      ((b + 1 : ℕ) : ℝ≥0) * ε κ := by
  refine (advantage_composeDyn_le_sum ρ π φ S C Z κ z hb).trans ?_
  calc ∑ j : Fin (b + 1),
        advantage π φ (dummyAdversary n _ _) S C (dynSessionHopEnv C ρ π φ S Z κ z b j) κ z
      ≤ ∑ _j : Fin (b + 1), ε κ := Finset.sum_le_sum fun _ _ => hstat C _ κ z
    _ = ((b + 1 : ℕ) : ℝ≥0) * ε κ := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem concreteWitness_runtime_of_ind
    (dSID : Decoder encSID)
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    {qA minCap₁ minCap₂ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hA : SteadyAdversaryAdmissible (dynOuterNetPort dSID party net subParty nq₁) control A)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hInd : Game.IndistinguishableWithin (ucGame (composeDyn ρ π) A)
      (ucGame (composeDyn ρ φ) (compSim (dynHybridSim S) A)) ucWithinCalls ε)
    (hbdReal : ∀ κ C, Computational.ExecReplyBoundedOn party control
      (composeDyn ρ π) A κ C (minCap₁ κ))
    (hbdIdeal : ∀ κ C, Computational.ExecReplyBoundedOn party control
      (composeDyn ρ φ) (compSim (dynHybridSimWord S) A) κ C (minCap₁ κ)) :
    Computational.ConcreteWitness
      (dynComposeRuntimeSource dSID party net subParty nq₁ control qA minCap₁)
      (dynComposeRuntimeTarget dSID party net subParty nq₂ control minCap₂)
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A)
      (fun _ b => b) (fun κ b => ε κ (2 * b.env.steps)) := by
  have hIndW : Game.IndistinguishableWithin (ucGame (composeDyn ρ π) A)
      (ucGame (composeDyn ρ φ) (compSim (dynHybridSimWord S) A)) ucWithinCalls ε := by
    intro κ qZ test htest
    simpa only [ucGame, exec_compSim_dynHybridSimWord] using hInd κ qZ test htest
  exact Computational.ConcreteWitness.of_ucWithinCalls_runtime hIndW
    ⟨isPPT_compSim_dynHybridSimWord dSID party net hS hSR hA, trivial⟩
    (fun κ _ _ _ _ _ hcap _ => ⟨trivial, (hmin κ).trans hcap⟩)
    (fun κ C _ _ => hbdReal κ C) (fun κ C _ _ => hbdIdeal κ C)

/-- `RuntimeBudget` concrete dynamic-SID composition witness from a call-bounded `ucWithinCalls`
single-session dummy bound, certifying strict PPT of `compSim (dynHybridSimWord S) A`. -/
theorem composeDyn_concreteWitness_runtime
    (dSID : Decoder encSID)
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    {qρ qπ qφ qS qA minCap₁ minCap₂ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hπ : ∀ κ C, (π κ C).IsBounded (qπ κ))
    (hφ : ∀ κ C, (φ κ C).IsBounded (qφ κ)) (hS_q : ∀ κ C, (S κ C).IsBounded (qS κ))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hA : (dynComposeRuntimeSource dSID party net subParty nq₁ control qA minCap₁).adversary A)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hsingle : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε)
    (hbdReal : ∀ κ C, Computational.ExecReplyBoundedOn party control
      (composeDyn ρ π) A κ C (minCap₁ κ))
    (hbdIdeal : ∀ κ C, Computational.ExecReplyBoundedOn party control
      (composeDyn ρ φ) (compSim (dynHybridSimWord S) A) κ C (minCap₁ κ)) :
    Computational.ConcreteWitness
      (dynComposeRuntimeSource dSID party net subParty nq₁ control qA minCap₁)
      (dynComposeRuntimeTarget dSID party net subParty nq₂ control minCap₂)
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A)
      (fun _ b => b)
      (fun κ b =>
        let r := ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ)
        ((r + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound r (qπ κ) (qφ κ) (qS κ))) :=
  concreteWitness_runtime_of_ind dSID hS hSR hA.2.1 hmin
    (indistinguishableWithin_composeDyn A hρ hπ hφ hS_q hA.2.2 hsingle) hbdReal hbdIdeal

/-- `RuntimeBudget` concrete dynamic-SID emulation from a call-bounded `ucWithinCalls`
single-session dummy bound, with strict-PPT simulators `compSim (dynHybridSimWord S) A`. -/
theorem composeDyn_concreteEmulates_runtime
    (dSID : Decoder encSID)
    {qρ qπ qφ qS qA minCap₁ minCap₂ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hπ : ∀ κ C, (π κ C).IsBounded (qπ κ))
    (hφ : ∀ κ C, (φ κ C).IsBounded (qφ κ)) (hS_q : ∀ κ C, (S κ C).IsBounded (qS κ))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hsingle : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε)
    (hbdReal : ∀ A,
      (dynComposeRuntimeSource dSID party net subParty nq₁ control qA minCap₁).adversary A →
      ∀ κ C, Computational.ExecReplyBoundedOn party control (composeDyn ρ π) A κ C (minCap₁ κ))
    (hbdIdeal : ∀ A,
      (dynComposeRuntimeSource dSID party net subParty nq₁ control qA minCap₁).adversary A →
      ∀ κ C, Computational.ExecReplyBoundedOn party control
        (composeDyn ρ φ) (compSim (dynHybridSimWord S) A) κ C (minCap₁ κ)) :
    Computational.ConcreteEmulates
      (dynComposeRuntimeSource dSID party net subParty nq₁ control qA minCap₁)
      (dynComposeRuntimeTarget dSID party net subParty nq₂ control minCap₂)
      (composeDyn ρ π) (composeDyn ρ φ) (fun _ b => b)
      (fun κ b =>
        let r := ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ)
        ((r + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound r (qπ κ) (qφ κ) (qS κ))) :=
  fun A hA => ⟨compSim (dynHybridSimWord S) A,
    composeDyn_concreteWitness_runtime dSID hρ hπ hφ hS_q hS hSR hA hmin hsingle
      (hbdReal A hA) (hbdIdeal A hA)⟩

/-- `RuntimeBudget` concrete dynamic-SID composition witness from an unconditional (uniform
statistical) single-session advantage bound `ε κ`, needing no call-budget schedules on `π`, `φ`, or
`S`. -/
theorem composeDyn_concreteWitness_runtime_of_uniform
    (dSID : Decoder encSID)
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    {qρ qA minCap₁ minCap₂ : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hA : (dynComposeRuntimeSource dSID party net subParty nq₁ control qA minCap₁).adversary A)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hstat : ∀ C D κ z, advantage π φ (dummyAdversary n _ _) S C D κ z ≤ ε κ)
    (hbdReal : ∀ κ C, Computational.ExecReplyBoundedOn party control
      (composeDyn ρ π) A κ C (minCap₁ κ))
    (hbdIdeal : ∀ κ C, Computational.ExecReplyBoundedOn party control
      (composeDyn ρ φ) (compSim (dynHybridSimWord S) A) κ C (minCap₁ κ)) :
    Computational.ConcreteWitness
      (dynComposeRuntimeSource dSID party net subParty nq₁ control qA minCap₁)
      (dynComposeRuntimeTarget dSID party net subParty nq₂ control minCap₂)
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A)
      (fun _ b => b)
      (fun κ b =>
        ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ) + 1 : ℕ) : ℝ≥0) * ε κ) := by
  have hDum : Game.IndistinguishableWithin (ucDummyGame (composeDyn ρ π))
      (ucGame (composeDyn ρ φ) (dynHybridSim S)) ucWithinCalls
      (fun κ qZ => ((ucAbsorbBound qZ (qρ κ) + 1 : ℕ) : ℝ≥0) * ε κ) := fun κ qZ test hZ =>
    advantage_composeDyn_le_of_uniform hstat test.corrupted test.env κ
      (ucAbsorbBound qZ (qρ κ)) test.aux
      (isQueryBounded_absorbDynHybrid_concrete test.corrupted (hρ κ test.corrupted) hZ)
  exact concreteWitness_runtime_of_ind dSID hS hSR hA.2.1 hmin
    (compSim_indistinguishableWithin_of_dummy hDum A hA.2.2) hbdReal hbdIdeal

/-- `RuntimeBudget` concrete dynamic-SID emulation from an unconditional (uniform statistical)
single-session advantage bound `ε κ`, needing no call-budget schedules on `π`, `φ`, or `S`. -/
theorem composeDyn_concreteEmulates_runtime_of_uniform
    (dSID : Decoder encSID)
    {qρ qA minCap₁ minCap₂ : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hstat : ∀ C D κ z, advantage π φ (dummyAdversary n _ _) S C D κ z ≤ ε κ)
    (hbdReal : ∀ A,
      (dynComposeRuntimeSource dSID party net subParty nq₁ control qA minCap₁).adversary A →
      ∀ κ C, Computational.ExecReplyBoundedOn party control (composeDyn ρ π) A κ C (minCap₁ κ))
    (hbdIdeal : ∀ A,
      (dynComposeRuntimeSource dSID party net subParty nq₁ control qA minCap₁).adversary A →
      ∀ κ C, Computational.ExecReplyBoundedOn party control
        (composeDyn ρ φ) (compSim (dynHybridSimWord S) A) κ C (minCap₁ κ)) :
    Computational.ConcreteEmulates
      (dynComposeRuntimeSource dSID party net subParty nq₁ control qA minCap₁)
      (dynComposeRuntimeTarget dSID party net subParty nq₂ control minCap₂)
      (composeDyn ρ π) (composeDyn ρ φ) (fun _ b => b)
      (fun κ b =>
        ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ) + 1 : ℕ) : ℝ≥0) * ε κ) :=
  fun A hA => ⟨compSim (dynHybridSimWord S) A,
    composeDyn_concreteWitness_runtime_of_uniform dSID hρ hS hSR hA hmin hstat
      (hbdReal A hA) (hbdIdeal A hA)⟩

end Concrete

/-! ### 4. Asymptotic strict-PPT dynamic-SID composition (`Witness` / `EmulatesOn`) -/

section Asymptotic

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
  {nq₁ : WordPort NQ₁ NR₁} {nq₂ : WordPort NQ₂ NR₂} {control : WordPort AdvQ AdvR}
  {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
  {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
  {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
    (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}

private theorem lift_dummyWitness_dyn
    (dSID : Decoder encSID)
    {X : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁)}
    {F : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂)}
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hdum : Computational.Witness party (dynOuterNetPort dSID party net subParty nq₁)
      (dynComposeSource dSID party net subParty nq₁
        (dynOuterNetPort dSID party net subParty nq₁))
      (dynComposeTarget dSID party net subParty nq₂
        (dynOuterNetPort dSID party net subParty nq₁))
      X F (dummyAdversary n _ _) (dynHybridSimWord S))
    (hA : (dynComposeSource dSID party net subParty nq₁ control).Eligible control A) :
    Computational.Witness party control
      (dynComposeSource dSID party net subParty nq₁ control)
      (dynComposeTarget dSID party net subParty nq₂ control)
      X F A (compSim (dynHybridSimWord S) A) := by
  rcases hA with ⟨hAppt, hAsteady, pA, hAq⟩
  refine hdum.of_dummy
    ⟨isPPT_compSim_dynHybridSimWord dSID party net hS hSR hAsteady, trivial⟩
    (fun C Z ⟨hZ, hcapA, pZ, hZq⟩ =>
      dynComposeSource_tests_dummy dSID party net subParty nq₁ C
        (hZ.absorbAdversary_of_reachable hAppt C hcapA)
        (absorbAdversary_polyBounded C hAq hZq))
    (fun C Z ⟨hZ, hcapA, hpZ⟩ _ =>
      ⟨hZ, ⟨trivial, Computational.adversaryCap_compSim (hSR.dynHybridSimWord dSID party net)
        hcapA⟩, hpZ⟩)

/-- Designated strict-PPT dummy-adversary `Computational.Witness` for `composeDyn ρ π` emulating
`composeDyn ρ φ` via `dynHybridSimWord S`, combining `Environment.IsPPT.dynUniformHopEnv`,
`advantage_sampled_composeDyn_eq_dyadicSize_mul`, `Adversary.IsPPT.dynHybridSimWord`, and
`Machine.IsReplyBounded.dynHybridSimWord`. -/
theorem composeDyn_dummyWitness (dSID : Decoder encSID)
    {pρ : Polynomial ℕ} (hρ_q : ρ.PolyBounded pρ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπ : π.IsPPT subParty nq₁)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hφS : ∀ C, SSP.Package.IsPPT (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hφSR : ∀ C, SSP.Package.IsReplyBounded (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hsingle : ∀ C (D : Environment n SubIn SubOut
        (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)),
      D.IsPPT subParty (WordPort.sum subParty nq₁) →
      Computational.Close (exec π (dummyAdversary n _ _) C D) (exec φ S C D)) :
    let outer₁ := dynOuterNetPort dSID party net subParty nq₁
    Computational.Witness party outer₁
      (dynComposeSource dSID party net subParty nq₁ outer₁)
      (dynComposeTarget dSID party net subParty nq₂ outer₁)
      (composeDyn ρ π) (composeDyn ρ φ) (dummyAdversary n _ _) (dynHybridSimWord S) := by
  refine ⟨⟨hS.dynHybridSimWord dSID party net, trivial⟩,
    fun C Z ⟨hZ, _, hpZ⟩ =>
      ⟨hZ, ⟨trivial, Computational.ReplyCap.of_global Z C
        ((hSR.dynHybridSimWord dSID party net).liftRight (iL := WordInterface.net party))⟩, hpZ⟩,
    fun C Z ⟨hZ, _, pZ, hZ_q⟩ draw hdraw => ?_⟩
  let b : ℕ → ℕ := fun κ => (absorbPoly pZ pρ).eval κ
  have hb : ComputableInPolyTime b encUnary encUnary :=
    ComputableInPolyTime.unary_eval (absorbPoly pZ pρ)
  have hneg := hsingle C _
    (hZ.dynUniformHopEnv dSID C hb hparty hsubParty hρ hρR hπ hπR (hφS C) (hφSR C)) draw hdraw
  negligible using fun κ => by
    simp only [Computational.sampled, exec_dynHybridSimWord]
    exact le_of_eq (advantage_sampled_composeDyn_eq_dyadicSize_mul ρ π φ S C Z b draw κ
      fun z _ => absorbDynHybrid_polyBounded C hρ_q hZ_q κ z)

/-- Designated strict-PPT general-adversary `Computational.Witness` for `composeDyn ρ π` emulating
`composeDyn ρ φ` via `compSim (dynHybridSimWord S) A`. -/
theorem composeDyn_witness (dSID : Decoder encSID)
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    {pρ : Polynomial ℕ} (hρ_q : ρ.PolyBounded pρ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπ : π.IsPPT subParty nq₁)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hφS : ∀ C, SSP.Package.IsPPT (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hφSR : ∀ C, SSP.Package.IsReplyBounded (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hsingle : ∀ C (D : Environment n SubIn SubOut
        (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)),
      D.IsPPT subParty (WordPort.sum subParty nq₁) →
      Computational.Close (exec π (dummyAdversary n _ _) C D) (exec φ S C D))
    (hA : (dynComposeSource dSID party net subParty nq₁ control).Eligible control A) :
    Computational.Witness party control
      (dynComposeSource dSID party net subParty nq₁ control)
      (dynComposeTarget dSID party net subParty nq₂ control)
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A) :=
  lift_dummyWitness_dyn dSID hS hSR
    (composeDyn_dummyWitness dSID hρ_q hparty hsubParty hρ hρR hπ hπR hS hSR hφS hφSR hsingle) hA

/-- **End-to-end strict-PPT dynamic-SID composition (`Computational.EmulatesOn`):** in the
pull-based, fixed-party, depth-1 dynamic-SID, static-corruption, uniform strict-PPT word model,
if `π` is computationally indistinguishable from `(φ, S)` against every strict-PPT single-session
environment (with `S` strict PPT and reply-bounded), then `composeDyn ρ π` emulates
`composeDyn ρ φ` from `dynComposeSource` to `dynComposeTarget`. -/
theorem composeDyn_emulatesOn (dSID : Decoder encSID)
    (control : WordPort AdvQ AdvR)
    {pρ : Polynomial ℕ} (hρ_q : ρ.PolyBounded pρ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπ : π.IsPPT subParty nq₁)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hφS : ∀ C, SSP.Package.IsPPT (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hφSR : ∀ C, SSP.Package.IsReplyBounded (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hsingle : ∀ C (D : Environment n SubIn SubOut
        (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)),
      D.IsPPT subParty (WordPort.sum subParty nq₁) →
      Computational.Close (exec π (dummyAdversary n _ _) C D) (exec φ S C D)) :
    Computational.EmulatesOn party control
      (dynComposeSource dSID party net subParty nq₁ control)
      (dynComposeTarget dSID party net subParty nq₂ control)
      (composeDyn ρ π) (composeDyn ρ φ) :=
  fun A hA => ⟨compSim (dynHybridSimWord S) A,
    composeDyn_witness dSID hρ_q hparty hsubParty hρ hρR hπ hπR hS hSR hφS hφSR hsingle hA⟩

/-- **Uniform-statistical strict-PPT dynamic-SID composition (`Computational.EmulatesOn`):** when
`(π, φ, S)` satisfies an unconditional negligible single-session advantage bound `ε κ` (with `S`
strict PPT and reply-bounded and `ρ` polynomially call-bounded), `composeDyn ρ π` emulates
`composeDyn ρ φ` from `dynComposeSource` to `dynComposeTarget` without requiring `π`/`φ`/`S` call
bounds or a global `IsReplyBounded` certificate on `execMachine φ S · C`. -/
theorem composeDyn_emulatesOn_of_uniform (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (control : WordPort AdvQ AdvR)
    {pρ : Polynomial ℕ} {ε : ℕ → ℝ≥0}
    (hρ_q : ρ.PolyBounded pρ) (hε : Negligible ε)
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hstat : ∀ C D κ z, advantage π φ (dummyAdversary n _ _) S C D κ z ≤ ε κ) :
    Computational.EmulatesOn party control
      (dynComposeSource dSID party net subParty nq₁ control)
      (dynComposeTarget dSID party net subParty nq₂ control)
      (composeDyn ρ π) (composeDyn ρ φ) := by
  let outer₁ := dynOuterNetPort dSID party net subParty nq₁
  have hdum : Computational.Witness party outer₁
      (dynComposeSource dSID party net subParty nq₁ outer₁)
      (dynComposeTarget dSID party net subParty nq₂ outer₁)
      (composeDyn ρ π) (composeDyn ρ φ) (dummyAdversary n _ _) (dynHybridSimWord S) := by
    refine ⟨⟨hS.dynHybridSimWord dSID party net, trivial⟩,
      fun C Z ⟨hZ, _, hpZ⟩ =>
        ⟨hZ, ⟨trivial, Computational.ReplyCap.of_global Z C
          ((hSR.dynHybridSimWord dSID party net).liftRight (iL := WordInterface.net party))⟩, hpZ⟩,
      fun C Z ⟨_, _, pZ, hZ_q⟩ draw _ => ?_⟩
    have hpoly : PolynomiallyBounded (fun κ => (absorbPoly pZ pρ).eval κ + 1) := by fun_prop
    have hneg : Negligible (fun κ => (((absorbPoly pZ pρ).eval κ + 1 : ℕ) : ℝ≥0) * ε κ) :=
      hε.polynomiallyBounded_mul hpoly
    negligible using fun κ => by
      refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => ?_
      rw [exec_dynHybridSimWord]
      exact advantage_composeDyn_le_of_uniform hstat C Z κ ((absorbPoly pZ pρ).eval κ) z
        (absorbDynHybrid_polyBounded C hρ_q hZ_q κ z)
  exact fun A hA => ⟨compSim (dynHybridSimWord S) A, lift_dummyWitness_dyn dSID hS hSR hdum hA⟩

private theorem emulatesOn_congr_exec {N₁ R₁ N₂ R₂ : Type}
    {p : Computational.Profile n In Out N₁ R₁ AdvQ AdvR}
    {t : Computational.Profile n In Out N₂ R₂ AdvQ AdvR}
    {X₁ X₂ : Protocol n In Out N₁ R₁} {F₁ F₂ : Protocol n In Out N₂ R₂}
    (hX : ∀ (A : ExecAdversary n In Out N₁ R₁ AdvQ AdvR) C
      (Z : Environment n In Out AdvQ AdvR) κ z, exec X₁ A C Z κ z = exec X₂ A C Z κ z)
    (hF : ∀ (S : ExecAdversary n In Out N₂ R₂ AdvQ AdvR) C
      (Z : Environment n In Out AdvQ AdvR) κ z, exec F₁ S C Z κ z = exec F₂ S C Z κ z) :
    Computational.EmulatesOn party control p t X₁ F₁ ↔
      Computational.EmulatesOn party control p t X₂ F₂ := by
  have hX' : ∀ (A : ExecAdversary n In Out N₁ R₁ AdvQ AdvR) C
      (Z : Environment n In Out AdvQ AdvR), exec X₁ A C Z = exec X₂ A C Z := fun A C Z =>
    funext fun κ => funext fun z => hX A C Z κ z
  have hF' : ∀ (S : ExecAdversary n In Out N₂ R₂ AdvQ AdvR) C
      (Z : Environment n In Out AdvQ AdvR), exec F₁ S C Z = exec F₂ S C Z := fun S C Z =>
    funext fun κ => funext fun z => hF S C Z κ z
  constructor <;> intro h A hA <;> obtain ⟨S, w⟩ := h A hA
  · exact ⟨S, w.eligible, w.carry, fun C Z hz => by rw [← hX', ← hF']; exact w.close C Z hz⟩
  · exact ⟨S, w.eligible, w.carry, fun C Z hz => by rw [hX', hF']; exact w.close C Z hz⟩

/-- Exact `Computational.EmulatesOn` equivalence between `composeDynWord` and `composeDyn` on any
fixed profile pair `(p, t)`. -/
theorem emulatesOn_composeDynWord_iff
    {p : Computational.Profile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)) (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    {t : Computational.Profile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)) (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁) (φ : Protocol n SubIn SubOut NQ₂ NR₂) :
    Computational.EmulatesOn party control p t (composeDynWord ρ π) (composeDynWord ρ φ) ↔
      Computational.EmulatesOn party control p t (composeDyn ρ π) (composeDyn ρ φ) :=
  emulatesOn_congr_exec (exec_composeDynWord ρ π) (exec_composeDynWord ρ φ)

/-- Word-state strict-PPT dynamic-SID composition (`Computational.EmulatesOn`) for
`composeDynWord ρ π` emulating `composeDynWord ρ φ`. -/
theorem composeDynWord_emulatesOn (dSID : Decoder encSID)
    (control : WordPort AdvQ AdvR)
    {pρ : Polynomial ℕ} (hρ_q : ρ.PolyBounded pρ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπ : π.IsPPT subParty nq₁)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hφS : ∀ C, SSP.Package.IsPPT (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hφSR : ∀ C, SSP.Package.IsReplyBounded (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hsingle : ∀ C (D : Environment n SubIn SubOut
        (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)),
      D.IsPPT subParty (WordPort.sum subParty nq₁) →
      Computational.Close (exec π (dummyAdversary n _ _) C D) (exec φ S C D)) :
    Computational.EmulatesOn party control
      (dynComposeSource dSID party net subParty nq₁ control)
      (dynComposeTarget dSID party net subParty nq₂ control)
      (composeDynWord ρ π) (composeDynWord ρ φ) :=
  (emulatesOn_composeDynWord_iff ρ π φ).mpr
    (composeDyn_emulatesOn dSID control hρ_q hparty hsubParty hρ hρR hπ hπR hS hSR hφS hφSR
      hsingle)

/-- Word-state uniform-statistical strict-PPT dynamic-SID composition (`Computational.EmulatesOn`)
for `composeDynWord ρ π` emulating `composeDynWord ρ φ`. -/
theorem composeDynWord_emulatesOn_of_uniform (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (control : WordPort AdvQ AdvR)
    {pρ : Polynomial ℕ} {ε : ℕ → ℝ≥0}
    (hρ_q : ρ.PolyBounded pρ) (hε : Negligible ε)
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hstat : ∀ C D κ z, advantage π φ (dummyAdversary n _ _) S C D κ z ≤ ε κ) :
    Computational.EmulatesOn party control
      (dynComposeSource dSID party net subParty nq₁ control)
      (dynComposeTarget dSID party net subParty nq₂ control)
      (composeDynWord ρ π) (composeDynWord ρ φ) :=
  (emulatesOn_composeDynWord_iff ρ π φ).mpr
    (composeDyn_emulatesOn_of_uniform dSID party net control hρ_q hε hS hSR hstat)

/-- Transitive dynamic-SID hybrid replacement for `composeDyn`: chains `composeDyn_emulatesOn` with
an outer emulation `composeDyn ρ φ` → `G` over `dynComposeTarget`. -/
theorem composeDyn_emulatesOn_trans {GQ GR : Type} (dSID : Decoder encSID)
    {u : Computational.Profile n In Out GQ GR AdvQ AdvR}
    {G : Protocol n In Out GQ GR}
    {pρ : Polynomial ℕ} (hρ_q : ρ.PolyBounded pρ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπ : π.IsPPT subParty nq₁)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hφS : ∀ C, SSP.Package.IsPPT (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hφSR : ∀ C, SSP.Package.IsReplyBounded (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hsingle : ∀ C (D : Environment n SubIn SubOut
        (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)),
      D.IsPPT subParty (WordPort.sum subParty nq₁) →
      Computational.Close (exec π (dummyAdversary n _ _) C D) (exec φ S C D))
    (hρG : Computational.EmulatesOn party control
      (dynComposeTarget dSID party net subParty nq₂ control) u (composeDyn ρ φ) G) :
    Computational.EmulatesOn party control
      (dynComposeSource dSID party net subParty nq₁ control) u (composeDyn ρ π) G :=
  (composeDyn_emulatesOn dSID control hρ_q hparty hsubParty hρ hρR hπ hπR hS hSR hφS hφSR
    hsingle).trans hρG

/-- Transitive dynamic-SID hybrid replacement for the word-state protocol `composeDynWord ρ π`
against any target protocol `G` (including `F.toProtocol`), chaining any emulation into
`composeDyn ρ φ` (computational or uniform-statistical) with `composeDyn ρ φ` → `G`. -/
theorem composeDynWord_emulatesOn_trans {GQ GR : Type}
    {p : Computational.Profile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)) (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    {t : Computational.Profile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)) (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR}
    {u : Computational.Profile n In Out GQ GR AdvQ AdvR}
    {G : Protocol n In Out GQ GR}
    (hstep : Computational.EmulatesOn party control p t (composeDyn ρ π) (composeDyn ρ φ))
    (hρG : Computational.EmulatesOn party control t u (composeDyn ρ φ) G) :
    Computational.EmulatesOn party control p u (composeDynWord ρ π) G :=
  (emulatesOn_congr_exec (exec_composeDynWord ρ π) (fun _ _ _ _ _ => rfl)).mpr (hstep.trans hρG)

omit [DecidableEq SID] in
private theorem emulatesOn_to_execCut {N₁ R₁ : Type} (dSID : Decoder encSID)
    {p : Computational.Profile n In Out N₁ R₁ AdvQ AdvR}
    {X : Protocol n In Out N₁ R₁}
    {F : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂)}
    (hFR : Machine.IsReplyBounded F WordInterface.empty
      (WordInterface.protocol party (WordPort.dynNet dSID net (WordPort.sum subParty nq₂))))
    (h : Computational.EmulatesOn party control p
      (dynComposeTarget dSID party net subParty nq₂ control) X F) :
    Computational.EmulatesOn party control p
      (Computational.Profile.execCut party
        (WordPort.dynNet dSID net (WordPort.sum subParty nq₂)) control F) X F :=
  h.mono (fun _ hA => hA) (fun _ hS => ⟨hS.1, trivial⟩) (fun _ _ _ _ hz => hz)
    (fun _ S _ _ C Z _ ⟨hZ, ⟨_, hcapS⟩, _⟩ =>
      ⟨hZ, hcapS, Computational.ReplyCap.of_global (absorbAdversary C S Z) C hFR.routeCorrupt⟩)

/-- Refine a `dynComposeTarget` emulation into `composeDyn ρ φ` to the execution-capped target
`Computational.Profile.execCut` (`#10521`) when both `ρ` and `φ` are globally reply-bounded. -/
theorem composeDyn_emulatesOn_execCut {N₁ R₁ : Type} (dSID : Decoder encSID)
    {p : Computational.Profile n In Out N₁ R₁ AdvQ AdvR}
    {X : Protocol n In Out N₁ R₁}
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hφR : Machine.IsReplyBounded φ WordInterface.empty (WordInterface.protocol subParty nq₂))
    (h : Computational.EmulatesOn party control p
      (dynComposeTarget dSID party net subParty nq₂ control) X (composeDyn ρ φ)) :
    Computational.EmulatesOn party control p
      (Computational.Profile.execCut party
        (WordPort.dynNet dSID net (WordPort.sum subParty nq₂)) control (composeDyn ρ φ))
      X (composeDyn ρ φ) :=
  emulatesOn_to_execCut dSID (hρR.composeDyn dSID hφR) h

/-- Refine a `dynComposeTarget` emulation into `composeDynWord ρ φ` to the execution-capped target
`Computational.Profile.execCut` (`#10521`) when both `ρ` and `φ` are globally reply-bounded. -/
theorem composeDynWord_emulatesOn_execCut {N₁ R₁ : Type} (dSID : Decoder encSID)
    {p : Computational.Profile n In Out N₁ R₁ AdvQ AdvR}
    {X : Protocol n In Out N₁ R₁}
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hφR : Machine.IsReplyBounded φ WordInterface.empty (WordInterface.protocol subParty nq₂))
    (h : Computational.EmulatesOn party control p
      (dynComposeTarget dSID party net subParty nq₂ control) X (composeDynWord ρ φ)) :
    Computational.EmulatesOn party control p
      (Computational.Profile.execCut party
        (WordPort.dynNet dSID net (WordPort.sum subParty nq₂)) control (composeDynWord ρ φ))
      X (composeDynWord ρ φ) :=
  emulatesOn_to_execCut dSID (hρR.composeDynWord dSID hφR) h

end Asymptotic

end Cslib.Crypto.Protocols.UC
