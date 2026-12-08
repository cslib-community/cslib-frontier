/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Certificates

/-!
# Admissible-Adversary Strict-PPT `Computational.EmulatesOn` for UC Sigma Zero-Knowledge

Lifts `SigmaZK.lean`'s statistical distinguishing bound `advantage_sigmaZK_le` into uniform
strict-PPT `Computational.EmulatesOn` against `SigmaZKAdversaryAdmissible` real adversaries
(quantifier order `∀ A ∃ S ∀ C ∀ Z ∀ draw`, with `S = compSim (sigmaZKSim cfg simComp) A`
independent of `C`; #8377 / #5293).

## Model boundary and scope caveats

Every headline theorem here is a library construction in `cslib-frontier`'s static-corruption,
two-party, single-session, pull-based local-port word model (`UC.Computational` / `UC.PPT`), not
the ITM UC theorem of [CanettiFischlin2001] / [Canetti2020]:

* **Adversary restriction (`SigmaZKAdversaryAdmissible`).** Because `SigmaZK` carriers may be
  unbounded (e.g. `List` carriers under parallel repetition), `sigmaZKSourceProfile` restricts real
  adversaries via `SigmaZKAdversaryAdmissible` (constraining only `A`, excluding stateful
  transcript-storing adversaries and adversaries whose `deliverCommit`/`commit` payload lengths
  depend on untruncated prior replies or stored state; satisfied unconditionally by
  `dummyAdversary`). Testers are unrestricted (`tester _ _ _ := True`) because the distinguishing
  bound `advantage_sigmaZK_le` is statistical and needs no reduction distinguisher.
* **Language-membership target (`fzkMembership`).** `fzkMembership R` checks `∃ w, R w x`
  classically on `corruptProve x` without demanding straight-line witness extraction; Canetti's
  witness-submission $\mathcal{F}_{\mathrm{zk}}$ remains open.
* **Built-in authenticated `0 → 1` channel and `fcomVal` hybrid.** Prover-to-verifier messages
  are authenticated inside `sigmaZKHybrid`, and verifier challenge commitment uses ideal
  `fcomVal 1 E`.
* **Pull-based weak emulation vs. completeness.** `EmulatesOn` does not itself assert liveness;
  honest-run completeness is established separately (`eval_exec_sigmaZKHonestEnv`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigmaZKSourceProfile`,
  `Cslib.Crypto.Protocols.UC.sigmaZKTargetProfile`: real and ideal `Computational.Profile`s.

## Main results

* `Cslib.Crypto.Protocols.UC.sigmaZKSourceProfile_eligible_dummy`: unconditional eligibility of
  `dummyAdversary` under `sigmaZKSourceProfile` (composition entry point).
* `Cslib.Crypto.Protocols.UC.advantage_sigmaZK_sampled_le`: sampled distinguishing advantage bound
  `≤ max (δ κ) (α κ)` for arbitrary `A`, `C`, `Z`, and auxiliary-input sampler `draw`.
* `Cslib.Crypto.Protocols.UC.sigmaZKWitness`, `Cslib.Crypto.Protocols.UC.sigmaZKDummyWitness`,
  `Cslib.Crypto.Protocols.UC.sigmaZK_emulatesOn_admissible`: uniform strict-PPT computational UC
  witnesses and admissible-adversary emulation across all four static corruption sets
  `C : Finset (Fin 2)`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Source and target admissibility profiles -/

section Profiles

variable {W X T E Z : Type}
  {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
  {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}

/-- Real-world `Computational.Profile` for `sigmaZKProtocol` at control port `control`
(#8377 / #5293). Uses `sigmaZKRealNetPort`, restricts adversaries via
`SigmaZKAdversaryAdmissible` (constraining only `A`, satisfied unconditionally by
`dummyAdversary`), and leaves testers unrestricted (`tester _ _ _ := True`). -/
@[expose] def sigmaZKSourceProfile {AdvQ AdvR : Type}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR where
  network := sigmaZKRealNetPort decX decW decT decE decZ
  adversary := SigmaZKAdversaryAdmissible decX decW decT decE decZ control
  tester _ _ _ := True

/-- Ideal-world `Computational.Profile` for `(fzkMembership R).toProtocol` at `zkIdealNetPort`
(#8377 / #5293), imposing no extra profile predicates outside uniform strict PPT. -/
@[expose] def sigmaZKTargetProfile (decX : Decoder encX) (decW : Decoder encW)
    (AdvQ AdvR : Type) :
    Computational.Profile 2 (ZKInput X W) (ZKOutput X)
      (ZKBackdoor X) (Option X) AdvQ AdvR where
  network := zkIdealNetPort decX decW
  adversary _ := True
  tester _ _ _ := True

/-- `dummyAdversary` is unconditionally eligible under `sigmaZKSourceProfile`. -/
theorem sigmaZKSourceProfile_eligible_dummy (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) :
    (sigmaZKSourceProfile decX decW decT decE decZ
        (sigmaZKRealNetPort decX decW decT decE decZ)).Eligible
      (sigmaZKRealNetPort decX decW decT decE decZ)
      (dummyAdversary 2 (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
        (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z))) :=
  ⟨Adversary.isPPT_dummyAdversary 2 _,
    sigmaZKAdversaryAdmissible_dummy decX decW decT decE decZ⟩

/-! ### Sampled advantage bound and headline `Computational.EmulatesOn` theorems -/

/-- Sampled distinguishing advantage between `sigmaZKProtocol cfg` with any adversary `A` and
`(fzkMembership cfg.rel).toProtocol` with `compSim (sigmaZKSim cfg simComp) A` over any
auxiliary-input sampler `draw` is at most `max (δ κ) (α κ)`, across all static corruption sets
`C : Finset (Fin 2)` (#8377, #5293). -/
theorem advantage_sigmaZK_sampled_le {AdvQ AdvR : Type} (cfg : SigmaZKParams W X T E Z)
    [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)} {δ α : ℕ → ℝ≥0}
    (hsec : SigmaZKSecurity cfg simComp δ α)
    (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR)
    (C : Finset (Fin 2)) (env : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
      (Computational.sampled (exec (sigmaZKProtocol cfg) A C env) draw κ)
      (Computational.sampled
        (exec (fzkMembership cfg.rel).toProtocol (compSim (sigmaZKSim cfg simComp) A) C env)
        draw κ) ≤
      max (δ κ) (α κ) := by
  refine Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z => ?_
  rw [exec_eq_exec_dummy (sigmaZKProtocol cfg) A, exec_compSim]
  exact advantage_sigmaZK_le cfg hsec C (absorbAdversary C A env) κ z

/-- For any `SigmaZKAdversaryAdmissible` strict-PPT real adversary `A`, constructs the uniform
strict-PPT `Computational.Witness` pairing `A` with `S = compSim (sigmaZKSim cfg simComp) A`
(independent of `C`, quantifying over all `C`, strict-PPT `Z`, and strict-PPT `draw`).

Library construction (not the cited theorem, which is stated in another model): scoped to
pull-based local ports, uniform strict PPT, language-membership `fzkMembership` (no witness
extraction), built-in authenticated `0 → 1` channel in `sigmaZKHybrid`, ideal `fcomVal 1 E`, and
`SigmaZKAdversaryAdmissible` (#5293, #8377). -/
theorem sigmaZKWitness {AdvQ AdvR : Type} (cfg : SigmaZKParams W X T E Z)
    [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)} {δ α : ℕ → ℝ≥0}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (control : WordPort AdvQ AdvR)
    (hppt : cfg.IsPPT simComp encX encT encE encZ)
    (hsec : SigmaZKSecurity cfg simComp δ α) (hδ : Negligible δ) (hα : Negligible α)
    (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR)
    (hA : (sigmaZKSourceProfile decX decW decT decE decZ control).Eligible control A) :
    Computational.Witness (zkPartyPort decX decW) control
      (sigmaZKSourceProfile decX decW decT decE decZ control)
      (sigmaZKTargetProfile decX decW AdvQ AdvR)
      (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol
      A (compSim (sigmaZKSim cfg simComp) A) :=
  ⟨⟨isPPT_compSim_sigmaZKSim cfg simComp decX decW decT decE decZ hppt hA.2, trivial⟩,
    fun _ _ henv => ⟨henv.1, trivial⟩,
    fun C env _ draw _ =>
      negligible_of_le (hδ.add hα) fun κ =>
        (advantage_sigmaZK_sampled_le cfg hsec A C env draw κ).trans
          (max_le (le_add_right le_rfl) (le_add_left le_rfl))⟩

/-- Direct uniform strict-PPT `Computational.Witness` pairing `dummyAdversary` with
`sigmaZKSim cfg simComp` (no outer forwarding wrapper, independent of `C`, quantifying over every
static corruption set `C`, strict-PPT environment `Z`, and strict-PPT sampler `draw`).

Library construction (not the cited theorem, which is stated in another model): scoped to
pull-based local ports, uniform strict PPT, language-membership `fzkMembership` (no witness
extraction), built-in authenticated `0 → 1` channel, and ideal `fcomVal 1 E` (#5293, #8377). -/
theorem sigmaZKDummyWitness (cfg : SigmaZKParams W X T E Z)
    [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)} {δ α : ℕ → ℝ≥0}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ)
    (hppt : cfg.IsPPT simComp encX encT encE encZ)
    (hsec : SigmaZKSecurity cfg simComp δ α) (hδ : Negligible δ) (hα : Negligible α) :
    Computational.Witness (zkPartyPort decX decW)
      (sigmaZKRealNetPort decX decW decT decE decZ)
      (sigmaZKSourceProfile decX decW decT decE decZ
        (sigmaZKRealNetPort decX decW decT decE decZ))
      (sigmaZKTargetProfile decX decW
        (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
        (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
      (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol
      (dummyAdversary 2 _ _) (sigmaZKSim cfg simComp) :=
  ⟨⟨sigmaZKSim_isPPT cfg simComp decX decW decT decE decZ hppt, trivial⟩,
    fun _ _ henv => ⟨henv.1, trivial⟩,
    fun C env _ draw _ =>
      negligible_of_le (hδ.add hα) fun κ =>
        (Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z =>
          advantage_sigmaZK_le cfg hsec C env κ z).trans
          (max_le (le_add_right le_rfl) (le_add_left le_rfl))⟩

/-- Uniform strict-PPT `Computational.EmulatesOn` of `(fzkMembership cfg.rel).toProtocol` by
`sigmaZKProtocol cfg` restricted to `SigmaZKAdversaryAdmissible` real adversaries (quantifier order
`∀ A ∃ S ∀ C ∀ Z ∀ draw`, with `S = compSim (sigmaZKSim cfg simComp) A` independent of `C`).

Library construction (not the cited theorem, which is stated in another model): scoped to
pull-based local ports (not ITM UC [Canetti2020]); uniform strict PPT; language-membership
`fzkMembership` without straight-line witness extraction; built-in authenticated `0 → 1` channel in
`sigmaZKHybrid`; ideal `fcomVal 1 E`; weak emulation (honest-run completeness proved separately in
`eval_exec_sigmaZKHonestEnv`); and `SigmaZKAdversaryAdmissible` (admitting `dummyAdversary`
unconditionally; testers unrestricted). Tracked under #5293 / #8377. -/
theorem sigmaZK_emulatesOn_admissible {AdvQ AdvR : Type} (cfg : SigmaZKParams W X T E Z)
    [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)} {δ α : ℕ → ℝ≥0}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (control : WordPort AdvQ AdvR)
    (hppt : cfg.IsPPT simComp encX encT encE encZ)
    (hsec : SigmaZKSecurity cfg simComp δ α) (hδ : Negligible δ) (hα : Negligible α) :
    Computational.EmulatesOn (zkPartyPort decX decW) control
      (sigmaZKSourceProfile decX decW decT decE decZ control)
      (sigmaZKTargetProfile decX decW AdvQ AdvR)
      (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol :=
  fun A hA => ⟨compSim (sigmaZKSim cfg simComp) A,
    sigmaZKWitness cfg decX decW decT decE decZ control hppt hsec hδ hα A hA⟩

end Profiles

end Cslib.Crypto.Protocols.UC

end
