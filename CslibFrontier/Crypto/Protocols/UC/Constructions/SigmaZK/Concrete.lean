/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Composition
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete

/-!
# Concrete `Game.IndistinguishableWithin` security and composition for UC `SigmaZK`

This module expresses concrete security of the commit-challenge-first UC zero-knowledge protocol
`sigmaZKProtocol cfg` (`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/Core.lean`) directly over
`Cslib.Crypto.Game.IndistinguishableWithin` for arbitrary `ℕ → ℕ` call schedules (no
`Polynomial` required), including concrete vertical composition when `fcomVal 1 E` is instantiated
by any concrete realization `π_com`.

## Scope

All theorems operate in `cslib-frontier`'s static-corruption, call-bounded, weak language-membership
(`fzkMembership`, not witness-extraction $\mathcal{F}_{\mathrm{zk}}$) port model, inheriting all
scope notes from `CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean`. No existing files
are modified.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigmaZKSimBudget`: polynomial per-activation call budget expression
  `(pCh + pSim + 2).eval κ` of `sigmaZKSim`.
* `Cslib.Crypto.Protocols.UC.sigmaZKHybridBudget`: polynomial per-activation call budget expression
  `(pCom + pCh + 2).eval κ` of `sigmaZKHybrid`.

## Main results

* `Cslib.Crypto.Protocols.UC.sigmaZK_indistinguishableWithin_dummy`,
  `Cslib.Crypto.Protocols.UC.sigmaZK_indistinguishableWithin`: concrete
  `Game.IndistinguishableWithin` bounds with explicit error `max (δ κ) (α κ)`.
* `Cslib.Crypto.Protocols.UC.sigmaZK_const_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.sigmaZK_parallelRepetition_indistinguishableWithin`: concrete
  `Game.IndistinguishableWithin` specializations for fixed uniform-challenge and `k`-fold parallel
  repeated Sigma protocols.
* `Cslib.Crypto.Protocols.UC.sigmaZK_compose_indistinguishableWithin_dummy`,
  `Cslib.Crypto.Protocols.UC.sigmaZK_compose_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.sigmaZK_compose_realizes`: concrete vertical composition replacing
  `fcomVal 1 E` inside `compose (sigmaZKHybrid cfg) π_com` with error `ε_com κ + max (δ κ) (α κ)`
  and asymptotic `Realizes` recovery.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto.Protocols (SigmaProtocol)
open Cslib.Probability (CloseTo)
open scoped ENNReal NNReal

variable {W X T E Z NQ NR : Type} (cfg : SigmaZKParams W X T E Z)

/-! ### Concrete call budgets (`sigmaZKSim` and `sigmaZKHybrid`) -/

/-- Per-activation call budget of `sigmaZKSim`: `(pCh + pSim + 2).eval κ`. -/
@[expose] noncomputable def sigmaZKSimBudget (pCh pSim : Polynomial ℕ) : ℕ → ℕ :=
  fun κ => (pCh + pSim + 2).eval κ

/-- Per-activation call budget of `sigmaZKHybrid`: `(pCom + pCh + 2).eval κ`. -/
@[expose] noncomputable def sigmaZKHybridBudget (pCom pCh : Polynomial ℕ) : ℕ → ℕ :=
  fun κ => (pCom + pCh + 2).eval κ

/-! ### Concrete `Game.IndistinguishableWithin` theorems for `sigmaZKProtocol` -/

/-- **Dummy-adversary concrete `Game.IndistinguishableWithin` bound for `sigmaZKProtocol`:**
unconditional over all static corruption sets `C : Finset (Fin 2)` and arbitrary (even
query-unbounded) environments, with error `max (δ κ) (α κ)`. -/
theorem sigmaZK_indistinguishableWithin_dummy [DecidableRel cfg.rel] [DecidableEq X]
    [DecidableEq T] [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {δ α : ℕ → ℝ≥0}
    (hsec : SigmaZKSecurity cfg simComp δ α) :
    Game.IndistinguishableWithin
      (staticWorld (sigmaZKProtocol cfg) (dummyAdversary 2 _ _))
      (staticWorld (fzkMembership cfg.rel).toProtocol (sigmaZKSim cfg simComp))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => max (δ κ) (α κ)) := by
  intro κ _ ⟨C, Z, z⟩ _
  exact advantage_sigmaZK_le cfg hsec C Z κ z

/-- **General-adversary concrete `Game.IndistinguishableWithin` bound for `sigmaZKProtocol`:**
against any adversary `A` (arbitrary per-activation call budget), `compSim (sigmaZKSim cfg simComp)
A` achieves distinguishing error at most `max (δ κ) (α κ)` against every environment. -/
theorem sigmaZK_indistinguishableWithin [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {δ α : ℕ → ℝ≥0}
    (hsec : SigmaZKSecurity cfg simComp δ α) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR) :
    Game.IndistinguishableWithin
      (staticWorld (sigmaZKProtocol cfg) A)
      (staticWorld (fzkMembership cfg.rel).toProtocol (compSim (sigmaZKSim cfg simComp) A))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => max (δ κ) (α κ)) := by
  intro κ _ ⟨C, Z, z⟩ _
  change advantage (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol A
      (compSim (sigmaZKSim cfg simComp) A) C Z κ z ≤ max (δ κ) (α κ)
  rw [advantage_compSim]
  exact advantage_sigmaZK_le cfg hsec C (absorbAdversary C A Z) κ z

/-- Concrete simulator budget of `compSim (sigmaZKSim cfg simComp) A` when `A` has concrete call
bound `qA` and `sampleChallenge` / `simComp` have polynomial bounds `pCh` / `pSim`. -/
theorem isBounded_compSim_sigmaZK_concrete [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)} {pCh pSim : Polynomial ℕ} {qA : ℕ → ℕ}
    (hCh : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded (pCh.eval κ))
    (hSim : ∀ κ x e, (simComp κ x e).IsQueryBounded (pSim.eval κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∀ κ C, ((compSim (sigmaZKSim cfg simComp) A) κ C).IsBounded
      (qA κ * (sigmaZKSimBudget pCh pSim κ + 1) + sigmaZKSimBudget pCh pSim κ) := fun κ C =>
  (hA κ C).comp (sigmaZKSim_polyBounded cfg hCh hSim κ C)

/-- Fixed uniform-challenge specialization of `sigmaZK_indistinguishableWithin`: error
`(Fintype.card E : ℝ≥0)⁻¹`. -/
theorem sigmaZK_const_indistinguishableWithin [Fintype E] [Nonempty E]
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {R : W → X → Prop} [DecidableRel R] (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp (T × P.State))
    (simComp : X → E → ProbComp (T × Z))
    (hcom : P.CommitRealizedBy sampleCommit)
    {extract : X → T → E → Z → E → Z → W} (hsound : P.SpecialSoundness R extract)
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    (hsim : ∀ x e, (simComp x e).eval = simulate x e)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR) :
    Game.IndistinguishableWithin
      (staticWorld (sigmaZKProtocol (constParams R P sampleCommit)) A)
      (staticWorld (fzkMembership R).toProtocol
        (compSim (sigmaZKSim (constParams R P sampleCommit) fun _ => simComp) A))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => (Fintype.card E : ℝ≥0)⁻¹) := by
  have hsec : SigmaZKSecurity (constParams R P sampleCommit) (fun _ => simComp)
      (fun _ => 0) (fun _ => (Fintype.card E : ℝ≥0)⁻¹) := {
    commit_realized := fun _ => hcom
    sound := fun _ => ⟨extract, hsound⟩
    hvzk := fun _ w x hR e => by
      rw [constParams, hsim x e, hhvzk.transcript_eq w x hR e]; exact CloseTo.refl _
    challenge_atom := fun _ e => by
      rw [constParams, ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply]
      have hne : (Fintype.card E : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [ENNReal.coe_inv hne, ENNReal.coe_natCast] }
  refine (sigmaZK_indistinguishableWithin (constParams R P sampleCommit) hsec A).mono fun _ _ => ?_
  simp

/-- Concrete `Game.IndistinguishableWithin` specialization for `k`-fold parallel repetition
`P.parallelRepetition k`, achieving concrete soundness error `(Fintype.card E : ℝ≥0)⁻¹ ^ k`
without `Polynomial` or `Negligible` assumptions. -/
theorem sigmaZK_parallelRepetition_indistinguishableWithin [Inhabited W] [Fintype E] [Nonempty E]
    [DecidableEq X] [DecidableEq T] [DecidableEq Z] (k : ℕ)
    {R : W → X → Prop} [DecidableRel R] (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp ((Fin k → T) × (P.parallelRepetition k).State))
    (simComp : X → (Fin k → E) → ProbComp ((Fin k → T) × (Fin k → Z)))
    (hcom : (P.parallelRepetition k).CommitRealizedBy sampleCommit)
    {extract : X → T → E → Z → E → Z → W} (hsound : P.SpecialSoundness R extract)
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    (hsim : ∀ x e, (simComp x e).eval = SigmaProtocol.parallelSimulate simulate k x e)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X (Fin k → T) (Fin k → E) (Fin k → Z))
      (SigmaZKFullNetR X (Fin k → T) (Fin k → E) (Fin k → Z)) AdvQ AdvR) :
    Game.IndistinguishableWithin
      (staticWorld (sigmaZKProtocol (constParams R (P.parallelRepetition k) sampleCommit)) A)
      (staticWorld (fzkMembership R).toProtocol
        (compSim
          (sigmaZKSim (constParams R (P.parallelRepetition k) sampleCommit) fun _ => simComp) A))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => (Fintype.card E : ℝ≥0)⁻¹ ^ k) := by
  classical
  have hrep := sigmaZK_const_indistinguishableWithin (P.parallelRepetition k) sampleCommit simComp
    hcom (SigmaProtocol.parallelRepetition_specialSoundness hsound)
    (SigmaProtocol.parallelRepetition_specialHVZK hhvzk) hsim A
  refine hrep.mono fun _ _ => ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]

/-! ### Concrete vertical `fcomVal` composition -/

private theorem exec_compose_sigmaZK_dummy_congr [DecidableRel cfg.rel] [DecidableEq X]
    [DecidableEq T] [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)}
    {S_com : Adversary 2 (RoutedNetQ 2 (ValComInput E) NQ) (RoutedNetR (ValComOutput E) NR)
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E)))}
    {π_com : Protocol 2 (ValComInput E) (ValComOutput E) NQ NR}
    {δ α ε_com : ℕ → ℝ≥0}
    (hsec : SigmaZKSecurity cfg simComp δ α)
    (C : Finset (Fin 2))
    (Z_env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKNetQ X T Z ⊕ RoutedNetQ 2 (ValComInput E) NQ))
      (RoutedNetR (ZKOutput X) (SigmaZKNetR X T Z ⊕ RoutedNetR (ValComOutput E) NR)))
    (κ : ℕ) (z : List Bool)
    (hcom : advantage π_com (fcomVal 1 E).toProtocol (dummyAdversary 2 _ _) S_com C
      (absorbHybrid C (sigmaZKHybrid cfg) Z_env) κ z ≤ ε_com κ) :
    advantage (compose (sigmaZKHybrid cfg) π_com) (fzkMembership cfg.rel).toProtocol
      (dummyAdversary 2 _ _) (compSim (sigmaZKSim cfg simComp) (hybridSim S_com)) C Z_env κ z ≤
      ε_com κ + max (δ κ) (α κ) := by
  calc advantage (compose (sigmaZKHybrid cfg) π_com) (fzkMembership cfg.rel).toProtocol
        (dummyAdversary 2 _ _) (compSim (sigmaZKSim cfg simComp) (hybridSim S_com)) C Z_env κ z
      ≤ advantage (compose (sigmaZKHybrid cfg) π_com) (sigmaZKProtocol cfg)
          (dummyAdversary 2 _ _) (hybridSim S_com) C Z_env κ z +
        advantage (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol
          (hybridSim S_com) (compSim (sigmaZKSim cfg simComp) (hybridSim S_com)) C Z_env κ z :=
        advantage_triangle ..
    _ ≤ ε_com κ + max (δ κ) (α κ) := by
        refine add_le_add ?_ ?_
        · change advantage (compose (sigmaZKHybrid cfg) π_com)
              (compose (sigmaZKHybrid cfg) (fcomVal 1 E).toProtocol)
              (dummyAdversary 2 _ _) (hybridSim S_com) C Z_env κ z ≤ ε_com κ
          rw [advantage_compose]
          exact hcom
        · rw [advantage_compSim]
          exact advantage_sigmaZK_le cfg hsec C (absorbAdversary C (hybridSim S_com) Z_env) κ z

/-- **Concrete dummy vertical composition for `SigmaZK`:** replacing `fcomVal 1 E` inside
`compose (sigmaZKHybrid cfg) π_com` by ANY protocol `π_com` that concretely realizes `fcomVal 1 E`
within `ε_com κ` (for dummy adversary against absorbed environment budget
`absorbConcreteBound qZ (sigmaZKHybridBudget pCom pCh)`) yields concrete `fzkMembership` realization
with error `ε_com κ + max (δ κ) (α κ)`. -/
theorem sigmaZK_compose_indistinguishableWithin_dummy [DecidableRel cfg.rel] [DecidableEq X]
    [DecidableEq T] [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)}
    {pCom pCh : Polynomial ℕ} {qZ : ℕ → ℕ} {δ α ε_com : ℕ → ℝ≥0}
    (hsec : SigmaZKSecurity cfg simComp δ α)
    (hCom : ∀ κ w x, (cfg.sampleCommit κ w x).IsQueryBounded (pCom.eval κ))
    (hCh : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded (pCh.eval κ))
    {π_com : Protocol 2 (ValComInput E) (ValComOutput E) NQ NR}
    (S_com : Adversary 2 (RoutedNetQ 2 (ValComInput E) NQ) (RoutedNetR (ValComOutput E) NR)
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))))
    (hcom : Game.IndistinguishableWithin
      (staticWorld π_com (dummyAdversary 2 _ _)) (staticWorld (fcomVal 1 E).toProtocol S_com)
      (StaticEnvWithin (absorbConcreteBound qZ (sigmaZKHybridBudget pCom pCh)))
      (fun κ _ => ε_com κ)) :
    Game.IndistinguishableWithin
      (staticWorld (compose (sigmaZKHybrid cfg) π_com) (dummyAdversary 2 _ _))
      (staticWorld (fzkMembership cfg.rel).toProtocol
        (compSim (sigmaZKSim cfg simComp) (hybridSim S_com)))
      (StaticEnvWithin qZ) (fun κ _ => ε_com κ + max (δ κ) (α κ)) := by
  intro κ _ ⟨C, Z_env, z⟩ hZ
  have hM : (routeCorrupt C (hybridWrap (NQ := RoutedNetQ 2 (ValComInput E) NQ)
      (NR := RoutedNetR (ValComOutput E) NR) (sigmaZKHybrid cfg κ C))).IsBounded
      (sigmaZKHybridBudget pCom pCh κ + 1) :=
    isBounded_routeCorrupt C (isBounded_hybridWrap (sigmaZKHybrid_polyBounded cfg hCom hCh κ C))
  have habs : OracleComp.IsQueryBounded (absorbHybrid C (sigmaZKHybrid cfg) Z_env κ z)
      (absorbConcreteBound qZ (sigmaZKHybridBudget pCom pCh) κ) :=
    (Machine.isQueryBounded_link hM hZ).mono (by dsimp only [absorbConcreteBound]; rfl)
  exact exec_compose_sigmaZK_dummy_congr cfg hsec C Z_env κ z
    (hcom κ () (C, absorbHybrid C (sigmaZKHybrid cfg) Z_env, z) habs)

/-- **Concrete general-adversary vertical composition for `SigmaZK`:** for any concrete adversary
`A` within per-activation budget `qA`, composing `S_com` (for `fcomVal 1 E`) with `sigmaZKSim` and
`A` concretely realizes `fzkMembership cfg.rel` with error `ε_com κ + max (δ κ) (α κ)`. -/
theorem sigmaZK_compose_indistinguishableWithin [DecidableRel cfg.rel] [DecidableEq X]
    [DecidableEq T] [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)}
    {pCom pCh : Polynomial ℕ} {qA qZ : ℕ → ℕ} {δ α ε_com : ℕ → ℝ≥0}
    (hsec : SigmaZKSecurity cfg simComp δ α)
    (hCom : ∀ κ w x, (cfg.sampleCommit κ w x).IsQueryBounded (pCom.eval κ))
    (hCh : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded (pCh.eval κ))
    {π_com : Protocol 2 (ValComInput E) (ValComOutput E) NQ NR}
    (S_com : Adversary 2 (RoutedNetQ 2 (ValComInput E) NQ) (RoutedNetR (ValComOutput E) NR)
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))))
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKNetQ X T Z ⊕ RoutedNetQ 2 (ValComInput E) NQ)
      (SigmaZKNetR X T Z ⊕ RoutedNetR (ValComOutput E) NR) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (hcom : Game.IndistinguishableWithin
      (staticWorld π_com (dummyAdversary 2 _ _)) (staticWorld (fcomVal 1 E).toProtocol S_com)
      (StaticEnvWithin
        (absorbConcreteBound (absorbConcreteBound qZ qA) (sigmaZKHybridBudget pCom pCh)))
      (fun κ _ => ε_com κ)) :
    Game.IndistinguishableWithin
      (staticWorld (compose (sigmaZKHybrid cfg) π_com) A)
      (staticWorld (fzkMembership cfg.rel).toProtocol
        (compSim (compSim (sigmaZKSim cfg simComp) (hybridSim S_com)) A))
      (StaticEnvWithin qZ) (fun κ _ => ε_com κ + max (δ κ) (α κ)) := by
  have hdummy := sigmaZK_compose_indistinguishableWithin_dummy cfg hsec hCom hCh S_com hcom
  intro κ _ ⟨C, Z_env, z⟩ hZ
  change advantage (compose (sigmaZKHybrid cfg) π_com) (fzkMembership cfg.rel).toProtocol A
      (compSim (compSim (sigmaZKSim cfg simComp) (hybridSim S_com)) A) C Z_env κ z ≤
    ε_com κ + max (δ κ) (α κ)
  rw [advantage_compSim]
  refine hdummy κ () (C, absorbAdversary C A Z_env, z) ?_
  have hlink := Machine.isQueryBounded_link
    (Machine.isBounded_liftRight (partySpec 2 _ _) (hA κ C)) hZ
  exact hlink.mono (by dsimp only [absorbConcreteBound]; rfl)

/-- Asymptotic recovery: composing `sigmaZKHybrid cfg` with any `Realizes π_com (fcomVal 1 E)`
yields `Realizes (compose (sigmaZKHybrid cfg) π_com) (fzkMembership cfg.rel)`. -/
theorem sigmaZK_compose_realizes [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {pCom pCh pSim : Polynomial ℕ}
    {δ α : ℕ → ℝ≥0} (hsec : SigmaZKSecurity cfg simComp δ α)
    (hCom : ∀ κ w x, (cfg.sampleCommit κ w x).IsQueryBounded (pCom.eval κ))
    (hCh : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded (pCh.eval κ))
    (hSim : ∀ κ x e, (simComp κ x e).IsQueryBounded (pSim.eval κ))
    (hδ : Negligible δ) (hα : Negligible α)
    {π_com : Protocol 2 (ValComInput E) (ValComOutput E) NQ NR}
    (hπ_com : Realizes π_com (fcomVal 1 E)) :
    Realizes (compose (sigmaZKHybrid cfg) π_com) (fzkMembership cfg.rel) :=
  Realizes.compose_trans
    (sigmaZKHybrid_polyBounded cfg (pCom := pCom) (pCh := pCh) hCom hCh)
    hπ_com
    (realizes_sigmaZK cfg hsec hCh hSim hδ hα)

end Cslib.Crypto.Protocols.UC

end
