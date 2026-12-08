/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Composition
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK

/-!
# Concrete `Game.IndistinguishableWithin` security and composition for UC `SigmaZK`

Original library infrastructure expressing concrete security of the commit-challenge-first UC
zero-knowledge protocol `sigmaZKProtocol cfg`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/Core.lean`) over
`Cslib.Crypto.Game.IndistinguishableWithin`, reusing `UCTest`, `ucWithinCalls`, `ucGame`,
`ucDummyGame`, `ucAbsorbBound`, `compSim_indistinguishableWithin_of_dummy`, and
`compose_dummy_indistinguishableWithin` from `CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`.

## Model and scope

* All theorems operate in `cslib-frontier`'s statistical, unbounded-local-computation,
  static-corruption, call-bounded, weak language-membership (`fzkMembership`, not
  witness-extraction $\mathcal{F}_{\mathrm{zk}}$) port model (#6043, #11047), inheriting all scope
  notes from `CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean`.
* The standalone `sigmaZKProtocol` bounds (`sigmaZK_indistinguishableWithin_dummy`,
  `sigmaZK_indistinguishableWithin`, `sigmaZK_const_indistinguishableWithin`, and
  `sigmaZK_parallelRepetition_indistinguishableWithin`) hold unconditionally over arbitrary
  `{Resource}` and `{Within}` (even query-unbounded environments and adversaries), without
  `Polynomial` or `Negligible` assumptions (and without `[Inhabited W]`).
* Vertical `fcomVal` composition (`sigmaZK_compose_indistinguishableWithin_dummy` and
  `sigmaZK_compose_indistinguishableWithin`) works under `ucWithinCalls` (`Resource := ℕ`, counting
  both external oracle queries and private random samples) for arbitrary commitment and challenge
  sampler schedules `qCom, qCh : ℕ → ℕ` (per-activation budget `qCom κ + qCh κ + 2`, via
  `sigmaZKHybrid_isBounded_at`).

## Main results

* `Cslib.Crypto.Protocols.UC.sigmaZK_indistinguishableWithin_dummy`,
  `Cslib.Crypto.Protocols.UC.sigmaZK_indistinguishableWithin`: unconditional concrete
  `Game.IndistinguishableWithin` bounds with explicit error `max (δ κ) (α κ)`.
* `Cslib.Crypto.Protocols.UC.sigmaZK_const_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.sigmaZK_parallelRepetition_indistinguishableWithin`: concrete
  `Game.IndistinguishableWithin` specializations for fixed uniform-challenge and `k`-fold parallel
  repeated Sigma protocols (error `(Fintype.card E : ℝ≥0)⁻¹ ^ k`, strictly `< 1` for `2 ≤ |E|`
  and `1 ≤ k`).
* `Cslib.Crypto.Protocols.UC.sigmaZK_compose_indistinguishableWithin_dummy`,
  `Cslib.Crypto.Protocols.UC.sigmaZK_compose_indistinguishableWithin`: concrete vertical
  composition replacing `fcomVal 1 E` inside `compose (sigmaZKHybrid cfg) π_com` under
  `ucWithinCalls`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto.Protocols (SigmaProtocol)
open scoped NNReal

variable {W X T E Z NQ NR : Type} (cfg : SigmaZKParams W X T E Z)

/-! ### Unconditional concrete `Game.IndistinguishableWithin` bounds for `sigmaZKProtocol` -/

/-- Dummy-adversary concrete `Game.IndistinguishableWithin` bound for `sigmaZKProtocol` against
`fzkMembership cfg.rel`: holds across all static corruption sets `C : Finset (Fin 2)` and arbitrary
`{Resource}` / `{Within}` with error `max (δ κ) (α κ)`. -/
theorem sigmaZK_indistinguishableWithin_dummy [DecidableRel cfg.rel] [DecidableEq X]
    [DecidableEq T] [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {δ α : ℕ → ℝ≥0}
    (hsec : SigmaZKSecurity cfg simComp δ α) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)) → Prop} :
    Game.IndistinguishableWithin
      (ucDummyGame (sigmaZKProtocol cfg))
      (ucGame (fzkMembership cfg.rel).toProtocol (sigmaZKSim cfg simComp))
      Within (fun κ _ => max (δ κ) (α κ)) :=
  fun κ _ test _ => advantage_sigmaZK_le cfg hsec test.corrupted test.env κ test.aux

/-- General-adversary concrete `Game.IndistinguishableWithin` bound for `sigmaZKProtocol` against
`fzkMembership cfg.rel`: for any adversary `A`, `compSim (sigmaZKSim cfg simComp) A` achieves error
at most `max (δ κ) (α κ)` across arbitrary `{Resource}` / `{Within}`. -/
theorem sigmaZK_indistinguishableWithin [DecidableRel cfg.rel] [DecidableEq X]
    [DecidableEq T] [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {δ α : ℕ → ℝ≥0}
    (hsec : SigmaZKSecurity cfg simComp δ α) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR)
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR → Prop} :
    Game.IndistinguishableWithin
      (ucGame (sigmaZKProtocol cfg) A)
      (ucGame (fzkMembership cfg.rel).toProtocol (compSim (sigmaZKSim cfg simComp) A))
      Within (fun κ _ => max (δ κ) (α κ)) := by
  intro κ _ test _
  change advantage (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol A
      (compSim (sigmaZKSim cfg simComp) A) test.corrupted test.env κ test.aux ≤ max (δ κ) (α κ)
  rw [advantage_compSim]
  exact advantage_sigmaZK_le cfg hsec test.corrupted
    (absorbAdversary test.corrupted A test.env) κ test.aux

/-- Fixed uniform-challenge specialization of `sigmaZK_indistinguishableWithin` (reusing
`sigmaZKSecurity_const`): concrete error `(Fintype.card E : ℝ≥0)⁻¹`. -/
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
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR)
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR → Prop} :
    Game.IndistinguishableWithin
      (ucGame (sigmaZKProtocol (constParams R P sampleCommit)) A)
      (ucGame (fzkMembership R).toProtocol
        (compSim (sigmaZKSim (constParams R P sampleCommit) fun _ => simComp) A))
      Within (fun _ _ => (Fintype.card E : ℝ≥0)⁻¹) :=
  (sigmaZK_indistinguishableWithin (constParams R P sampleCommit)
    (sigmaZKSecurity_const P sampleCommit simComp hcom hsound hhvzk hsim) A).mono fun _ _ => by simp

private def parallelExtractNonempty [DecidableEq E] {k' : ℕ}
    (extract : X → T → E → Z → E → Z → W) (x : X) (t : Fin (k' + 1) → T)
    (c : Fin (k' + 1) → E) (z : Fin (k' + 1) → Z) (c' : Fin (k' + 1) → E)
    (z' : Fin (k' + 1) → Z) : W :=
  match (List.finRange (k' + 1)).find? (fun j => c j != c' j) with
  | some j => extract x (t j) (c j) (z j) (c' j) (z' j)
  | none => extract x (t 0) (c 0) (z 0) (c' 0) (z' 0)

private theorem parallelRepetition_specialSoundness_succ [DecidableEq E] {k' : ℕ}
    {R : W → X → Prop} {P : SigmaProtocol W X T E Z} {extract : X → T → E → Z → E → Z → W}
    (hsound : P.SpecialSoundness R extract) :
    (P.parallelRepetition (k' + 1)).SpecialSoundness R (parallelExtractNonempty extract) := by
  intro x t c z c' z' hc hz hz'
  rw [SigmaProtocol.parallelRepetition_accepts_iff] at hz hz'
  unfold parallelExtractNonempty
  cases hfind : (List.finRange (k' + 1)).find? (fun j => c j != c' j) with
  | none =>
    exact absurd
      (funext fun j => by simpa using List.find?_eq_none.mp hfind j (List.mem_finRange j)) hc
  | some j =>
    exact hsound x (t j) (c j) (z j) (c' j) (z' j)
      (by simpa using List.find?_some hfind) (hz j) (hz' j)

/-- Concrete `Game.IndistinguishableWithin` specialization for `k`-fold parallel repetition
`P.parallelRepetition k`, achieving error `(Fintype.card E : ℝ≥0)⁻¹ ^ k` (strictly below `1` when
`2 ≤ Fintype.card E` and `1 ≤ k`) without `Polynomial`, `Negligible`, or `[Inhabited W]`
assumptions. -/
theorem sigmaZK_parallelRepetition_indistinguishableWithin [Fintype E] [Nonempty E]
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
      (SigmaZKFullNetR X (Fin k → T) (Fin k → E) (Fin k → Z)) AdvQ AdvR)
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR → Prop} :
    Game.IndistinguishableWithin
      (ucGame (sigmaZKProtocol (constParams R (P.parallelRepetition k) sampleCommit)) A)
      (ucGame (fzkMembership R).toProtocol
        (compSim
          (sigmaZKSim (constParams R (P.parallelRepetition k) sampleCommit) fun _ => simComp) A))
      Within (fun _ _ => (Fintype.card E : ℝ≥0)⁻¹ ^ k) := by
  classical
  cases k with
  | zero =>
    exact fun κ _ test _ => by rw [pow_zero]; exact Game.advantage_le_one _ _
  | succ k' =>
    have hrep := sigmaZK_const_indistinguishableWithin (P.parallelRepetition (k' + 1)) sampleCommit
      simComp hcom (parallelRepetition_specialSoundness_succ hsound)
      (SigmaProtocol.parallelRepetition_specialHVZK hhvzk) hsim A (Within := Within)
    refine hrep.mono fun _ _ => ?_
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]

/-! ### Concrete vertical `fcomVal` composition -/

/-- Concrete dummy vertical composition for `SigmaZK` under `ucWithinCalls` (`Resource := ℕ`):
for arbitrary commitment and challenge sampler bounds `qCom, qCh : ℕ → ℕ`, replacing `fcomVal 1 E`
inside `compose (sigmaZKHybrid cfg) π_com` by any protocol `π_com` with concrete `ucWithinCalls`
realization error `ε_com` yields error
`ε_com κ (ucAbsorbBound qZ (qCom κ + qCh κ + 2)) + max (δ κ) (α κ)`. -/
theorem sigmaZK_compose_indistinguishableWithin_dummy [DecidableRel cfg.rel] [DecidableEq X]
    [DecidableEq T] [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)}
    {qCom qCh : ℕ → ℕ} {δ α : ℕ → ℝ≥0} {ε_com : ℕ → ℕ → ℝ≥0}
    (hsec : SigmaZKSecurity cfg simComp δ α)
    (hCom : ∀ κ w x, (cfg.sampleCommit κ w x).IsQueryBounded (qCom κ))
    (hCh : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded (qCh κ))
    {π_com : Protocol 2 (ValComInput E) (ValComOutput E) NQ NR}
    (S_com : Adversary 2 (RoutedNetQ 2 (ValComInput E) NQ) (RoutedNetR (ValComOutput E) NR)
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))))
    (hcom : Game.IndistinguishableWithin
      (ucDummyGame π_com) (ucGame (fcomVal 1 E).toProtocol S_com) ucWithinCalls ε_com) :
    Game.IndistinguishableWithin
      (ucDummyGame (compose (sigmaZKHybrid cfg) π_com))
      (ucGame (fzkMembership cfg.rel).toProtocol
        (compSim (sigmaZKSim cfg simComp) (hybridSim S_com)))
      ucWithinCalls
      (fun κ qZ => ε_com κ (ucAbsorbBound qZ (qCom κ + qCh κ + 2)) + max (δ κ) (α κ)) :=
  (compose_dummy_indistinguishableWithin (ρ := sigmaZKHybrid cfg)
    (fun κ => sigmaZKHybrid_isBounded_at cfg (hCom κ) (hCh κ)) hcom).trans
    (sigmaZK_indistinguishableWithin cfg hsec (hybridSim S_com))

/-- Concrete general-adversary vertical composition for `SigmaZK` under `ucWithinCalls`
(`Resource := ℕ`): for any adversary `A` with per-activation call budget `qA κ` and arbitrary
sampler bounds `qCom, qCh : ℕ → ℕ`, composing `S_com` with `sigmaZKSim` and `A` realizes
`fzkMembership cfg.rel` with shifted commitment error plus `max (δ κ) (α κ)`. -/
theorem sigmaZK_compose_indistinguishableWithin [DecidableRel cfg.rel] [DecidableEq X]
    [DecidableEq T] [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)}
    {qCom qCh qA : ℕ → ℕ} {δ α : ℕ → ℝ≥0} {ε_com : ℕ → ℕ → ℝ≥0}
    (hsec : SigmaZKSecurity cfg simComp δ α)
    (hCom : ∀ κ w x, (cfg.sampleCommit κ w x).IsQueryBounded (qCom κ))
    (hCh : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded (qCh κ))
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
      (ucDummyGame π_com) (ucGame (fcomVal 1 E).toProtocol S_com) ucWithinCalls ε_com) :
    Game.IndistinguishableWithin
      (ucGame (compose (sigmaZKHybrid cfg) π_com) A)
      (ucGame (fzkMembership cfg.rel).toProtocol
        (compSim (compSim (sigmaZKSim cfg simComp) (hybridSim S_com)) A))
      ucWithinCalls
      (fun κ qZ =>
        ε_com κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qCom κ + qCh κ + 2)) +
          max (δ κ) (α κ)) :=
  compSim_indistinguishableWithin_of_dummy
    (sigmaZK_compose_indistinguishableWithin_dummy cfg hsec hCom hCh S_com hcom) A hA

end Cslib.Crypto.Protocols.UC

end
