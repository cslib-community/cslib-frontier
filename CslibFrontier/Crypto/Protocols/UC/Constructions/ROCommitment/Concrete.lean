/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete

/-!
# Concrete bounds and parameter-regime separations for random-oracle commitment

This module specializes the random-oracle commitment protocol `roCommitProtocol`
(`CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment`) to concrete per-activation call
budgets, explicit `Cslib.Crypto.Game.IndistinguishableWithin` bounds across corruption sets,
subroutine-replacement and dynamic multi-session composition bounds, and sharp parameter-regime
separations against arbitrary simulators.

## Main results

* `Cslib.Crypto.Protocols.UC.roCommitHybrid_isBounded`,
  `Cslib.Crypto.Protocols.UC.roCommitSim_isBounded`,
  `Cslib.Crypto.Protocols.UC.roCommitProtocol_isBounded`: pointwise per-activation call budgets
  (`2`, `3`, and `7` calls respectively).
* `Cslib.Crypto.Protocols.UC.roCommitConcreteDummyError`: concrete dummy-adversary distinguishing
  error `max ((qZ - 1) / 2 ^ saltBits κ) (qZ.choose 2 / 2 ^ outBits κ)`.
* `Cslib.Crypto.Protocols.UC.roCommit_corruptBoth_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.roCommit_corruptBoth_indistinguishableWithin`: exact zero-error
  realization when both parties are corrupted (`C = {0, 1}`), without environment or adversary call
  budgets.
* `Cslib.Crypto.Protocols.UC.roCommit_honestCommitter_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.roCommit_corruptCommitter_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.roCommit_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.roCommit_indistinguishableWithin`: concrete
  `Game.IndistinguishableWithin` realization bounds for honest-committer (`0 ∉ C`),
  corrupted-committer (`C = {0}`), and general corruption sets against both the dummy adversary and
  arbitrary budgeted adversaries.
* `Cslib.Crypto.Protocols.UC.roCommitHybrid_compose_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.roCommit_composeDyn_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.roCommit_composeDyn_indistinguishableWithin`: concrete realization
  preserved under replacing `froDyadic` inside `roCommitHybrid` and under dynamic multi-session
  composition `composeDyn`.
* `Cslib.Crypto.Protocols.UC.exists_saltGuess_not_roCommit_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.exists_equivocation_not_roCommit_indistinguishableWithin`: sharp
  parameter-regime hiding (`C = {1}`, `3` calls) and binding (`C = {0}`, `2`/`6` calls) lower
  bounds holding against arbitrary simulators `S`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

/-! ### Pointwise per-activation call budgets -/

/-- Pointwise per-activation call budget of `roCommitHybrid`: every activation makes at most `2`
calls. -/
theorem roCommitHybrid_isBounded (saltBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (roCommitHybrid saltBits κ C).IsBounded 2 := by
  simpa only [Polynomial.eval_ofNat] using roCommitHybrid_polyBounded saltBits κ C

/-- Pointwise per-activation call budget of `roCommitSim`: every activation of the simulator makes
at most `3` calls. -/
theorem roCommitSim_isBounded (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (roCommitSim saltBits outBits κ C).IsBounded 3 := by
  simpa only [Polynomial.eval_ofNat] using roCommitSim_polyBounded saltBits outBits κ C

/-- Pointwise per-activation call budget of `roCommitProtocol`: every activation makes at most `7`
calls. -/
theorem roCommitProtocol_isBounded (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (roCommitProtocol saltBits outBits κ C).IsBounded 7 := by
  simpa only [Polynomial.eval_ofNat] using roCommitProtocol_polyBounded saltBits outBits κ C

/-! ### Concrete realization bounds -/

/-- Concrete dummy-adversary distinguishing error for `roCommitProtocol saltBits outBits` at
security parameter `κ` when the environment makes at most `qZ` oracle/coin calls. -/
@[expose] noncomputable def roCommitConcreteDummyError (saltBits outBits : ℕ → ℕ)
    (κ qZ : ℕ) : ℝ≥0 :=
  max (((qZ - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ)
    ((qZ.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ outBits κ)

/-- Exact zero-error dummy-adversary realization when both parties are corrupted (`C = {0, 1}`),
for arbitrary `{Resource : Type*}` without any environment call budget. -/
theorem roCommit_corruptBoth_dummy_indistinguishableWithin {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop)
    (hC : ∀ κ r test, Within κ r test → test.corrupted = {0, 1}) :
    Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol saltBits outBits))
      (ucGame fcom.toProtocol (roCommitSim saltBits outBits)) Within 0 := by
  intro κ r test htest
  change advantage (roCommitProtocol saltBits outBits) fcom.toProtocol
    (dummyAdversary 2 _ _) (roCommitSim saltBits outBits) test.corrupted test.env κ test.aux ≤ 0
  rw [hC κ r test htest, advantage, eval_exec_roCommit_corruptBoth, Game.advantage_self]

/-- Exact zero-error realization against any adversary `A` when both parties are corrupted
(`C = {0, 1}`), without call budgets on `A` or the environment. -/
theorem roCommit_corruptBoth_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR)
    (Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput AdvQ AdvR → Prop)
    (hC : ∀ κ r test, Within κ r test → test.corrupted = {0, 1}) :
    Game.IndistinguishableWithin (ucGame (roCommitProtocol saltBits outBits) A)
      (ucGame fcom.toProtocol (compSim (roCommitSim saltBits outBits) A)) Within 0 := by
  intro κ r test htest
  change advantage (roCommitProtocol saltBits outBits) fcom.toProtocol A
    (compSim (roCommitSim saltBits outBits) A) test.corrupted test.env κ test.aux ≤ 0
  rw [hC κ r test htest, advantage_compSim, advantage, eval_exec_roCommit_corruptBoth,
    Game.advantage_self]

private def constEnv {n : ℕ} {In Out AdvQ AdvR : Type} (test : UCTest n In Out AdvQ AdvR)
    (κ : ℕ) : Environment n In Out AdvQ AdvR :=
  fun _ _ => test.env κ test.aux

private theorem constEnv_polyBounded {n : ℕ} {In Out AdvQ AdvR : Type}
    {test : UCTest n In Out AdvQ AdvR} {κ qZ : ℕ}
    (hZ : ucWithinCalls κ qZ test) : (constEnv test κ).PolyBounded (Polynomial.C qZ) := by
  intro _ _
  rw [Polynomial.eval_C]
  exact hZ

/-- Concrete dummy-adversary realization when the committer is honest (`0 ∉ C`), for any
`{Resource : Type*}` and environment call budget `qZ κ r`. -/
theorem roCommit_honestCommitter_dummy_indistinguishableWithin {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∉ test.corrupted ∧ ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol saltBits outBits))
      (ucGame fcom.toProtocol (roCommitSim saltBits outBits)) Within
      (fun κ r => ((qZ κ r - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ) := by
  intro κ r test htest
  rcases hW κ r test htest with ⟨h0, hZ⟩
  change advantage (roCommitProtocol saltBits outBits) fcom.toProtocol (dummyAdversary 2 _ _)
    (roCommitSim saltBits outBits) test.corrupted (constEnv test κ) κ test.aux ≤
    ((qZ κ r - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ
  have h := advantage_roCommit_honestCommitter saltBits outBits h0
    (constEnv_polyBounded hZ) κ test.aux
  rwa [Polynomial.eval_C] at h

/-- Concrete dummy-adversary realization when only the committer is corrupted (`C = {0}`), for any
`{Resource : Type*}` and environment call budget `qZ κ r`. -/
theorem roCommit_corruptCommitter_dummy_indistinguishableWithin {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test →
      test.corrupted = {0} ∧ ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol saltBits outBits))
      (ucGame fcom.toProtocol (roCommitSim saltBits outBits)) Within
      (fun κ r => ((qZ κ r).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ outBits κ) := by
  intro κ r test htest
  rcases hW κ r test htest with ⟨hC0, hZ⟩
  change advantage (roCommitProtocol saltBits outBits) fcom.toProtocol (dummyAdversary 2 _ _)
    (roCommitSim saltBits outBits) test.corrupted (constEnv test κ) κ test.aux ≤
    ((qZ κ r).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ outBits κ
  rw [hC0]
  have h := advantage_roCommit_corruptCommitter saltBits outBits
    (constEnv_polyBounded hZ) κ test.aux
  rwa [Polynomial.eval_C] at h

private theorem roCommitDummyError_C (saltBits outBits : ℕ → ℕ) (κ qZ : ℕ) :
    roCommitDummyError saltBits outBits (Polynomial.C qZ) κ =
      roCommitConcreteDummyError saltBits outBits κ qZ := by
  simp only [roCommitDummyError, roCommitConcreteDummyError, Polynomial.eval_C]

/-- Concrete dummy-adversary realization for all static corruption sets `C : Finset (Fin 2)` and
arbitrary `{Resource : Type*}`. -/
theorem roCommit_dummy_indistinguishableWithin {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol saltBits outBits))
      (ucGame fcom.toProtocol (roCommitSim saltBits outBits)) Within
      (fun κ r => roCommitConcreteDummyError saltBits outBits κ (qZ κ r)) := by
  intro κ r test htest
  change advantage (roCommitProtocol saltBits outBits) fcom.toProtocol (dummyAdversary 2 _ _)
    (roCommitSim saltBits outBits) test.corrupted (constEnv test κ) κ test.aux ≤
    roCommitConcreteDummyError saltBits outBits κ (qZ κ r)
  rw [← roCommitDummyError_C]
  exact advantage_roCommitSim_le saltBits outBits test.corrupted
    (constEnv_polyBounded (hW κ r test htest)) κ test.aux

/-- Concrete realization against an arbitrary adversary `A` with per-activation call budget `qA`,
over arbitrary `{Resource : Type*}`. -/
theorem roCommit_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (saltBits outBits : ℕ → ℕ)
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput AdvQ AdvR → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin (ucGame (roCommitProtocol saltBits outBits) A)
      (ucGame fcom.toProtocol (compSim (roCommitSim saltBits outBits) A)) Within
      (fun κ r => roCommitConcreteDummyError saltBits outBits κ
        (ucAbsorbBound (qZ κ r) (qA κ))) := by
  let hDummy := roCommit_dummy_indistinguishableWithin saltBits outBits ucWithinCalls
    (fun _ q => q) (fun _ _ _ h => h)
  have hSim := compSim_indistinguishableWithin (roCommitSim_isBounded saltBits outBits) hDummy A hA
  exact hSim.2.of_within qZ hW

/-! ### Subroutine replacement and dynamic multi-session composition -/

/-- Subroutine-replacement realization: replacing `froDyadic` inside `roCommitHybrid saltBits` by
any concrete realization `π_ro` yields a concrete realization of `fcom`. -/
theorem roCommitHybrid_compose_dummy_indistinguishableWithin {NQ NR : Type} {Resource : Type*}
    (saltBits outBits : ℕ → ℕ) (π_ro : Protocol 2 ROCommitQuery ℕ NQ NR)
    (S_ro : Adversary 2 (RoutedNetQ 2 ROCommitQuery NQ) (RoutedNetR ℕ NR)
      (RoutedNetQ 2 ROCommitQuery ROCommitQuery) (RoutedNetR ℕ ℕ))
    (qS_ro : ℕ → ℕ) (hS_ro : ∀ κ C, (S_ro κ C).IsBounded (qS_ro κ)) (ε_ro : ℕ → ℕ → ℝ≥0)
    (h_ro : Game.IndistinguishableWithin (ucDummyGame π_ro)
      (ucGame (froDyadic 2 ROCommitQuery outBits).toProtocol S_ro) ucWithinCalls ε_ro)
    (Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput (ROCommitNetQ ⊕ RoutedNetQ 2 ROCommitQuery NQ))
      (RoutedNetR CommitmentOutput (ROCommitNetR ⊕ RoutedNetR ℕ NR)) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin (ucDummyGame (compose (roCommitHybrid saltBits) π_ro))
      (ucGame fcom.toProtocol (compSim (roCommitSim saltBits outBits) (hybridSim S_ro))) Within
      (fun κ r => ε_ro κ (ucAbsorbBound (qZ κ r) 2) +
        roCommitConcreteDummyError saltBits outBits κ (ucAbsorbBound (qZ κ r) (qS_ro κ + 1))) := by
  have h1 := compose_dummy_indistinguishableWithin (roCommitHybrid_isBounded saltBits) h_ro
  have h2 := roCommit_indistinguishableWithin saltBits outBits (hybridSim S_ro)
    (fun κ => qS_ro κ + 1) (fun κ => hybridSim_isBounded_at (hS_ro κ)) ucWithinCalls
    (fun _ q => q) (fun _ _ _ h => h)
  exact (h1.trans h2).of_within qZ hW

/-- Concrete dummy-adversary realization under dynamic multi-session composition `composeDyn`. -/
theorem roCommit_composeDyn_dummy_indistinguishableWithin {SID : Type} [DecidableEq SID]
    {In Out NetQ NetR : Type} {Resource : Type*} (saltBits outBits : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR CommitmentInput CommitmentOutput)
    (qρ : ℕ → ℕ) (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (Within : ℕ → Resource → UCTest 2 In Out
      (RoutedNetQ 2 In (DynNetQ SID NetQ (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR)) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ (roCommitProtocol saltBits outBits)))
      (ucGame (composeDyn ρ fcom.toProtocol) (dynHybridSim (roCommitSim saltBits outBits)))
      Within fun κ r =>
        ((ucAbsorbBound (qZ κ r) (qρ κ) + 1 : ℕ) : ℝ≥0) *
          roCommitConcreteDummyError saltBits outBits κ
            (dynSessionHopBound (ucAbsorbBound (qZ κ r) (qρ κ)) 7 0 3) :=
  (indistinguishableWithin_composeDyn_dummy hρ (roCommitProtocol_isBounded saltBits outBits)
    (fun κ C => fcom_isBounded κ C) (roCommitSim_isBounded saltBits outBits)
    (roCommit_dummy_indistinguishableWithin saltBits outBits ucWithinCalls
      (fun _ q => q) (fun _ _ _ h => h))).of_within qZ hW

/-- Concrete realization against an arbitrary adversary `A` under dynamic multi-session
composition `composeDyn`. -/
theorem roCommit_composeDyn_indistinguishableWithin {SID : Type} [DecidableEq SID]
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*} (saltBits outBits : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR CommitmentInput CommitmentOutput)
    (qρ : ℕ → ℕ) (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (A : ExecAdversary 2 In Out
      (DynNetQ SID NetQ (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ))
      (NetR ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR) AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (Within : ℕ → Resource → UCTest 2 In Out AdvQ AdvR → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    Game.IndistinguishableWithin
      (ucGame (composeDyn ρ (roCommitProtocol saltBits outBits)) A)
      (ucGame (composeDyn ρ fcom.toProtocol)
        (compSim (dynHybridSim (roCommitSim saltBits outBits)) A))
      Within fun κ r =>
        let b := ucAbsorbBound (ucAbsorbBound (qZ κ r) (qA κ)) (qρ κ)
        ((b + 1 : ℕ) : ℝ≥0) *
          roCommitConcreteDummyError saltBits outBits κ (dynSessionHopBound b 7 0 3) :=
  (indistinguishableWithin_composeDyn A hρ (roCommitProtocol_isBounded saltBits outBits)
    (fun κ C => fcom_isBounded κ C) (roCommitSim_isBounded saltBits outBits) hA
    (roCommit_dummy_indistinguishableWithin saltBits outBits ucWithinCalls
      (fun _ q => q) (fun _ _ _ h => h))).of_within qZ hW

/-! ### Sharp parameter-regime separations against arbitrary simulators -/

open scoped ENNReal

private theorem eval_bind_dyadicSample_decide_eq (bits : ℕ → ℕ) (κ : ℕ) :
    ((dyadicSample bits κ).eval.bind fun h =>
      (dyadicSample bits κ).eval.bind fun v => PMF.pure (decide (v = h))) true =
      ((2 : ℝ≥0∞) ^ bits κ)⁻¹ := by
  rw [PMF.bind_apply]
  have hInner (h : ℕ) :
      ((dyadicSample bits κ).eval.bind fun v => PMF.pure (decide (v = h))) true =
        (dyadicSample bits κ).eval h := by
    rw [PMF.bind_apply]
    refine (tsum_eq_single h fun v hv => ?_).trans (by simp)
    simp [PMF.pure_apply, hv]
  simp_rw [hInner, eval_dyadicSample_apply]
  rw [tsum_eq_sum (s := Finset.range (2 ^ bits κ)) (fun h hh => by
    rw [Finset.mem_range, not_lt] at hh
    simp [Nat.not_lt_of_ge hh])]
  have hSum : ∑ h ∈ Finset.range (2 ^ bits κ),
      (if h < 2 ^ bits κ then ((2 : ℝ≥0∞) ^ bits κ)⁻¹ else 0) *
        (if h < 2 ^ bits κ then ((2 : ℝ≥0∞) ^ bits κ)⁻¹ else 0) =
      (2 : ℝ≥0∞) ^ bits κ * (((2 : ℝ≥0∞) ^ bits κ)⁻¹ * ((2 : ℝ≥0∞) ^ bits κ)⁻¹) := by
    have hCongr : ∑ h ∈ Finset.range (2 ^ bits κ),
        (if h < 2 ^ bits κ then ((2 : ℝ≥0∞) ^ bits κ)⁻¹ else 0) *
          (if h < 2 ^ bits κ then ((2 : ℝ≥0∞) ^ bits κ)⁻¹ else 0) =
        ∑ _ ∈ Finset.range (2 ^ bits κ),
          (((2 : ℝ≥0∞) ^ bits κ)⁻¹ * ((2 : ℝ≥0∞) ^ bits κ)⁻¹) :=
      Finset.sum_congr rfl fun h hh => by simp [Finset.mem_range.mp hh]
    rw [hCongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hSum, ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top (by simp)), one_mul]

private def roSaltGuessEnv (b : Bool) :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) :=
  fun _ _ => do
    let _ ← queryParty 0 (ValComInput.commit b)
    let rc ← queryAdv (.inr (.inl PlainNetQ.readCommit))
    let ro ← queryAdv (.inr (.inr (.inl (1, (true, 0)))))
    match rc, ro with
    | Sum.inr (Sum.inl (PlainNetR.commitMsg (some h))),
        Sum.inr (Sum.inr (Sum.inl (some v))) => pure (decide (v = h))
    | _, _ => pure false

private abbrev ROCommitExecSpec :=
  execSpec 2 CommitmentInput CommitmentOutput
    (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (RoutedNetR CommitmentOutput ROCommitFullNetR)

private theorem isQueryBounded_roCommitExec_query (q : (Fin 2 × CommitmentInput) ⊕
    RoutedNetQ 2 CommitmentInput ROCommitFullNetQ) :
    OracleComp.IsQueryBounded (ProbOracleComp.query (spec := ROCommitExecSpec) q) 1 := by
  dsimp only [OracleComp.IsQueryBounded, ProbOracleComp.query]
  exact OracleComp.IsCostBounded.query (spec := probOracleSpec ROCommitExecSpec) (.inr q)

private theorem roSaltGuessEnv_isQueryBounded (b : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (roSaltGuessEnv b κ z) 3 := by
  rw [roSaltGuessEnv]
  exact (OracleComp.IsCostBounded.bind (n := 1) (m := 2) (isQueryBounded_roCommitExec_query _)
    fun _ => OracleComp.IsCostBounded.bind (n := 1) (m := 1)
      (isQueryBounded_roCommitExec_query _) fun rc =>
      OracleComp.IsCostBounded.bind (n := 1) (m := 0)
        (isQueryBounded_roCommitExec_query _) fun ro => by
          split <;> exact OracleComp.IsCostBounded.pure _ 0)

private theorem closeEval_roCommitProtocol_fro (saltBits outBits : ℕ → ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (qRO : ROCommitQuery) (κ : ℕ)
    (sH : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (sRO : RandomOracleState ROCommitQuery ℕ) :
    Machine.closeEval ((((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inr (.inr (.inr (.inl (i, qRO)))))).run (sH, sRO))) =
      match List.lookup qRO sRO.cache with
      | some v => PMF.pure (.inr (.inr (.inl (some v))), (sH, sRO))
      | none => (dyadicSample outBits sRO.secParam).eval.bind fun v =>
          PMF.pure (.inr (.inr (.inl (some v))),
            (sH, { secParam := sRO.secParam, cache := (qRO, v) :: sRO.cache })) := by
  erw [closeEval_corruptRouter_inr_inr C (roCommitProtocol saltBits outBits κ C)]
  erw [Machine.closeEval_comp_handle (hybridWrap (roCommitHybrid saltBits κ C))
    (corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C))
    (.inr (.inr (.inl (i, qRO)))) sH sRO]
  erw [hybridWrap_handle_inr_inr, Machine.runFrom_map, Machine.runFrom_query]
  erw [Machine.closeEval_map, closeEval_corruptRouter_inr_inl_mem C
    ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C) hi qRO sRO]
  dsimp only [IdealFunctionality.toProtocol, fro, froDyadic]
  simp only [StateT.run_bind, StateT.run_pure]
  dsimp only [evalRandomOracle, Cslib.memoize, StateT.run]
  cases List.lookup qRO sRO.cache with
  | some v =>
    simp only [Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure]
    dsimp only [PMF.map, Function.comp_def, Prod.map_apply, id_eq, Equiv.prodAssoc_apply]
    repeat (first | refine (PMF.pure_bind _ _).trans ?_ | erw [_root_.PMF.bind_bind])
    dsimp only
    rfl
  | none =>
    simp only [Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure]
    dsimp only [PMF.map, Function.comp_def, Prod.map_apply, id_eq, Equiv.prodAssoc_apply]
    repeat rw [_root_.PMF.bind_bind]
    erw [_root_.PMF.bind_bind, _root_.PMF.bind_bind, _root_.PMF.bind_bind]
    refine congrArg _ (funext fun v => ?_)
    repeat (first | refine (PMF.pure_bind _ _).trans ?_ | erw [_root_.PMF.bind_bind])
    dsimp only [Equiv.prodAssoc_apply, Prod.map_apply, id_eq]
    rfl

private theorem roCommitProtocol_saltGuess_handle_commit (saltBits outBits : ℕ → ℕ)
    (b : Bool) (κ : ℕ) :
    Machine.closeEval ((((corruptRouter {1} (roCommitProtocol saltBits outBits κ {1})).handle
        (.inl (0, ValComInput.commit b))).run
        ((CommitterState.idle, ROReceiverState.waiting),
          ({ secParam := κ, cache := [] } : RandomOracleState ROCommitQuery ℕ)))) =
      (dyadicSample saltBits κ).eval.bind fun salt =>
        (dyadicSample outBits κ).eval.bind fun h =>
          PMF.pure (none, ((CommitterState.committed h (b, salt), ROReceiverState.waiting),
            ({ secParam := κ, cache := [((b, salt), h)] } :
              RandomOracleState ROCommitQuery ℕ))) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [corruptRouter_handle_inl_of_notMem _ _ h0]
  erw [Machine.closeEval_comp_handle (hybridWrap (roCommitHybrid saltBits κ {1}))
    (corruptRouter {1} ((froDyadic 2 ROCommitQuery outBits).toProtocol κ {1}))
    (.inl (0, ValComInput.commit b)) (CommitterState.idle, ROReceiverState.waiting)
    { secParam := κ, cache := [] }]
  erw [hybridWrap_handle_inl]
  dsimp only [roCommitHybrid, StateT.run]
  simp only [h0, ↓reduceIte, liftParty_bind, liftParty_sample, liftParty_query, queryParty]
  erw [Machine.runFrom_bind, Machine.runFrom_sample]
  simp only [Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
    PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun salt => ?_)
  dsimp only [Function.comp_def]
  erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ h0]
  dsimp only [IdealFunctionality.toProtocol, fro, froDyadic]
  simp only [StateT.run_bind, StateT.run_pure]
  dsimp only [evalRandomOracle, Cslib.memoize, StateT.run]
  simp only [List.lookup]
  erw [Machine.closeEval_bind, Machine.closeEval_sample]
  erw [ProbComp.eval_bind, ProbComp.eval_bind, ProbComp.eval_bind]
  erw [PMF.map_bind, _root_.PMF.bind_bind, _root_.PMF.bind_bind, _root_.PMF.bind_bind]
  refine congrArg _ (funext fun h => ?_)
  erw [ProbComp.eval_pure]
  refine (PMF.pure_bind _ _).trans ?_
  erw [ProbComp.eval_pure]
  refine (PMF.pure_bind _ _).trans ?_
  erw [ProbComp.eval_pure]
  refine (PMF.pure_bind _ _).trans ?_
  erw [liftParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

private theorem eval_exec_roSaltGuessEnv_real (saltBits outBits : ℕ → ℕ) (b : Bool) (κ : ℕ)
    (z : List Bool) :
    (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) {1}
      (roSaltGuessEnv b) κ z).eval =
      (dyadicSample saltBits κ).eval.bind fun salt =>
        (dyadicSample outBits κ).eval.bind fun h =>
          if b && decide (salt = 0) then PMF.pure true
          else (dyadicSample outBits κ).eval.bind fun v => PMF.pure (decide (v = h)) := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hInit : (corruptRouter {1} (roCommitProtocol saltBits outBits κ {1})).init =
      pure ((CommitterState.idle, ROReceiverState.waiting),
        ({ secParam := κ, cache := [] } : RandomOracleState ROCommitQuery ℕ)) := rfl
  erw [hInit, ProbComp.eval_pure, PMF.pure_bind]
  rw [roSaltGuessEnv]
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  rw [Machine.closeEval_bind]
  erw [roCommitProtocol_saltGuess_handle_commit]
  erw [PMF.map_bind, _root_.PMF.bind_bind]
  refine congrArg _ (funext fun salt => ?_)
  erw [_root_.PMF.bind_bind]
  refine congrArg _ (funext fun h => ?_)
  erw [PMF.pure_bind]
  have hRead : Machine.closeEval ((((corruptRouter {1} (roCommitProtocol saltBits outBits κ
      {1})).handle (.inr (.inr (.inl PlainNetQ.readCommit)))).run
      ((CommitterState.committed h (b, salt), ROReceiverState.waiting),
        ({ secParam := κ, cache := [((b, salt), h)] } :
          RandomOracleState ROCommitQuery ℕ)))) =
      PMF.pure (.inr (.inl (PlainNetR.commitMsg (some h))),
        ((CommitterState.committed h (b, salt), ROReceiverState.waiting),
          ({ secParam := κ, cache := [((b, salt), h)] } :
            RandomOracleState ROCommitQuery ℕ))) := by
    erw [closeEval_corruptRouter_inr_inr {1} (roCommitProtocol saltBits outBits κ {1})]
    erw [Machine.closeEval_comp_handle (hybridWrap (roCommitHybrid saltBits κ {1}))
      (corruptRouter {1} ((froDyadic 2 ROCommitQuery outBits).toProtocol κ {1}))
      (.inr (.inl PlainNetQ.readCommit)) (CommitterState.committed h (b, salt),
        ROReceiverState.waiting) { secParam := κ, cache := [((b, salt), h)] }]
    erw [hybridWrap_handle_inr_inl]
    dsimp only [roCommitHybrid, StateT.run]
    erw [Machine.runFrom_pure]
    simp only [Machine.closeEval_pure]
    erw [PMF.pure_map]
    erw [PMF.pure_map]
    rfl
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  dsimp only
  erw [Machine.closeEval_bind, hRead, PMF.pure_bind]
  dsimp only
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  erw [closeEval_roCommitProtocol_fro saltBits outBits {1} (by decide)]
  by_cases hbs : b && decide (salt = 0)
  · have hEq : ((true, 0) == (b, salt)) = true := by
      rcases Bool.and_eq_true_iff.mp hbs with ⟨rfl, hs⟩
      simp [decide_eq_true_eq.mp hs]
    simp only [List.lookup, hEq]
    erw [PMF.pure_bind]
    erw [Machine.runFrom_pure]
    simp [hbs, Machine.closeEval_pure, PMF.pure_map]
  · have hEq : ((true, 0) == (b, salt)) = false := by cases b <;> simp_all [BEq.beq, eq_comm]
    simp only [List.lookup, hEq]
    erw [PMF.map_bind, _root_.PMF.bind_bind]
    simp only [hbs, Bool.false_eq_true, ↓reduceIte]
    refine congrArg _ (funext fun v => ?_)
    refine (PMF.pure_bind _ _).trans ?_
    dsimp only
    erw [Machine.runFrom_pure]
    simp [Machine.closeEval_pure, PMF.pure_map]

private theorem runFrom_liftNet_inv {α : Type}
    (M : Machine OracleSpec.empty (protocolSpec 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput))))
    (P : M.State → Prop) (f : M.State → M.State)
    (hHandle : ∀ q s, P s →
      (Machine.closeEval ((M.handle (.inr q)).run s)).map (Prod.map _root_.id f) =
        Machine.closeEval ((M.handle (.inr q)).run (f s)) ∧
      ∀ r ∈ (Machine.closeEval ((M.handle (.inr q)).run s)).support, P r.2)
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput))) α)
    (s : M.State) (hs : P s) :
    (Machine.closeEval (M.runFrom (liftNet p) s)).map (Prod.map _root_.id f) =
      Machine.closeEval (M.runFrom (liftNet p) (f s)) ∧
    ∀ r ∈ (Machine.closeEval (M.runFrom (liftNet p) s)).support, P r.2 := by
  induction p using OracleComp.induction generalizing s with
  | pure a => simp [liftNet, Machine.liftRightProgram, PMF.pure_map, hs]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | q
    · have hStep (t : M.State) : Machine.closeEval (M.runFrom (liftNet (OracleComp.query (.inl k)
          >>= cont)) t) = (ProbComp.unifFin k).eval.bind fun a =>
          Machine.closeEval (M.runFrom (liftNet (cont a)) t) := by
        dsimp only [liftNet, Machine.liftRightProgram]
        rw [OracleComp.interpret_bind, OracleComp.interpret_query]
        simp only [OracleComp.sumHandler]
        erw [Machine.runFrom_bind, Machine.runFrom_query_inl, bind_map_left]
        simp [Machine.closeEval_bind, Machine.closeEval_sample]
      rw [hStep s, hStep (f s), PMF.map_bind]
      refine ⟨congrArg _ (funext fun a => (ih a s hs).1), fun r hr => ?_⟩
      rw [PMF.mem_support_bind_iff] at hr
      rcases hr with ⟨a, _, hra⟩
      exact (ih a s hs).2 r hra
    · obtain ⟨hstep, hcl⟩ := hHandle q s hs
      have hStep (t : M.State) : M.runFrom (liftNet (OracleComp.query (.inr q) >>= cont)) t =
          ((M.handle (.inr q)).run t) >>= fun r => M.runFrom (liftNet (cont r.1)) r.2 := by
        dsimp only [liftNet, Machine.liftRightProgram]
        rw [OracleComp.interpret_bind, OracleComp.interpret_query]
        change M.runFrom (ProbOracleComp.query (.inr q) >>= fun r => liftNet (cont r)) t = _
        erw [Machine.runFrom_bind, Machine.runFrom_query]
        rfl
      erw [hStep s, hStep (f s), Machine.closeEval_bind, Machine.closeEval_bind, ← hstep,
        PMF.map_bind, PMF.bind_map]
      refine ⟨PMF.ext fun y => ?_, fun r' hr' => ?_⟩
      · simp only [PMF.bind_apply, Function.comp_apply]
        refine tsum_congr fun ⟨r1, r2⟩ => ?_
        dsimp only [Prod.map, id_eq]
        by_cases hr : (r1, r2) ∈ (Machine.closeEval ((M.handle (.inr q)).run s)).support
        · rw [(ih r1 r2 (hcl (r1, r2) hr)).1]
        · rw [PMF.mem_support_iff, not_not] at hr
          simp [hr]
      · rw [PMF.mem_support_bind_iff] at hr'
        rcases hr' with ⟨r, hr, hr'⟩
        exact (ih r.1 r.2 (hcl r hr)).2 r' hr'

private theorem closeEval_execMachine_inr_inv
    (S : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR))
    (κ : ℕ) (C : Finset (Fin 2)) (P : ValComState Bool → Prop)
    (f : ValComState Bool → ValComState Bool)
    (hHandle : ∀ q s, P s →
      (Machine.closeEval (((corruptRouter C (fcom.toProtocol κ C)).handle (.inr q)).run s)).map
          (Prod.map _root_.id f) =
        Machine.closeEval (((corruptRouter C (fcom.toProtocol κ C)).handle (.inr q)).run (f s)) ∧
      ∀ r ∈ (Machine.closeEval (((corruptRouter C (fcom.toProtocol κ C)).handle
        (.inr q)).run s)).support, P r.2)
    (q : RoutedNetQ 2 CommitmentInput ROCommitFullNetQ) (sA : (S κ C).State)
    (sF : (corruptRouter C (fcom.toProtocol κ C)).State) (hs : P sF) :
    (Machine.closeEval (((execMachine fcom.toProtocol S κ C).handle (.inr q)).run (sA, sF))).map
        (fun p => (p.1, (p.2.1, (f p.2.2 :
          (corruptRouter C (fcom.toProtocol κ C)).State)))) =
      Machine.closeEval (((execMachine fcom.toProtocol S κ C).handle (.inr q)).run
        (sA, (f sF : (corruptRouter C (fcom.toProtocol κ C)).State))) ∧
    ∀ r ∈ (Machine.closeEval (((execMachine fcom.toProtocol S κ C).handle (.inr q)).run
      (sA, sF))).support, P r.2.2 := by
  erw [execMachine_handle_inr, Machine.closeEval_map]
  obtain ⟨heq, hcl⟩ := runFrom_liftNet_inv (corruptRouter C (fcom.toProtocol κ C)) P f hHandle
    (((S κ C).handle q).run sA) sF hs
  refine ⟨by erw [execMachine_handle_inr, Machine.closeEval_map, ← heq, PMF.map_comp,
    PMF.map_comp]; rfl, fun r hr => ?_⟩
  rw [PMF.mem_support_map_iff] at hr
  rcases hr with ⟨r₀, hr₀, rfl⟩
  exact hcl r₀ hr₀

private def ValComClosed : ValComState Bool → Prop
  | .idle => True
  | .active _ ph => ph.opened = false ∧ ph.openDelivered = false

private def ValComMask : ValComState Bool → ValComState Bool
  | .idle => .idle
  | .active _ ph => .active false ⟨false, ph.recDelivered, false⟩

private theorem closeEval_corruptRouter_fcom_inr_mask (κ : ℕ)
    (q : RoutedNetQ 2 CommitmentInput CommitmentBackdoor) (s : ValComState Bool)
    (hs : ValComClosed s) :
    (Machine.closeEval (((corruptRouter {1} (fcom.toProtocol κ {1})).handle (.inr q)).run s)).map
        (Prod.map _root_.id ValComMask) =
      Machine.closeEval
        (((corruptRouter {1} (fcom.toProtocol κ {1})).handle (.inr q)).run (ValComMask s)) ∧
      ∀ r ∈ (Machine.closeEval (((corruptRouter {1} (fcom.toProtocol κ {1})).handle
        (.inr q)).run s)).support, ValComClosed r.2 := by
  rcases q with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ ({1} : Finset (Fin 2))
    · have hi1 : i = 1 := Finset.mem_singleton.mp hi
      subst hi1
      erw [closeEval_corruptRouter_inr_inl_mem {1} (fcom.toProtocol κ {1}) hi x s,
        closeEval_corruptRouter_inr_inl_mem {1} (fcom.toProtocol κ {1}) hi x (ValComMask s)]
      cases x <;> cases s with
      | idle =>
        simp only [IdealFunctionality.toProtocol, fcom, fcomVal, ValComState.stepInput,
          ValComState.receiverView, StateT.run, Machine.closeEval_sample, ProbComp.eval_pure]
        erw [PMF.pure_map]
        refine ⟨by simp [ValComMask], fun r hr => ?_⟩
        erw [PMF.mem_support_pure_iff] at hr
        subst hr
        trivial
      | active v ph =>
        rcases hs with ⟨hOp, hDel⟩
        simp only [IdealFunctionality.toProtocol, fcom, fcomVal, ValComState.stepInput,
          ValComState.receiverView, StateT.run, Machine.closeEval_sample, ProbComp.eval_pure]
        erw [PMF.pure_map]
        refine ⟨by simp [ValComMask, hDel], fun r hr => ?_⟩
        erw [PMF.mem_support_pure_iff] at hr
        subst hr
        exact ⟨hOp, hDel⟩
    · erw [closeEval_corruptRouter_inr_inl_notMem {1} (fcom.toProtocol κ {1}) hi x s,
        closeEval_corruptRouter_inr_inl_notMem {1} (fcom.toProtocol κ {1}) hi x (ValComMask s)]
      refine ⟨?_, fun r hr => ?_⟩
      · erw [PMF.pure_map]
        rfl
      · erw [PMF.mem_support_pure_iff] at hr
        subst hr
        exact hs
  · erw [closeEval_corruptRouter_inr_inr {1} (fcom.toProtocol κ {1}) bq s,
      closeEval_corruptRouter_inr_inr {1} (fcom.toProtocol κ {1}) bq (ValComMask s)]
    cases bq <;> cases s with
    | idle =>
      simp only [IdealFunctionality.toProtocol, fcom, fcomVal, ValComState.stepBackdoor,
        ValComState.backdoorView, ValComState.applyDeliverCommit, ValComState.applyDeliverOpen,
        StateT.run, Machine.closeEval_sample, ProbComp.eval_pure]
      erw [PMF.pure_map]
      refine ⟨by simp [ValComMask], fun r hr => ?_⟩
      erw [PMF.mem_support_pure_iff] at hr
      subst hr
      trivial
    | active v ph =>
      rcases hs with ⟨hOp, hDel⟩
      simp only [IdealFunctionality.toProtocol, fcom, fcomVal, ValComState.stepBackdoor,
        ValComState.backdoorView, ValComState.applyDeliverCommit, ValComState.applyDeliverOpen,
        StateT.run, Machine.closeEval_sample, ProbComp.eval_pure]
      erw [PMF.pure_map]
      refine ⟨by simp [ValComMask, hOp, hDel], fun r hr => ?_⟩
      erw [PMF.mem_support_pure_iff] at hr
      subst hr
      simp [ValComClosed, hOp, hDel]

private theorem eval_exec_roSaltGuessEnv_ideal_eq
    (S : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol S {1} (roSaltGuessEnv false) κ z).eval =
      (exec fcom.toProtocol S {1} (roSaltGuessEnv true) κ z).eval := by
  let M := execMachine fcom.toProtocol S κ {1}
  let CR := (corruptRouter {1} (fcom.toProtocol κ {1})).State
  have hMaskStep := closeEval_execMachine_inr_inv S κ {1} ValComClosed ValComMask
    (closeEval_corruptRouter_fcom_inr_mask κ)
  have hMaskQuery (q) (k : RoutedNetR CommitmentOutput ROCommitFullNetR →
      ProbOracleComp ROCommitExecSpec Bool) sA (sF : CR) (hs : ValComClosed sF)
      (hk : ∀ r ∈ (Machine.closeEval ((M.handle (.inr q)).run (sA, sF))).support,
        PMF.map Prod.fst (Machine.closeEval (M.runFrom (k r.1) r.2)) = PMF.map Prod.fst
          (Machine.closeEval (M.runFrom (k r.1) (r.2.1, (ValComMask r.2.2 : CR))))) :
      PMF.map Prod.fst (Machine.closeEval (M.runFrom (queryAdv q >>= k) (sA, sF))) =
      PMF.map Prod.fst (Machine.closeEval (M.runFrom (queryAdv q >>= k)
        (sA, (ValComMask sF : CR)))) := by
    obtain ⟨hstep, _⟩ := hMaskStep q sA sF hs
    conv_lhs =>
      erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind]
    conv_rhs =>
      erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind,
        ← hstep]
    erw [PMF.bind_map]
    refine PMF.ext fun y => ?_
    simp only [PMF.bind_apply]
    refine tsum_congr fun r => ?_
    by_cases hr : r ∈ (Machine.closeEval ((M.handle (.inr q)).run (sA, sF))).support
    · exact congrArg₂ (· * ·) rfl (congrFun (congrArg DFunLike.coe (hk r hr)) y)
    · rw [PMF.mem_support_iff, not_not] at hr
      dsimp only [M] at hr ⊢
      simp [hr]
  have hTail (b : Bool) (sA : (liftAdversary (S κ {1})).State) (sF : ValComState Bool) :
      PMF.map Prod.fst (Machine.closeEval (M.runFrom (roSaltGuessEnv b κ z) (sA, sF))) =
      PMF.map Prod.fst (Machine.closeEval (M.runFrom (do
        let rc ← queryAdv (.inr (.inl PlainNetQ.readCommit))
        let ro ← queryAdv (.inr (.inr (.inl (1, (true, 0)))))
        match rc, ro with
        | .inr (.inl (.commitMsg (some h))), .inr (.inr (.inl (some v))) => pure (decide (v = h))
        | _, _ => pure false) (sA, match sF with
          | .idle => ValComState.active b ⟨false, false, false⟩ | s => s))) := by
    erw [roSaltGuessEnv, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      show Machine.closeEval ((M.handle (.inl (0, ValComInput.commit b))).run (sA, sF)) =
        PMF.pure (none, ((sA, match sF with
          | .idle => ValComState.active b ⟨false, false, false⟩ | s => s) : M.State)) from by
        dsimp only [M]
        erw [execMachine_handle_inl_of_notMem _ _ _ _
          (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))]
        cases sF <;> simp only [IdealFunctionality.toProtocol, fcom, fcomVal, ValComState.stepInput,
          ValComState.committed, StateT.run, ↓reduceIte, Machine.closeEval_map,
          Machine.closeEval_sample, ProbComp.eval_pure] <;> erw [PMF.pure_map] <;> rfl,
      PMF.map_bind]
    exact PMF.pure_bind _ _
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine congrArg _ (funext fun ⟨sA, sF⟩ => ?_)
  rcases sF with _ | ⟨v₀, ph₀⟩
  · have hIdle (b : Bool) : PMF.map Prod.fst (Machine.closeEval (M.runFrom (roSaltGuessEnv b κ z)
        (sA, ValComState.idle))) = _ :=
      let act : CR := ValComState.active b ⟨false, false, false⟩
      (hTail b sA .idle).trans (hMaskQuery (.inr (.inl PlainNetQ.readCommit)) _ sA act
        ⟨rfl, rfl⟩ fun r1 hr1 => hMaskQuery (.inr (.inr (.inl (1, (true, 0))))) _ r1.2.1 r1.2.2
          ((hMaskStep _ sA act ⟨rfl, rfl⟩).2 r1 hr1) fun r2 _ => by
            split <;> repeat erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map])
    exact (hIdle false).trans (hIdle true).symm
  · exact (hTail false sA (.active v₀ ph₀)).trans (hTail true sA (.active v₀ ph₀)).symm

/-- Sharp hiding lower bound against `C = {1}` (`0 ∉ C`): there exist `3`-call environments
`env₀, env₁` that no simulator `S` can simulate within error strictly below
`((2 : ℝ≥0) ^ saltBits κ)⁻¹ * (1 - ((2 : ℝ≥0) ^ outBits κ)⁻¹) / 2`. -/
theorem exists_saltGuess_not_roCommit_indistinguishableWithin :
    ∃ env₀ env₁ : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR),
      (∀ κ z, OracleComp.IsQueryBounded (env₀ κ z) 3) ∧
      (∀ κ z, OracleComp.IsQueryBounded (env₁ κ z) 3) ∧
      ∀ (saltBits outBits : ℕ → ℕ) (κ : ℕ) (z : List Bool)
        {Resource : Type*} {Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
          (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
          (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop}
        {r : Resource} {ε : ℕ → Resource → NNReal},
        Within κ r ⟨{1}, env₀, z⟩ →
        Within κ r ⟨{1}, env₁, z⟩ →
        (2 : ℝ≥0) * ε κ r <
          ((2 : ℝ≥0) ^ saltBits κ)⁻¹ * (1 - ((2 : ℝ≥0) ^ outBits κ)⁻¹) →
        ∀ S : ExecAdversary 2 CommitmentInput CommitmentOutput
            CommitmentBackdoor (Option CommitmentOutput)
            (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
            (RoutedNetR CommitmentOutput ROCommitFullNetR),
          ¬ Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol saltBits outBits))
              (ucGame fcom.toProtocol S) Within ε := by
  refine ⟨roSaltGuessEnv false, roSaltGuessEnv true, roSaltGuessEnv_isQueryBounded false,
    roSaltGuessEnv_isQueryBounded true, ?_⟩
  intro saltBits outBits κ z Resource Within r ε hW0 hW1 hEps S hInd
  let pS : ℝ≥0 := ((2 : ℝ≥0) ^ saltBits κ)⁻¹
  let pO : ℝ≥0 := ((2 : ℝ≥0) ^ outBits κ)⁻¹
  have hPO : ((dyadicSample outBits κ).eval.bind fun h => (dyadicSample outBits κ).eval.bind
      fun v => PMF.pure (decide (v = h))) true = (pO : ℝ≥0∞) := by
    rw [eval_bind_dyadicSample_decide_eq]
    simp [pO]
  have hFalse : (ucDummyGame (roCommitProtocol saltBits outBits)
      ⟨{1}, roSaltGuessEnv false, z⟩ κ).succProbability = pO := by
    simp only [Game.succProbability, ucDummyGame, ucGame]
    rw [eval_exec_roSaltGuessEnv_real]
    simp [PMF.bind_const, hPO]
  have hTrue : (ucDummyGame (roCommitProtocol saltBits outBits)
      ⟨{1}, roSaltGuessEnv true, z⟩ κ).succProbability = pS + (1 - pS) * pO := by
    simp only [Game.succProbability, ucDummyGame, ucGame]
    rw [eval_exec_roSaltGuessEnv_real, PMF.bind_apply]
    simp only [Bool.true_and, decide_eq_true_eq]
    rw [tsum_eq_add_tsum_ite (0 : ℕ)]
    have h0 : (dyadicSample saltBits κ).eval 0 = (pS : ℝ≥0∞) := by
      simp [pS, eval_dyadicSample_apply, Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)]
    have hRest : (∑' s, @ite ℝ≥0∞ (s = 0) (Classical.propDecidable _) 0
        ((dyadicSample saltBits κ).eval s)) = ((1 - pS : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_sub, ENNReal.coe_one]
      exact ENNReal.eq_sub_of_add_eq' ENNReal.coe_ne_top (by
        simpa [h0, add_comm] using (tsum_eq_add_tsum_ite (0 : ℕ)
          (f := (dyadicSample saltBits κ).eval)).symm.trans (dyadicSample saltBits κ).eval.tsum_coe)
    rw [h0, show (∑' s, @ite ℝ≥0∞ (s = 0) (Classical.propDecidable _) 0
        ((dyadicSample saltBits κ).eval s * ((dyadicSample outBits κ).eval.bind fun h =>
          if s = 0 then PMF.pure true else
            (dyadicSample outBits κ).eval.bind fun v => PMF.pure (decide (v = h))) true)) =
        ((1 - pS : ℝ≥0) : ℝ≥0∞) * pO from by
      rw [← hRest, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun s => by by_cases hs : s = 0 <;> simp [hs, hPO]]
    simp only [PMF.bind_const, PMF.pure_apply, ↓reduceIte, mul_one]
    rw [← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.toNNReal_coe]
  have hIdEq : (ucGame fcom.toProtocol S ⟨{1}, roSaltGuessEnv false, z⟩ κ).succProbability =
      (ucGame fcom.toProtocol S ⟨{1}, roSaltGuessEnv true, z⟩ κ).succProbability := by
    simp only [ucGame, Game.succProbability, eval_exec_roSaltGuessEnv_ideal_eq]
  have hMid : ε κ r + ε κ r <
      (ucDummyGame (roCommitProtocol saltBits outBits) ⟨{1}, roSaltGuessEnv false, z⟩ κ).advantage
        (ucGame fcom.toProtocol S ⟨{1}, roSaltGuessEnv false, z⟩ κ) +
      (ucDummyGame (roCommitProtocol saltBits outBits) ⟨{1}, roSaltGuessEnv true, z⟩ κ).advantage
        (ucGame fcom.toProtocol S ⟨{1}, roSaltGuessEnv true, z⟩ κ) := by
    have hP1 (n) : ((2 : ℝ≥0) ^ n)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))
    have hEpsR : (2 : ℝ) * ε κ r < (pS : ℝ) * (1 - pO) := by
      simpa [pS, pO, NNReal.coe_sub (hP1 _)] using NNReal.coe_lt_coe.mpr hEps
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add, Game.coe_advantage,
      Game.coe_advantage, hFalse, hTrue, hIdEq, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub (hP1 _), NNReal.coe_one]
    let idP : ℝ := (ucGame fcom.toProtocol S ⟨{1}, roSaltGuessEnv true, z⟩ κ).succProbability
    linarith [hEpsR, le_abs_self ((pS : ℝ) + (1 - pS) * pO - idP),
      abs_sub_comm (pO : ℝ) idP ▸ le_abs_self (idP - pO)]
  exact not_lt_of_ge (add_le_add (hInd κ r ⟨{1}, roSaltGuessEnv false, z⟩ hW0)
    (hInd κ r ⟨{1}, roSaltGuessEnv true, z⟩ hW1)) hMid

private def roCollPrefix : ProbOracleComp ROCommitExecSpec (ℕ × ℕ) := do
  let r₀ ← queryAdv (.inr (.inr (.inl (0, (false, 0)))))
  let r₁ ← queryAdv (.inr (.inr (.inl (0, (true, 0)))))
  match r₀, r₁ with
  | Sum.inr (Sum.inr (Sum.inl (some h₀))), Sum.inr (Sum.inr (Sum.inl (some h₁))) => pure (h₀, h₁)
  | _, _ => pure (0, 1)

private def roCollProbeEnv :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) :=
  fun _ _ => (fun p => decide (p.1 = p.2)) <$> roCollPrefix

private def roBindPost (b : Bool) (h : ℕ) : ProbOracleComp ROCommitExecSpec Bool := do
  let _ ← queryAdv (.inr (.inl (PlainNetQ.deliverCommit h)))
  let r₁ ← queryParty 1 ValComInput.query
  let _ ← queryAdv (.inr (.inl (PlainNetQ.deliverOpen (b, 0))))
  let r₂ ← queryParty 1 ValComInput.query
  pure (decide (r₁ = some ValComOutput.receipt ∧ r₂ = some (ValComOutput.opened b)))

private def roBindEquivocEnv (b : Bool) :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) :=
  fun _ _ => do
    let p ← roCollPrefix
    if p.1 = p.2 then roBindPost b p.1 else pure false

private theorem roCollPrefix_isQueryBounded : OracleComp.IsQueryBounded roCollPrefix 2 := by
  rw [roCollPrefix]
  exact (OracleComp.IsCostBounded.bind (n := 1) (m := 1) (isQueryBounded_roCommitExec_query _)
    fun r₀ => OracleComp.IsCostBounded.bind (n := 1) (m := 0)
      (isQueryBounded_roCommitExec_query _) fun r₁ => by
        split <;> exact OracleComp.IsCostBounded.pure _ 0)

private theorem roCollProbeEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (roCollProbeEnv κ z) 2 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr roCollPrefix_isQueryBounded

private theorem roBindEquivocEnv_isQueryBounded (b : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (roBindEquivocEnv b κ z) 6 := by
  rw [roBindEquivocEnv]
  refine (OracleComp.IsCostBounded.bind (n := 2) (m := 4) roCollPrefix_isQueryBounded
    fun p => ?_)
  split_ifs
  · exact (OracleComp.IsCostBounded.bind (n := 1) (m := 3) (isQueryBounded_roCommitExec_query _)
      fun _ => OracleComp.IsCostBounded.bind (n := 1) (m := 2)
        (isQueryBounded_roCommitExec_query _) fun _ =>
        OracleComp.IsCostBounded.bind (n := 1) (m := 1)
          (isQueryBounded_roCommitExec_query _) fun _ =>
          OracleComp.IsCostBounded.bind (n := 1) (m := 0)
            (isQueryBounded_roCommitExec_query _) fun _ => OracleComp.IsCostBounded.pure _ 0)
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (by decide)

private theorem runFrom_roCollPrefix_real (saltBits outBits : ℕ → ℕ) (κ : ℕ) :
    Machine.closeEval ((corruptRouter {0} (roCommitProtocol saltBits outBits κ {0})).runFrom
      roCollPrefix ((CommitterState.idle, ROReceiverState.waiting),
        ({ secParam := κ, cache := [] } : RandomOracleState ROCommitQuery ℕ))) =
      (dyadicSample outBits κ).eval.bind fun h₀ =>
        (dyadicSample outBits κ).eval.bind fun h₁ =>
          PMF.pure ((h₀, h₁), ((CommitterState.idle, ROReceiverState.waiting),
            ({ secParam := κ, cache := [((true, 0), h₁), ((false, 0), h₀)] } :
              RandomOracleState ROCommitQuery ℕ))) := by
  rw [roCollPrefix]
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  rw [Machine.closeEval_bind, closeEval_roCommitProtocol_fro saltBits outBits {0} (by decide)]
  simp only [List.lookup, _root_.PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun h₀ => ?_)
  have hNe : ((true, 0) == (false, 0)) = false := rfl
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  rw [Machine.closeEval_bind, closeEval_roCommitProtocol_fro saltBits outBits {0} (by decide)]
  simp only [List.lookup, hNe, _root_.PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun h₁ => ?_)
  erw [Machine.runFrom_pure]
  simp only [Machine.closeEval_pure]
  rfl

private theorem roBindPost_real_eq (saltBits outBits : ℕ → ℕ) (b : Bool) (h : ℕ) (κ : ℕ) :
    Machine.closeEval (Prod.fst <$> (corruptRouter {0}
      (roCommitProtocol saltBits outBits κ {0})).runFrom (roBindPost b h)
      ((CommitterState.idle, ROReceiverState.waiting),
        ({ secParam := κ, cache := [((true, 0), h), ((false, 0), h)] } :
          RandomOracleState ROCommitQuery ℕ))) = PMF.pure true := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  let P0 := corruptRouter {0} (roCommitProtocol saltBits outBits κ {0})
  let cacheRO : RandomOracleState ROCommitQuery ℕ :=
    { secParam := κ, cache := [((true, 0), h), ((false, 0), h)] }
  have hDelC : Machine.closeEval ((P0.handle (.inr (.inr (.inl (PlainNetQ.deliverCommit h))))).run
      ((CommitterState.idle, ROReceiverState.waiting), cacheRO)) =
      PMF.pure (.inr (.inl PlainNetR.ack), ((CommitterState.idle, ROReceiverState.committed h),
        cacheRO)) := by
    erw [closeEval_corruptRouter_inr_inr {0} (roCommitProtocol saltBits outBits κ {0}),
      Machine.closeEval_comp_handle (hybridWrap (roCommitHybrid saltBits κ {0}))
        (corruptRouter {0} ((froDyadic 2 ROCommitQuery outBits).toProtocol κ {0}))
        (.inr (.inl (PlainNetQ.deliverCommit h)))
        (CommitterState.idle, ROReceiverState.waiting) cacheRO, hybridWrap_handle_inr_inl]
    dsimp only [roCommitHybrid, h0, StateT.run]
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
    rfl
  have hQ (r : ROReceiverState) : Machine.closeEval ((P0.handle (.inl (1, ValComInput.query))).run
      ((CommitterState.idle, r), cacheRO)) =
      PMF.pure ((match r with
        | .waiting => none
        | .committed _ => some ValComOutput.receipt
        | .opened v => some (ValComOutput.opened v)), ((CommitterState.idle, r), cacheRO)) := by
    rw [corruptRouter_handle_inl_of_notMem _ _ h1]
    erw [Machine.closeEval_comp_handle (hybridWrap (roCommitHybrid saltBits κ {0}))
      (corruptRouter {0} ((froDyadic 2 ROCommitQuery outBits).toProtocol κ {0}))
      (.inl (1, ValComInput.query)) (CommitterState.idle, r) cacheRO, hybridWrap_handle_inl]
    dsimp only [liftParty, roCommitHybrid, StateT.run]
    cases r <;> erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map] <;> rfl
  have hDelO : Machine.closeEval ((P0.handle
      (.inr (.inr (.inl (PlainNetQ.deliverOpen (b, 0)))))).run
      ((CommitterState.idle, ROReceiverState.committed h), cacheRO)) = PMF.pure
      (.inr (.inl PlainNetR.ack), ((CommitterState.idle, ROReceiverState.opened b), cacheRO)) := by
    erw [closeEval_corruptRouter_inr_inr {0} (roCommitProtocol saltBits outBits κ {0}),
      Machine.closeEval_comp_handle (hybridWrap (roCommitHybrid saltBits κ {0}))
        (corruptRouter {0} ((froDyadic 2 ROCommitQuery outBits).toProtocol κ {0}))
        (.inr (.inl (PlainNetQ.deliverOpen (b, 0))))
        (CommitterState.idle, ROReceiverState.committed h) cacheRO, hybridWrap_handle_inr_inl]
    dsimp only [roCommitHybrid, StateT.run]
    simp only [h0, h1, ↓reduceIte, liftParty_bind, liftParty_query, liftParty_pure, queryParty]
    erw [Machine.runFrom_map, Machine.closeEval_map, Machine.runFrom_bind, Machine.runFrom_query,
      corruptRouter_handle_inl_of_notMem _ _ h1]
    dsimp only [IdealFunctionality.toProtocol, fro, froDyadic]
    simp only [StateT.run_bind, StateT.run_pure]
    dsimp only [evalRandomOracle, Cslib.memoize, StateT.run]
    rw [show List.lookup (b, (0 : ℕ)) [((true, (0 : ℕ)), h), ((false, (0 : ℕ)), h)] = some h by
      cases b <;> rfl]
    erw [Machine.closeEval_bind, Machine.closeEval_sample]
    repeat (first | erw [ProbComp.eval_bind] | erw [ProbComp.eval_pure] | erw [PMF.map_bind])
    repeat (first | refine (PMF.pure_bind _ _).trans ?_ | erw [_root_.PMF.bind_bind])
    erw [Equiv.prodAssoc_apply, Prod.map_apply, id_eq, Function.comp_apply]
    simp only [↓reduceIte]
    rfl
  erw [roBindPost, Machine.closeEval_map, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeEval_bind, hDelC, PMF.pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeEval_bind, hQ (.committed h), PMF.pure_bind, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.closeEval_bind, hDelO, PMF.pure_bind, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.closeEval_bind, hQ (.opened b), PMF.pure_bind,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp

private theorem eval_exec_roEquivoc_real (saltBits outBits : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) {0}
      roCollProbeEnv κ z).eval true = ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ ∧
    ∀ b : Bool, (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) {0}
      (roBindEquivocEnv b) κ z).eval true = ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by
  have hInit : (corruptRouter {0} (roCommitProtocol saltBits outBits κ {0})).init =
      pure ((CommitterState.idle, ROReceiverState.waiting),
        ({ secParam := κ, cache := [] } : RandomOracleState ROCommitQuery ℕ)) := rfl
  have hColl : (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) {0}
      roCollProbeEnv κ z).eval = (dyadicSample outBits κ).eval.bind fun h₀ =>
        (dyadicSample outBits κ).eval.bind fun h₁ => PMF.pure (decide (h₁ = h₀)) := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    erw [hInit, ProbComp.eval_pure, PMF.pure_bind]
    rw [roCollProbeEnv]
    erw [Machine.runFrom_map]
    rw [Machine.closeEval_map, PMF.map_comp]
    erw [runFrom_roCollPrefix_real, PMF.map_bind]
    refine congrArg _ (funext fun h₀ => ?_)
    erw [PMF.map_bind]
    refine congrArg _ (funext fun h₁ => ?_)
    erw [PMF.pure_map]
    dsimp only [Function.comp_def, Prod.map]
    by_cases hEq' : h₀ = h₁
    · subst hEq'
      simp
    · simp [hEq', Ne.symm hEq']
  refine ⟨?_, fun b => ?_⟩
  · rw [hColl, eval_bind_dyadicSample_decide_eq]
  · rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    erw [hInit, ProbComp.eval_pure, PMF.pure_bind]
    rw [roBindEquivocEnv]
    erw [Machine.runFrom_bind]
    rw [Machine.closeEval_bind, PMF.map_bind]
    erw [runFrom_roCollPrefix_real, _root_.PMF.bind_bind]
    have hBind : ((dyadicSample outBits κ).eval.bind fun h₀ =>
        ((dyadicSample outBits κ).eval.bind fun h₁ =>
          PMF.pure ((h₀, h₁), ((CommitterState.idle, ROReceiverState.waiting),
            ({ secParam := κ, cache := [((true, 0), h₁), ((false, 0), h₀)] } :
              RandomOracleState ROCommitQuery ℕ)))).bind fun r =>
          PMF.map Prod.fst (Machine.closeEval ((corruptRouter {0}
            (roCommitProtocol saltBits outBits κ {0})).runFrom
            (if r.1.1 = r.1.2 then roBindPost b r.1.1 else pure false) r.2))) =
        (dyadicSample outBits κ).eval.bind fun h₀ =>
          (dyadicSample outBits κ).eval.bind fun h₁ => PMF.pure (decide (h₁ = h₀)) := by
      refine congrArg _ (funext fun h₀ => ?_)
      erw [_root_.PMF.bind_bind]
      refine congrArg _ (funext fun h₁ => ?_)
      erw [PMF.pure_bind]
      by_cases hEq : h₀ = h₁
      · subst hEq
        simp only [↓reduceIte]
        erw [← Machine.closeEval_map, roBindPost_real_eq]
        simp
      · simp only [hEq, ↓reduceIte]
        erw [Machine.runFrom_pure]
        simp [Machine.closeEval_pure, PMF.pure_map, eq_comm, hEq]
    erw [hBind, eval_bind_dyadicSample_decide_eq]

private def ValComHasVal (v : Bool) : ValComState Bool → Prop
  | .idle => False
  | .active w _ => w = v

private theorem roBindOpen_ideal_le (S : ExecAdversary 2 CommitmentInput CommitmentOutput
    CommitmentBackdoor (Option CommitmentOutput) (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (RoutedNetR CommitmentOutput ROCommitFullNetR)) (κ : ℕ) (v b : Bool)
    (s : (execMachine fcom.toProtocol S κ {0}).State) (hs : ValComHasVal v s.2) :
    Machine.closeEval (Prod.fst <$> (execMachine fcom.toProtocol S κ {0}).runFrom
      (do let _ ← queryAdv (.inr (.inl (PlainNetQ.deliverOpen (b, 0))))
          let r₂ ← queryParty 1 ValComInput.query
          pure (decide (r₂ = some (ValComOutput.opened b)))) s) true ≤
      if b = v then (1 : ℝ≥0∞) else 0 := by
  by_cases hbv : b = v
  · simp only [hbv, ↓reduceIte]; exact PMF.coe_le_one _ _
  · simp only [hbv, ↓reduceIte, nonpos_iff_eq_zero]
    rw [Machine.closeEval_map, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      PMF.map_bind, PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun r₀ => ?_
    by_cases hr₀ : r₀ ∈ (Machine.closeEval (((execMachine fcom.toProtocol S κ {0}).handle
        (.inr (.inr (.inl (PlainNetQ.deliverOpen (b, 0)))))).run s)).support
    · have hHandle q t (ht : ValComHasVal v t) : (Machine.closeEval (((corruptRouter {0}
          (fcom.toProtocol κ {0})).handle (.inr q)).run t)).map (Prod.map _root_.id _root_.id) =
          Machine.closeEval (((corruptRouter {0} (fcom.toProtocol κ {0})).handle (.inr q)).run t) ∧
          ∀ r ∈ (Machine.closeEval (((corruptRouter {0} (fcom.toProtocol κ {0})).handle
            (.inr q)).run t)).support, ValComHasVal v r.2 := by
        refine ⟨by change PMF.map _root_.id _ = _; exact PMF.map_id _, fun r hr => ?_⟩
        rcases q with ⟨i, x⟩ | bq
        · by_cases hi : i ∈ ({0} : Finset (Fin 2))
          · have hi0 := Finset.mem_singleton.mp hi
            subst hi0
            erw [closeEval_corruptRouter_inr_inl_mem {0} (fcom.toProtocol κ {0}) hi x t] at hr
            cases t with | idle => cases ht | active w ph =>
              cases x <;> simp only [IdealFunctionality.toProtocol, fcom, fcomVal,
                ValComState.stepInput, ValComState.applyOpen, StateT.run, Machine.closeEval_sample,
                ProbComp.eval_pure, PMF.pure_map] at hr <;>
                erw [PMF.mem_support_pure_iff] at hr <;> subst hr <;> exact ht
          · erw [closeEval_corruptRouter_inr_inl_notMem {0} (fcom.toProtocol κ {0}) hi x t,
              PMF.mem_support_pure_iff] at hr
            subst hr
            exact ht
        · erw [closeEval_corruptRouter_inr_inr {0} (fcom.toProtocol κ {0}) bq t] at hr
          cases t with | idle => cases ht | active w ph =>
            cases bq <;> simp only [IdealFunctionality.toProtocol, fcom, fcomVal,
              ValComState.stepBackdoor, ValComState.backdoorView, ValComState.applyDeliverCommit,
              ValComState.applyDeliverOpen, StateT.run, Machine.closeEval_sample,
              ProbComp.eval_pure, PMF.pure_map] at hr <;> (try split_ifs at hr) <;>
              erw [PMF.mem_support_pure_iff] at hr <;> subst hr <;> exact ht
      have hs' := (closeEval_execMachine_inr_inv S κ {0} (ValComHasVal v) _root_.id hHandle
        (.inr (.inl (PlainNetQ.deliverOpen (b, 0)))) s.1 s.2 hs).2 r₀ hr₀
      rcases r₀ with ⟨_, ⟨sA', _ | ⟨w, ph⟩⟩⟩
      · cases hs'
      · change w = v at hs'
        subst hs'
        have hEq : PMF.map Prod.fst (Machine.closeEval
            ((execMachine fcom.toProtocol S κ {0}).runFrom
              (do let r₂ ← queryParty 1 ValComInput.query
                  pure (decide (r₂ = some (ValComOutput.opened b))))
              (sA', ValComState.active w ph))) = PMF.pure false := by
          erw [Machine.runFrom_bind, Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _
            (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))), Machine.closeEval_bind,
            Machine.closeEval_map]
          simp only [IdealFunctionality.toProtocol, fcom, fcomVal, ValComState.stepInput,
            ValComState.receiverView, StateT.run, Machine.closeEval_sample, ProbComp.eval_pure]
          erw [PMF.pure_map, PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure,
            PMF.pure_map]
          split_ifs <;> simp [hbv, eq_comm]
        erw [hEq, PMF.pure_apply]
        simp
    · simp only [PMF.mem_support_iff, not_not] at hr₀
      simp [hr₀]

private theorem roBindPost_ideal_sum_le (S : ExecAdversary 2 CommitmentInput CommitmentOutput
    CommitmentBackdoor (Option CommitmentOutput) (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (RoutedNetR CommitmentOutput ROCommitFullNetR)) (κ h : ℕ)
    (s₁ : (execMachine fcom.toProtocol S κ {0}).State) :
    Machine.closeEval (Prod.fst <$> (execMachine fcom.toProtocol S κ {0}).runFrom
      (roBindPost false h) s₁) true +
      Machine.closeEval (Prod.fst <$> (execMachine fcom.toProtocol S κ {0}).runFrom
      (roBindPost true h) s₁) true ≤ 1 := by
  let M := execMachine fcom.toProtocol S κ {0}
  let pre : ProbOracleComp ROCommitExecSpec (Option CommitmentOutput) := do
    let _ ← queryAdv (.inr (.inl (PlainNetQ.deliverCommit h)))
    queryParty 1 ValComInput.query
  have hPreEq (b : Bool) : Machine.closeEval (Prod.fst <$> M.runFrom (roBindPost b h) s₁) true =
      ((Machine.closeEval (M.runFrom pre s₁)).bind fun x =>
        if x.1 = some ValComOutput.receipt then
          Machine.closeEval (Prod.fst <$> M.runFrom
            (do let _ ← queryAdv (.inr (.inl (PlainNetQ.deliverOpen (b, 0))))
                let r₂ ← queryParty 1 ValComInput.query
                pure (decide (r₂ = some (ValComOutput.opened b)))) x.2)
        else PMF.pure false) true := by
    simp only [roBindPost, pre, Machine.runFrom_bind, Machine.closeEval_map,
      Machine.closeEval_bind, PMF.map_bind, _root_.PMF.bind_bind]
    refine congrArg (fun p : PMF Bool => p true) (congrArg _ (funext fun _ =>
      congrArg _ (funext fun ⟨r₁, s₂⟩ => ?_)))
    by_cases hr₁ : r₁ = some ValComOutput.receipt <;>
      simp [hr₁, Machine.runFrom_query, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map,
        PMF.bind_const]
  rw [hPreEq false, hPreEq true, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine le_trans (tsum_le_tsum (g := fun x => Machine.closeEval (M.runFrom pre s₁) x)
    fun ⟨r₁, s₂⟩ => ?_) (Machine.closeEval (M.runFrom pre s₁)).tsum_coe.le
  by_cases hMem : (r₁, s₂) ∈ (Machine.closeEval (M.runFrom pre s₁)).support
  · rw [← mul_add]
    refine (mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq (mul_one _)
    by_cases hr₁ : r₁ = some ValComOutput.receipt
    · subst hr₁
      have hs₂ : ∃ v, ValComHasVal v s₂.2 := by
        dsimp only [pre] at hMem
        rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
          PMF.mem_support_bind_iff] at hMem
        rcases hMem with ⟨⟨_, st₁⟩, _, hrMem⟩
        have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
        dsimp only [M] at hrMem
        rw [queryParty] at hrMem
        erw [Machine.runFrom_query] at hrMem
        rcases st₁ with ⟨sA₁, sF₁⟩
        erw [execMachine_handle_inl_of_notMem _ _ _ _ h1, Machine.closeEval_map,
          Machine.closeEval_sample] at hrMem
        simp only [IdealFunctionality.toProtocol, fcom, fcomVal, ValComState.stepInput, StateT.run,
          ProbComp.eval_pure] at hrMem
        erw [PMF.pure_map, PMF.mem_support_pure_iff] at hrMem
        cases sF₁ with
        | idle => cases hrMem
        | active v ph =>
          have h2 : s₂.2 = ValComState.active v ph := congrArg Prod.snd (congrArg Prod.snd hrMem)
          exact ⟨v, h2 ▸ rfl⟩
      rcases hs₂ with ⟨v, hv⟩
      simp only [↓reduceIte]
      exact (add_le_add (roBindOpen_ideal_le S κ v false s₂ hv)
        (roBindOpen_ideal_le S κ v true s₂ hv)).trans (by cases v <;> simp)
    · simp [hr₁]
  · simp only [PMF.mem_support_iff, not_not] at hMem
    dsimp only
    simp [hMem]

private theorem eval_exec_roEquivoc_ideal_le
    (S : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol S {0} (roBindEquivocEnv false) κ z).eval true +
      (exec fcom.toProtocol S {0} (roBindEquivocEnv true) κ z).eval true ≤
      (exec fcom.toProtocol S {0} roCollProbeEnv κ z).eval true := by
  have hMap (p : PMF ((ℕ × ℕ) × (execMachine fcom.toProtocol S κ {0}).State)) :
      (PMF.map (Prod.fst ∘ Prod.map (fun q : ℕ × ℕ => decide (q.1 = q.2)) _root_.id) p) true =
        ∑' x, p x * if x.1.1 = x.1.2 then (1 : ℝ≥0∞) else 0 := by
    simp [PMF.map_apply]
  simp only [exec, Machine.eval_run_eq_bind_closeEval, roBindEquivocEnv, roCollProbeEnv,
    Machine.runFrom_bind, Machine.runFrom_map, Machine.closeEval_map, Machine.closeEval_bind,
    PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum (fun s₀ => ?_)
  rw [← mul_add, PMF.bind_apply, PMF.bind_apply, hMap, ← tsum_add]
  refine mul_le_mul_of_nonneg_left (tsum_le_tsum (fun ⟨p, s₁⟩ => ?_)) zero_le
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hp : p.1 = p.2
  · simp only [hp, ↓reduceIte]
    simpa [← Machine.closeEval_map] using roBindPost_ideal_sum_le S κ p.2 s₁
  · simp [hp, Machine.runFrom_pure, Machine.closeEval_pure]

/-- Sharp binding lower bound against `C = {0}`: there exist `2`-call / `6`-call environments
`envColl, env₀, env₁` that no simulator `S` can simulate within error strictly below
`((2 : ℝ≥0) ^ outBits κ)⁻¹ / 3`. -/
theorem exists_equivocation_not_roCommit_indistinguishableWithin :
    ∃ envColl env₀ env₁ : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR),
      (∀ κ z, OracleComp.IsQueryBounded (envColl κ z) 2) ∧
      (∀ κ z, OracleComp.IsQueryBounded (env₀ κ z) 6) ∧
      (∀ κ z, OracleComp.IsQueryBounded (env₁ κ z) 6) ∧
      ∀ (saltBits outBits : ℕ → ℕ) (κ : ℕ) (z : List Bool)
        {Resource : Type*} {Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
          (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
          (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop}
        {r : Resource} {ε : ℕ → Resource → NNReal},
        Within κ r ⟨{0}, envColl, z⟩ →
        Within κ r ⟨{0}, env₀, z⟩ →
        Within κ r ⟨{0}, env₁, z⟩ →
        (3 : ℝ≥0) * ε κ r < ((2 : ℝ≥0) ^ outBits κ)⁻¹ →
        ∀ S : ExecAdversary 2 CommitmentInput CommitmentOutput
            CommitmentBackdoor (Option CommitmentOutput)
            (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
            (RoutedNetR CommitmentOutput ROCommitFullNetR),
          ¬ Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol saltBits outBits))
              (ucGame fcom.toProtocol S) Within ε := by
  refine ⟨roCollProbeEnv, roBindEquivocEnv false, roBindEquivocEnv true,
    roCollProbeEnv_isQueryBounded, roBindEquivocEnv_isQueryBounded false,
    roBindEquivocEnv_isQueryBounded true, ?_⟩
  intro saltBits outBits κ z Resource Within r ε hWC hW0 hW1 hEps S hInd
  let pO : ℝ≥0 := ((2 : ℝ≥0) ^ outBits κ)⁻¹
  obtain ⟨hCollR, hBindR⟩ := eval_exec_roEquivoc_real saltBits outBits κ z
  have hIdealSum := eval_exec_roEquivoc_ideal_le S κ z
  let adv (E) := (ucDummyGame (roCommitProtocol saltBits outBits) ⟨{0}, E, z⟩ κ).advantage
    (ucGame fcom.toProtocol S ⟨{0}, E, z⟩ κ)
  have hSumAdv : pO ≤ adv roCollProbeEnv + adv (roBindEquivocEnv false) +
      adv (roBindEquivocEnv true) := by
    let iC := (ucGame fcom.toProtocol S ⟨{0}, roCollProbeEnv, z⟩ κ).succProbability
    let i0 := (ucGame fcom.toProtocol S ⟨{0}, roBindEquivocEnv false, z⟩ κ).succProbability
    let i1 := (ucGame fcom.toProtocol S ⟨{0}, roBindEquivocEnv true, z⟩ κ).succProbability
    have hIle : i0 + i1 ≤ iC := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_add]
      simpa [i0, i1, iC, ucGame, Game.succProbability,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using hIdealSum
    have hrEq {E} (hE : (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) {0} E
        κ z).eval true = ((2 : ℝ≥0∞) ^ outBits κ)⁻¹) :
        (ucDummyGame (roCommitProtocol saltBits outBits) ⟨{0}, E, z⟩ κ).succProbability = pO := by
      rw [Game.succProbability, ucDummyGame, ucGame]
      dsimp only
      rw [hE, show ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ = (pO : ℝ≥0∞) by simp [pO], ENNReal.toNNReal_coe]
    have hrC := hrEq hCollR
    have hr0 := hrEq (hBindR false)
    have hr1 := hrEq (hBindR true)
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, Game.coe_advantage,
      Game.coe_advantage, Game.coe_advantage, hrC, hr0, hr1]
    have hIleR : (i0 : ℝ) + i1 ≤ iC := NNReal.coe_le_coe.mpr hIle
    linarith [le_abs_self ((pO : ℝ) - i0), le_abs_self ((pO : ℝ) - i1),
      le_abs_self ((iC : ℝ) - pO), abs_sub_comm (pO : ℝ) iC]
  have hGt : ε κ r + ε κ r + ε κ r < adv roCollProbeEnv + adv (roBindEquivocEnv false) +
      adv (roBindEquivocEnv true) := by
    have h3 : ε κ r + ε κ r + ε κ r = 3 * ε κ r := by ring
    exact lt_of_lt_of_le (h3 ▸ hEps) hSumAdv
  by_contra hAll
  have hC := hInd κ r ⟨{0}, roCollProbeEnv, z⟩ hWC
  have h0 := hInd κ r ⟨{0}, roBindEquivocEnv false, z⟩ hW0
  have h1 := hInd κ r ⟨{0}, roBindEquivocEnv true, z⟩ hW1
  exact not_lt_of_ge (add_le_add (add_le_add hC h0) h1) hGt

end Cslib.Crypto.Protocols.UC
