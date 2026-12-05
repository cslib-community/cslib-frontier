/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTDecoupling
public import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTHazard

/-!
# Concrete security and attack bounds for anonymous-token CRT witnesses

This module connects the anonymous-token CRT witness-reuse decoupling bound
(`CslibFrontier/Crypto/Protocols/AnonymousToken/CRTDecoupling.lean`) and CRT Issue-to-Spend
prefix-leakage break (`CslibFrontier/Crypto/Protocols/AnonymousToken/CRTHazard.lean`) to the
concrete `Game.IndistinguishableWithin` framework
(`CslibFrontier/Crypto/Game/Concrete.lean`):

* **`crtDecouple_indistinguishableWithin_of_reduction_le`**: conditional concrete reduction step
  helper (explicitly scoped per `#5285`, `#7068`, and `#11120`) lifting `crtDecouple_advantage_le`
  into `Game.IndistinguishableWithin` for `g8Game` vs `g85Game`, yielding explicit error
  `qTok * (εHide + εBind) + εIvColl` relative to caller-supplied concrete hiding, binding, and IV
  collision bounds.
* **`crtIssueSpend_not_indistinguishableWithin`**: unconditional `kGates`-query non-vacuity
  refutation using `crtIssueSpendAdversary` and `crtIssueSpendAdversary_advantage_ge`, proving
  `¬ Game.IndistinguishableWithin CRTIssueSpendWithinQueries ... ε` whenever `nf₀ ≠ nf₁`,
  `Hsub * F.submatrix sub id = 0` with surjective `Hsub.mulVecLin`, and
  `ε κ (kGates κ) < 1 - ((2 : ℝ)⁻¹ ^ (nMask κ * rSub κ) + (2 : ℝ)⁻¹ ^ lam κ)`. Uses bespoke
  `CRTIssueSpendWithinQueries` because `Game.WithinQueries` only supports
  `ℕ → List Bool → ProbOracleComp` programs rather than multi-argument `CRTIssueSpendAdv`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Conditional concrete CRT decoupling step helper (`G8 → G8.5`) -/

section CRTDecoupleConcrete

open CRTDecoupling

/-- Conditional concrete reduction step helper (explicitly documenting `#5285` / `#7068` /
`#11120` finite-transfer scope): lifts `crtDecouple_advantage_le` into
`Game.IndistinguishableWithin` for `g8Game` vs `g85Game`. Given a setup family `setup` indexed
by adversary parameter `adv`, concrete bounds `εHide` and `εBind` for `badH5HidingReduction` and
`badH5BindingReduction`, and an IV-collision bound `εIvColl`, every `Within κ r adv` achieves
advantage at most `qTok κ * (εHide κ r + εBind κ r) + εIvColl κ r`. -/
theorem crtDecouple_indistinguishableWithin_of_reduction_le
    {CommitKey C Nullifier Context IV : ℕ → Type}
    [∀ κ, DecidableEq (C κ)] [∀ κ, Fintype (IV κ)] [∀ κ, DecidableEq (IV κ)]
    [∀ κ, DecidableEq (Nullifier κ)] [∀ κ, DecidableEq (Context κ)]
    {nMult lam nMask qTok : ℕ → ℕ} [∀ κ, NeZero (qTok κ)]
    {Adversary Resource : Type*}
    (setup : Adversary → ∀ κ, G85Setup (CommitKey κ) (C κ) (Nullifier κ) (Context κ)
      (IV κ) (nMult κ) (lam κ) (nMask κ) (qTok κ))
    (Within : ℕ → Resource → Adversary → Prop)
    (εHide εBind εIvColl : ℕ → Resource → ℝ≥0)
    (hHide : ∀ κ r adv, Within κ r adv →
      Experiment.advantage
        ((setup adv κ).Com.toScheme.hidingExperiment (badH5HidingReduction (setup adv κ)) false)
        ((setup adv κ).Com.toScheme.hidingExperiment (badH5HidingReduction (setup adv κ)) true) ≤
        εHide κ r)
    (hBind : ∀ κ r adv, Within κ r adv →
      Experiment.succProbability
        ((setup adv κ).Com.toScheme.bindingExperiment (badH5BindingReduction (setup adv κ))) ≤
        εBind κ r)
    (hIv : ∀ κ r adv, Within κ r adv →
      g85IvCollisionProb (setup adv κ) ≤ εIvColl κ r) :
    Game.IndistinguishableWithin
      (fun adv κ => g8Game (setup adv κ))
      (fun adv κ => g85Game (setup adv κ))
      Within
      (fun κ r => qTok κ * (εHide κ r + εBind κ r) + εIvColl κ r) := by
  intro κ r adv hW
  have h1 : (Experiment.advantage
      ((setup adv κ).Com.toScheme.hidingExperiment (badH5HidingReduction (setup adv κ)) false)
      ((setup adv κ).Com.toScheme.hidingExperiment (badH5HidingReduction (setup adv κ)) true) :
      ℝ) ≤ εHide κ r := by exact_mod_cast hHide κ r adv hW
  have h2 : (Experiment.succProbability
      ((setup adv κ).Com.toScheme.bindingExperiment (badH5BindingReduction (setup adv κ))) : ℝ) ≤
      εBind κ r := by exact_mod_cast hBind κ r adv hW
  have h3 := hIv κ r adv hW
  have hle := crtDecouple_advantage_le (setup adv κ)
  have hreal : (Game.advantage (g8Game (setup adv κ)) (g85Game (setup adv κ)) : ℝ) ≤
      ((qTok κ * (εHide κ r + εBind κ r) + εIvColl κ r : ℝ≥0) : ℝ) := by
    push_cast
    exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg _))
      h3)
  exact_mod_cast hreal

end CRTDecoupleConcrete

/-! ### Unconditional `kGates`-query CRT Issue-to-Spend concrete break -/

section CRTHazardConcrete

open CRTHazard

/-- Type of `H5`-adaptive Issue-to-Spend prefix distinguishers parameterized by `κ`. -/
abbrev CRTIssueSpendAdv (IV : ℕ → Type) (nMult lam nMask kGates : ℕ → ℕ) : Type :=
  ∀ κ, CRTMaskTable (IV κ) (nMult κ) (lam κ) (nMask κ) →
    (Fin (kGates κ) → Fin (nMask κ) → ZMod 2) →
    CRTMaskTable (IV κ) (nMult κ) (lam κ) (nMask κ) →
    (Fin (kGates κ) → Fin (nMask κ) → ZMod 2) →
    (Fin (lam κ) → ZMod 2) → ProbOracleComp (H5Spec (IV κ) (nMult κ) (lam κ) (nMask κ)) Bool

/-- `WithinQueries kGates` predicate for `CRTIssueSpendAdv`: at `(κ, q)`, every query count made by
`adv κ` is bounded by `q` for all input tables, active hashes, and nullifier challenges. -/
def CRTIssueSpendWithinQueries {IV : ℕ → Type} {nMult lam nMask kGates : ℕ → ℕ}
    (κ q : ℕ) (adv : CRTIssueSpendAdv IV nMult lam nMask kGates) : Prop :=
  ∀ tbl₀ hAct₀ tbl₁ hAct₁ nf,
    (adv κ tbl₀ hAct₀ tbl₁ hAct₁ nf).IsQueryBounded q

/-- Unconditional `kGates`-query non-vacuity refutation: whenever `Hsub κ * (F κ).submatrix (sub κ)
id = 0`, `(Hsub κ).mulVecLin` is surjective, and `nf₀ κ ≠ nf₁ κ`, the concrete `kGates`-query
adversary `crtIssueSpendAdversary` breaks `crtIssueSpendGame` in `CRTIssueSpendWithinQueries`,
refuting `Game.IndistinguishableWithin` for any bound `ε κ (kGates κ) < 1 - (2⁻¹ ^ (nMask κ *
rSub κ) + 2⁻¹ ^ lam κ)`. -/
theorem crtIssueSpend_not_indistinguishableWithin
    {IV : ℕ → Type} [∀ κ, Fintype (IV κ)] [∀ κ, DecidableEq (IV κ)]
    {nMult lam nMask kGates rSub : ℕ → ℕ}
    (sub : ∀ κ, Fin (kGates κ) ↪ Fin (nMult κ))
    (Hsub : ∀ κ, Matrix (Fin (rSub κ)) (Fin (kGates κ)) (ZMod 2))
    (iv₀ iv₁ : ∀ κ, IV κ)
    (L0₀ L0₁ : ∀ κ, Fin (nMult κ) → Fin (lam κ) → ZMod 2)
    (active₀ active₁ : ∀ κ, Fin (nMult κ) → Bool)
    (F : ∀ κ, Matrix (Fin (nMult κ)) (Fin (lam κ)) (ZMod 2))
    (maskInput₀ maskInput₁ : ∀ κ, Fin (nMask κ) → Fin (lam κ) → ZMod 2)
    (nf₀ nf₁ : ∀ κ, Fin (lam κ) → ZMod 2)
    {ε : ℕ → ℕ → ℝ≥0} {κ : ℕ}
    (hHF : Hsub κ * (F κ).submatrix (sub κ) id = 0)
    (hsurj : Function.Surjective (Hsub κ).mulVecLin)
    (hne : nf₁ κ ≠ nf₀ κ)
    (hlt : (ε κ (kGates κ) : ℝ) <
      1 - ((2 : ℝ)⁻¹ ^ (nMask κ * rSub κ) + (2 : ℝ)⁻¹ ^ lam κ)) :
    ¬ Game.IndistinguishableWithin
      (fun adv i => crtIssueSpendGame (sub i) (iv₀ i) (iv₁ i) (L0₀ i) (L0₁ i)
        (active₀ i) (active₁ i) (F i) (maskInput₀ i) (maskInput₁ i) (nf₀ i) (nf₁ i) (adv i)
        false)
      (fun adv i => crtIssueSpendGame (sub i) (iv₀ i) (iv₁ i) (L0₀ i) (L0₁ i)
        (active₀ i) (active₁ i) (F i) (maskInput₀ i) (maskInput₁ i) (nf₀ i) (nf₁ i) (adv i)
        true)
      CRTIssueSpendWithinQueries ε := by
  intro h
  let adv : CRTIssueSpendAdv IV nMult lam nMask kGates :=
    fun i => crtIssueSpendAdversary (sub i) (Hsub i)
  have hW : CRTIssueSpendWithinQueries κ (kGates κ) adv :=
    fun tbl₀ hAct₀ tbl₁ hAct₁ nf =>
      crtIssueSpendAdversary_isQueryBounded (sub κ) (Hsub κ) tbl₀ hAct₀ tbl₁ hAct₁ nf
  have hle : (Game.advantage
      (crtIssueSpendGame (sub κ) (iv₀ κ) (iv₁ κ) (L0₀ κ) (L0₁ κ) (active₀ κ) (active₁ κ) (F κ)
        (maskInput₀ κ) (maskInput₁ κ) (nf₀ κ) (nf₁ κ) (adv κ) false)
      (crtIssueSpendGame (sub κ) (iv₀ κ) (iv₁ κ) (L0₀ κ) (L0₁ κ) (active₀ κ) (active₁ κ) (F κ)
        (maskInput₀ κ) (maskInput₁ κ) (nf₀ κ) (nf₁ κ) (adv κ) true) : ℝ) ≤ ε κ (kGates κ) := by
    exact_mod_cast h κ (kGates κ) adv hW
  have hge := crtIssueSpendAdversary_advantage_ge (sub κ) (Hsub κ) (F κ) hHF hsurj
    (iv₀ κ) (iv₁ κ) (L0₀ κ) (L0₁ κ) (active₀ κ) (active₁ κ) (maskInput₀ κ) (maskInput₁ κ) hne
  linarith

end CRTHazardConcrete

end Cslib.Crypto.AnonymousToken
