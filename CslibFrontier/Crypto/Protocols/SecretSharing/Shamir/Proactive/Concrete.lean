/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Proactive

/-!
# Concrete Mobile-Adversary Games and Attacks for Proactive Shamir Secret Sharing

This module wraps the exact-`PMF` proactive share-refreshing experiments from
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Proactive` in resource-indexed
`Game.IndistinguishableWithin` security bounds over arbitrary `{Within}` predicates, together with
matching exact `= 1` attacks when either:

1. **Same-epoch `(t + 1)`-corruption break:** an adversary corrupts at least `t + 1` parties in a
   single epoch `e₀` (`not_proactiveMobile_sameEpoch_indistinguishableWithin_lt` and
   `not_proactiveMobileParty_sameEpoch_indistinguishableWithin_lt`).
2. **Unrefreshed cross-epoch break:** without zero-share refreshing (`unrefreshedCrossEpochGame`),
   even two unauthorized coalitions `I₀, I₁` (`|I₀|, |I₁| ≤ t`) whose union `I₀ ∪ I₁` has size at
   least `t + 1` distinguish secrets with advantage `= 1`
   (`not_unrefreshedCrossEpoch_indistinguishableWithin_lt`), whereas a single refresh makes the same
   two coalitions `0`-advantage indistinguishable (`refreshPair_indistinguishableWithin`).
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open Cslib.Crypto Cslib.Probability
open scoped NNReal

section MobileGames

variable {F Party : ℕ → Type*}
variable [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]

/-- Cross-epoch mobile distinguisher observing `(I n e).restrict (epochShares ... e)` for every
epoch `e : Fin (E n + 1)`. -/
abbrev MobileAdversary (F Party : ℕ → Type*) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n)) :=
  ∀ n, (∀ e : Fin (E n + 1), I n e → F n) → ProbComp Bool

/-- Concrete mobile-adversary indistinguishability game wrapping `mobileAdversaryView`. -/
noncomputable def proactiveMobileGame (params : ∀ n, Params (F n) (Party n))
    (E : ℕ → ℕ) (I : ∀ n, Fin (E n + 1) → Finset (Party n)) (a : ∀ n, F n)
    (D : MobileAdversary F Party E I) (n : ℕ) : Game :=
  (ProbComp.eval (mobileAdversaryView (params n) (E n) (I n) (a n))).bind fun v =>
    ProbComp.eval (D n v)

/-- Concrete multiparty mobile-adversary game with one honest refreshing party `h n e` per step
and arbitrary deterministic zero-polynomials `advZero n` from other parties. -/
noncomputable def proactiveMobilePartyGame [∀ n, DecidableEq (Party n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (h : ∀ n, Fin (E n) → Party n)
    (advZero : ∀ n, Fin (E n) → Party n → Randomness (params n)) (a : ∀ n, F n)
    (D : MobileAdversary F Party E I) (n : ℕ) : Game :=
  (ProbComp.eval
    (mobilePartyAdversaryView (params n) (E n) (I n) (h n) (advZero n) (a n))).bind fun v =>
      ProbComp.eval (D n v)

/-- **Concrete mobile-adversary privacy:** when every epoch's corrupted coalition has size at most
`(params n).threshold`, `proactiveMobileGame` has `0` distinguishing advantage across arbitrary
`{Within}`, even if `⋃ e, I n e = Finset.univ`. -/
theorem proactiveMobile_indistinguishableWithin {Resource : Type*}
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (hI : ∀ n e, (I n e).card ≤ (params n).threshold) (a₀ a₁ : ∀ n, F n)
    (Within : ℕ → Resource → MobileAdversary F Party E I → Prop) :
    Game.IndistinguishableWithin (proactiveMobileGame params E I a₀)
      (proactiveMobileGame params E I a₁) Within (fun _ _ => 0) := by
  intro n _ D _
  have hdist : proactiveMobileGame params E I a₀ D n = proactiveMobileGame params E I a₁ D n := by
    simp only [proactiveMobileGame,
      eval_mobileAdversaryView_eq (params n) (E n) (I n) (hI n) (a₀ n) (a₁ n)]
  rw [hdist, Game.advantage_self]

/-- **Concrete multiparty mobile-adversary privacy:** with a single honest party per refresh step
and arbitrary deterministic zero-polynomials `advZero`, `proactiveMobilePartyGame` achieves `0`
distinguishing advantage across arbitrary `{Within}` whenever `∀ n e, (I n e).card ≤ threshold`. -/
theorem proactiveMobileParty_indistinguishableWithin {Resource : Type*}
    [∀ n, DecidableEq (Party n)] (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (hI : ∀ n e, (I n e).card ≤ (params n).threshold)
    (h : ∀ n, Fin (E n) → Party n)
    (advZero : ∀ n, Fin (E n) → Party n → Randomness (params n)) (a₀ a₁ : ∀ n, F n)
    (Within : ℕ → Resource → MobileAdversary F Party E I → Prop) :
    Game.IndistinguishableWithin (proactiveMobilePartyGame params E I h advZero a₀)
      (proactiveMobilePartyGame params E I h advZero a₁) Within (fun _ _ => 0) := by
  intro n _ D _
  have hdist : proactiveMobilePartyGame params E I h advZero a₀ D n =
      proactiveMobilePartyGame params E I h advZero a₁ D n := by
    simp only [proactiveMobilePartyGame,
      eval_mobilePartyAdversaryView_eq (params n) (E n) (I n) (hI n) (h n) (advZero n)
        (a₀ n) (a₁ n)]
  rw [hdist, Game.advantage_self]

/-- Deterministic single-epoch `(t + 1)`-corruption distinguisher reconstructing from epoch `e₀`. -/
noncomputable def proactiveEpochReconstructDistinguisher [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (e₀ : ∀ n, Fin (E n + 1)) (a₀ : ∀ n, F n) : MobileAdversary F Party E I :=
  fun n v =>
    pure (decide (reconstruct (params n) (I n (e₀ n)) (v (e₀ n)) = a₀ n))

private theorem proactiveMobileGame_reconstruct_eq_pure [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n)) (e₀ : ∀ n, Fin (E n + 1)) (a₀ a : ∀ n, F n)
    {n : ℕ} (hI : (params n).threshold + 1 ≤ (I n (e₀ n)).card) :
    proactiveMobileGame params E I a (proactiveEpochReconstructDistinguisher params E I e₀ a₀) n =
      PMF.pure (decide (a n = a₀ n)) := by
  rw [proactiveMobileGame, mobileAdversaryView, ProbComp.eval_freeMBind, ProbComp.eval_uniform,
    PMF.bind_bind]
  have hinner : ∀ r₀ : Randomness (params n),
      ((ProbComp.eval (PFunctor.FreeM.map
        (fun δ (e : Fin (E n + 1)) (i : I n e) => epochShares (params n) (a n) r₀ δ e i)
        (ProbComp.uniform (Fin (E n) → Randomness (params n))))).bind fun v =>
          ProbComp.eval (proactiveEpochReconstructDistinguisher params E I e₀ a₀ n v)) =
        PMF.pure (decide (a n = a₀ n)) := by
    intro r₀
    rw [ProbComp.eval_freeMMap, ProbComp.eval_uniform, PMF.bind_map]
    have hfun :
        (fun δ : Fin (E n) → Randomness (params n) =>
          ProbComp.eval (proactiveEpochReconstructDistinguisher params E I e₀ a₀ n
            (fun e i => epochShares (params n) (a n) r₀ δ e i))) =
          fun _ => PMF.pure (decide (a n = a₀ n)) := by
      funext δ
      dsimp only [proactiveEpochReconstructDistinguisher, Function.comp_def]
      rw [ProbComp.eval_pure]
      have hrec := reconstruct_share_eq_secret (params n)
        (epochRandomness (params n) r₀ δ (e₀ n)) (a n) hI
      change PMF.pure (decide (reconstruct (params n) (I n (e₀ n))
        (fun i : I n (e₀ n) => share (params n) (epochRandomness (params n) r₀ δ (e₀ n))
          (a n) i) = a₀ n)) = PMF.pure (decide (a n = a₀ n))
      rw [hrec]
    change ((PMF.uniformOfFintype (Fin (E n) → Randomness (params n))).bind
      (fun δ => ProbComp.eval (proactiveEpochReconstructDistinguisher params E I e₀ a₀ n
        (fun e i => epochShares (params n) (a n) r₀ δ e i)))) =
      PMF.pure (decide (a n = a₀ n))
    rw [hfun, PMF.bind_const]
  rw [show (fun r₀ : Randomness (params n) =>
      ((ProbComp.eval (PFunctor.FreeM.map
        (fun δ (e : Fin (E n + 1)) (i : I n e) => epochShares (params n) (a n) r₀ δ e i)
        (ProbComp.uniform (Fin (E n) → Randomness (params n))))).bind fun v =>
          ProbComp.eval (proactiveEpochReconstructDistinguisher params E I e₀ a₀ n v))) =
      fun _ => PMF.pure (decide (a n = a₀ n)) from funext hinner, PMF.bind_const]

/-- **Same-epoch `(t + 1)`-corruption break (`mobileAdversaryView`, `= 1` advantage):** if any
epoch `e₀ n₀` contains at least `(params n₀).threshold + 1` corrupt parties and `a₀ n₀ ≠ a₁ n₀`,
`proactiveMobileGame` is distinguishable with advantage `1`. -/
theorem not_proactiveMobile_sameEpoch_indistinguishableWithin_lt {Resource : Type*}
    [∀ n, DecidableEq (F n)] (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n)) (e₀ : ∀ n, Fin (E n + 1)) (a₀ a₁ : ∀ n, F n)
    (Within : ℕ → Resource → MobileAdversary F Party E I → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (res : Resource)
    (hw : Within n₀ res (proactiveEpochReconstructDistinguisher params E I e₀ a₀))
    (hI : (params n₀).threshold + 1 ≤ (I n₀ (e₀ n₀)).card) (hne : a₀ n₀ ≠ a₁ n₀)
    (hε : ε n₀ res < 1) :
    ¬ Game.IndistinguishableWithin (proactiveMobileGame params E I a₀)
      (proactiveMobileGame params E I a₁) Within ε := by
  intro h
  have hle := h n₀ res _ hw
  rw [proactiveMobileGame_reconstruct_eq_pure params E I e₀ a₀ a₀ hI,
    proactiveMobileGame_reconstruct_eq_pure params E I e₀ a₀ a₁ hI,
    decide_eq_true rfl, decide_eq_false hne.symm] at hle
  simp only [Game.advantage, Game.succProbability, PMF.pure_apply, ↓reduceIte,
    ENNReal.toNNReal_one] at hle
  norm_num at hle
  exact hε.not_ge hle

/-- **Same-epoch `(t + 1)`-corruption break (`mobilePartyAdversaryView`, `= 1` advantage):**
same-epoch `t + 1` corruption equally breaks multiparty proactive privacy. -/
theorem not_proactiveMobileParty_sameEpoch_indistinguishableWithin_lt {Resource : Type*}
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (h : ∀ n, Fin (E n) → Party n)
    (advZero : ∀ n, Fin (E n) → Party n → Randomness (params n))
    (e₀ : ∀ n, Fin (E n + 1)) (a₀ a₁ : ∀ n, F n)
    (Within : ℕ → Resource → MobileAdversary F Party E I → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (res : Resource)
    (hw : Within n₀ res (proactiveEpochReconstructDistinguisher params E I e₀ a₀))
    (hI : (params n₀).threshold + 1 ≤ (I n₀ (e₀ n₀)).card) (hne : a₀ n₀ ≠ a₁ n₀)
    (hε : ε n₀ res < 1) :
    ¬ Game.IndistinguishableWithin (proactiveMobilePartyGame params E I h advZero a₀)
      (proactiveMobilePartyGame params E I h advZero a₁) Within ε := by
  intro hsec
  have hle := hsec n₀ res _ hw
  have hrew : ∀ a : ∀ n, F n,
      proactiveMobilePartyGame params E I h advZero a
        (proactiveEpochReconstructDistinguisher params E I e₀ a₀) n₀ =
        proactiveMobileGame params E I a
          (proactiveEpochReconstructDistinguisher params E I e₀ a₀) n₀ := fun a => by
    simp only [proactiveMobilePartyGame, proactiveMobileGame,
      eval_mobilePartyAdversaryView_eq_mobileAdversaryView]
  rw [hrew a₀, hrew a₁,
    proactiveMobileGame_reconstruct_eq_pure params E I e₀ a₀ a₀ hI,
    proactiveMobileGame_reconstruct_eq_pure params E I e₀ a₀ a₁ hI,
    decide_eq_true rfl, decide_eq_false hne.symm] at hle
  simp only [Game.advantage, Game.succProbability, PMF.pure_apply, ↓reduceIte,
    ENNReal.toNNReal_one] at hle
  norm_num at hle
  exact hε.not_ge hle

end MobileGames

section RefreshVsUnrefreshed

variable {F Party : ℕ → Type*}
variable [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]

/-- Distinguisher observing pre-refresh shares on `I₀ n` and post-refresh shares on `I₁ n`. -/
abbrev TwoEpochAdversary (F Party : ℕ → Type*) (I₀ I₁ : ∀ n, Finset (Party n)) :=
  ∀ n, (I₀ n → F n) × (I₁ n → F n) → ProbComp Bool

/-- Two-epoch game **with** zero-share refresh (`r_ref`) between `I₀` and `I₁`. -/
noncomputable def refreshPairGame (params : ∀ n, Params (F n) (Party n))
    (I₀ I₁ : ∀ n, Finset (Party n)) (a : ∀ n, F n)
    (D : TwoEpochAdversary F Party I₀ I₁) (n : ℕ) : Game :=
  ((PMF.uniformOfFintype (Randomness (params n))).bind fun r₀ =>
    (PMF.uniformOfFintype (Randomness (params n))).map fun r_ref =>
      ((I₀ n).restrict (share (params n) r₀ (a n)),
       (I₁ n).restrict (refreshShare (params n) (share (params n) r₀ (a n)) r_ref))).bind fun v =>
    ProbComp.eval (D n v)

/-- Two-epoch game **without** zero-share refresh (`δ = 0`, repeating `share (params n) r₀`). -/
noncomputable def unrefreshedCrossEpochGame (params : ∀ n, Params (F n) (Party n))
    (I₀ I₁ : ∀ n, Finset (Party n)) (a : ∀ n, F n)
    (D : TwoEpochAdversary F Party I₀ I₁) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Randomness (params n))).bind fun r₀ =>
    ProbComp.eval (D n ((I₀ n).restrict (share (params n) r₀ (a n)),
      (I₁ n).restrict (share (params n) r₀ (a n))))

/-- **Refreshed two-epoch privacy:** when `|I₀ n| ≤ t` and `|I₁ n| ≤ t` (even when `I₀ ∪ I₁` is
authorized), a single uniform zero-share refresh makes `refreshPairGame` `0`-advantage
indistinguishable across arbitrary `{Within}`. -/
theorem refreshPair_indistinguishableWithin {Resource : Type*}
    (params : ∀ n, Params (F n) (Party n))
    (I₀ I₁ : ∀ n, Finset (Party n))
    (hI₀ : ∀ n, (I₀ n).card ≤ (params n).threshold)
    (hI₁ : ∀ n, (I₁ n).card ≤ (params n).threshold)
    (a₀ a₁ : ∀ n, F n) (Within : ℕ → Resource → TwoEpochAdversary F Party I₀ I₁ → Prop) :
    Game.IndistinguishableWithin (refreshPairGame params I₀ I₁ a₀)
      (refreshPairGame params I₀ I₁ a₁) Within (fun _ _ => 0) := by
  intro n _ D _
  classical
  have hdist : refreshPairGame params I₀ I₁ a₀ D n = refreshPairGame params I₀ I₁ a₁ D n := by
    simp only [refreshPairGame,
      refreshPair_coalitionView_eq_uniform (params n) (a₀ n) (I₀ n) (I₁ n) (hI₀ n) (hI₁ n),
      refreshPair_coalitionView_eq_uniform (params n) (a₁ n) (I₀ n) (I₁ n) (hI₀ n) (hI₁ n)]
  rw [hdist, Game.advantage_self]

/-- Mobile cross-epoch distinguisher combining unrefreshed views from `I₀ n` and `I₁ n` onto
`I₀ n ∪ I₁ n` and reconstructing the secret. -/
noncomputable def unrefreshedCrossEpochDistinguisher
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (I₀ I₁ : ∀ n, Finset (Party n))
    (a₀ : ∀ n, F n) : TwoEpochAdversary F Party I₀ I₁ :=
  fun n v =>
    let combined : (I₀ n ∪ I₁ n : Finset (Party n)) → F n := fun i =>
      if hi₀ : i.val ∈ I₀ n then v.fst ⟨i.val, hi₀⟩
      else v.snd ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hi₀⟩
    pure (decide (reconstruct (params n) (I₀ n ∪ I₁ n) combined = a₀ n))

private theorem unrefreshedCrossEpochGame_dist_eq_pure
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (I₀ I₁ : ∀ n, Finset (Party n))
    (a₀ a : ∀ n, F n) {n : ℕ} (hU : (params n).threshold + 1 ≤ (I₀ n ∪ I₁ n).card) :
    unrefreshedCrossEpochGame params I₀ I₁ a
        (unrefreshedCrossEpochDistinguisher params I₀ I₁ a₀) n =
      PMF.pure (decide (a n = a₀ n)) := by
  simp only [unrefreshedCrossEpochGame, unrefreshedCrossEpochDistinguisher, ProbComp.eval_pure]
  have hfun :
      (fun r₀ : Randomness (params n) =>
        PMF.pure (decide (reconstruct (params n) (I₀ n ∪ I₁ n)
          (fun i : (I₀ n ∪ I₁ n : Finset (Party n)) =>
            if hi₀ : i.val ∈ I₀ n then
              (I₀ n).restrict (share (params n) r₀ (a n)) ⟨i.val, hi₀⟩
            else
              (I₁ n).restrict (share (params n) r₀ (a n))
                ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hi₀⟩) = a₀ n))) =
        fun _ => PMF.pure (decide (a n = a₀ n)) := by
    funext r₀
    have hcomb :
        (fun i : (I₀ n ∪ I₁ n : Finset (Party n)) =>
          if hi₀ : i.val ∈ I₀ n then
            (I₀ n).restrict (share (params n) r₀ (a n)) ⟨i.val, hi₀⟩
          else
            (I₁ n).restrict (share (params n) r₀ (a n))
              ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hi₀⟩) =
          fun i : (I₀ n ∪ I₁ n : Finset (Party n)) => share (params n) r₀ (a n) i := by
      ext i
      split_ifs <;> rfl
    rw [hcomb, reconstruct_share_eq_secret (params n) r₀ (a n) hU]
  rw [hfun, PMF.bind_const]

/-- **Unrefreshed cross-epoch break (`= 1` advantage):** without refreshing, two individually
unauthorized coalitions `I₀ n₀, I₁ n₀` whose union `I₀ n₀ ∪ I₁ n₀` has size at least `t + 1`
break indistinguishability with advantage `1`. -/
theorem not_unrefreshedCrossEpoch_indistinguishableWithin_lt {Resource : Type*}
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (I₀ I₁ : ∀ n, Finset (Party n))
    (a₀ a₁ : ∀ n, F n) (Within : ℕ → Resource → TwoEpochAdversary F Party I₀ I₁ → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (res : Resource)
    (hw : Within n₀ res (unrefreshedCrossEpochDistinguisher params I₀ I₁ a₀))
    (hU : (params n₀).threshold + 1 ≤ (I₀ n₀ ∪ I₁ n₀).card) (hne : a₀ n₀ ≠ a₁ n₀)
    (hε : ε n₀ res < 1) :
    ¬ Game.IndistinguishableWithin (unrefreshedCrossEpochGame params I₀ I₁ a₀)
      (unrefreshedCrossEpochGame params I₀ I₁ a₁) Within ε := by
  intro h
  have hle := h n₀ res _ hw
  rw [unrefreshedCrossEpochGame_dist_eq_pure params I₀ I₁ a₀ a₀ hU,
    unrefreshedCrossEpochGame_dist_eq_pure params I₀ I₁ a₀ a₁ hU,
    decide_eq_true rfl, decide_eq_false hne.symm] at hle
  simp only [Game.advantage, Game.succProbability, PMF.pure_apply, ↓reduceIte,
    ENNReal.toNNReal_one] at hle
  norm_num at hle
  exact hε.not_ge hle

end RefreshVsUnrefreshed

end Cslib.Crypto.Protocols.SecretSharing.Shamir
