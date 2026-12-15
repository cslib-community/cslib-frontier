/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Crypto.Protocols.MPC.ICPAuthenticatedShamir
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security, Coalition-Size Amplification, and Sharpness for ICP-Authenticated Shamir

Extends `CslibFrontier/Crypto/Protocols/MPC/ICPAuthenticatedShamir.lean` with
coalition-size threshold amplification, exact single-forger tightness, threshold-violation breaks,
concrete `Game.IndistinguishableWithin` / `Game.SuccWithin` security, and asymptotic recovery:

1. **Coalition-size soundness amplification (`icAuth_reconstruct_sound_choose_le`,
   `icAuthReconstruct_succWithin_of_card`):**
   Under honest majority `2 * t + 1 ≤ n` and `c = |C| ≤ t`, any corrupt party can obtain at most
   `c` self-votes from `C` and must therefore forge check vectors against at least `t + 1 - c`
   independent honest verifiers in `Cᶜ`. Unioning over `(i, J)` with `i ∈ C` and
   `J ∈ Cᶜ.powersetCard (t + 1 - c)` yields reconstruction failure probability at most
   `c * (n - c).choose (t + 1 - c) / (|F| - 1) ^ (t + 1 - c)`.
   - At `C = ∅`, failure probability is exact `0` (`icAuthReconstruct_succWithin_of_card` at
     `c = 0`).
   - For `1 ≤ c < t`, the error decays exponentially in the honest-vote deficit `t + 1 - c` (versus
     the worst-case `t * (n - t) / (|F| - 1)` bound of `icAuth_reconstruct_sound_le`).
   - At `c = t`, it recovers `t * (n - t) / (|F| - 1)`.
2. **Concrete `Game` packaging and polynomial-party asymptotic soundness:**
   - `icAuthPrivacy_indistinguishableWithin`: exact `0`-error `Game.IndistinguishableWithin` lift
     of `icAuth_privacy` for arbitrary `{Within}` enforcing `|corrupt| ≤ t`.
   - `icAuthReconstruct_succWithin` and `icAuthReconstruct_indistinguishable_of_poly`:
     `t * (n - t) / (|F| - 1)` concrete `Game.SuccWithin` soundness and non-vacuous asymptotic
     `Negligible` reconstruction soundness whenever `n` is `PolynomiallyBounded` and `(|F| - 1)⁻¹`
     is `Negligible` (where `choose (n - c) (t + 1 - c)` can otherwise grow exponentially with
     `t`).
3. **Exact tightness and threshold breakdowns (`icAuthShiftForgeAdv`, `icAuthAbstainAdv`,
   `icAuthPrivacyReconstructAdv`):**
   - `succProbability_icAuthReconstructGame_shiftForgeAdv`: when `2 * t + 1 ≤ n`, `|C| = t`, and
     `i₀ ∈ C`, the explicit `(val + 1, masks - 1)` shift adversary `icAuthShiftForgeAdv` with
     all-`true` coalition votes breaks reconstruction with exact probability
     `1 - (1 - (|F| - 1)⁻¹) ^ (n - t)`, refuting any strictly smaller `Game.SuccWithin` bound and
     matching the `(n - t) / (|F| - 1)` scaling of `icAuth_reconstruct_sound_le`.
   - `succProbability_icAuthReconstructGame_shiftForgeAdv_above_threshold`: for `t + 1 ≤ |C|`,
     the same adversary forces probability-`1` wrong reconstruction unconditionally.
   - `succProbability_icAuthReconstructGame_abstainAdv`: whenever `n ≤ |C| + t` (including `|C| = t`
     and `n ≤ 2 * t`), silent abstention empties `icAuthAcceptedSet`, breaking reconstruction of
     every `s ≠ 0` with probability `1`.
   - `advantage_icAuthPrivacyGame_reconstructAdv`: Lagrange reconstruction over `C` breaks
     sharing-phase privacy with exact `Game.advantage = 1` whenever `t + 1 ≤ |C|`.

## Scope

Inherits the honest-dealer, synchronous broadcast opening model of
`CslibFrontier/Crypto/Protocols/MPC/ICPAuthenticatedShamir.lean`. Positive concrete
bounds are unconditional (over arbitrary `{Resource, Within}`) and involve no computational
hardness assumptions or reduction-profile wrappers.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.ICAuthPrivacyAdversary`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthPrivacyGame`: concrete sharing-phase
  coalition-view distinguishing game.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.ICAuthActiveAdversary`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthReconstructGame`: concrete active
  reconstruction-failure game.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthShiftForgeAdv`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthActiveShiftForgeAdv`: explicit shift
  forgery adversary used for both honest-majority tightness and `t + 1` threshold breaking.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthAbstainAdv`: abstaining adversary
  breaking non-honest-majority parameters (`n ≤ |C| + t`).
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthPrivacyReconstructAdv`: coalition
  reconstruction distinguisher breaking privacy for `t + 1 ≤ |C|`.

## Main results

* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuth_reconstruct_sound_choose_le`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthReconstruct_succWithin_of_card`:
  honest-verifier threshold amplification bound
  `c * (n - c).choose (t + 1 - c) / (|F| - 1) ^ (t + 1 - c)` (vanishing at `c = 0`).
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthReconstruct_succWithin`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthReconstruct_indistinguishable_of_poly`:
  concrete `0`-error privacy, `t * (n - t) / (|F| - 1)` reconstruction soundness, and asymptotic
  `Negligible` reconstruction soundness.
* `ICPAuthenticatedShamir.succProbability_icAuthReconstructGame_shiftForgeAdv`,
  `ICPAuthenticatedShamir.not_icAuthReconstruct_succWithin_of_lt`:
  exact `1 - (1 - (|F| - 1)⁻¹) ^ (n - t)` forgery success probability and `Game.SuccWithin`
  tightness refutation.
* `ICPAuthenticatedShamir.succProbability_icAuthReconstructGame_shiftForgeAdv_above_threshold`,
  `ICPAuthenticatedShamir.not_icAuthReconstruct_succWithin_of_corrupt_gt`,
  `ICPAuthenticatedShamir.succProbability_icAuthReconstructGame_abstainAdv`,
  `ICPAuthenticatedShamir.not_icAuthReconstruct_succWithin_of_no_honest_majority`,
  `ICPAuthenticatedShamir.advantage_icAuthPrivacyGame_reconstructAdv`,
  `ICPAuthenticatedShamir.not_icAuthPrivacy_indistinguishableWithin_of_lt`:
  probability-`1` / advantage-`1` threshold sharpness refutations.

## References

* T. Rabin and M. Ben-Or, *Verifiable Secret Sharing and Multiparty Protocols with Honest
  Majority*, STOC 1989 (background motivation; concrete threshold-amplification bounds and sharpness
  constructions are specific to `ICPAuthenticatedShamir.lean`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped ENNReal NNReal

section Amplification

private lemma toOuterMeasure_uniformOfFintype_pi_le_inv_pow_of_injOn
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
    (S : Finset α) (E : Set (α → β))
    (hinj : ∀ f₁ ∈ E, ∀ f₂ ∈ E, (∀ a ∉ S, f₁ a = f₂ a) → f₁ = f₂) :
    (PMF.uniformOfFintype (α → β)).toOuterMeasure E ≤
      ((Fintype.card β : ℝ≥0∞)⁻¹) ^ S.card := by
  classical
  let rest : (α → β) → ({a : α // a ∉ S} → β) := fun f a => f a.val
  have hInjOn : Set.InjOn rest (Finset.univ.filter (· ∈ E)) := by
    intro f₁ hf₁ f₂ hf₂ heq
    exact hinj f₁ (by simpa using hf₁) f₂ (by simpa using hf₂) fun a ha => congrFun heq ⟨a, ha⟩
  have hcard : (Finset.univ.filter (· ∈ E)).card ≤
      Fintype.card ({a : α // a ∉ S} → β) :=
    Finset.card_le_card_of_injOn rest (fun _ _ => Finset.mem_univ _) hInjOn
  have hpow : Fintype.card ({a : α // a ∉ S} → β) =
      (Fintype.card β) ^ (Fintype.card α - S.card) := by
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]
  have hsplit : Fintype.card (α → β) =
      (Fintype.card β) ^ (Fintype.card α - S.card) * (Fintype.card β) ^ S.card := by
    rw [Fintype.card_fun, ← pow_add, Nat.sub_add_cancel S.card_le_univ]
  have hq0 : ((Fintype.card β : ℝ≥0∞) ^ (Fintype.card α - S.card)) ≠ 0 := by
    positivity
  have hqtop : ((Fintype.card β : ℝ≥0∞) ^ (Fintype.card α - S.card)) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype, hsplit, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, ENNReal.mul_inv (Or.inl hq0) (Or.inl hqtop), ← mul_assoc]
  have hcle : ((Finset.univ.filter (· ∈ E)).card : ℝ≥0∞) ≤
      ((Fintype.card β : ℝ≥0∞) ^ (Fintype.card α - S.card)) := by
    exact_mod_cast (hcard.trans_eq hpow)
  calc ((Finset.univ.filter (· ∈ E)).card : ℝ≥0∞) *
          ((Fintype.card β : ℝ≥0∞) ^ (Fintype.card α - S.card))⁻¹ *
          ((Fintype.card β : ℝ≥0∞) ^ S.card)⁻¹
      ≤ ((Fintype.card β : ℝ≥0∞) ^ (Fintype.card α - S.card)) *
          ((Fintype.card β : ℝ≥0∞) ^ (Fintype.card α - S.card))⁻¹ *
          ((Fintype.card β : ℝ≥0∞) ^ S.card)⁻¹ := by gcongr
    _ = ((Fintype.card β : ℝ≥0∞)⁻¹) ^ S.card := by
      rw [ENNReal.mul_inv_cancel hq0 hqtop, one_mul, ENNReal.inv_pow]

private lemma exists_corrupt_forgery_subset_of_reconstruct_ne {F : Type} [Field F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthAdversary F n C) (r : Shamir.Randomness params) (s : F)
    (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ)
    (hne : icAuthReconstruct params
        (icAuthVotes C adv (icAuthStateOf (Shamir.share params r s) y b))
        (icAuthOpenSigs C adv (icAuthStateOf (Shamir.share params r s) y b)) ≠ s) :
    ∃ i ∈ C, ∃ J ∈ Cᶜ.powersetCard (params.threshold + 1 - C.card),
      let st := icAuthStateOf (Shamir.share params r s) y b
      let oS := icAuthOpenSigs C adv st
      (oS i).val ≠ Shamir.share params r s i ∧
        ∀ j ∈ J, (st.checks i j).Verify ⟨(oS i).val, (oS i).masks j⟩ := by
  let st := icAuthStateOf (Shamir.share params r s) y b
  let votes := icAuthVotes C adv st
  have hhon : Cᶜ ⊆ icAuthAcceptedSet params votes := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      icAuth_honest_always_accepted params h2t C hC adv (Shamir.share params r s) y b
        (Finset.mem_compl.mp hi)⟩
  have hauth : Shamir.authorized params (icAuthAcceptedSet params votes) := by
    have hcard : params.threshold + 1 ≤ Cᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    exact hcard.trans (Finset.card_le_card hhon)
  obtain ⟨i, hiA, hiNe⟩ : ∃ i ∈ icAuthAcceptedSet params votes,
      (icAuthOpenSigs C adv st i).val ≠ Shamir.share params r s i := by
    by_contra! hall
    refine hne ?_
    rw [icAuthReconstruct, show (fun x : icAuthAcceptedSet params votes =>
          (icAuthOpenSigs C adv st x.val).val) = fun x => Shamir.share params r s x.val from
        funext fun x => hall x.val x.property]
    exact Shamir.reconstruct_share_eq_secret params r s hauth
  have hiC : i ∈ C := by
    by_contra h
    exact hiNe (by simp [icAuthOpenSigs, st, icAuthStateOf, h])
  let honVotes := Finset.univ.filter fun j => j ∉ C ∧ votes j i = true
  have hacc : params.threshold + 1 ≤ (Finset.univ.filter fun j => votes j i = true).card := by
    simpa [icAuthAccepted] using (Finset.mem_filter.mp hiA).2
  have hsplit : Finset.univ.filter (fun j => votes j i = true) ⊆ C ∪ honVotes := by
    intro j hj
    by_cases hjC : j ∈ C
    · exact Finset.mem_union_left _ hjC
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjC, (Finset.mem_filter.mp hj).2⟩)
  have hle : params.threshold + 1 - C.card ≤ honVotes.card := by
    finset_card [hsplit, hacc]
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨i, hiC, J, Finset.mem_powersetCard.mpr ⟨?_, hJcard⟩, hiNe, fun j hj => ?_⟩
  · intro j hj
    exact Finset.mem_compl.mpr (Finset.mem_filter.mp (hJsub hj)).2.1
  · have hjv := (Finset.mem_filter.mp (hJsub hj)).2
    simpa [votes, icAuthVotes, hjv.1] using hjv.2

private lemma icAuth_auth_reconstruct_sound_choose_ennreal_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthAdversary F n C) (r : Shamir.Randomness params) (s : F) :
    (icAuthAuthRun params C adv r s).toOuterMeasure {s' | s' ≠ s} ≤
      ((C.card * (n - C.card).choose (params.threshold + 1 - C.card) : ℕ) : ℝ≥0∞) *
        (((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (params.threshold + 1 - C.card) := by
  classical
  let k := params.threshold + 1 - C.card
  let sh := Shamir.share params r s
  let badSub (y : Fin n → Fin n → F) (i : Fin n) (J : Finset (Fin n)) : Set (Fin n × Fin n → Fˣ) :=
    {b | let st := icAuthStateOf sh y b; let oS := icAuthOpenSigs C adv st
         (oS i).val ≠ sh i ∧ ∀ j ∈ J, (st.checks i j).Verify ⟨(oS i).val, (oS i).masks j⟩}
  rw [icAuthAuthRun, icAuthVectors, PMF.map_comp, PMF.toOuterMeasure_map_apply,
    ← Probability.PMF.uniformOfFintype_prod]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun y => ?_
  rw [PMF.toOuterMeasure_map_apply]
  refine ((PMF.uniformOfFintype _).toOuterMeasure.mono fun b hb => ?_).trans
    ((MeasureTheory.measure_biUnion_finset_le
      (μ := (PMF.uniformOfFintype (Fin n × Fin n → Fˣ)).toOuterMeasure)
      C (fun i => ⋃ J ∈ Cᶜ.powersetCard k, badSub y i J)).trans ?_)
  · obtain ⟨i, hiC, J, hJ, h1, h2⟩ :=
      exists_corrupt_forgery_subset_of_reconstruct_ne params h2t C hC adv r s y b hb
    exact Set.mem_biUnion hiC (Set.mem_biUnion hJ ⟨h1, h2⟩)
  · have hterm : ∀ i ∈ C, (PMF.uniformOfFintype _).toOuterMeasure
        (⋃ J ∈ Cᶜ.powersetCard k, badSub y i J) ≤ (((n - C.card).choose k : ℕ) : ℝ≥0∞) *
          (((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ k := fun i hiC => by
      refine (MeasureTheory.measure_biUnion_finset_le (Cᶜ.powersetCard k) (badSub y i)).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ k)
        fun J hJ => ?_).trans_eq ?_
      · rcases Finset.mem_powersetCard.mp hJ with ⟨hJsub, hJcard⟩
        let S : Finset (Fin n × Fin n) := J.image (Prod.mk i)
        have hScard : S.card = k :=
          hJcard ▸ Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
        refine (toOuterMeasure_uniformOfFintype_pi_le_inv_pow_of_injOn S (badSub y i J)
          fun b₁ hb₁ b₂ hb₂ hEq => ?_).trans_eq (by rw [Fintype.card_units, hScard])
        have hview : icAuthViewOf C (icAuthStateOf sh y b₁) =
            icAuthViewOf C (icAuthStateOf sh y b₂) := by
          have hbC : ∀ p : Fin n, ∀ j ∈ C, b₁ (p, j) = b₂ (p, j) := fun p j hj =>
            hEq (p, j) fun hmem => by
              rcases Finset.mem_image.mp hmem with ⟨j', hj', hpair⟩
              rcases Prod.ext_iff.mp hpair with ⟨_, rfl⟩
              exact Finset.mem_compl.mp (hJsub hj') hj
          refine ICAuthCoalitionView.ext rfl (funext fun p => funext fun ⟨j, hj⟩ => ?_)
          simp only [icAuthViewOf, icAuthStateOf, hbC p j hj]
        have hoS : icAuthOpenSigs C adv (icAuthStateOf sh y b₁) i =
            icAuthOpenSigs C adv (icAuthStateOf sh y b₂) i := by
          simp only [icAuthOpenSigs, hiC, ↓reduceDIte, hview]
          rfl
        funext ⟨p, j⟩
        by_cases hpS : (p, j) ∈ S
        · rcases Finset.mem_image.mp hpS with ⟨j', hj', hpair⟩
          rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
          exact ICSignature.verify_forge_subsingleton ⟨sh i, y i j'⟩
            ⟨(icAuthOpenSigs C adv (icAuthStateOf sh y b₁) i).val,
              (icAuthOpenSigs C adv (icAuthStateOf sh y b₁) i).masks j'⟩
            hb₁.1 (by simpa [icAuthStateOf] using hb₁.2 j' hj')
            (by have hb2' := hb₂.2 j' hj'; rw [← hoS] at hb2'; simpa [icAuthStateOf] using hb2')
        · exact hEq (p, j) hpS
      · rw [nsmul_eq_mul, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
    refine (Finset.sum_le_card_nsmul C _ _ hterm).trans_eq ?_
    rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]

/-- **Honest-Verifier Threshold Amplification (`2t + 1 ≤ n`, `|C| ≤ t`):** any coalition `C`
of size `c ≤ t` can supply at most `c` self-votes, so a corrupt opening must simultaneously
deceive `t + 1 - c` independent honest verifiers in `Cᶜ`. Reconstruction therefore fails with
probability at most `c * (n - c).choose (t + 1 - c) / (|F| - 1) ^ (t + 1 - c)`, giving exact `0`
when `C = ∅` and exponential decay in `t + 1 - c` when `c < t`. -/
theorem icAuth_reconstruct_sound_choose_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthAdversary F n C) (s : F) :
    ((icAuthRun params C adv s).toOuterMeasure {s' | s' ≠ s}).toReal ≤
      ((C.card * (n - C.card).choose (params.threshold + 1 - C.card) : ℕ) : ℝ) /
        ((Fintype.card F : ℝ) - 1) ^ (params.threshold + 1 - C.card) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hrun : icAuthRun params C adv s =
      (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
        icAuthAuthRun params C adv r s := by
    rw [icAuthRun, icAuthShare, PMF.map_bind]
    rfl
  have hinvTop : ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hbound : (icAuthRun params C adv s).toOuterMeasure {s' | s' ≠ s} ≤
      ((C.card * (n - C.card).choose (params.threshold + 1 - C.card) : ℕ) : ℝ≥0∞) *
        (((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (params.threshold + 1 - C.card) := by
    rw [hrun]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun r =>
      icAuth_auth_reconstruct_sound_choose_ennreal_le params h2t C hC adv r s
  have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Nat.cast_sub (le_of_lt h1), Nat.cast_one]
  rw [div_eq_mul_inv, ← inv_pow, ← hcast]
  ennreal_to_real using hbound

end Amplification

section ConcreteGames

variable {F : ℕ → Type} {n : ℕ → ℕ}
  [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]

/-- Coalition-view distinguisher specifying a static corrupt coalition `corrupt κ ⊆ Fin (n κ)` and
a view distinguisher `dist κ`. -/
@[ext] structure ICAuthPrivacyAdversary (F : ℕ → Type) (n : ℕ → ℕ) where
  /-- Corrupt party indices at parameter `κ`. -/
  corrupt : ∀ κ, Finset (Fin (n κ))
  /-- Sharing-phase view distinguisher. -/
  dist : ∀ κ, ICAuthCoalitionView (F κ) (n κ) (corrupt κ) → ProbComp Bool

/-- Concrete sharing-phase privacy game returning `adversary.dist κ` applied to the coalition view
of `icAuthShare (params κ) (s κ)`. -/
@[expose] noncomputable def icAuthPrivacyGame
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (s : ∀ κ, F κ) (adversary : ICAuthPrivacyAdversary F n) (κ : ℕ) : Game :=
  (icAuthShare (params κ) (s κ)).bind fun st =>
    (adversary.dist κ (icAuthViewOf (adversary.corrupt κ) st)).eval

/-- Active reconstruction adversary specifying a static corrupt coalition `corrupt κ` and a rushing
`ICAuthAdversary`. -/
@[ext] structure ICAuthActiveAdversary (F : ℕ → Type) (n : ℕ → ℕ) where
  /-- Corrupt party indices at parameter `κ`. -/
  corrupt : ∀ κ, Finset (Fin (n κ))
  /-- Rushing active reconstruction strategy. -/
  adv : ∀ κ, ICAuthAdversary (F κ) (n κ) (corrupt κ)

/-- Concrete reconstruction-failure game checking whether `icAuthRun` outputs a value `s' ≠ s κ`. -/
@[expose] noncomputable def icAuthReconstructGame
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (s : ∀ κ, F κ) (adversary : ICAuthActiveAdversary F n) (κ : ℕ) : Game :=
  (icAuthRun (params κ) (adversary.corrupt κ) (adversary.adv κ) (s κ)).map fun s' =>
    decide (s' ≠ s κ)

/-- **Concrete `0`-error sharing-phase privacy (`|corrupt| ≤ t`):** over arbitrary `{Resource,
Within}` enforcing `(adversary.corrupt κ).card ≤ (params κ).threshold`, `icAuthPrivacyGame`
distributions for `s₀` and `s₁` have exact distinguishing advantage `0`. -/
theorem icAuthPrivacy_indistinguishableWithin {Resource : Type*}
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (Within : ℕ → Resource → ICAuthPrivacyAdversary F n → Prop)
    (hC : ∀ κ r adv, Within κ r adv → (adv.corrupt κ).card ≤ (params κ).threshold)
    (s₀ s₁ : ∀ κ, F κ) :
    Game.IndistinguishableWithin (icAuthPrivacyGame params s₀) (icAuthPrivacyGame params s₁)
      Within (fun _ _ => 0) := by
  intro κ r adversary hw
  have hpriv := icAuth_privacy (params κ) (adversary.corrupt κ) (hC κ r adversary hw)
    (s₀ κ) (s₁ κ)
  have h0 : icAuthPrivacyGame params s₀ adversary κ =
      ((icAuthShare (params κ) (s₀ κ)).map (icAuthViewOf (adversary.corrupt κ))).bind
        fun v => (adversary.dist κ v).eval := by
    rw [icAuthPrivacyGame]
    exact (PMF.bind_map (icAuthShare (params κ) (s₀ κ)) (icAuthViewOf (adversary.corrupt κ))
      fun v => (adversary.dist κ v).eval).symm
  have h1 : icAuthPrivacyGame params s₁ adversary κ =
      ((icAuthShare (params κ) (s₁ κ)).map (icAuthViewOf (adversary.corrupt κ))).bind
        fun v => (adversary.dist κ v).eval := by
    rw [icAuthPrivacyGame]
    exact (PMF.bind_map (icAuthShare (params κ) (s₁ κ)) (icAuthViewOf (adversary.corrupt κ))
      fun v => (adversary.dist κ v).eval).symm
  rw [h0, h1, hpriv]
  simp

/-- **Concrete honest-verifier threshold soundness (`|corrupt| = c κ`):** for arbitrary `{Resource,
Within}` enforcing `(adv.corrupt κ).card = c κ`, reconstruction failure has `Game.SuccWithin`
bound `c * (n - c).choose (t + 1 - c) / (|F| - 1) ^ (t + 1 - c)` (vanishing at `c = 0`). -/
theorem icAuthReconstruct_succWithin_of_card {Resource : Type*}
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (Within : ℕ → Resource → ICAuthActiveAdversary F n → Prop)
    (h2t : ∀ κ, 2 * (params κ).threshold + 1 ≤ n κ)
    (c : ℕ → ℕ) (hc : ∀ κ, c κ ≤ (params κ).threshold)
    (hC : ∀ κ r adv, Within κ r adv → (adv.corrupt κ).card = c κ)
    (s : ∀ κ, F κ) :
    Game.SuccWithin (icAuthReconstructGame params s) Within
      (fun κ _ =>
        ((c κ * (n κ - c κ).choose ((params κ).threshold + 1 - c κ) : ℕ) : ℝ≥0) /
          ((Fintype.card (F κ) : ℝ≥0) - 1) ^ ((params κ).threshold + 1 - c κ)) := by
  intro κ r adv hw
  have hcard : (adv.corrupt κ).card = c κ := hC κ r adv hw
  have hle : (adv.corrupt κ).card ≤ (params κ).threshold := hcard.le.trans (hc κ)
  have hreal := icAuth_reconstruct_sound_choose_le (params κ) (h2t κ) (adv.corrupt κ) hle
    (adv.adv κ) (s κ)
  rw [hcard] at hreal
  rw [icAuthReconstructGame, Game.succProbability_map_eq_toOuterMeasure]
  simp only [decide_eq_true_eq]
  rw [← NNReal.coe_le_coe, ENNReal.coe_toNNReal_eq_toReal]
  have h1 : 1 ≤ Fintype.card (F κ) := Fintype.card_pos
  simpa [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_sub, h1] using hreal

/-- **Concrete robust reconstruction soundness (`|corrupt| ≤ t`):** over arbitrary `{Resource,
Within}` enforcing `(adv.corrupt κ).card ≤ (params κ).threshold`, reconstruction fails with
probability at most `t * (n - t) / (|F| - 1)`. -/
theorem icAuthReconstruct_succWithin {Resource : Type*}
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (Within : ℕ → Resource → ICAuthActiveAdversary F n → Prop)
    (h2t : ∀ κ, 2 * (params κ).threshold + 1 ≤ n κ)
    (hC : ∀ κ r adv, Within κ r adv → (adv.corrupt κ).card ≤ (params κ).threshold)
    (s : ∀ κ, F κ) :
    Game.SuccWithin (icAuthReconstructGame params s) Within
      (fun κ _ => ((params κ).threshold * (n κ - (params κ).threshold) : ℕ) /
        ((Fintype.card (F κ) : ℝ≥0) - 1)) := by
  intro κ r adv hw
  have hreal := icAuth_reconstruct_sound_le (params κ) (h2t κ) (adv.corrupt κ)
    (hC κ r adv hw) (adv.adv κ) (s κ)
  rw [icAuthReconstructGame, Game.succProbability_map_eq_toOuterMeasure]
  simp only [decide_eq_true_eq]
  rw [← NNReal.coe_le_coe, ENNReal.coe_toNNReal_eq_toReal]
  have h1 : (1 : ℝ) ≤ Fintype.card (F κ) := by exact_mod_cast Fintype.card_pos (α := F κ)
  rw [NNReal.coe_div, NNReal.coe_sub (by exact_mod_cast Fintype.card_pos (α := F κ)),
    NNReal.coe_natCast, NNReal.coe_natCast, NNReal.coe_one]
  exact hreal

/-- **Asymptotic reconstruction soundness (`Negligible` failure):** whenever honest majority holds
(`2 * t + 1 ≤ n`), party count `n` is `PolynomiallyBounded`, and `(|F| - 1)⁻¹` is `Negligible`,
`icAuthReconstructGame` is asymptotically `Game.Indistinguishable` from `PMF.pure false` against
all coalitions with `|corrupt| ≤ t`. -/
theorem icAuthReconstruct_indistinguishable_of_poly
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold + 1 ≤ n κ)
    (hn : PolynomiallyBounded n)
    (hF : Negligible fun κ => ((Fintype.card (F κ) : ℝ≥0) - 1)⁻¹)
    (s : ∀ κ, F κ) :
    Game.Indistinguishable (icAuthReconstructGame params s) (fun _ _ => PMF.pure false)
      (fun adv => ∀ κ, (adv.corrupt κ).card ≤ (params κ).threshold) := by
  refine Game.SuccWithin.indistinguishable_pure_false
    (Within := fun κ (_ : Unit) adv => (adv.corrupt κ).card ≤ (params κ).threshold)
    (PolyResource := fun _ => True)
    (icAuthReconstruct_succWithin params _ h2t (fun _ _ _ hw => hw) s)
    (fun adv hadv => ⟨fun _ => (), trivial, hadv⟩) ?_
  intro _ _
  have hpoly : PolynomiallyBounded fun κ =>
      (params κ).threshold * (n κ - (params κ).threshold) := by
    refine (hn.mul hn).mono_of_le fun κ => ?_
    have h2tκ := h2t κ
    exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
  simpa only [div_eq_mul_inv, Nat.cast_mul] using hF.polynomiallyBounded_mul hpoly

end ConcreteGames

section SharpnessAndBreaks

private lemma icAuthReconstruct_add_single_ne {F : Type} [Field F] {n : ℕ}
    (params : Shamir.Params F (Fin n)) (S : Finset (Fin n))
    (hS : params.threshold + 1 ≤ S.card) {i₀ : Fin n} (hi₀ : i₀ ∈ S)
    (r : Shamir.Randomness params) (s δ : F) (hδ : δ ≠ 0)
    (f : S → F) (hf : ∀ x : S, f x = Shamir.share params r s x.val + if x.val = i₀ then δ else 0) :
    Shamir.reconstruct params S f ≠ s := by
  have hfun : f = (fun x : S => Shamir.share params r s x.val) +
      Pi.single (⟨i₀, hi₀⟩ : S) δ := by
    ext x
    simp [hf, Pi.single_apply, Subtype.ext_iff, eq_comm]
  rw [hfun, Shamir.reconstruct_add, Shamir.reconstruct_share_eq_secret params r s hS,
    Shamir.reconstruct, Shamir.Polynomial.reconstruct_single]
  have hnz : Shamir.Polynomial.lagrangeWeightAtZero
      (fun x : S => params.point x.val) ⟨i₀, hi₀⟩ ≠ 0 :=
    Shamir.Polynomial.lagrangeWeightAtZero_ne_zero
      (fun a b hab => Subtype.ext (params.point_injective hab))
      (fun a => params.point_nonzero a.val) ⟨i₀, hi₀⟩
  exact add_ne_left.mpr (mul_ne_zero hδ hnz)

/-- Explicit shift-forgery `ICAuthAdversary`: corrupt party `i₀` adds `1` to its opened value
and `-1` to every verification mask while all corrupt verifiers vote `true`. -/
@[expose] def icAuthShiftForgeAdv {F : Type} [Add F] [Sub F] [One F] {n : ℕ}
    (C : Finset (Fin n)) (i₀ : Fin n) : ICAuthAdversary F n C where
  forgeSigs view _ i :=
    if i.val = i₀ then ⟨(view.sigs i).val + 1, fun j => (view.sigs i).masks j - 1⟩
    else view.sigs i
  forgeVotes _ _ _ _ := true

/-- Active family wrapper around `icAuthShiftForgeAdv`. -/
@[expose] def icAuthActiveShiftForgeAdv {F : ℕ → Type} {n : ℕ → ℕ}
    [∀ κ, Add (F κ)] [∀ κ, Sub (F κ)] [∀ κ, One (F κ)]
    (C : ∀ κ, Finset (Fin (n κ))) (i₀ : ∀ κ, Fin (n κ)) : ICAuthActiveAdversary F n where
  corrupt := C
  adv κ := icAuthShiftForgeAdv (C κ) (i₀ κ)

/-- Explicit abstention `ICAuthActiveAdversary`: all corrupt parties open honestly but vote
`false` for every party. -/
@[expose] def icAuthAbstainAdv {F : ℕ → Type} {n : ℕ → ℕ}
    (C : ∀ κ, Finset (Fin (n κ))) : ICAuthActiveAdversary F n where
  corrupt := C
  adv _ :=
    { forgeSigs := fun view _ i => view.sigs i
      forgeVotes := fun _ _ _ _ => false }

/-- Coalition Lagrange reconstruction distinguisher testing whether `C`'s Shamir shares
reconstruct `s₀ κ`. -/
@[expose] noncomputable def icAuthPrivacyReconstructAdv {F : ℕ → Type} {n : ℕ → ℕ}
    [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (C : ∀ κ, Finset (Fin (n κ))) (s₀ : ∀ κ, F κ) : ICAuthPrivacyAdversary F n where
  corrupt := C
  dist κ view :=
    pure (decide (Shamir.reconstruct (params κ) (C κ) (fun i => (view.sigs i).val) = s₀ κ))

private lemma icAuthShiftForgeAdv_votes_honest_eq_true {F : Type} [Field F] [DecidableEq F]
    {n : ℕ} (C : Finset (Fin n)) (i₀ : Fin n)
    (sh : Fin n → F) (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ)
    {j i : Fin n} (hij : j ∈ C ∨ i ≠ i₀) :
    icAuthVotes C (icAuthShiftForgeAdv C i₀) (icAuthStateOf sh y b) j i = true := by
  by_cases hj : j ∈ C
  · simp [icAuthVotes, icAuthShiftForgeAdv, hj]
  · have hi : i ≠ i₀ := hij.resolve_left hj
    by_cases hiC : i ∈ C
    · simp [icAuthVotes, icAuthOpenSigs, icAuthShiftForgeAdv, icAuthViewOf, icAuthStateOf,
        ICSignature.CheckVec.Verify, hj, hiC, hi]
    · simp [icAuthVotes, icAuthOpenSigs, icAuthStateOf, ICSignature.CheckVec.Verify, hj, hiC]

private lemma icAuthShiftForgeAdv_votes_i₀_iff {F : Type} [Field F] [DecidableEq F]
    {n : ℕ} (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∈ C)
    (sh : Fin n → F) (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ) (j : Fin n) :
    icAuthVotes C (icAuthShiftForgeAdv C i₀) (icAuthStateOf sh y b) j i₀ = true ↔
      j ∈ C ∨ (j ∉ C ∧ b (i₀, j) = 1) := by
  by_cases hj : j ∈ C
  · simp [hj, icAuthShiftForgeAdv_votes_honest_eq_true C i₀ sh y b (Or.inl hj)]
  · simp only [hj, false_or]
    have heq : (sh i₀ + 1 + (y i₀ j - 1) * (b (i₀, j) : F) =
        sh i₀ + y i₀ j * (b (i₀, j) : F)) ↔ b (i₀, j) = 1 := by
      rw [← Units.val_inj, Units.val_one]
      constructor
      · intro h
        have h0 : (1 : F) - (b (i₀, j) : F) = 0 := by linear_combination h
        exact (sub_eq_zero.mp h0).symm
      · intro h
        rw [h]
        ring
    simpa [icAuthVotes, icAuthOpenSigs, icAuthShiftForgeAdv, icAuthViewOf,
      icAuthStateOf, ICSignature.CheckVec.Verify, hj, hi₀] using heq

private lemma icAuthShiftForgeAdv_reconstruct_ne_iff {F : Type} [Field F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card = params.threshold) {i₀ : Fin n} (hi₀ : i₀ ∈ C)
    (r : Shamir.Randomness params) (s : F) (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ) :
    let st := icAuthStateOf (Shamir.share params r s) y b
    icAuthReconstruct params (icAuthVotes C (icAuthShiftForgeAdv C i₀) st)
        (icAuthOpenSigs C (icAuthShiftForgeAdv C i₀) st) ≠ s ↔
      ∃ j ∈ Cᶜ, b (i₀, j) = 1 := by
  intro st
  let votes := icAuthVotes C (icAuthShiftForgeAdv C i₀) st
  let oS := icAuthOpenSigs C (icAuthShiftForgeAdv C i₀) st
  have hvotes_i₀ := icAuthShiftForgeAdv_votes_i₀_iff C hi₀ (Shamir.share params r s) y b
  have hhon : Cᶜ ⊆ icAuthAcceptedSet params votes := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      icAuth_honest_always_accepted params h2t C hC.le (icAuthShiftForgeAdv C i₀) _ y b
        (Finset.mem_compl.mp hi)⟩
  have hauth : Shamir.authorized params (icAuthAcceptedSet params votes) := by
    have hcard : params.threshold + 1 ≤ Cᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    exact hcard.trans (Finset.card_le_card hhon)
  constructor
  · intro hne
    by_contra! hall
    have hfilt : Finset.univ.filter (fun j => votes j i₀ = true) ⊆ C := fun j hj => by
      rcases (hvotes_i₀ j).mp (Finset.mem_filter.mp hj).2 with hjC | ⟨hjNotC, hb1⟩
      · exact hjC
      · exact absurd hb1 (hall j (Finset.mem_compl.mpr hjNotC))
    have hi₀NotAcc : i₀ ∉ icAuthAcceptedSet params votes := by
      intro hi₀A
      have hcard : params.threshold + 1 ≤ (Finset.univ.filter fun j => votes j i₀ = true).card :=
        by simpa [icAuthAccepted] using (Finset.mem_filter.mp hi₀A).2
      have hle := (Finset.card_le_card hfilt).trans_eq hC
      omega
    refine hne ?_
    rw [icAuthReconstruct, show (fun x : icAuthAcceptedSet params votes => (oS x.val).val) =
        fun x => Shamir.share params r s x.val from funext fun ⟨k, hk⟩ => by
          have hk0 : k ≠ i₀ := fun heq => hi₀NotAcc (heq ▸ hk)
          by_cases hkC : k ∈ C <;>
            simp [oS, icAuthOpenSigs, icAuthShiftForgeAdv, icAuthViewOf, st, icAuthStateOf,
              hkC, hk0]]
    exact Shamir.reconstruct_share_eq_secret params r s hauth
  · rintro ⟨j₀, hj₀, hb1⟩
    have hj₀NotC : j₀ ∉ C := Finset.mem_compl.mp hj₀
    have hsub : insert j₀ C ⊆ Finset.univ.filter fun j => votes j i₀ = true := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hvotes_i₀ j).mpr ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjC
      · exact Or.inr ⟨hj₀NotC, hb1⟩
      · exact Or.inl hjC
    have hi₀Acc : i₀ ∈ icAuthAcceptedSet params votes := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ?_⟩
      simp only [icAuthAccepted, decide_eq_true_eq]
      have hcard : (insert j₀ C).card = params.threshold + 1 := by
        rw [Finset.card_insert_of_notMem hj₀NotC, hC]
      exact hcard ▸ Finset.card_le_card hsub
    refine icAuthReconstruct_add_single_ne params (icAuthAcceptedSet params votes) hauth hi₀Acc
      r s 1 one_ne_zero _ fun ⟨k, _⟩ => ?_
    by_cases hki₀ : k = i₀
    · subst hki₀
      dsimp only [oS, st]
      simp [icAuthOpenSigs, icAuthShiftForgeAdv, icAuthViewOf, icAuthStateOf, hi₀]
    · by_cases hkC : k ∈ C <;>
        · dsimp only [oS, st]
          simp [icAuthOpenSigs, icAuthShiftForgeAdv, icAuthViewOf, icAuthStateOf, hkC, hki₀]

private lemma toOuterMeasure_exists_eq_one_iff_compl {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (C : Finset (Fin n)) (i₀ : Fin n) :
    (PMF.uniformOfFintype (Fin n × Fin n → Fˣ)).toOuterMeasure
        {b | ∃ j ∈ Cᶜ, b (i₀, j) = 1} =
      1 - ((((Fintype.card F - 2 : ℕ) : ℝ≥0∞)) ^ Cᶜ.card) *
        ((((Fintype.card F - 1 : ℕ) : ℝ≥0∞)) ^ Cᶜ.card)⁻¹ := by
  classical
  let I : Finset (Fin n × Fin n) := Cᶜ.image (Prod.mk i₀)
  have hIcard : I.card = Cᶜ.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have hcompl : {b : Fin n × Fin n → Fˣ | ∃ j ∈ Cᶜ, b (i₀, j) = 1}ᶜ =
      (fun b => I.restrict b) ⁻¹' {f : I → Fˣ | ∀ x : I, f x ≠ 1} := by
    ext b
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, Set.mem_preimage, I]
    constructor
    · intro h ⟨p, hp⟩
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      exact h j hj
    · intro h j hj
      exact h ⟨(i₀, j), Finset.mem_image_of_mem _ hj⟩
  have hsub : (PMF.uniformOfFintype (Fin n × Fin n → Fˣ)).toOuterMeasure
      {b | ∃ j ∈ Cᶜ, b (i₀, j) = 1}ᶜ =
      ((((Fintype.card F - 2 : ℕ) : ℝ≥0∞)) ^ Cᶜ.card) *
        ((((Fintype.card F - 1 : ℕ) : ℝ≥0∞)) ^ Cᶜ.card)⁻¹ := by
    rw [hcompl, ← PMF.toOuterMeasure_map_apply, Probability.PMF.uniformOfFintype_pi_map_restrict,
      Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_units, hIcard, Nat.cast_pow]
    have hfilt : (Finset.univ.filter (· ∈ {f : I → Fˣ | ∀ x, f x ≠ 1})) =
        Fintype.piFinset fun _ : I => Finset.univ.filter fun u : Fˣ => u ≠ 1 := by
      ext f
      simp
    have hcard_ne1 : (Finset.univ.filter fun u : Fˣ => u ≠ 1).card = Fintype.card F - 2 := by
      have h1lt : 1 < Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_units]
      omega
    rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      hIcard, hcard_ne1, Nat.cast_pow]
  have hsum := Probability.PMF.toOuterMeasure_add_compl_ennreal
    (PMF.uniformOfFintype (Fin n × Fin n → Fˣ)) {b | ∃ j ∈ Cᶜ, b (i₀, j) = 1}
  have hneTop : (PMF.uniformOfFintype (Fin n × Fin n → Fˣ)).toOuterMeasure
      {b | ∃ j ∈ Cᶜ, b (i₀, j) = 1}ᶜ ≠ ⊤ :=
    Probability.PMF.toOuterMeasure_ne_top _ _
  rw [← hsub]
  exact ENNReal.eq_sub_of_add_eq hneTop hsum

variable {F : ℕ → Type} {n : ℕ → ℕ}
  [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]

/-- Active reconstruction `toOuterMeasure` evaluation for `icAuthShiftForgeAdv` under `|C| = t`. -/
private lemma icAuthRun_shiftForgeAdv_toOuterMeasure
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card = params.threshold) {i₀ : Fin n} (hi₀ : i₀ ∈ C) (s : F) :
    (icAuthRun params C (icAuthShiftForgeAdv C i₀) s).toOuterMeasure {s' | s' ≠ s} =
      1 - ((((Fintype.card F - 2 : ℕ) : ℝ≥0∞)) ^ (n - params.threshold)) *
        ((((Fintype.card F - 1 : ℕ) : ℝ≥0∞)) ^ (n - params.threshold))⁻¹ := by
  rw [icAuthRun, icAuthShare, PMF.map_bind, PMF.toOuterMeasure_bind_apply]
  have hconst (r : Shamir.Randomness params) :
      ((icAuthVectors (Shamir.share params r s)).map fun st =>
          icAuthReconstruct params (icAuthVotes C (icAuthShiftForgeAdv C i₀) st)
            (icAuthOpenSigs C (icAuthShiftForgeAdv C i₀) st)).toOuterMeasure {s' | s' ≠ s} =
        1 - ((((Fintype.card F - 2 : ℕ) : ℝ≥0∞)) ^ (n - params.threshold)) *
          ((((Fintype.card F - 1 : ℕ) : ℝ≥0∞)) ^ (n - params.threshold))⁻¹ := by
    rw [icAuthVectors, PMF.map_comp, ← Probability.PMF.uniformOfFintype_prod, PMF.map_bind,
      PMF.toOuterMeasure_bind_apply]
    simp_rw [PMF.map_comp]
    dsimp only [Function.comp_def]
    have hinner (y : Fin n → Fin n → F) :
        ((PMF.uniformOfFintype (Fin n × Fin n → Fˣ)).map fun b =>
            icAuthReconstruct params
              (icAuthVotes C (icAuthShiftForgeAdv C i₀)
                (icAuthStateOf (Shamir.share params r s) y b))
              (icAuthOpenSigs C (icAuthShiftForgeAdv C i₀)
                (icAuthStateOf (Shamir.share params r s) y b))).toOuterMeasure {s' | s' ≠ s} =
          1 - ((((Fintype.card F - 2 : ℕ) : ℝ≥0∞)) ^ (n - params.threshold)) *
            ((((Fintype.card F - 1 : ℕ) : ℝ≥0∞)) ^ (n - params.threshold))⁻¹ := by
      rw [PMF.toOuterMeasure_map_apply]
      have hpre :
          (fun b =>
            icAuthReconstruct params
              (icAuthVotes C (icAuthShiftForgeAdv C i₀)
                (icAuthStateOf (Shamir.share params r s) y b))
              (icAuthOpenSigs C (icAuthShiftForgeAdv C i₀)
                (icAuthStateOf (Shamir.share params r s) y b))) ⁻¹' {s' | s' ≠ s} =
            {b | ∃ j ∈ Cᶜ, b (i₀, j) = 1} := by
        ext b
        exact icAuthShiftForgeAdv_reconstruct_ne_iff params h2t C hC hi₀ r s y b
      rw [hpre, toOuterMeasure_exists_eq_one_iff_compl, Finset.card_compl, Fintype.card_fin, hC]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, _root_.PMF.tsum_coe, one_mul]
  have hconst' (r : Shamir.Randomness params) :
      (PMF.uniformOfFintype (Shamir.Randomness params)) r *
          ((icAuthVectors (Shamir.share params r s)).map fun st =>
              icAuthReconstruct params (icAuthVotes C (icAuthShiftForgeAdv C i₀) st)
                (icAuthOpenSigs C (icAuthShiftForgeAdv C i₀) st)).toOuterMeasure {s' | s' ≠ s} =
        (PMF.uniformOfFintype (Shamir.Randomness params)) r *
          (1 - ((((Fintype.card F - 2 : ℕ) : ℝ≥0∞)) ^ (n - params.threshold)) *
            ((((Fintype.card F - 1 : ℕ) : ℝ≥0∞)) ^ (n - params.threshold))⁻¹) :=
    congrArg _ (hconst r)
  simp_rw [hconst']
  rw [ENNReal.tsum_mul_right, _root_.PMF.tsum_coe, one_mul]

/-- **Exact tightness in `1 / (|F| - 1)` and `n - t` (`|C| = t`, `2t + 1 ≤ n`):** under honest
majority with a full-threshold coalition `C κ₀` (`|C κ₀| = t κ₀`) containing `i₀`,
`icAuthActiveShiftForgeAdv` defeats `icAuthReconstructGame` with exact probability
`1 - (1 - (|F κ₀| - 1)⁻¹) ^ (n κ₀ - t κ₀)`. -/
theorem succProbability_icAuthReconstructGame_shiftForgeAdv
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (C : ∀ κ, Finset (Fin (n κ))) (i₀ : ∀ κ, Fin (n κ)) (s : ∀ κ, F κ) (κ₀ : ℕ)
    (h2t : 2 * (params κ₀).threshold + 1 ≤ n κ₀)
    (hC : (C κ₀).card = (params κ₀).threshold) (hi₀ : i₀ κ₀ ∈ C κ₀) :
    Game.succProbability
        (icAuthReconstructGame params s (icAuthActiveShiftForgeAdv C i₀) κ₀) =
      1 - (1 - ((Fintype.card (F κ₀) : ℝ≥0) - 1)⁻¹) ^
        (n κ₀ - (params κ₀).threshold) := by
  have hmeas := icAuthRun_shiftForgeAdv_toOuterMeasure (params κ₀) h2t (C κ₀) hC hi₀ (s κ₀)
  rw [icAuthReconstructGame, Game.succProbability_map_eq_toOuterMeasure]
  simp only [icAuthActiveShiftForgeAdv, decide_eq_true_eq]
  have h1lt : 1 < Fintype.card (F κ₀) := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hcast : ((Fintype.card (F κ₀) - 1 : ℕ) : ℝ≥0) = (Fintype.card (F κ₀) : ℝ≥0) - 1 := by
    exact NNReal.coe_inj.mp (by
      rw [NNReal.coe_natCast, Nat.cast_sub (le_of_lt h1lt), NNReal.coe_sub
        (by exact_mod_cast le_of_lt h1lt)]
      simp)
  have hne0 : (Fintype.card (F κ₀) : ℝ≥0) - 1 ≠ 0 := by
    rw [← hcast]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hpowTop :
      ((((Fintype.card (F κ₀) - 2 : ℕ) : ℝ≥0∞)) ^ (n κ₀ - (params κ₀).threshold)) *
        ((((Fintype.card (F κ₀) - 1 : ℕ) : ℝ≥0∞)) ^
          (n κ₀ - (params κ₀).threshold))⁻¹ ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ ?_))
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [hmeas, ENNReal.toNNReal_sub hpowTop]
  have hsub : ((Fintype.card (F κ₀) - 2 : ℕ) : ℝ≥0) / ((Fintype.card (F κ₀) - 1 : ℕ) : ℝ≥0) =
      1 - ((Fintype.card (F κ₀) : ℝ≥0) - 1)⁻¹ := by
    have hle1 : ((Fintype.card (F κ₀) : ℝ≥0) - 1)⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      rw [← hcast]
      exact_mod_cast (by omega : 1 ≤ Fintype.card (F κ₀) - 1)
    rw [eq_comm, tsub_eq_iff_eq_add_of_le hle1, div_eq_mul_inv]
    have hnat : ((Fintype.card (F κ₀) - 2 : ℕ) : ℝ≥0) + 1 = (Fintype.card (F κ₀) : ℝ≥0) - 1 := by
      rw [← hcast, ← Nat.cast_one (R := ℝ≥0), ← Nat.cast_add]
      exact_mod_cast (by omega : Fintype.card (F κ₀) - 2 + 1 = Fintype.card (F κ₀) - 1)
    rw [hcast, ← hnat]
    field_simp [hne0]
  have hnn : ((((Fintype.card (F κ₀) - 2 : ℕ) : ℝ≥0∞) ^ (n κ₀ - (params κ₀).threshold)) *
      (((Fintype.card (F κ₀) - 1 : ℕ) : ℝ≥0∞) ^ (n κ₀ - (params κ₀).threshold))⁻¹).toNNReal =
      (1 - ((Fintype.card (F κ₀) : ℝ≥0) - 1)⁻¹) ^ (n κ₀ - (params κ₀).threshold) := by
    ennreal_to_nnreal
    rw [← div_eq_mul_inv, ← div_pow, hsub]
  rw [ENNReal.toNNReal_one, hnn]

/-- Any `Game.SuccWithin` claim admitting `icAuthActiveShiftForgeAdv C i₀` at `(κ₀, r₀)` with
`|C κ₀| = t κ₀` and `2t + 1 ≤ n` is false whenever
`ε κ₀ r₀ < 1 - (1 - (|F κ₀| - 1)⁻¹) ^ (n - t)`. -/
theorem not_icAuthReconstruct_succWithin_of_lt {Resource : Type*}
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (Within : ℕ → Resource → ICAuthActiveAdversary F n → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (C : ∀ κ, Finset (Fin (n κ))) (i₀ : ∀ κ, Fin (n κ)) (s : ∀ κ, F κ)
    (κ₀ : ℕ) (r₀ : Resource)
    (hw : Within κ₀ r₀ (icAuthActiveShiftForgeAdv C i₀))
    (h2t : 2 * (params κ₀).threshold + 1 ≤ n κ₀)
    (hC : (C κ₀).card = (params κ₀).threshold) (hi₀ : i₀ κ₀ ∈ C κ₀)
    (hlt : ε κ₀ r₀ < 1 - (1 - ((Fintype.card (F κ₀) : ℝ≥0) - 1)⁻¹) ^
      (n κ₀ - (params κ₀).threshold)) :
    ¬ Game.SuccWithin (icAuthReconstructGame params s) Within ε :=
  Game.SuccWithin.not_of_lt κ₀ r₀ (icAuthActiveShiftForgeAdv C i₀) hw
    (lt_of_lt_of_eq hlt
      (succProbability_icAuthReconstructGame_shiftForgeAdv params C i₀ s κ₀ h2t hC hi₀).symm)

/-- **Corruption-threshold breakdown (`t + 1 ≤ |C|`):** once `|C κ₀| ≥ t κ₀ + 1`, corrupt
parties vote `true` for all parties (`icAuthAcceptedSet = univ`) and shifting one corrupt party
`i₀ ∈ C κ₀` breaks `icAuthReconstructGame` with exact probability `1`. -/
theorem succProbability_icAuthReconstructGame_shiftForgeAdv_above_threshold
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (C : ∀ κ, Finset (Fin (n κ))) (i₀ : ∀ κ, Fin (n κ)) (s : ∀ κ, F κ) (κ₀ : ℕ)
    (hC : (params κ₀).threshold + 1 ≤ (C κ₀).card) (hi₀ : i₀ κ₀ ∈ C κ₀) :
    Game.succProbability
        (icAuthReconstructGame params s (icAuthActiveShiftForgeAdv C i₀) κ₀) = 1 := by
  dsimp only [icAuthReconstructGame, icAuthActiveShiftForgeAdv]
  rw [Game.succProbability_eq_one_iff, Probability.PMF.map_eq_pure_iff]
  intro s' hs'
  supp_cases hs' [icAuthRun, icAuthShare, icAuthVectors] with ⟨_, ⟨r, ⟨y, b⟩, rfl⟩, rfl⟩
  let st := icAuthStateOf (Shamir.share (params κ₀) r (s κ₀)) y b
  let votes := icAuthVotes (C κ₀) (icAuthShiftForgeAdv (C κ₀) (i₀ κ₀)) st
  let oS := icAuthOpenSigs (C κ₀) (icAuthShiftForgeAdv (C κ₀) (i₀ κ₀)) st
  have hacc : ∀ i : Fin (n κ₀), i ∈ icAuthAcceptedSet (params κ₀) votes := fun i => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    simp only [icAuthAccepted, decide_eq_true_eq]
    have hsub : C κ₀ ⊆ Finset.univ.filter fun j => votes j i = true := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        icAuthShiftForgeAdv_votes_honest_eq_true (C κ₀) (i₀ κ₀) _ y b (Or.inl hj)⟩
    exact hC.trans (Finset.card_le_card hsub)
  have hauth : Shamir.authorized (params κ₀) (icAuthAcceptedSet (params κ₀) votes) := by
    have huniv : icAuthAcceptedSet (params κ₀) votes = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr hacc
    rw [huniv]
    change (params κ₀).threshold + 1 ≤ Finset.univ.card
    rw [Finset.card_univ, Fintype.card_fin]
    exact hC.trans (by simpa [Fintype.card_fin] using Finset.card_le_univ (C κ₀))
  refine decide_eq_true ?_
  refine icAuthReconstruct_add_single_ne (params κ₀) (icAuthAcceptedSet (params κ₀) votes)
    hauth (hacc (i₀ κ₀)) r (s κ₀) 1 one_ne_zero _ fun ⟨k, _⟩ => ?_
  by_cases hki₀ : k = i₀ κ₀
  · subst hki₀
    simp [icAuthOpenSigs, icAuthShiftForgeAdv, icAuthViewOf, icAuthStateOf, hi₀]
  · by_cases hkC : k ∈ C κ₀ <;>
      simp [icAuthOpenSigs, icAuthShiftForgeAdv, icAuthViewOf, icAuthStateOf, hkC, hki₀]

/-- Refutes any `Game.SuccWithin` bound `< 1` once a `|C| ≥ t + 1` coalition is admitted. -/
theorem not_icAuthReconstruct_succWithin_of_corrupt_gt {Resource : Type*}
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (Within : ℕ → Resource → ICAuthActiveAdversary F n → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (C : ∀ κ, Finset (Fin (n κ))) (i₀ : ∀ κ, Fin (n κ)) (s : ∀ κ, F κ)
    (κ₀ : ℕ) (r₀ : Resource)
    (hw : Within κ₀ r₀ (icAuthActiveShiftForgeAdv C i₀))
    (hC : (params κ₀).threshold + 1 ≤ (C κ₀).card) (hi₀ : i₀ κ₀ ∈ C κ₀)
    (hlt : ε κ₀ r₀ < 1) :
    ¬ Game.SuccWithin (icAuthReconstructGame params s) Within ε :=
  Game.SuccWithin.not_of_lt κ₀ r₀ (icAuthActiveShiftForgeAdv C i₀) hw
    (lt_of_lt_of_eq hlt
      (succProbability_icAuthReconstructGame_shiftForgeAdv_above_threshold
        params C i₀ s κ₀ hC hi₀).symm)

/-- **Honest-majority breakdown (`n ≤ |C| + t`):** whenever fewer than `t + 1` honest verifiers
exist (`n κ₀ ≤ (C κ₀).card + t κ₀`, e.g. `n κ₀ ≤ 2 * t κ₀` with `|C κ₀| = t κ₀`), corrupt abstention
`icAuthAbstainAdv C` empties `icAuthAcceptedSet` and forces `icAuthReconstruct = 0 ≠ s κ₀` with
exact probability `1`. -/
theorem succProbability_icAuthReconstructGame_abstainAdv
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (C : ∀ κ, Finset (Fin (n κ))) (s : ∀ κ, F κ) (κ₀ : ℕ)
    (hnohm : n κ₀ ≤ (C κ₀).card + (params κ₀).threshold) (hs : s κ₀ ≠ 0) :
    Game.succProbability (icAuthReconstructGame params s (icAuthAbstainAdv C) κ₀) = 1 := by
  dsimp only [icAuthReconstructGame, icAuthAbstainAdv]
  rw [Game.succProbability_eq_one_iff, Probability.PMF.map_eq_pure_iff]
  intro s' hs'
  supp_cases hs' [icAuthRun, icAuthShare, icAuthVectors] with ⟨_, ⟨r, ⟨y, b⟩, rfl⟩, rfl⟩
  let st := icAuthStateOf (Shamir.share (params κ₀) r (s κ₀)) y b
  let votes := icAuthVotes (C κ₀) ((icAuthAbstainAdv C).adv κ₀) st
  have hempty : icAuthAcceptedSet (params κ₀) votes = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    have hacc : (params κ₀).threshold + 1 ≤
        (Finset.univ.filter fun j => votes j i = true).card := by
      simpa [icAuthAcceptedSet, icAuthAccepted] using (Finset.mem_filter.mp hi).2
    have hsub : Finset.univ.filter (fun j => votes j i = true) ⊆ (C κ₀)ᶜ := fun j hj => by
      have hjv : votes j i = true := (Finset.mem_filter.mp hj).2
      exact Finset.mem_compl.mpr fun hjC => by
        simp [votes, icAuthVotes, icAuthAbstainAdv, hjC] at hjv
    finset_card [hsub, hacc, hnohm]
  refine decide_eq_true ?_
  have hempty' : IsEmpty (icAuthAcceptedSet (params κ₀) votes) :=
    ⟨fun ⟨_, hx⟩ => by rw [hempty] at hx; exact Finset.notMem_empty _ hx⟩
  have hzero : icAuthReconstruct (params κ₀) votes
      (icAuthOpenSigs (C κ₀) ((icAuthAbstainAdv C).adv κ₀) st) = 0 := by
    rw [icAuthReconstruct, Shamir.reconstruct,
      Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero, Fintype.sum_empty]
  change icAuthReconstruct (params κ₀) votes
    (icAuthOpenSigs (C κ₀) ((icAuthAbstainAdv C).adv κ₀) st) ≠ s κ₀
  rw [hzero]
  exact hs.symm

/-- Refutes any `Game.SuccWithin` bound `< 1` when honest majority fails (`n ≤ |C| + t`). -/
theorem not_icAuthReconstruct_succWithin_of_no_honest_majority {Resource : Type*}
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (Within : ℕ → Resource → ICAuthActiveAdversary F n → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (C : ∀ κ, Finset (Fin (n κ))) (s : ∀ κ, F κ) (κ₀ : ℕ) (r₀ : Resource)
    (hw : Within κ₀ r₀ (icAuthAbstainAdv C))
    (hnohm : n κ₀ ≤ (C κ₀).card + (params κ₀).threshold) (hs : s κ₀ ≠ 0)
    (hlt : ε κ₀ r₀ < 1) :
    ¬ Game.SuccWithin (icAuthReconstructGame params s) Within ε :=
  Game.SuccWithin.not_of_lt κ₀ r₀ (icAuthAbstainAdv C) hw
    (lt_of_lt_of_eq hlt
      (succProbability_icAuthReconstructGame_abstainAdv params C s κ₀ hnohm hs).symm)

/-- **Privacy threshold breakdown (`t + 1 ≤ |C|`):** an authorized coalition reconstructs the
dealt secret from `view.sigs`, achieving exact distinguishing advantage `1`. -/
theorem advantage_icAuthPrivacyGame_reconstructAdv
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (C : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, F κ) (κ₀ : ℕ)
    (hC : (params κ₀).threshold + 1 ≤ (C κ₀).card) (hne : s₁ κ₀ ≠ s₀ κ₀) :
    Game.advantage
        (icAuthPrivacyGame params s₀ (icAuthPrivacyReconstructAdv params C s₀) κ₀)
        (icAuthPrivacyGame params s₁ (icAuthPrivacyReconstructAdv params C s₀) κ₀) = 1 := by
  have heval (s : ∀ κ, F κ) :
      icAuthPrivacyGame params s (icAuthPrivacyReconstructAdv params C s₀) κ₀ =
        PMF.pure (decide (s κ₀ = s₀ κ₀)) := by
    rw [icAuthPrivacyGame, icAuthShare, PMF.bind_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    rw [icAuthVectors, PMF.bind_map]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨y, b⟩ _ => ?_
    dsimp only [Function.comp_def, icAuthPrivacyReconstructAdv, icAuthViewOf, icAuthStateOf]
    rw [ProbComp.eval_pure, Shamir.reconstruct_share_eq_secret (params κ₀) r (s κ₀) hC]
  rw [heval s₀, heval s₁, decide_eq_true rfl, decide_eq_false hne]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

/-- Refutes any `Game.IndistinguishableWithin` privacy claim `< 1` when `t + 1 ≤ |C|`. -/
theorem not_icAuthPrivacy_indistinguishableWithin_of_lt {Resource : Type*}
    (params : ∀ κ, Shamir.Params (F κ) (Fin (n κ)))
    (Within : ℕ → Resource → ICAuthPrivacyAdversary F n → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (C : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, F κ) (κ₀ : ℕ) (r₀ : Resource)
    (hw : Within κ₀ r₀ (icAuthPrivacyReconstructAdv params C s₀))
    (hC : (params κ₀).threshold + 1 ≤ (C κ₀).card) (hne : s₁ κ₀ ≠ s₀ κ₀)
    (hlt : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin (icAuthPrivacyGame params s₀)
      (icAuthPrivacyGame params s₁) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ₀ r₀ (icAuthPrivacyReconstructAdv params C s₀) hw
    (lt_of_lt_of_eq hlt
      (advantage_icAuthPrivacyGame_reconstructAdv params C s₀ s₁ κ₀ hC hne).symm)

end SharpnessAndBreaks

end Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir
