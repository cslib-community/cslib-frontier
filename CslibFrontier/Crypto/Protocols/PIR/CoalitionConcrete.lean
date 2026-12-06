/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Concrete
public import CslibFrontier.Crypto.Protocols.PIR.Collusion
public import CslibFrontier.Crypto.Protocols.PIR.CoveringCode
public import CslibFrontier.Crypto.Protocols.PIR.LinearSummation
public import CslibFrontier.Crypto.Protocols.PIR.Shamir
public import CslibFrontier.Crypto.Protocols.PIR.SmoothConverse
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Coalition Privacy, Scheme Bounds, and CGKS Refutations for Non-Interactive PIR

This module extends the shared single-server non-interactive PIR layer in
`CslibFrontier/Crypto/Protocols/PIR/Concrete.lean` (`serverPrivacyGame`, `correctnessFailureGame`,
`queryPredicateDistinguisher`, `advantage_serverPrivacyGame_le_of_closeTo`,
`indistinguishableWithin_serverPrivacyGame_of_isStatPrivate`,
`indistinguishableWithin_serverPrivacyGame_of_isPrivate`,
`succWithin_correctnessFailureGame_of_isCorrect`, `advantage_serverPrivacyGame_predicate_eq_one`,
and `not_indistinguishableWithin_serverPrivacyGame_of_sep`) to coalition distinguishers, concrete
scheme families, smooth-code reductions, and CGKS lower-bound refutations (Part of #4088):

## Main definitions

* `Cslib.Crypto.Protocols.PIR.coalitionPrivacyGame`: concrete distinguishing game on a coalition
  `T : Finset S`'s joint query marginal `P.coalitionQuery T i` for one-round `PIR.Scheme`.
* `Cslib.Crypto.Protocols.PIR.twoServerXorDistinguisher`: explicit `advantage = 1` parity
  distinguisher on full two-server query pairs built from `queryPredicateDistinguisher`.

## Main results

* `Cslib.Crypto.Protocols.PIR.indistinguishableWithin_serverPrivacyGame_of_isStatPrivateAt`:
  fixed-reference-index statistical concrete security `IsStatPrivateAt i₀ δ` via
  `advantage_serverPrivacyGame_le_of_closeTo`.
* `Cslib.Crypto.Protocols.PIR.indistinguishableWithin_coalitionPrivacyGame_of_isTPrivate`,
  `Cslib.Crypto.Protocols.PIR.isTPrivate_iff_forall_indistinguishableWithin`: `0`-error concrete
  `t`-collusion security and its bidirectional characterization.
* `Cslib.Crypto.Protocols.PIR.isStatPrivateAt_iff_forall_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.PIR.isSmoothDecoder_smoothDecoder_of_indistinguishableWithin`: concrete
  characterization of `IsStatPrivateAt i₀ δ` and the GKST smooth-code bridge
  ([Goldreich, Karloff, Schulman and Trevisan][GoldreichKarloffSchulmanTrevisan2006]).
* `Cslib.Crypto.Protocols.PIR.advantage_coalitionPrivacyGame_predicate_eq_one`,
  `Cslib.Crypto.Protocols.PIR.not_indistinguishableWithin_coalitionPrivacyGame_of_sep`: exact
  `advantage = 1` coalition query separation and concrete refutation via
  `queryPredicateDistinguisher`.
* Concrete `0`-error scheme instantiations (`indistinguishableWithin_twoServer`,
  `indistinguishableWithin_cube`, `indistinguishableWithin_coveringCode`,
  `indistinguishableWithin_shamir_of_card_le`, `indistinguishableWithin_shamirCube_of_card_le`)
  paired with sharp lower-bound refutations (`not_indistinguishableWithin_twoServer_full`,
  `not_indistinguishableWithin_shamir_succ`, `not_indistinguishableWithin_shamirCube_succ`,
  `not_indistinguishableWithin_coalition_of_communication_lt`,
  `not_indistinguishableWithin_linearSummation_of_ncard_lt`;
  [Chor, Goldreich, Kushilevitz and Sudan][ChorGoldreichKushilevitzSudan1998]).

## References

* [B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private information retrieval*, J. ACM 45(6),
  1998][ChorGoldreichKushilevitzSudan1998].
* [O. Goldreich, H. Karloff, L. J. Schulman, A. Trevisan, *Lower bounds for linear locally
  decodable codes and private information retrieval*, Computational Complexity 15(3),
  2006][GoldreichKarloffSchulmanTrevisan2006].
-/

public section

namespace Cslib.Crypto.Protocols.PIR

open Cslib.Crypto
open Cslib.Crypto.Game
open Cslib.Probability
open scoped ENNReal NNReal

section Helpers

private theorem eval_eq_of_forall_decide_advantage_zero {α : Type} [DecidableEq α]
    (μ ν : PMF α)
    (h : ∀ x₀ : α, Game.advantage (μ.bind fun x => ProbComp.eval (pure (decide (x = x₀))))
      (ν.bind fun x => ProbComp.eval (pure (decide (x = x₀)))) ≤ 0) :
    μ = ν := by
  ext x₀
  have h0 := h x₀
  have h1 : (μ.bind fun x => ProbComp.eval (pure (decide (x = x₀)))) =
      μ.map (fun x => decide (x = x₀)) := by
    simpa [ProbComp.eval_pure, Function.comp_def] using PMF.bind_pure_comp _ μ
  have h2 : (ν.bind fun x => ProbComp.eval (pure (decide (x = x₀)))) =
      ν.map (fun x => decide (x = x₀)) := by
    simpa [ProbComp.eval_pure, Function.comp_def] using PMF.bind_pure_comp _ ν
  rw [h1, h2] at h0
  have hadv : Game.advantage (μ.map fun x => decide (x = x₀))
      (ν.map fun x => decide (x = x₀)) = 0 := le_antisymm h0 zero_le
  have hsucc : Game.succProbability (μ.map fun x => decide (x = x₀)) =
      Game.succProbability (ν.map fun x => decide (x = x₀)) := by
    have hadv' := hadv
    rw [Game.advantage] at hadv'
    exact NNReal.coe_injective (sub_eq_zero.mp (abs_eq_zero.mp (congrArg NNReal.toReal hadv')))
  have hnn : (μ x₀).toNNReal = (ν x₀).toNNReal := by
    simpa [Game.succProbability, PMF.map_apply] using hsucc
  exact (ENNReal.toNNReal_eq_toNNReal_iff' (PMF.apply_ne_top μ x₀)
    (PMF.apply_ne_top ν x₀)).mp hnn

end Helpers

section NonInteractiveAndCoalition

variable {ι S R Q A β : Type}

/-- Concrete distinguishing game on a coalition `T : Finset S`'s joint query distribution. -/
@[expose] noncomputable def coalitionPrivacyGame (P : Scheme ι S R Q A β) (T : Finset S) (i : ι)
    (adv : ℕ → (T → Q) → ProbComp Bool) (n : ℕ) : Game :=
  (ProbComp.eval (P.coalitionQuery T i)).bind fun qs => ProbComp.eval (adv n qs)

/-- **Fixed-index statistical single-server concrete security:** `IsStatPrivateAt i₀ δ` (`0 ≤ δ`)
gives `(Within, ⟨δ, hδ⟩)`-indistinguishability between every `i` and `i₀`, extending
`PIR.Concrete` via `advantage_serverPrivacyGame_le_of_closeTo`. -/
theorem indistinguishableWithin_serverPrivacyGame_of_isStatPrivateAt {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop}
    {P : Scheme ι S R Q A β} {i₀ : ι} {δ : ℝ} (hδ : 0 ≤ δ) (hpriv : P.IsStatPrivateAt i₀ δ)
    (s : S) (i : ι) :
    Game.IndistinguishableWithin (serverPrivacyGame P s i) (serverPrivacyGame P s i₀) Within
      (fun _ _ => (⟨δ, hδ⟩ : ℝ≥0)) := by
  intro n _ adv _
  have hclose := hpriv s i
  rw [ENNReal.ofReal_eq_coe_nnreal hδ] at hclose
  exact advantage_serverPrivacyGame_le_of_closeTo hclose adv n

/-- **Exact `t`-collusion concrete security (`ε = 0`):** whenever `P.IsTPrivate t` and
`T.card ≤ t`, any two queried indices are `0`-indistinguishable under every `Within`. -/
theorem indistinguishableWithin_coalitionPrivacyGame_of_isTPrivate {Resource : Type*}
    {P : Scheme ι S R Q A β} {t : ℕ} (hpriv : P.IsTPrivate t) (T : Finset S) (hT : T.card ≤ t)
    (i i' : ι) (Within : ℕ → Resource → (ℕ → (T → Q) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (coalitionPrivacyGame P T i) (coalitionPrivacyGame P T i')
      Within (fun _ _ => 0) := by
  intro n _ adv _
  simp only [coalitionPrivacyGame, hpriv.eval_coalitionQuery_eq T hT i i']
  exact (Game.advantage_self _).le

/-- **Characterization of `t`-collusion privacy:** `P.IsTPrivate t` holds if and only if all
coalitions `T.card ≤ t` satisfy concrete `0`-indistinguishability over unrestricted decision
distinguishers. -/
theorem isTPrivate_iff_forall_indistinguishableWithin (P : Scheme ι S R Q A β) (t : ℕ) :
    P.IsTPrivate t ↔
      ∀ (T : Finset S), T.card ≤ t → ∀ i i',
        Game.IndistinguishableWithin (coalitionPrivacyGame P T i) (coalitionPrivacyGame P T i')
          (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  classical
  refine ⟨fun h T hT i i' =>
    indistinguishableWithin_coalitionPrivacyGame_of_isTPrivate h T hT i i' _, ?_⟩
  intro h
  rw [Scheme.isTPrivate_iff]
  intro T hT i i'
  exact eval_eq_of_forall_decide_advantage_zero _ _ fun qs₀ =>
    h T hT i i' 0 () (queryPredicateDistinguisher fun qs => decide (qs = qs₀)) trivial

/-- **Characterization of statistical server privacy at `i₀`:** `P.IsStatPrivateAt i₀ δ` holds if
and only if every randomized distinguisher `test : ℕ → Q → Game` has advantage at most `δ`. -/
theorem isStatPrivateAt_iff_forall_indistinguishableWithin (P : Scheme ι S R Q A β) (i₀ : ι)
    (δ : ℝ≥0) :
    P.IsStatPrivateAt i₀ δ ↔
      ∀ s i, Game.IndistinguishableWithin
        (fun (adv : ℕ → Q → Game) n => (ProbComp.eval (P.serverQuery s i)).bind (adv n))
        (fun adv n => (ProbComp.eval (P.serverQuery s i₀)).bind (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => δ) := by
  change (∀ s i, CloseTo (ProbComp.eval (P.serverQuery s i))
    (ProbComp.eval (P.serverQuery s i₀)) (ENNReal.ofReal (δ : ℝ))) ↔ _
  simp_rw [ENNReal.ofReal_coe_nnreal, Game.closeTo_iff_forall_advantage_bind_le]
  exact ⟨fun h s i _ _ adv _ => h s i (adv _), fun h s i test => h s i 0 () (fun _ => test) trivial⟩

/-- **GKST smooth-code bridge:** concrete `(fun _ _ _ => True, δ)`-indistinguishability of single-
server query distributions plus `Recovers P ε` yields the locally smooth code decoder of
[Goldreich, Karloff, Schulman and Trevisan][GoldreichKarloffSchulmanTrevisan2006] with error
parameter `ε - |S| * δ / 2`. -/
theorem isSmoothDecoder_smoothDecoder_of_indistinguishableWithin [Fintype S] [DecidableEq S]
    [Fintype Q] (P : Scheme ι S R Q A Bool) (i₀ : ι) {ε : ℝ} [DecidableEq Q] (δnn : ℝ≥0)
    (hpriv : ∀ s i, Game.IndistinguishableWithin
      (fun (adv : ℕ → Q → Game) n => (ProbComp.eval (P.serverQuery s i)).bind (adv n))
      (fun adv n => (ProbComp.eval (P.serverQuery s i₀)).bind (adv n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => δnn))
    (hrec : P.Recovers ε) :
    Code.IsSmoothDecoder (smoothCode P i₀) (Fintype.card S) (Fintype.card S + 1)
      (ε - Fintype.card S * (δnn : ℝ) / 2) (smoothDecoder P i₀) :=
  isSmoothDecoder_smoothDecoder P i₀ δnn.coe_nonneg
    ((isStatPrivateAt_iff_forall_indistinguishableWithin P i₀ δnn).mpr hpriv) hrec

/-- Coalition query counterpart of `advantage_serverPrivacyGame_predicate_eq_one`: any predicate
`p` separating the support of `P.coalitionQuery T i₀` (`false`) from `P.coalitionQuery T i₁`
(`true`) achieves exact advantage `1` via `queryPredicateDistinguisher p`. -/
theorem advantage_coalitionPrivacyGame_predicate_eq_one {P : Scheme ι S R Q A β} {T : Finset S}
    {i₀ i₁ : ι} {p : (T → Q) → Bool}
    (h0 : ∀ qs ∈ (ProbComp.eval (P.coalitionQuery T i₀)).support, p qs = false)
    (h1 : ∀ qs ∈ (ProbComp.eval (P.coalitionQuery T i₁)).support, p qs = true) (n : ℕ) :
    Game.advantage (coalitionPrivacyGame P T i₀ (queryPredicateDistinguisher p) n)
      (coalitionPrivacyGame P T i₁ (queryPredicateDistinguisher p) n) = 1 := by
  have hbind (i : ι) (b : Bool)
      (hb : ∀ qs ∈ (ProbComp.eval (P.coalitionQuery T i)).support, p qs = b) :
      coalitionPrivacyGame P T i (queryPredicateDistinguisher p) n = PMF.pure b := by
    rw [coalitionPrivacyGame]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b)
      fun qs hqs => ?_).trans (PMF.bind_const _ _)
    rw [queryPredicateDistinguisher, ProbComp.eval_pure, hb qs hqs]
  rw [hbind i₀ false h0, hbind i₁ true h1, Game.advantage_pure_false_left]
  simp [Game.succProbability]

/-- Coalition query counterpart of `not_indistinguishableWithin_serverPrivacyGame_of_sep`: refutes
`Game.IndistinguishableWithin` over any `Within` admitting `queryPredicateDistinguisher p` with
`ε n r < 1`. -/
theorem not_indistinguishableWithin_coalitionPrivacyGame_of_sep {Resource : Type*}
    {P : Scheme ι S R Q A β} {T : Finset S}
    {Within : ℕ → Resource → (ℕ → (T → Q) → ProbComp Bool) → Prop}
    {i₀ i₁ : ι} {p : (T → Q) → Bool}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (h0 : ∀ qs ∈ (ProbComp.eval (P.coalitionQuery T i₀)).support, p qs = false)
    (h1 : ∀ qs ∈ (ProbComp.eval (P.coalitionQuery T i₁)).support, p qs = true)
    (hw : Within n r (queryPredicateDistinguisher p)) (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (coalitionPrivacyGame P T i₀) (coalitionPrivacyGame P T i₁)
        Within ε :=
  fun hind =>
    not_le_of_gt (lt_of_lt_of_eq hlt (advantage_coalitionPrivacyGame_predicate_eq_one h0 h1 n).symm)
      (hind n r (queryPredicateDistinguisher p) hw)

end NonInteractiveAndCoalition

section ConcreteSchemesAndLowerBounds

variable {Resource : Type*}

/-- **Exact `twoServer` single-server concrete privacy (`ε = 0`)** via
`indistinguishableWithin_serverPrivacyGame_of_isPrivate`. -/
theorem indistinguishableWithin_twoServer {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Bool) (i i' : ι)
    (Within : ℕ → Resource → (ℕ → (ι → Bool) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (serverPrivacyGame (twoServer ι) s i)
      (serverPrivacyGame (twoServer ι) s i') Within (fun _ _ => 0) :=
  indistinguishableWithin_serverPrivacyGame_of_isPrivate (isPrivate_twoServer (ι := ι)) s i i'

/-- **Exact `cube` single-server concrete privacy (`ε = 0`)** via
`indistinguishableWithin_serverPrivacyGame_of_isPrivate`. -/
theorem indistinguishableWithin_cube {D κ : Type} [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] (s : D → Bool) (i i' : D → κ)
    (Within : ℕ → Resource → (ℕ → (D → κ → Bool) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (serverPrivacyGame (cube D κ) s i)
      (serverPrivacyGame (cube D κ) s i') Within (fun _ _ => 0) :=
  indistinguishableWithin_serverPrivacyGame_of_isPrivate (isPrivate_cube (D := D) (ι := κ)) s i i'

/-- **Exact covering-code single-server concrete privacy (`ε = 0`)** via
`indistinguishableWithin_serverPrivacyGame_of_isPrivate`. -/
theorem indistinguishableWithin_coveringCode {S D M ι : Type} [Fintype D] [DecidableEq D]
    [Fintype ι] [DecidableEq ι] (C : RadiusOneCover S D M) (s : S) (i i' : D → ι)
    (Within : ℕ → Resource → (ℕ → (D → ι → Bool) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (serverPrivacyGame (C.scheme ι) s i)
      (serverPrivacyGame (C.scheme ι) s i') Within (fun _ _ => 0) :=
  indistinguishableWithin_serverPrivacyGame_of_isPrivate C.isPrivate_scheme s i i'

private theorem xor_of_add_eq_true {a b : Bool} (h : a + b = true) : xor a b = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem xor_of_add_eq_false {a b : Bool} (h : a + b = false) : xor a b = false := by
  cases a <;> cases b <;> cases h <;> rfl

/-- Explicit XOR distinguisher on the full two-server query pair testing whether the two servers'
queries differ at coordinate `i₀`. -/
@[expose] def twoServerXorDistinguisher (ι : Type) (i₀ : ι) :
    ℕ → (↥(Finset.univ : Finset Bool) → (ι → Bool)) → ProbComp Bool :=
  queryPredicateDistinguisher fun qs =>
    xor (qs ⟨false, Finset.mem_univ _⟩ i₀) (qs ⟨true, Finset.mem_univ _⟩ i₀)

private theorem twoServer_full_support_xor {ι : Type} [Fintype ι] [DecidableEq ι]
    {i₀ i : ι} {b : Bool} (hb : (Pi.single i true : ι → Bool) i₀ = b)
    (qs : ↥(Finset.univ : Finset Bool) → (ι → Bool))
    (hqs : qs ∈ (ProbComp.eval ((twoServer ι).coalitionQuery Finset.univ i)).support) :
    xor (qs ⟨false, Finset.mem_univ _⟩ i₀) (qs ⟨true, Finset.mem_univ _⟩ i₀) = b := by
  rw [Scheme.eval_coalitionQuery] at hqs
  obtain ⟨⟨r, q⟩, hrq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hqs
  have h0 := congrFun (query_add_query_twoServer hrq) i₀
  rw [Pi.add_apply, hb] at h0
  cases b
  · exact xor_of_add_eq_false h0
  · exact xor_of_add_eq_true h0

/-- **Full-coalition `twoServer` break (`advantage = 1`):** for any distinct `i₀ ≠ i₁`,
`twoServerXorDistinguisher` achieves advantage `1` against the two-server coalition
`Finset.univ`. -/
theorem advantage_twoServerXorDistinguisher_eq_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁) (n : ℕ) :
    Game.advantage
        (coalitionPrivacyGame (twoServer ι) Finset.univ i₀ (twoServerXorDistinguisher ι i₀) n)
        (coalitionPrivacyGame (twoServer ι) Finset.univ i₁ (twoServerXorDistinguisher ι i₀) n) =
      1 := by
  rw [Game.advantage_comm]
  exact advantage_coalitionPrivacyGame_predicate_eq_one
    (twoServer_full_support_xor (by rw [Pi.single_eq_of_ne hne]; rfl))
    (twoServer_full_support_xor (Pi.single_eq_same (M := fun _ => Bool) i₀ true)) n

/-- **Concrete refutation of full-coalition `twoServer` privacy:** no concrete bound `ε < 1`
admitting `twoServerXorDistinguisher` can hold. -/
theorem not_indistinguishableWithin_twoServer_full {ι : Type} [Fintype ι] [DecidableEq ι]
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (Within : ℕ → Resource → (ℕ → (↥(Finset.univ : Finset Bool) → (ι → Bool)) → ProbComp Bool) →
      Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hwith : ∃ n r, Within n r (twoServerXorDistinguisher ι i₀) ∧ ε n r < 1) :
    ¬ Game.IndistinguishableWithin (coalitionPrivacyGame (twoServer ι) Finset.univ i₀)
        (coalitionPrivacyGame (twoServer ι) Finset.univ i₁) Within ε := by
  intro hind
  obtain ⟨n, r, hw, hlt⟩ := hwith
  exact not_indistinguishableWithin_coalitionPrivacyGame_of_sep
    (twoServer_full_support_xor (by rw [Pi.single_eq_of_ne hne]; rfl))
    (twoServer_full_support_xor (Pi.single_eq_same (M := fun _ => Bool) i₀ true)) hw hlt
    fun n' r' adv' hw' => (Game.advantage_comm _ _ ▸ hind n' r' adv' hw')

/-- **Shamir PIR `t`-collusion concrete security (`ε = 0`).** -/
theorem indistinguishableWithin_shamir_of_card_le {ι F S : Type} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype S] (params : SecretSharing.Shamir.Params F S)
    {T : Finset S} (hT : T.card ≤ params.threshold) (i i' : ι)
    (Within : ℕ → Resource → (ℕ → (T → ι → F) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (coalitionPrivacyGame (shamir ι params) T i)
      (coalitionPrivacyGame (shamir ι params) T i') Within (fun _ _ => 0) :=
  indistinguishableWithin_coalitionPrivacyGame_of_isTPrivate
    (isTPrivate_shamir params) T hT i i' _

/-- **Refutation of `(t + 1)`-collusion privacy for `shamir`:** when `Nontrivial ι`, concrete
`0`-indistinguishability cannot hold across all `(t + 1)`-coalitions. -/
theorem not_indistinguishableWithin_shamir_succ {ι F S : Type} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] [Field F] [Fintype F] [Fintype S] (params : SecretSharing.Shamir.Params F S) :
    ¬ ∀ (T : Finset S), T.card ≤ params.threshold + 1 → ∀ i i',
      Game.IndistinguishableWithin (coalitionPrivacyGame (shamir ι params) T i)
        (coalitionPrivacyGame (shamir ι params) T i')
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro h
  exact not_isTPrivate_succ_shamir params
    ((isTPrivate_iff_forall_indistinguishableWithin (shamir ι params) (params.threshold + 1)).mpr h)

/-- **Shamir-cube PIR `t`-collusion concrete security (`ε = 0`).** -/
theorem indistinguishableWithin_shamirCube_of_card_le {D κ F S : Type} [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Field F] [Fintype F] [Fintype S]
    (params : SecretSharing.Shamir.Params F S) {T : Finset S}
    (hT : T.card ≤ params.threshold) (i i' : D → κ)
    (Within : ℕ → Resource → (ℕ → (T → D → κ → F) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (coalitionPrivacyGame (shamirCube D κ params) T i)
      (coalitionPrivacyGame (shamirCube D κ params) T i') Within (fun _ _ => 0) :=
  indistinguishableWithin_coalitionPrivacyGame_of_isTPrivate
    (isTPrivate_shamirCube params) T hT i i' _

/-- **Refutation of `(t + 1)`-collusion privacy for `shamirCube`:** when `D` is nonempty and `κ`
is nontrivial, concrete `0`-indistinguishability cannot hold across all `(t + 1)`-coalitions. -/
theorem not_indistinguishableWithin_shamirCube_succ {D κ F S : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] [Fintype κ] [DecidableEq κ] [Nontrivial κ] [Field F] [Fintype F] [Fintype S]
    (params : SecretSharing.Shamir.Params F S) :
    ¬ ∀ (T : Finset S), T.card ≤ params.threshold + 1 → ∀ i i',
      Game.IndistinguishableWithin (coalitionPrivacyGame (shamirCube D κ params) T i)
        (coalitionPrivacyGame (shamirCube D κ params) T i')
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro h
  exact not_isTPrivate_succ_shamirCube params
    ((isTPrivate_iff_forall_indistinguishableWithin (shamirCube D κ params)
      (params.threshold + 1)).mpr h)

/-- **CGKS communication lower-bound refutation:** any correct PIR scheme with total
communication strictly below `Fintype.card ι` cannot achieve concrete `0`-indistinguishability
against full-server coalitions `T.card ≤ Fintype.card S`. -/
theorem not_indistinguishableWithin_coalition_of_communication_lt
    {ι S R Q A : Type} [Fintype ι] [Fintype S] [Fintype Q] [Fintype A]
    (P : Scheme ι S R Q A Bool) (hcorrect : P.IsCorrect)
    (hcomm : communication S Q A < Fintype.card ι) :
    ¬ ∀ (T : Finset S), T.card ≤ Fintype.card S → ∀ i i',
      Game.IndistinguishableWithin (coalitionPrivacyGame P T i) (coalitionPrivacyGame P T i')
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  classical
  intro h
  have hpriv : P.IsTPrivate (Fintype.card S) :=
    (isTPrivate_iff_forall_indistinguishableWithin P (Fintype.card S)).mpr h
  exact absurd (Scheme.card_le_communication_of_card_le hcorrect hpriv le_rfl) hcomm.not_ge

/-- **CGKS linear-summation query-support refutation:** if `P.IsLinearSummation` and `P.IsCorrect`,
yet server `s` has query support cardinality strictly below `2 ^ (|ι| - 1)`, then single-server
`0`-indistinguishability cannot hold. -/
theorem not_indistinguishableWithin_linearSummation_of_ncard_lt
    {ι R : Type} [Fintype ι] (P : Scheme ι Bool R (ι → Bool) Bool Bool)
    (hlin : P.IsLinearSummation) (hcorrect : P.IsCorrect) (s : Bool) (i₀ : ι)
    (hlt : (ProbComp.eval (P.serverQuery s i₀)).support.ncard < 2 ^ (Fintype.card ι - 1)) :
    ¬ ∀ b i i', Game.IndistinguishableWithin (serverPrivacyGame P b i) (serverPrivacyGame P b i')
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  classical
  intro h
  have hpriv : P.IsPrivate := P.isPrivate_iff.mpr fun b i i' =>
    eval_eq_of_forall_decide_advantage_zero _ _ fun q₀ =>
      h b i i' 0 () (queryPredicateDistinguisher fun q => decide (q = q₀)) trivial
  exact absurd (hlin.two_pow_le_ncard_support hcorrect hpriv s i₀) hlt.not_ge

end ConcreteSchemesAndLowerBounds

end Cslib.Crypto.Protocols.PIR
