/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.PIR.Collusion
public import CslibFrontier.Crypto.Protocols.PIR.CoveringCode
public import CslibFrontier.Crypto.Protocols.PIR.Cube
public import CslibFrontier.Crypto.Protocols.PIR.LinearSummation
public import CslibFrontier.Crypto.Protocols.PIR.MultiInteractive
public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Piano
public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Plinko
public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Relocation
public import CslibFrontier.Crypto.Protocols.PIR.Shamir
public import CslibFrontier.Crypto.Protocols.PIR.SingleServer
public import CslibFrontier.Crypto.Protocols.PIR.SmoothConverse
public import CslibFrontier.Crypto.Protocols.PIR.Symmetric.Toy
import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Probability.PMF.Support

/-!
# Game-level privacy, adaptive preprocessing, and lower bounds for Private Information Retrieval

This module lifts the PIR schemes, collusion bounds, smooth-code reductions, interactive
transcripts, adaptive preprocessing schemes, and symmetric preprocessing batch bounds into
resource-indexed concrete security games (`Cslib.Crypto.Game.IndistinguishableWithin`) paired with
non-vacuous lower-bound refutations (`¬ Cslib.Crypto.Game.IndistinguishableWithin`).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.serverPrivacyGame`,
  `Cslib.Crypto.Protocols.PIR.coalitionPrivacyGame`: concrete single-server and `T`-coalition
  query distinguishing games for non-interactive PIR.
* `Cslib.Crypto.Protocols.PIR.interactivePrivacyGame`,
  `Cslib.Crypto.Protocols.PIR.multiCoalitionPrivacyGame`: concrete transcript distinguishing games
  for interactive single-server and channel-isolated multi-server PIR.
* `Cslib.Crypto.Protocols.PIR.PreprocAdversary`,
  `Cslib.Crypto.Protocols.PIR.preprocRealGame`,
  `Cslib.Crypto.Protocols.PIR.preprocIdealGame`,
  `Cslib.Crypto.Protocols.PIR.relocationPrivacyGame`: adaptive preprocessing real/ideal view games.
* `Cslib.Crypto.Protocols.PIR.symServerViewGame`,
  `Cslib.Crypto.Protocols.PIR.symClientViewGame`: concrete query-privacy and data-privacy games
  for symmetric preprocessing PIR.
* `Cslib.Crypto.Protocols.PIR.twoServerXorDistinguisher`,
  `Cslib.Crypto.Protocols.PIR.toyRepeatDistinguisher`: explicit `advantage = 1` distinguishers.

## Main results

* Exact `ε = 0` and statistical `ε = δ` concrete indistinguishability over arbitrary `{Resource,
  Within}` for `Scheme`, `twoServer`, `cube`, `RadiusOneCover.scheme`, `shamir`, `shamirCube`,
  `InteractiveScheme`, `MultiInteractiveScheme`, `pianoIdealScheme` (open Theorem 3.3 failure
  rate and PRF reductions `#6041`), `plinkoHybridScheme` (idealized stand-in `#5736`),
  `relocationPrivacyGame`, `toyScheme` (on injective or `≤ 1`-query batches), and
  `parallelToyScheme`.
* Bidirectional characterizations (`isTPrivate_iff_forall_indistinguishableWithin`) and the
  smooth-code bridge `isSmoothDecoder_smoothDecoder_of_indistinguishableWithin`
  ([Goldreich, Karloff, Schulman and Trevisan][GoldreichKarloffSchulmanTrevisan2006]).
* Lower-bound refutations: `twoServer` full-coalition XOR break (`advantage = 1`), `shamir` and
  `shamirCube` `(t + 1)`-collusion breaks, CGKS sublinear communication and support size breaks
  ([Chor, Goldreich, Kushilevitz and Sudan][ChorGoldreichKushilevitzSudan1998]), `toyScheme`
  repeat-query break (`advantage = 1`), and batch SPIR storage-error impossibility
  ([Hoover, Persiano and Yeo][HooverPersianoYeo2026]).

## References

* [B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private information retrieval*, J. ACM 45(6),
  1998][ChorGoldreichKushilevitzSudan1998].
* [O. Goldreich, H. Karloff, L. J. Schulman, A. Trevisan, *Lower bounds for linear locally
  decodable codes and private information retrieval*, Computational Complexity 15(3),
  2006][GoldreichKarloffSchulmanTrevisan2006].
* [A. Shamir, *How to share a secret*][Shamir1979], Comm. ACM 22(11), 1979.
* [M. Zhou, S. Park, W. Zheng, E. Shi, *Piano: Extremely Simple, Single-Server PIR with Sublinear
  Server Computation*][ZhouParkZhengShi2024], IEEE S&P 2024.
* [A. Hoover, S. Patel, G. Persiano, K. Yeo, *Plinko: Single-Server PIR with Efficient Updates via
  Invertible PRFs*][HooverPatelPersianoYeo2025].
* [A. Hoover, G. Persiano, K. Yeo, *Lower Bounds on Preprocessing PIR*][HooverPersianoYeo2026].
* [C. Wang, L. Ren, *Relocation Data Structures*][WangRen2025].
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

private theorem advantage_bind_pure_decide {α : Type} (μ₁ μ₂ : PMF α) (f : α → Bool)
    (h₁ : ∀ x ∈ μ₁.support, f x = true) (h₂ : ∀ x ∈ μ₂.support, f x = false) :
    Game.advantage (μ₁.bind fun x => ProbComp.eval (pure (f x)))
      (μ₂.bind fun x => ProbComp.eval (pure (f x))) = 1 := by
  have hmap₁ : μ₁.map f = PMF.pure true := (Cslib.Probability.PMF.map_eq_pure_iff).mpr h₁
  have hmap₂ : μ₂.map f = PMF.pure false := (Cslib.Probability.PMF.map_eq_pure_iff).mpr h₂
  have h₁' : (μ₁.bind fun x => ProbComp.eval (pure (f x))) = μ₁.map f := by
    simpa [ProbComp.eval_pure, Function.comp_def] using PMF.bind_pure_comp f μ₁
  have h₂' : (μ₂.bind fun x => ProbComp.eval (pure (f x))) = μ₂.map f := by
    simpa [ProbComp.eval_pure, Function.comp_def] using PMF.bind_pure_comp f μ₂
  rw [h₁', h₂', hmap₁, hmap₂, Game.advantage_pure_false]
  simp [Game.succProbability]

end Helpers

section NonInteractive

variable {ι S R Q A β Resource : Type}

/-- Concrete distinguishing game on the single server `s`'s query distribution. -/
@[expose] noncomputable def serverPrivacyGame (P : Scheme ι S R Q A β) (s : S) (i : ι)
    (adv : ℕ → Q → ProbComp Bool) (n : ℕ) : Game :=
  (ProbComp.eval (P.serverQuery s i)).bind fun q => ProbComp.eval (adv n q)

/-- Concrete distinguishing game on a coalition `T : Finset S`'s joint query distribution. -/
@[expose] noncomputable def coalitionPrivacyGame (P : Scheme ι S R Q A β) (T : Finset S) (i : ι)
    (adv : ℕ → (T → Q) → ProbComp Bool) (n : ℕ) : Game :=
  (ProbComp.eval (P.coalitionQuery T i)).bind fun qs => ProbComp.eval (adv n qs)

/-- **Statistical single-server concrete security (`ε = δ`):** `IsStatPrivate` gives concrete
`(Within, δ)`-indistinguishability over arbitrary `{Resource, Within}`. -/
theorem indistinguishableWithin_serverPrivacyGame_of_statPrivate {P : Scheme ι S R Q A β}
    {δ : ℝ≥0} (hpriv : P.IsStatPrivate δ) (s : S) (i i' : ι)
    (Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (serverPrivacyGame P s i) (serverPrivacyGame P s i')
      Within (fun _ _ => δ) := by
  intro n _ adv _
  have hle := Game.advantage_bind_le_of_closeTo (hpriv s i i') fun q => ProbComp.eval (adv n q)
  simpa [serverPrivacyGame] using hle

/-- **Fixed-index statistical single-server concrete security:** `IsStatPrivateAt i₀ δ` gives
`(Within, δ)`-indistinguishability between every `i` and `i₀`. -/
theorem indistinguishableWithin_serverPrivacyGame_of_statPrivateAt {P : Scheme ι S R Q A β}
    {i₀ : ι} {δ : ℝ≥0} (hpriv : P.IsStatPrivateAt i₀ δ) (s : S) (i : ι)
    (Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (serverPrivacyGame P s i) (serverPrivacyGame P s i₀)
      Within (fun _ _ => δ) := by
  intro n _ adv _
  have hle := Game.advantage_bind_le_of_closeTo (hpriv s i) fun q => ProbComp.eval (adv n q)
  simpa [serverPrivacyGame] using hle

/-- **Perfect single-server concrete security (`ε = 0`).** -/
theorem indistinguishableWithin_serverPrivacyGame_of_isPrivate {P : Scheme ι S R Q A β}
    (hpriv : P.IsPrivate) (s : S) (i i' : ι)
    (Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (serverPrivacyGame P s i) (serverPrivacyGame P s i')
      Within (fun _ _ => 0) := by
  intro n _ adv _
  simp only [serverPrivacyGame, hpriv.eval_serverQuery_eq s i i']
  exact (Game.advantage_self _).le

/-- **Exact `t`-collusion concrete security (`ε = 0`):** whenever `P.IsTPrivate t` and
`T.card ≤ t`, any two queried indices are `0`-indistinguishable under every `Within`. -/
theorem indistinguishableWithin_coalitionPrivacyGame_of_isTPrivate {P : Scheme ι S R Q A β}
    {t : ℕ} (hpriv : P.IsTPrivate t) (T : Finset S) (hT : T.card ≤ t) (i i' : ι)
    (Within : ℕ → Resource → (ℕ → (T → Q) → ProbComp Bool) → Prop) :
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
    h T hT i i' 0 () (fun _ qs => pure (decide (qs = qs₀))) trivial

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

end NonInteractive

section ConcreteSchemesAndLowerBounds

variable {Resource : Type}

/-- **Exact `twoServer` single-server concrete privacy (`ε = 0`).** -/
theorem indistinguishableWithin_twoServer {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Bool) (i i' : ι)
    (Within : ℕ → Resource → (ℕ → (ι → Bool) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (serverPrivacyGame (twoServer ι) s i)
      (serverPrivacyGame (twoServer ι) s i') Within (fun _ _ => 0) :=
  indistinguishableWithin_serverPrivacyGame_of_isPrivate (isPrivate_twoServer (ι := ι)) s i i' _

/-- **Exact `cube` single-server concrete privacy (`ε = 0`).** -/
theorem indistinguishableWithin_cube {D κ : Type} [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] (s : D → Bool) (i i' : D → κ)
    (Within : ℕ → Resource → (ℕ → (D → κ → Bool) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (serverPrivacyGame (cube D κ) s i)
      (serverPrivacyGame (cube D κ) s i') Within (fun _ _ => 0) :=
  indistinguishableWithin_serverPrivacyGame_of_isPrivate (isPrivate_cube (D := D) (ι := κ)) s i
    i' _

/-- **Exact covering-code single-server concrete privacy (`ε = 0`).** -/
theorem indistinguishableWithin_coveringCode {S D M ι : Type} [Fintype D] [DecidableEq D]
    [Fintype ι] [DecidableEq ι] (C : RadiusOneCover S D M) (s : S) (i i' : D → ι)
    (Within : ℕ → Resource → (ℕ → (D → ι → Bool) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (serverPrivacyGame (C.scheme ι) s i)
      (serverPrivacyGame (C.scheme ι) s i') Within (fun _ _ => 0) :=
  indistinguishableWithin_serverPrivacyGame_of_isPrivate C.isPrivate_scheme s i i' _

private theorem xor_of_add_eq_true {a b : Bool} (h : a + b = true) : xor a b = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem xor_of_add_eq_false {a b : Bool} (h : a + b = false) : xor a b = false := by
  cases a <;> cases b <;> cases h <;> rfl

/-- Explicit XOR distinguisher on the full two-server query pair testing whether the two servers'
queries differ at coordinate `i₀`. -/
@[expose] def twoServerXorDistinguisher (ι : Type) (i₀ : ι) :
    ℕ → (↥(Finset.univ : Finset Bool) → (ι → Bool)) → ProbComp Bool :=
  fun _ qs => pure (xor (qs ⟨false, Finset.mem_univ _⟩ i₀) (qs ⟨true, Finset.mem_univ _⟩ i₀))

/-- **Full-coalition `twoServer` break (`advantage = 1`):** for any distinct `i₀ ≠ i₁`,
`twoServerXorDistinguisher` achieves advantage `1` against the two-server coalition
`Finset.univ`. -/
theorem advantage_twoServerXorDistinguisher_eq_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁) (n : ℕ) :
    Game.advantage
        (coalitionPrivacyGame (twoServer ι) Finset.univ i₀ (twoServerXorDistinguisher ι i₀) n)
        (coalitionPrivacyGame (twoServer ι) Finset.univ i₁ (twoServerXorDistinguisher ι i₀) n) =
      1 := by
  dsimp only [coalitionPrivacyGame, twoServerXorDistinguisher]
  refine advantage_bind_pure_decide
    (ProbComp.eval ((twoServer ι).coalitionQuery Finset.univ i₀))
    (ProbComp.eval ((twoServer ι).coalitionQuery Finset.univ i₁))
    (fun qs => xor (qs ⟨false, Finset.mem_univ _⟩ i₀) (qs ⟨true, Finset.mem_univ _⟩ i₀))
    (fun qs hqs => ?_) (fun qs hqs => ?_)
  · rw [Scheme.eval_coalitionQuery] at hqs
    obtain ⟨⟨r, q⟩, hrq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hqs
    have hsum := query_add_query_twoServer hrq
    have h0 := congrFun hsum i₀
    simp only [Pi.add_apply, Pi.single_eq_same] at h0
    exact xor_of_add_eq_true h0
  · rw [Scheme.eval_coalitionQuery] at hqs
    obtain ⟨⟨r, q⟩, hrq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hqs
    have hsum := query_add_query_twoServer hrq
    have h0 := congrFun hsum i₀
    simp only [Pi.add_apply, Pi.single_eq_of_ne hne] at h0
    exact xor_of_add_eq_false h0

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
  have hle := hind n r _ hw
  rw [advantage_twoServerXorDistinguisher_eq_one hne n] at hle
  exact hlt.not_ge hle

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
      h b i i' 0 () (fun _ q => pure (decide (q = q₀))) trivial
  exact absurd (hlin.two_pow_le_ncard_support hcorrect hpriv s i₀) hlt.not_ge

end ConcreteSchemesAndLowerBounds

section Interactive

variable {ι S C D β Resource : Type}

/-- Concrete transcript distinguishing game for single-server interactive PIR. -/
@[expose] noncomputable def interactivePrivacyGame (P : InteractiveScheme ι C D β)
    (x : ι → β) (i : ι) (adv : ℕ → Fin P.protocol.leafCount → ProbComp Bool) (n : ℕ) : Game :=
  (ProbComp.eval (P.transcript x i)).bind fun τ => ProbComp.eval (adv n τ)

/-- **Exact interactive single-server concrete security (`ε = 0`).** -/
theorem indistinguishableWithin_interactivePrivacyGame_of_isPrivate
    {P : InteractiveScheme ι C D β} (hpriv : P.IsPrivate) (x : ι → β) (i i' : ι)
    (Within : ℕ → Resource → (ℕ → Fin P.protocol.leafCount → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (interactivePrivacyGame P x i)
      (interactivePrivacyGame P x i') Within (fun _ _ => 0) := by
  intro n _ adv _
  simp only [interactivePrivacyGame, P.isPrivate_iff.mp hpriv x i i']
  exact (Game.advantage_self _).le

/-- **Interactive depth lower-bound refutation:** any correct single-server interactive PIR scheme
with protocol depth strictly below `Fintype.card ι` cannot satisfy concrete `0`-indistinguishability
of transcripts. -/
theorem not_indistinguishableWithin_interactive_of_depth_lt [Fintype ι]
    {P : InteractiveScheme ι C D Bool} (hcorrect : P.IsCorrect)
    (hdepth : P.protocol.depth < Fintype.card ι) :
    ¬ ∀ x i i', Game.IndistinguishableWithin (interactivePrivacyGame P x i)
        (interactivePrivacyGame P x i') (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  classical
  intro h
  have hpriv : P.IsPrivate := P.isPrivate_iff.mpr fun x i i' =>
    eval_eq_of_forall_decide_advantage_zero _ _ fun τ₀ =>
      h x i i' 0 () (fun _ τ => pure (decide (τ = τ₀))) trivial
  exact absurd (InteractiveScheme.card_le_depth hcorrect hpriv) hdepth.not_ge

variable {Ds : S → Type} [DecidableEq S]

/-- Concrete coalition-transcript distinguishing game for multi-server interactive PIR. -/
@[expose] noncomputable def multiCoalitionPrivacyGame
    (P : MultiInteractiveScheme ι S C Ds β) (T : Finset S) (x : ι → β) (i : ι)
    (adv : ℕ → List (S × ChannelMsg) → ProbComp Bool) (n : ℕ) : Game :=
  (ProbComp.eval (P.coalitionTranscript T x i)).bind fun τ => ProbComp.eval (adv n τ)

/-- **Exact multi-server interactive `t`-collusion concrete security (`ε = 0`).** -/
theorem indistinguishableWithin_multiCoalitionPrivacyGame_of_isTPrivate
    {P : MultiInteractiveScheme ι S C Ds β} {t : ℕ} (hpriv : P.IsTPrivate t)
    (T : Finset S) (hT : T.card ≤ t) (x : ι → β) (i i' : ι)
    (Within : ℕ → Resource → (ℕ → List (S × ChannelMsg) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (multiCoalitionPrivacyGame P T x i)
      (multiCoalitionPrivacyGame P T x i') Within (fun _ _ => 0) := by
  intro n _ adv _
  have heq := (P.isTPrivate_iff t).mp hpriv T hT x i i'
  simp only [multiCoalitionPrivacyGame, heq]
  exact (Game.advantage_self _).le

/-- **Exact combined-coalition privacy for `P.toInteractiveScheme` (`ε = 0`) when `|S| ≤ t`.** -/
theorem indistinguishableWithin_toInteractiveScheme_of_card_le [Fintype S]
    {P : MultiInteractiveScheme ι S C Ds β} {t : ℕ} (hpriv : P.IsTPrivate t)
    (hcard : Fintype.card S ≤ t) (x : ι → β) (i i' : ι)
    (Within : ℕ → Resource → (ℕ → Fin P.toInteractiveScheme.protocol.leafCount → ProbComp Bool) →
      Prop) :
    Game.IndistinguishableWithin (interactivePrivacyGame P.toInteractiveScheme x i)
      (interactivePrivacyGame P.toInteractiveScheme x i') Within (fun _ _ => 0) :=
  indistinguishableWithin_interactivePrivacyGame_of_isPrivate
    (MultiInteractiveScheme.isPrivate_toInteractiveScheme_of_card_le hpriv hcard) x i i' _

/-- **Channel-isolated interactive depth lower-bound refutation:** a correct
`MultiInteractiveScheme` with tree depth strictly below `Fintype.card ι` cannot satisfy concrete
`0`-indistinguishability for coalitions of size up to `Fintype.card S`. -/
theorem not_indistinguishableWithin_multiCoalition_of_depth_lt [Fintype ι] [Fintype S]
    {P : MultiInteractiveScheme ι S C Ds Bool} (hcorrect : P.IsCorrect)
    (hdepth : P.tree.depth < Fintype.card ι) :
    ¬ ∀ (T : Finset S), T.card ≤ Fintype.card S → ∀ x i i',
      Game.IndistinguishableWithin (multiCoalitionPrivacyGame P T x i)
        (multiCoalitionPrivacyGame P T x i')
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  classical
  intro h
  have hpriv : P.IsTPrivate (Fintype.card S) := (P.isTPrivate_iff (Fintype.card S)).mpr
    fun T hT x i i' => eval_eq_of_forall_decide_advantage_zero _ _ fun τ₀ =>
      h T hT x i i' 0 () (fun _ τ => pure (decide (τ = τ₀))) trivial
  exact absurd (MultiInteractiveScheme.card_le_depth_of_card_le hcorrect hpriv le_rfl) hdepth.not_ge

end Interactive

section AdaptivePreprocessing

variable {Index State Rec Query Answer St Resource : Type}

/-- Adaptive preprocessing adversary bundling database, online query count, initial state,
stateful adaptive server, and final distinguishing predicate `guess : St → Bool`. -/
structure PreprocAdversary (Index Query Answer St : Type) where
  /-- Server database supplied to preprocessing and answering. -/
  db : Index → Bool
  /-- Number of adaptive online queries made by the server. -/
  numQueries : ℕ
  /-- Stateful adaptive server distinguisher interacting with the client. -/
  server : Preprocessing.AdaptiveServer Index Query Answer St
  /-- Initial server state. -/
  init : St
  /-- Final Boolean distinguishing decision computed from the server's terminal state. -/
  guess : St → Bool

/-- Concrete real-execution game for an adaptive preprocessing PIR scheme. -/
@[expose] noncomputable def preprocRealGame
    (P : Preprocessing.Scheme Index State Rec Query Answer)
    (adv : PreprocAdversary Index Query Answer St) (_ : ℕ) : Game :=
  ProbComp.eval
    (adv.guess <$> P.realAdaptiveView adv.server adv.db adv.numQueries adv.init)

/-- Concrete simulator-execution game for an adaptive preprocessing PIR scheme. -/
@[expose] noncomputable def preprocIdealGame (sim : ProbComp Query)
    (adv : PreprocAdversary Index Query Answer St) (_ : ℕ) : Game :=
  ProbComp.eval
    (adv.guess <$> Preprocessing.idealAdaptiveView sim adv.server adv.numQueries adv.init)

/-- **Exact adaptive preprocessing concrete security (`ε = 0`):** every
`P.IsPerfectlyPrivateWith sim` scheme achieves concrete `0`-advantage against every
resource-bounded adaptive adversary family `Within`. -/
theorem indistinguishableWithin_preprocRealGame
    {P : Preprocessing.Scheme Index State Rec Query Answer} {sim : ProbComp Query}
    (hpriv : P.IsPerfectlyPrivateWith sim)
    (Within : ℕ → Resource → PreprocAdversary Index Query Answer St → Prop) :
    Game.IndistinguishableWithin (preprocRealGame P) (preprocIdealGame sim)
      Within (fun _ _ => 0) := by
  intro n _ adv _
  have heq :
      ProbComp.eval (P.realAdaptiveView adv.server adv.db adv.numQueries adv.init) =
        ProbComp.eval (Preprocessing.idealAdaptiveView sim adv.server adv.numQueries adv.init) :=
    hpriv (St := St) adv.server adv.db adv.numQueries adv.init
  simp only [preprocRealGame, preprocIdealGame, ProbComp.eval_map, heq]
  exact (Game.advantage_self _).le

/-- **Concrete adaptive `(Within, 0)` security for `pianoIdealScheme`** ([Zhou, Park, Zheng and
Shi][ZhouParkZhengShi2024]): holds unconditionally for `pianoIdealScheme` against any resource class
`Within` (note: Theorem 3.3 failure rate and Theorems 3.2/C.1 PRF reductions remain open in
`#6041`). -/
theorem indistinguishableWithin_pianoIdealScheme (M₁ M₂ : ℕ) (Chunk Offset : Type)
    [Fintype Chunk] [DecidableEq Chunk] [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (Within : ℕ → Resource → PreprocAdversary (Chunk × Offset) (Chunk → Offset) Bool St → Prop) :
    Game.IndistinguishableWithin
      (preprocRealGame (Preprocessing.Piano.pianoIdealScheme M₁ M₂ Chunk Offset))
      (preprocIdealGame (ProbComp.uniform (Chunk → Offset))) Within (fun _ _ => 0) :=
  indistinguishableWithin_preprocRealGame
    (Preprocessing.Piano.isPerfectlyPrivateWith_pianoIdealScheme) Within

/-- **Concrete adaptive `(Within, 0)` security for `plinkoHybridScheme`** when `Even c`
([Hoover, Patel, Persiano and Yeo][HooverPatelPersianoYeo2025]; note: idealized hint-resampling
stand-in without iPRF or hint-table depletion, `#5736`). -/
theorem indistinguishableWithin_plinkoHybridScheme (c w : ℕ) [Fact (Even c)] [NeZero w]
    (Within : ℕ → Resource →
      PreprocAdversary (Fin c × Fin w) (Preprocessing.Plinko.PlinkoQuery c w) (Bool × Bool) St →
      Prop) :
    Game.IndistinguishableWithin
      (preprocRealGame (Preprocessing.Plinko.plinkoHybridScheme c w))
      (preprocIdealGame (Preprocessing.Plinko.plinkoSim c w)) Within (fun _ _ => 0) :=
  indistinguishableWithin_preprocRealGame
    (Preprocessing.Plinko.isPerfectlyPrivateWith_plinkoHybridScheme (c := c) (w := w)) Within

/-- Concrete distinguishing game between Wang–Ren's real permutation relocation experiment and the
ideal relocation experiment ([Wang, Ren][WangRen2025]). -/
@[expose] noncomputable def relocationPrivacyGame (m m' Q : ℕ) (c : Fin Q → Fin m')
    (hm : m ≤ m') (isReal : Bool)
    (adv : ℕ → Preprocessing.Relocation.RelocationOutput m m' → ProbComp Bool) (n : ℕ) : Game :=
  let exp :=
    if isReal then Preprocessing.Relocation.realExperiment m m' Q c hm
    else Preprocessing.Relocation.idealExperiment m m' Q c hm
  (ProbComp.eval exp).bind fun out => ProbComp.eval (adv n out)

/-- **Exact relocation concrete security (`ε = 0`):** for `Q ≤ m' - m` injective positions, the
real and ideal Wang–Ren relocation experiments are `0`-indistinguishable under every `Within`. -/
theorem indistinguishableWithin_relocationPrivacyGame {m m' Q : ℕ} {c : Fin Q → Fin m'}
    (hc : Function.Injective c) (hQ : Q ≤ m' - m) (hm : m ≤ m')
    (Within : ℕ → Resource →
      (ℕ → Preprocessing.Relocation.RelocationOutput m m' → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (relocationPrivacyGame m m' Q c hm true)
      (relocationPrivacyGame m m' Q c hm false) Within (fun _ _ => 0) := by
  intro n _ adv _
  simp only [relocationPrivacyGame, ite_true,
    Preprocessing.Relocation.eval_realExperiment_eq_idealExperiment hc hQ hm]
  exact (Game.advantage_self _).le

end AdaptivePreprocessing

section SymmetricPreprocessing

variable {n k : ℕ} {R St Toff Tu Td Resource : Type}

/-- Concrete server-view query-privacy distinguishing game for symmetric preprocessing PIR. -/
@[expose] noncomputable def symServerViewGame
    (P : Symmetric.Preprocessing.Scheme n k R St Toff Tu Td) (D : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : ℕ → R × Toff × Tu × Td → ProbComp Bool) (sec : ℕ) : Game :=
  (ProbComp.eval (P.serverView D Q)).bind fun v => ProbComp.eval (adv sec v)

/-- Concrete client-view data-privacy distinguishing game for symmetric preprocessing PIR. -/
@[expose] noncomputable def symClientViewGame
    (P : Symmetric.Preprocessing.Scheme n k R St Toff Tu Td) (D : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : ℕ → St × Toff × Tu × Td → ProbComp Bool) (sec : ℕ) : Game :=
  (ProbComp.eval (P.clientView D Q)).bind fun v => ProbComp.eval (adv sec v)

/-- **Exact `toyScheme` query privacy on injective batches (`ε = 0`).** -/
theorem indistinguishableWithin_toyScheme_injective (n k : ℕ) (D : Fin n → Bool)
    {Q₀ Q₁ : Fin k → Fin n} (hQ₀ : Function.Injective Q₀) (hQ₁ : Function.Injective Q₁)
    (Within : ℕ → Resource →
      (ℕ → (Fin n → Bool) × Unit × (Fin k → Fin n) × (Fin k → Bool) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (symServerViewGame (Symmetric.Preprocessing.toyScheme n k) D Q₀)
      (symServerViewGame (Symmetric.Preprocessing.toyScheme n k) D Q₁) Within (fun _ _ => 0) := by
  intro sec _ adv _
  have heq := Symmetric.Preprocessing.toyScheme_isPerfectlyPrivateOn_injective n k D Q₀ hQ₀ Q₁ hQ₁
  simp only [symServerViewGame]
  rw [heq]
  exact (Game.advantage_self _).le

/-- **Exact `toyScheme` query privacy for `k ≤ 1` (`ε = 0`).** -/
theorem indistinguishableWithin_toyScheme_of_le_one (n k : ℕ) (hk : k ≤ 1) (D : Fin n → Bool)
    (Q₀ Q₁ : Fin k → Fin n)
    (Within : ℕ → Resource →
      (ℕ → (Fin n → Bool) × Unit × (Fin k → Fin n) × (Fin k → Bool) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (symServerViewGame (Symmetric.Preprocessing.toyScheme n k) D Q₀)
      (symServerViewGame (Symmetric.Preprocessing.toyScheme n k) D Q₁) Within (fun _ _ => 0) := by
  intro sec _ adv _
  have heq := (Symmetric.Preprocessing.toyScheme_isPerfectlyPrivate_of_le_one hk) D Q₀ Q₁
  simp only [symServerViewGame]
  rw [heq]
  exact (Game.advantage_self _).le

/-- Explicit repeat-query distinguisher on `toyScheme`'s online query tuple checking whether the
first two submitted query positions coincide. -/
@[expose] def toyRepeatDistinguisher (n k : ℕ) (hk : 2 ≤ k) :
    ℕ → (Fin n → Bool) × Unit × (Fin k → Fin n) × (Fin k → Bool) → ProbComp Bool :=
  fun _ ⟨_, _, τu, _⟩ => pure (decide (τu ⟨0, by omega⟩ = τu ⟨1, by omega⟩))

/-- **Repeat-query break on `toyScheme` (`advantage = 1`):** whenever `2 ≤ n` and `2 ≤ k`,
`toyRepeatDistinguisher` distinguishes a repeated query `(0, 0, ...)` from `(0, 1, ...)` with exact
advantage `1`. -/
theorem advantage_toyRepeatDistinguisher_eq_one {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (D : Fin n → Bool) (sec : ℕ) :
    let Qrep : Fin k → Fin n := fun _ => ⟨0, by omega⟩
    let Qdist : Fin k → Fin n := fun j => if j.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    Game.advantage
        (symServerViewGame (Symmetric.Preprocessing.toyScheme n k) D Qrep
          (toyRepeatDistinguisher n k hk) sec)
        (symServerViewGame (Symmetric.Preprocessing.toyScheme n k) D Qdist
          (toyRepeatDistinguisher n k hk) sec) = 1 := by
  intro Qrep Qdist
  dsimp only [symServerViewGame, toyRepeatDistinguisher]
  refine advantage_bind_pure_decide
    (ProbComp.eval ((Symmetric.Preprocessing.toyScheme n k).serverView D Qrep))
    (ProbComp.eval ((Symmetric.Preprocessing.toyScheme n k).serverView D Qdist))
    (fun ⟨_, _, τu, _⟩ => decide (τu ⟨0, by omega⟩ = τu ⟨1, by omega⟩))
    (fun v hv => ?_) (fun v hv => ?_)
  · simp only [Symmetric.Preprocessing.toyScheme, Symmetric.Preprocessing.Scheme.serverView,
      Symmetric.Preprocessing.Scheme.serverViewAt, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
    rcases hv with ⟨_, _, _, _, rfl⟩
    simp [Qrep]
  · simp only [Symmetric.Preprocessing.toyScheme, Symmetric.Preprocessing.Scheme.serverView,
      Symmetric.Preprocessing.Scheme.serverViewAt, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
    rcases hv with ⟨_, _, _, _, rfl⟩
    simp [Qdist, Fin.ext_iff]

/-- **Concrete refutation of `toyScheme` query privacy for `2 ≤ n, 2 ≤ k`:** no concrete bound
`ε < 1` admitting `toyRepeatDistinguisher` can hold. -/
theorem not_indistinguishableWithin_toyScheme_repeat {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (D : Fin n → Bool)
    (Within : ℕ → Resource →
      (ℕ → (Fin n → Bool) × Unit × (Fin k → Fin n) × (Fin k → Bool) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hwith : ∃ sec r, Within sec r (toyRepeatDistinguisher n k hk) ∧ ε sec r < 1) :
    let Qrep : Fin k → Fin n := fun _ => ⟨0, by omega⟩
    let Qdist : Fin k → Fin n := fun j => if j.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    ¬ Game.IndistinguishableWithin
        (symServerViewGame (Symmetric.Preprocessing.toyScheme n k) D Qrep)
        (symServerViewGame (Symmetric.Preprocessing.toyScheme n k) D Qdist) Within ε := by
  intro Qrep Qdist hind
  obtain ⟨sec, r, hw, hlt⟩ := hwith
  have hle := hind sec r _ hw
  rw [advantage_toyRepeatDistinguisher_eq_one hn hk D sec] at hle
  exact hlt.not_ge hle

/-- **Exact `parallelToyScheme` concrete security (`ε = 0`):** running `k` independent instances
restores `0`-indistinguishability across all batch query sequences `Q₀, Q₁`. -/
theorem indistinguishableWithin_parallelToyScheme (n k : ℕ) (D : Fin n → Bool)
    (Q₀ Q₁ : Fin k → Fin n)
    (Within : ℕ → Resource →
      (ℕ → (Fin k → Fin n → Bool) × Unit × (Fin k → Fin n) × (Fin k → Bool) → ProbComp Bool) →
      Prop) :
    Game.IndistinguishableWithin
      (symServerViewGame (Symmetric.Preprocessing.parallelToyScheme n k) D Q₀)
      (symServerViewGame (Symmetric.Preprocessing.parallelToyScheme n k) D Q₁)
      Within (fun _ _ => 0) := by
  intro sec _ adv _
  have heq := (Symmetric.Preprocessing.parallelToyScheme_isPerfectlyPrivate n k) D Q₀ Q₁
  simp only [symServerViewGame]
  rw [heq]
  exact (Game.advantage_self _).le

/-- **Batch SPIR storage-error impossibility ([Hoover, Persiano and Yeo][HooverPersianoYeo2026]):**
in the deterministic online model of `Symmetric.Preprocessing.correct_le_two_pow_sub`, any scheme
with `s`-bit client storage (`Fintype.card St ≤ 2 ^ s`) satisfying concrete `0`-indistinguishable
query privacy and data privacy has correctness error at most `2 ^ ((s : ℤ) - (k : ℤ))`, refuting
any `IsCorrectWith ε` above `2 ^ ((s : ℤ) - (k : ℤ))` (when `2 ≤ n`, `k ≤ n`). -/
theorem not_isCorrectWith_of_symPrivacyWithin_and_storage [Fintype St]
    (P : Symmetric.Preprocessing.Scheme n k R St Toff Tu Td) {s : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (hkn : k ≤ n) (hst : Fintype.card St ≤ 2 ^ s)
    (hpriv : ∀ D Q₀ Q₁, Game.IndistinguishableWithin (symServerViewGame P D Q₀)
      (symServerViewGame P D Q₁) (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0))
    (hdpriv : ∀ D₀ D₁ Q, D₀ ∘ Q = D₁ ∘ Q →
      Game.IndistinguishableWithin (symClientViewGame P D₀ Q)
        (symClientViewGame P D₁ Q) (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0))
    (hlt : (2 : ℝ) ^ ((s : ℤ) - (k : ℤ)) < ε) :
    ¬ P.IsCorrectWith ε := by
  classical
  intro hcorr
  have hp : P.IsPerfectlyPrivate := fun D Q₀ Q₁ =>
    eval_eq_of_forall_decide_advantage_zero _ _ fun v₀ =>
      hpriv D Q₀ Q₁ 0 () (fun _ v => pure (decide (v = v₀))) trivial
  have hdp : P.IsPerfectlyDataPrivate := fun D₀ D₁ Q hD =>
    eval_eq_of_forall_decide_advantage_zero _ _ fun v₀ =>
      hdpriv D₀ D₁ Q hD 0 () (fun _ v => pure (decide (v = v₀))) trivial
  exact hlt.not_ge (P.correct_le_two_pow_sub hn hkn hst hp hdp hcorr)

end SymmetricPreprocessing

end Cslib.Crypto.Protocols.PIR
