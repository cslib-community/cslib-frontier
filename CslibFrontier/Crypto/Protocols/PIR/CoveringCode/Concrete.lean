/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.CoveringCode
public import CslibFrontier.Crypto.Protocols.PIR.Statistical
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Event

/-!
# Concrete privacy, correctness, and sharpness bounds for covering-code PIR

This module packages the information-theoretic covering-code private information retrieval
(`PIR.RadiusOneCover`) and statistical PIR results of
`CslibFrontier/Crypto/Protocols/PIR/CoveringCode.lean` and
`CslibFrontier/Crypto/Protocols/PIR/Statistical.lean` into concrete resource-indexed security games
(`Cslib.Crypto.Game.IndistinguishableWithin`, `Cslib.Crypto.Game.SuccWithin`) together with
explicit advantage-`1` query-leakage counterexamples.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.serverQueryGame`: two-world concrete distinguishing game playing
  distinguisher `D n` against `P.serverQuery s i₀` (`b = false`) or `P.serverQuery s i₁`
  (`b = true`).
* `Cslib.Crypto.Protocols.PIR.correctnessFailureGame`: one-sided failure game where adversary
  `adv n` chooses `(x, i)` and wins when user execution `P.run x i` outputs anything other than
  `x i`.
* `Cslib.Crypto.Protocols.PIR.queryPredicateDistinguisher`: deterministic distinguisher returning
  `p q` on server query `q`.
* `Cslib.Crypto.Protocols.PIR.unmaskedSingleServerScheme`: unmasked 1-server baseline sending index
  `i` in the clear, broken with exact advantage `1` whenever two indices differ.

## Main results

* `Cslib.Crypto.Protocols.PIR.indistinguishableWithin_serverQueryGame_of_isStatPrivate`:
  `δ`-statistical privacy gives `(Within, δ)`-indistinguishability over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.PIR.indistinguishableWithin_serverQueryGame_scheme`,
  `Cslib.Crypto.Protocols.PIR.indistinguishableWithin_serverQueryGame_cubeThree`,
  `Cslib.Crypto.Protocols.PIR.indistinguishableWithin_serverQueryGame_cubeFour`: `0`-error
  concrete query privacy for `K.scheme ι`, `RadiusOneCover.cubeThree.scheme ι`, and
  `RadiusOneCover.cubeFour.scheme ι`.
* `Cslib.Crypto.Protocols.PIR.succWithin_correctnessFailureGame_scheme`: `0`-error correctness
  failure bound for `K.scheme ι`, alongside the packing bound `RadiusOneCover.two_pow_card_le`.
* `Cslib.Crypto.Protocols.PIR.not_indistinguishableWithin_serverQueryGame_of_sep`,
  `Cslib.Crypto.Protocols.PIR.not_indistinguishableWithin_unmaskedSingleServerScheme`: exact
  advantage-`1` breaks and arbitrary-`{Within}` `Game.IndistinguishableWithin` refutations when
  server-query masking fails.
-/

public section

namespace Cslib.Crypto.Protocols.PIR

open Cslib.Crypto Probability
open scoped NNReal ENNReal

section ServerQueryGame

variable {ι S R Q A β : Type}

/-- Concrete single-server query-distinguishing experiment: draw query `q ← P.serverQuery s i`
for `i = i₁` (`b = true`) or `i = i₀` (`b = false`) and run distinguisher `D n q`. -/
@[expose] noncomputable def serverQueryGame (P : Scheme ι S R Q A β) (s : S) (i₀ i₁ : ι)
    (D : ℕ → Q → ProbComp Bool) (b : Bool) (n : ℕ) : Game :=
  ProbComp.eval (P.serverQuery s (if b then i₁ else i₀) >>= D n)

/-- Concrete correctness-failure game: adversary `adv n` chooses database `x : ι → β` and query
index `i : ι`, returning `true` when `P.run x i ≠ x i`. -/
@[expose] noncomputable def correctnessFailureGame [DecidableEq β] (P : Scheme ι S R Q A β)
    (adv : ℕ → ProbComp ((ι → β) × ι)) (n : ℕ) : Game :=
  ProbComp.eval (adv n >>= fun xi => P.run xi.1 xi.2 >>= fun y => pure (decide (y ≠ xi.1 xi.2)))

/-- Deterministic distinguisher returning `p q` on server query `q`. -/
@[expose] def queryPredicateDistinguisher (p : Q → Bool) : ℕ → Q → ProbComp Bool :=
  fun _ q => pure (p q)

@[simp]
theorem eval_serverQueryGame (P : Scheme ι S R Q A β) (s : S) (i₀ i₁ : ι)
    (D : ℕ → Q → ProbComp Bool) (b : Bool) (n : ℕ) :
    serverQueryGame P s i₀ i₁ D b n =
      (ProbComp.eval (P.serverQuery s (if b then i₁ else i₀))).bind
        fun q => ProbComp.eval (D n q) := by
  simp only [serverQueryGame, ProbComp.eval_bind]

/-- Statistical closeness `CloseTo` between server query laws bounds `serverQueryGame` advantage
for every distinguisher `D`. -/
theorem advantage_serverQueryGame_le_of_closeTo {P : Scheme ι S R Q A β} {s : S} {i₀ i₁ : ι}
    {δ : ℝ≥0}
    (hclose : CloseTo (ProbComp.eval (P.serverQuery s i₀))
      (ProbComp.eval (P.serverQuery s i₁)) δ)
    (D : ℕ → Q → ProbComp Bool) (n : ℕ) :
    Game.advantage (serverQueryGame P s i₀ i₁ D false n)
      (serverQueryGame P s i₀ i₁ D true n) ≤ δ := by
  simp only [eval_serverQueryGame, ↓reduceIte]
  exact Game.advantage_bind_le_of_closeTo hclose fun q => ProbComp.eval (D n q)

/-- Any `δ`-statistically private PIR scheme (`0 ≤ δ`) satisfies concrete
`Game.IndistinguishableWithin` with bound `⟨δ, hδ⟩` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_serverQueryGame_of_isStatPrivate {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop}
    {P : Scheme ι S R Q A β} {δ : ℝ} (hδ : 0 ≤ δ) (hpriv : P.IsStatPrivate δ)
    (s : S) (i₀ i₁ : ι) :
    Game.IndistinguishableWithin (fun D n => serverQueryGame P s i₀ i₁ D false n)
      (fun D n => serverQueryGame P s i₀ i₁ D true n) Within
      (fun _ _ => (⟨δ, hδ⟩ : ℝ≥0)) := by
  intro n _ D _
  have hclose := hpriv s i₀ i₁
  rw [ENNReal.ofReal_eq_coe_nnreal hδ] at hclose
  exact advantage_serverQueryGame_le_of_closeTo hclose D n

/-- Every perfectly private PIR scheme achieves `0`-error concrete server-query indistinguishability
over arbitrary `{Within}`. -/
theorem indistinguishableWithin_serverQueryGame_of_isPrivate {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop}
    {P : Scheme ι S R Q A β} (hpriv : P.IsPrivate) (s : S) (i₀ i₁ : ι) :
    Game.IndistinguishableWithin (fun D n => serverQueryGame P s i₀ i₁ D false n)
      (fun D n => serverQueryGame P s i₀ i₁ D true n) Within
      (fun _ _ => 0) :=
  indistinguishableWithin_serverQueryGame_of_isStatPrivate le_rfl hpriv.isStatPrivate_zero s i₀ i₁

/-- Every perfectly correct PIR scheme achieves `0`-error concrete correctness failure in
`correctnessFailureGame` over arbitrary `{Within}`. -/
theorem succWithin_correctnessFailureGame_of_isCorrect [DecidableEq β] {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp ((ι → β) × ι)) → Prop}
    {P : Scheme ι S R Q A β} (hcorr : P.IsCorrect) :
    Game.SuccWithin (correctnessFailureGame P) Within (fun _ _ => 0) := by
  intro n _ adv _
  have hrun := (Scheme.isCorrect_iff_eval_run (P := P)).mp hcorr
  apply le_of_eq
  rw [Game.succProbability, ENNReal.toNNReal_eq_zero_iff]
  left
  rw [correctnessFailureGame, ProbComp.eval_bind, PMF.bind_apply, tsum_eq_zero_iff]
  intro xi
  rw [ProbComp.eval_bind, hrun xi.1 xi.2, PMF.pure_bind, ProbComp.eval_pure, PMF.pure_apply]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte, mul_zero]

/-- Concrete `queryPredicateDistinguisher p` achieves advantage `1` whenever `p` separates the
support of `P.serverQuery s i₀` (`false`) from the support of `P.serverQuery s i₁` (`true`). -/
theorem advantage_serverQueryGame_predicate_eq_one {P : Scheme ι S R Q A β} {s : S}
    {i₀ i₁ : ι} {p : Q → Bool}
    (h0 : ∀ q ∈ (ProbComp.eval (P.serverQuery s i₀)).support, p q = false)
    (h1 : ∀ q ∈ (ProbComp.eval (P.serverQuery s i₁)).support, p q = true) (n : ℕ) :
    Game.advantage (serverQueryGame P s i₀ i₁ (queryPredicateDistinguisher p) false n)
      (serverQueryGame P s i₀ i₁ (queryPredicateDistinguisher p) true n) = 1 := by
  have hFalse : Game.succProbability
      (serverQueryGame P s i₀ i₁ (queryPredicateDistinguisher p) false n) = 0 := by
    rw [Game.succProbability, ENNReal.toNNReal_eq_zero_iff]
    left
    rw [eval_serverQueryGame]
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [queryPredicateDistinguisher]
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro q
    rw [ProbComp.eval_pure, PMF.pure_apply]
    by_cases hmem : q ∈ (ProbComp.eval (P.serverQuery s i₀)).support
    · simp only [h0 q hmem, Bool.true_eq_false, ↓reduceIte, mul_zero]
    · simp only [PMF.mem_support_iff, ne_eq, not_not] at hmem
      simp only [hmem, zero_mul]
  have hTrue : Game.succProbability
      (serverQueryGame P s i₀ i₁ (queryPredicateDistinguisher p) true n) = 1 := by
    rw [Game.succProbability, ENNReal.toNNReal_eq_one_iff]
    rw [eval_serverQueryGame]
    simp only [↓reduceIte]
    dsimp only [queryPredicateDistinguisher]
    rw [PMF.bind_apply]
    calc ∑' q, (ProbComp.eval (P.serverQuery s i₁)) q * (ProbComp.eval (pure (p q))) true
        = ∑' q, (ProbComp.eval (P.serverQuery s i₁)) q * 1 := by
          refine tsum_congr fun q => ?_
          by_cases hmem : q ∈ (ProbComp.eval (P.serverQuery s i₁)).support
          · simp only [ProbComp.eval_pure, h1 q hmem, PMF.pure_apply_self]
          · simp only [PMF.mem_support_iff, ne_eq, not_not] at hmem
            simp only [hmem, zero_mul]
      _ = 1 := by simp only [mul_one, PMF.tsum_coe]
  rw [Game.advantage, hFalse, hTrue, NNReal.nndist_eq]
  norm_num

/-- Concrete refutation of `Game.IndistinguishableWithin` over arbitrary `{Within}` from any
support-separating query predicate `p`. -/
theorem not_indistinguishableWithin_serverQueryGame_of_sep {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop}
    {P : Scheme ι S R Q A β} {s : S} {i₀ i₁ : ι} {p : Q → Bool} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource}
    (h0 : ∀ q ∈ (ProbComp.eval (P.serverQuery s i₀)).support, p q = false)
    (h1 : ∀ q ∈ (ProbComp.eval (P.serverQuery s i₁)).support, p q = true)
    (hw : Within n r (queryPredicateDistinguisher p)) (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (fun D n => serverQueryGame P s i₀ i₁ D false n)
        (fun D n => serverQueryGame P s i₀ i₁ D true n) Within ε := by
  intro hind
  have hle := hind n r (queryPredicateDistinguisher p) hw
  rw [advantage_serverQueryGame_predicate_eq_one h0 h1 n] at hle
  exact not_lt_of_ge hle hlt

end ServerQueryGame

section CoveringCodeConcrete

variable {S D M : Type} [DecidableEq D] [Fintype D] (K : RadiusOneCover S D M)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Concrete `0`-error single-server query indistinguishability for any covering-code PIR scheme
`K.scheme ι` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_serverQueryGame_scheme {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → (D → ι → Bool) → ProbComp Bool) → Prop}
    (s : S) (i₀ i₁ : D → ι) :
    Game.IndistinguishableWithin
      (fun Dist n => serverQueryGame (K.scheme ι) s i₀ i₁ Dist false n)
      (fun Dist n => serverQueryGame (K.scheme ι) s i₀ i₁ Dist true n) Within
      (fun _ _ => 0) :=
  indistinguishableWithin_serverQueryGame_of_isPrivate (K.isPrivate_scheme (ι := ι)) s i₀ i₁

/-- Concrete `0`-error correctness bound for `K.scheme ι` over arbitrary `{Within}`. -/
theorem succWithin_correctnessFailureGame_scheme {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp (((D → ι) → Bool) × (D → ι))) → Prop} :
    Game.SuccWithin (correctnessFailureGame (K.scheme ι)) Within (fun _ _ => 0) :=
  succWithin_correctnessFailureGame_of_isCorrect (K.isCorrect_scheme (ι := ι))

/-- Concrete `0`-error query privacy for Corollary 2's 2-server balanced cube-`3` cover
`RadiusOneCover.cubeThree`. -/
theorem indistinguishableWithin_serverQueryGame_cubeThree {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → (Fin 3 → ι → Bool) → ProbComp Bool) → Prop}
    (s : Bool) (i₀ i₁ : Fin 3 → ι) :
    Game.IndistinguishableWithin
      (fun Dist n => serverQueryGame (RadiusOneCover.cubeThree.scheme ι) s i₀ i₁ Dist false n)
      (fun Dist n => serverQueryGame (RadiusOneCover.cubeThree.scheme ι) s i₀ i₁ Dist true n)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_serverQueryGame_scheme RadiusOneCover.cubeThree s i₀ i₁

/-- Concrete `0`-error query privacy for Corollary 2's 4-server balanced cube-`4` cover
`RadiusOneCover.cubeFour`. -/
theorem indistinguishableWithin_serverQueryGame_cubeFour {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → (Fin 4 → ι → Bool) → ProbComp Bool) → Prop}
    (s : Bool × Bool) (i₀ i₁ : Fin 4 → ι) :
    Game.IndistinguishableWithin
      (fun Dist n => serverQueryGame (RadiusOneCover.cubeFour.scheme ι) s i₀ i₁ Dist false n)
      (fun Dist n => serverQueryGame (RadiusOneCover.cubeFour.scheme ι) s i₀ i₁ Dist true n)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_serverQueryGame_scheme RadiusOneCover.cubeFour s i₀ i₁

end CoveringCodeConcrete

section Sharpness

/-- Unmasked 1-server PIR scheme: the user sends index `i : ι` in the clear and the single
server returns `x i`. Perfectly correct, yet every pair `i₀ ≠ i₁` is distinguished with exact
advantage `1`. -/
@[expose] def unmaskedSingleServerScheme (ι : Type) : Scheme ι Unit Unit ι Bool where
  query i := pure ((), fun _ => i)
  answer _ x q := x q
  reconstruct _ _ a := a ()

theorem isCorrect_unmaskedSingleServerScheme (ι : Type) :
    (unmaskedSingleServerScheme ι).IsCorrect := by
  rw [Scheme.isCorrect_iff_eval_run]
  intro x i
  rw [Scheme.eval_run]
  simp only [unmaskedSingleServerScheme, ProbComp.eval_pure, PMF.map, Function.comp_def,
    PMF.pure_bind]

/-- Exact advantage-`1` query distinguisher against `unmaskedSingleServerScheme ι` whenever
`i₀ ≠ i₁`, refuting `Game.IndistinguishableWithin` over arbitrary `{Within}` when `ε n r < 1`. -/
theorem not_indistinguishableWithin_unmaskedSingleServerScheme {ι : Type} [DecidableEq ι]
    {Resource : Type*} {Within : ℕ → Resource → (ℕ → ι → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {i₀ i₁ : ι} (hne : i₀ ≠ i₁) {n : ℕ} {r : Resource}
    (hw : Within n r (queryPredicateDistinguisher (fun q => decide (q = i₁))))
    (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (fun D n => serverQueryGame (unmaskedSingleServerScheme ι) () i₀ i₁ D false n)
        (fun D n => serverQueryGame (unmaskedSingleServerScheme ι) () i₀ i₁ D true n)
        Within ε := by
  refine not_indistinguishableWithin_serverQueryGame_of_sep ?_ ?_ hw hlt
  · intro q hq
    rw [Scheme.eval_serverQuery] at hq
    simp only [unmaskedSingleServerScheme, ProbComp.eval_pure, PMF.map, Function.comp_def,
      PMF.pure_bind, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact decide_eq_false hne
  · intro q hq
    rw [Scheme.eval_serverQuery] at hq
    simp only [unmaskedSingleServerScheme, ProbComp.eval_pure, PMF.map, Function.comp_def,
      PMF.pure_bind, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact decide_eq_true rfl

end Sharpness

end Cslib.Crypto.Protocols.PIR
