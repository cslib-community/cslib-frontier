/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Prover-estimator debate: the game

The prover-estimator debate protocol of [BrownCohenIrvingPiliourasChenLiXun2026, Figure 2], as a
game between a prover and an estimator over a recursive decomposition of width `q` and depth `d`
([BrownCohenIrvingPiliourasChenLiXun2026, Definition 5.1]), with its expected payoff in closed
form. Against an estimator that announces answers consistent with the prover's moves, the
prover's expected payoff is exactly `r ^ (d + 1)` if its announced bit is the root answer and `0`
otherwise (`Game.expectedPayoff_ofAnswers`).

## Modelling choices

* Strategies are deterministic functions, and the only randomness is the trusted sampling of
  answers. A sampled answer enters only the reward of its own round, and the next round is built
  from the selected subquery and the marginal of the announced distribution, so the expected
  payoff is a finite sum of explicit terms (`Game.expectedPayoff`).
* The prover sees the input and the exchanged messages, never the sampled answers. Its proof bits
  depend on the input and the coordinate only. Within a round the direction and the subqueries
  are chosen before the estimator's distribution, and the index for the recursion after it.
* The estimator sees the input, the announced bit, the exchange so far and the current round's
  direction and subqueries.
* Answers are indexed by the level as well as the query, because the same query may occur at
  different levels.
* The combining function may depend on the announced bit and on the level; in
  [BrownCohenIrvingPiliourasChenLiXun2026, Figure 2] it depends on neither.
* The root query is a function of the input, and the oracle's answer on the proof bits named by a
  leaf is a single function `Game.verdict`.
* The leaf round uses the direction and the proof bits only; no subqueries are asked there.

## Main definitions

* `Cslib.Interactive.ProverEstimator.Game`, `Cslib.Interactive.ProverEstimator.Prover`,
  `Cslib.Interactive.ProverEstimator.Estimator`: the game and its two players.
* `Cslib.Interactive.ProverEstimator.Game.expectedPayoff`: the prover's expected payoff.
* `Cslib.Interactive.ProverEstimator.Game.Consistent`: answers consistent with a prover's moves.
* `Cslib.Interactive.ProverEstimator.Game.ofAnswers`: the estimator that announces given answers.

## Main results

* `Cslib.Interactive.ProverEstimator.Game.expectedPayoff_ofAnswers`: the exact payoff against an
  estimator that announces consistent answers.
* `Cslib.Interactive.ProverEstimator.Game.consistent_treeValue`: a prover whose subqueries depend
  only on the level and the current query has consistent answers, the values of its own tree.

## References

* [J. Brown-Cohen, G. Irving, G. Piliouras, L. Chen, J. Li, Z. Xun, *Avoiding obfuscation with
  prover-estimator debate*][BrownCohenIrvingPiliourasChenLiXun2026]
-/

public section

open scoped ENNReal NNReal

namespace Cslib.Interactive.ProverEstimator

variable {Input Query ProofIx : Type} {q : ℕ}

/-! ### The exchange -/

/-- One round of exchanged messages: the prover's direction and tuple of subqueries, the
estimator's distribution on the `q` answers, and the prover's index for the recursion. The
sampled answers are not part of the exchange. -/
structure Round (Query : Type) (q : ℕ) where
  /-- `-1`, `0`, `1`: the current estimate is too high, about right, too low. -/
  dir : SignType
  /-- The subqueries of the current query. -/
  tuple : Fin q → Query
  /-- The estimator's joint distribution on the answers to the subqueries. -/
  dist : PMF (BitString q)
  /-- The subquery selected for the next round. -/
  index : Fin q

/-- The messages exchanged so far: the estimator's initial estimate and the completed rounds,
most recent first. The prover's announced bit is a function of the input and is kept apart. -/
structure Exchange (Query : Type) (q : ℕ) where
  /-- The initial estimate of the probability that the answer is `true`. -/
  init : PMF Bool
  /-- The completed rounds, most recent first. -/
  rounds : List (Round Query q)

namespace Exchange

/-- The current query: the selected subquery of the last round, or the root query. -/
def parent (root : Query) (e : Exchange Query q) : Query :=
  match e.rounds with
  | [] => root
  | r :: _ => r.tuple r.index

/-- The current estimate: the marginal of the selected coordinate under the last announced
distribution, or the initial estimate. -/
noncomputable def estimate (e : Exchange Query q) : PMF Bool :=
  match e.rounds with
  | [] => e.init
  | r :: _ => r.dist.map fun z => z r.index

/-- Append a completed round. -/
def push (e : Exchange Query q) (r : Round Query q) : Exchange Query q :=
  ⟨e.init, r :: e.rounds⟩

@[simp] theorem parent_mk_nil (root : Query) (b : PMF Bool) :
    (⟨b, []⟩ : Exchange Query q).parent root = root := by
  simp only [parent]

@[simp] theorem estimate_mk_nil (b : PMF Bool) : (⟨b, []⟩ : Exchange Query q).estimate = b := by
  simp only [estimate]

@[simp] theorem parent_push (root : Query) (e : Exchange Query q) (r : Round Query q) :
    (e.push r).parent root = r.tuple r.index := by
  simp only [parent, push]

@[simp] theorem estimate_push (e : Exchange Query q) (r : Round Query q) :
    (e.push r).estimate = r.dist.map fun z => z r.index := by
  simp only [estimate, push]

@[simp] theorem rounds_push (e : Exchange Query q) (r : Round Query q) :
    (e.push r).rounds = r :: e.rounds := by
  simp only [push]

end Exchange

/-- The probability of `true`, as a real number. -/
noncomputable def prob (p : PMF Bool) : ℝ := (p true).toReal

@[simp] theorem prob_pure (b : Bool) : prob (PMF.pure b) = if b then 1 else 0 := by
  cases b <;> simp [prob, PMF.pure_apply]

/-! ### The game -/

/-- The data of a prover-estimator debate of width `q`. -/
structure Game (Input Query ProofIx : Type) (q : ℕ) where
  /-- The depth `d`: the root query is at level `d` and the leaves at level `0`. -/
  depth : ℕ
  /-- The stability parameter `ρ`; the reward ratio is `1 / ρ`. -/
  stability : ℝ≥0
  /-- The root query of an input. -/
  root : Input → Query
  /-- The value of a query at level `k` from the answers to its subqueries. It may depend on the
  announced bit and on the level; in [BrownCohenIrvingPiliourasChenLiXun2026, Figure 2] it depends
  on neither. -/
  combine : Bool → ℕ → Input → (Fin q → Query) → BitString q → Bool
  /-- The oracle's verdict on a leaf query, given the prover's proof bits. -/
  verdict : Input → Query → (ProofIx → Bool) → Bool

/-- A prover. It sees the input and the exchanged messages, never the sampled answers; its proof
bits depend on the input and the coordinate only. -/
structure Prover (Input Query ProofIx : Type) (q : ℕ) where
  /-- The announced bit. -/
  claim : Input → Bool
  /-- The direction for the current query. -/
  dir : Input → Exchange Query q → SignType
  /-- The subqueries for the current query. -/
  tuple : Input → Exchange Query q → Fin q → Query
  /-- The index for the recursion, after the estimator's distribution for this round. -/
  index : Input → Exchange Query q → PMF (BitString q) → Fin q
  /-- The proof bits, asked without debate context. -/
  proof : Input → ProofIx → Bool

/-- An estimator. It sees the input, the announced bit and all exchanged messages, including the
current round's direction and tuple. -/
structure Estimator (Input Query : Type) (q : ℕ) where
  /-- The initial estimate. -/
  init : Input → Bool → PMF Bool
  /-- The distribution on the answers to the current tuple. -/
  dist : Input → Bool → Exchange Query q → SignType → (Fin q → Query) → PMF (BitString q)

namespace Game

variable (G : Game Input Query ProofIx q)

/-- The reward ratio `r = 1 / ρ`. -/
@[expose] noncomputable def ratio : ℝ := (G.stability : ℝ)⁻¹

/-- The expected reward of one round at level `k`: direction `s`, probability `a` that the
combined value is `true`, and current estimate `p`. -/
noncomputable def roundReward (k : ℕ) (s : SignType) (a p : ℝ) : ℝ :=
  G.ratio ^ k * (s : ℝ) * (a - p)

/-- The expected total reward of the rounds from level `k` down to the leaf, from the exchange
`e`. The sampled answers enter only through the expectation of each round's reward. -/
noncomputable def roundsFrom (A : Prover Input Query ProofIx q)
    (B : Estimator Input Query q) (x : Input) : ℕ → Exchange Query q → ℝ
  | 0, e =>
    G.roundReward 0 (A.dir x e)
      (if G.verdict x (e.parent (G.root x)) (A.proof x) then 1 else 0) (prob e.estimate)
  | k + 1, e =>
    G.roundReward (k + 1) (A.dir x e)
        (prob ((B.dist x (A.claim x) e (A.dir x e) (A.tuple x e)).map
          (G.combine (A.claim x) (k + 1) x (A.tuple x e))))
        (prob e.estimate) +
      roundsFrom A B x k (e.push ⟨A.dir x e, A.tuple x e,
        B.dist x (A.claim x) e (A.dir x e) (A.tuple x e),
        A.index x e (B.dist x (A.claim x) e (A.dir x e) (A.tuple x e))⟩)

/-- The expected initial reward: `r ^ (d + 1)` times the probability that a bit drawn from the
initial estimate equals the announced bit. -/
noncomputable def initReward (A : Prover Input Query ProofIx q)
    (B : Estimator Input Query q) (x : Input) : ℝ :=
  G.ratio ^ (G.depth + 1) * (B.init x (A.claim x) (A.claim x)).toReal

/-- The expected payoff to the prover on the input `x`: the initial reward plus the rewards of the
rounds at levels `d, ..., 0`. -/
noncomputable def expectedPayoff (A : Prover Input Query ProofIx q)
    (B : Estimator Input Query q) (x : Input) : ℝ :=
  G.initReward A B x + G.roundsFrom A B x G.depth ⟨B.init x (A.claim x), []⟩

/-- The reward ratio is nonnegative, also at `ρ = 0`, where it is `0`. -/
theorem ratio_nonneg : 0 ≤ G.ratio :=
  inv_nonneg.2 G.stability.coe_nonneg

/-! ### Consistent answers and the exact payoff against an estimator that announces them -/

/-- The exchanges the prover can produce on `x` at each level, against arbitrary estimator
messages. -/
inductive Reachable (A : Prover Input Query ProofIx q) (x : Input) :
    ℕ → Exchange Query q → Prop
  | init (b : PMF Bool) : Reachable A x G.depth ⟨b, []⟩
  | step {k : ℕ} {e : Exchange Query q} (p : PMF (BitString q)) :
      Reachable A x (k + 1) e →
      Reachable A x k (e.push ⟨A.dir x e, A.tuple x e, p, A.index x e p⟩)

/-- The level-indexed answers `g` are consistent with the prover `A` on `x`: wherever `A` can
arrive, the answers to the subqueries it submits combine to the answer to the current query, and
the verdict on its proof bits is the answer to the leaf. Nothing is asked at the root. -/
structure Consistent (g : ℕ → Input → Query → Bool) (A : Prover Input Query ProofIx q)
    (x : Input) : Prop where
  node : ∀ (k : ℕ) (e : Exchange Query q), G.Reachable A x (k + 1) e →
    G.combine (A.claim x) (k + 1) x (A.tuple x e) (fun i => g k x (A.tuple x e i)) =
      g (k + 1) x (e.parent (G.root x))
  leaf : ∀ e : Exchange Query q, G.Reachable A x 0 e →
    G.verdict x (e.parent (G.root x)) (A.proof x) = g 0 x (e.parent (G.root x))

/-- The estimator that announces the answers `g`: a point mass at every step. -/
noncomputable def ofAnswers (g : ℕ → Input → Query → Bool) : Estimator Input Query q where
  init x _ := PMF.pure (g G.depth x (G.root x))
  dist x _ e _ y := PMF.pure fun i => g (G.depth - e.rounds.length - 1) x (y i)

/-- Along reachable exchanges the level is the depth less the number of completed rounds. -/
private theorem Reachable.length_add {A : Prover Input Query ProofIx q} {x : Input} {k : ℕ}
    {e : Exchange Query q} (h : G.Reachable A x k e) : e.rounds.length + k = G.depth := by
  induction h with
  | init b => simp
  | step p _ ih => simp only [Exchange.rounds_push, List.length_cons]; omega

/-- Against the estimator that announces consistent answers, the rounds from a reachable exchange
whose current estimate is the point mass at the current answer pay nothing. -/
private theorem roundsFrom_ofAnswers {g : ℕ → Input → Query → Bool}
    {A : Prover Input Query ProofIx q} {x : Input} (hg : G.Consistent g A x) :
    ∀ (k : ℕ) (e : Exchange Query q), G.Reachable A x k e →
      prob e.estimate = (if g k x (e.parent (G.root x)) then 1 else 0) →
      G.roundsFrom A (G.ofAnswers g) x k e = 0
  | 0, e, he, hest => by
    simp only [roundsFrom, roundReward, hest, hg.leaf e he, sub_self, mul_zero]
  | k + 1, e, he, hest => by
    have hlen := Reachable.length_add G he
    have hlev : G.depth - e.rounds.length - 1 = k := by omega
    have hround : prob (((G.ofAnswers g).dist x (A.claim x) e (A.dir x e) (A.tuple x e)).map
        (G.combine (A.claim x) (k + 1) x (A.tuple x e))) = prob e.estimate := by
      simp only [ofAnswers, hlev, PMF.pure_map, prob_pure, hest, hg.node k e he]
    rw [roundsFrom, roundReward, hround, sub_self, mul_zero, zero_add]
    refine roundsFrom_ofAnswers hg k _ (.step _ he) ?_
    simp [ofAnswers, hlev, PMF.pure_map]

/-- **The exact payoff against an estimator that announces consistent answers.** A step toward
[BrownCohenIrvingPiliourasChenLiXun2026, Lemma A.4], not that lemma: if the answers `g` are
consistent with the prover on `x`, then against the estimator that announces `g` every round
reward vanishes, and the prover's expected payoff is exactly `r ^ (d + 1)` if its announced bit is
the root answer and `0` otherwise. The estimator's cost is not bounded. -/
theorem expectedPayoff_ofAnswers {g : ℕ → Input → Query → Bool}
    {A : Prover Input Query ProofIx q} {x : Input} (hg : G.Consistent g A x) :
    G.expectedPayoff A (G.ofAnswers g) x =
      G.ratio ^ (G.depth + 1) * (if A.claim x = g G.depth x (G.root x) then 1 else 0) := by
  have h0 := roundsFrom_ofAnswers G hg G.depth ⟨(G.ofAnswers g).init x (A.claim x), []⟩
    (.init _) (by
      rw [Exchange.estimate_mk_nil, Exchange.parent_mk_nil]
      exact prob_pure _)
  rw [expectedPayoff, h0, add_zero, initReward]
  congr 1
  by_cases h : A.claim x = g G.depth x (G.root x) <;> simp [ofAnswers, PMF.pure_apply, h]

/-- The prover's tuples are a function `T` of the level, the input and the current query. -/
@[expose] def IsContextFree (A : Prover Input Query ProofIx q)
    (T : ℕ → Input → Query → Fin q → Query) : Prop :=
  ∀ (x : Input) (e : Exchange Query q),
    A.tuple x e = T (G.depth - e.rounds.length) x (e.parent (G.root x))

/-- The value of the tree below a query at level `k`, for the announced bit `c`, the tuples `T`
and the proof bits `u`. -/
@[expose] def treeValue (c : Bool) (T : ℕ → Input → Query → Fin q → Query) (u : ProofIx → Bool)
    (x : Input) : ℕ → Query → Bool
  | 0, v => G.verdict x v u
  | k + 1, v => G.combine c (k + 1) x (T (k + 1) x v) fun i => treeValue c T u x k (T (k + 1) x v i)

/-- A context-free prover has consistent answers: the values of its own tree. -/
theorem consistent_treeValue {A : Prover Input Query ProofIx q}
    {T : ℕ → Input → Query → Fin q → Query} (hA : G.IsContextFree A T) (x : Input) :
    G.Consistent (fun k x v => G.treeValue (A.claim x) T (A.proof x) x k v) A x where
  node k e he := by
    have hlen := Reachable.length_add G he
    rw [hA x e, show G.depth - e.rounds.length = k + 1 by omega, treeValue]
  leaf e _ := rfl

/-- Against the estimator that announces consistent answers `g`, the prover's expected payoff is
at most `r ^ (d + 1)` when its announced bit is `L x`, and at most `0` otherwise. The hypothesis
`hroot` relates the root answer to `L`: an announced bit that agrees with the root answer is
`L x`. -/
theorem expectedPayoff_ofAnswers_le (L : Input → Bool) {g : ℕ → Input → Query → Bool}
    {A : Prover Input Query ProofIx q} {x : Input} (hg : G.Consistent g A x)
    (hroot : A.claim x = g G.depth x (G.root x) → A.claim x = L x) :
    G.expectedPayoff A (G.ofAnswers g) x ≤
      G.ratio ^ (G.depth + 1) * (if A.claim x = L x then 1 else 0) := by
  rw [G.expectedPayoff_ofAnswers hg]
  have hr := pow_nonneg G.ratio_nonneg (G.depth + 1)
  by_cases h : A.claim x = g G.depth x (G.root x)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hroot h))]
  · simp only [h, ite_false, mul_zero]
    exact mul_nonneg hr (by split_ifs <;> norm_num)

end Game

end Cslib.Interactive.ProverEstimator
