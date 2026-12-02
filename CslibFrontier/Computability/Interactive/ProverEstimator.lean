/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.FractionalBlockSensitivity
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal

/-!
# Prover-estimator debate: the game

The prover-estimator debate protocol of [BrownCohenIrvingPiliourasChenLiXun2026, Figure 2], as a
game between a prover and an estimator over a recursive decomposition of width `q` and depth `d`
([BrownCohenIrvingPiliourasChenLiXun2026, Definition 5.1]), with its expected payoff in closed
form. Against an estimator that announces answers consistent with the prover's moves, the
prover's expected payoff is exactly `r ^ (d + 1)` if its announced bit is the root answer and `0`
otherwise (`Game.expectedPayoff_ofAnswers`). With `1 ≤ ρ`, on an input where a tree of the
decomposition is correct and `ρ`-stable, the honest prover for that tree is paid at least
`r ^ (d + 1)` against every estimator (`Game.le_expectedPayoff_honestProver`,
`Game.toOuterMeasure_le_expectedPayoff_honestProver`).

## Deviations from the source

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
* [BrownCohenIrvingPiliourasChenLiXun2026, Figure 2] shows a single decomposition `M_D`. Here the
  combining function receives the announced bit and the level, as in the reading of Figure 2 below.
* The root query is a function of the input, and the oracle's answer on the proof bits named by a
  leaf is a single function `Game.verdict`.
* The leaf round uses the direction and the proof bits only; no subqueries are asked there.

## The reading of Figure 2

The game follows the reading of [BrownCohenIrvingPiliourasChenLiXun2026, Figure 2] recorded on
cslib-frontier issue #7579. The announced bit selects the decomposition: that of the membership
verifier when it is `true`, that of the non-membership verifier when it is `false`. Here the
answers are membership bits throughout, and `combine` receives the announced bit and the level; so
the `false` branch's combining function at the root level is the negation of the non-membership
verifier's, and its top round scores one minus the sampled root output against the initial
estimate of membership (`Game.roundsFrom_succ`). The root query and the oracle's verdict are shared
by the two branches. The hypothesis that whenever the decomposed computation for the announced bit
accepts, the bit is correct, is `hroot` in `Game.expectedPayoff_ofAnswers_le`.

## Main definitions

* `Cslib.Interactive.ProverEstimator.Game`, `Cslib.Interactive.ProverEstimator.Prover`,
  `Cslib.Interactive.ProverEstimator.Estimator`: the game and its two players.
* `Cslib.Interactive.ProverEstimator.Game.expectedPayoff`: the prover's expected payoff.
* `Cslib.Interactive.ProverEstimator.Game.Consistent`: answers consistent with a prover's moves.
* `Cslib.Interactive.ProverEstimator.Game.ofAnswers`: the estimator that announces given answers.
* `Cslib.Interactive.ProverEstimator.Game.IsProvableAt`,
  `Cslib.Interactive.ProverEstimator.Game.IsStableAlong`: a tree of the decomposition is correct,
  and `ρ`-stable, on an input.
* `Cslib.Interactive.ProverEstimator.Game.honestProver`: the honest prover for a tree.

## Main results

* `Cslib.Interactive.ProverEstimator.Game.expectedPayoff_ofAnswers`: the exact payoff against an
  estimator that announces consistent answers.
* `Cslib.Interactive.ProverEstimator.Game.consistent_treeValue`: a prover whose subqueries depend
  only on the level and the current query has consistent answers, the values of its own tree.
* `Cslib.Interactive.ProverEstimator.Game.le_expectedPayoff_honestProver`,
  `Cslib.Interactive.ProverEstimator.Game.toOuterMeasure_le_expectedPayoff_honestProver`:
  completeness at one input and over a distribution of inputs, as steps toward
  [BrownCohenIrvingPiliourasChenLiXun2026, Lemma A.5].

## Not in this file

No soundness statement: [BrownCohenIrvingPiliourasChenLiXun2026, Lemma A.4] constructs, for any
prover, an estimator of bounded circuit size that holds the prover's expected payoff down, and
nothing here constructs one. The payoff is bounded here only against the estimator that announces
consistent answers (`Game.expectedPayoff_ofAnswers_le`). Theorem 6.1 is not stated, neither
player's cost is bounded, and no complexity class is defined. These remain milestone 4 of
cslib-frontier issue #7579.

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

/-- `prob p` is the mass of `true`. -/
theorem prob_eq (p : PMF Bool) : prob p = (p true).toReal := by
  rw [prob]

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
  /-- The value of a query at level `k` from the answers to its subqueries. The announced bit
  selects the decomposition, and the level lets the `false` branch negate its root (the reading of
  [BrownCohenIrvingPiliourasChenLiXun2026, Figure 2] in the module docstring). -/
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
the verdict on its proof bits is the answer to the leaf. No condition ties the answer at the root
to the announced bit. -/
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
`hroot` says that if the answers `g` make the decomposed computation for the announced bit accept,
that is, if the announced bit is the root answer, then the announced bit is `L x`: the hypothesis
on both verifiers in the reading of Figure 2 in the module docstring. -/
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


/-! ### The payoff, unfolded -/

/-- The expected payoff is the initial reward plus the rewards of the rounds from the root. -/
theorem expectedPayoff_eq (A : Prover Input Query ProofIx q) (B : Estimator Input Query q)
    (x : Input) :
    G.expectedPayoff A B x =
      G.initReward A B x + G.roundsFrom A B x G.depth ⟨B.init x (A.claim x), []⟩ := by
  rw [expectedPayoff]

/-- The expected initial reward. -/
theorem initReward_eq (A : Prover Input Query ProofIx q) (B : Estimator Input Query q)
    (x : Input) :
    G.initReward A B x = G.ratio ^ (G.depth + 1) * (B.init x (A.claim x) (A.claim x)).toReal := by
  rw [initReward]

/-- The expected reward of one round. -/
theorem roundReward_eq (k : ℕ) (s : SignType) (a p : ℝ) :
    G.roundReward k s a p = G.ratio ^ k * (s : ℝ) * (a - p) := by
  rw [roundReward]

/-- The leaf round: its reward compares the verdict on the prover's proof bits with the current
estimate. -/
theorem roundsFrom_zero (A : Prover Input Query ProofIx q) (B : Estimator Input Query q)
    (x : Input) (e : Exchange Query q) :
    G.roundsFrom A B x 0 e =
      G.roundReward 0 (A.dir x e)
        (if G.verdict x (e.parent (G.root x)) (A.proof x) then 1 else 0) (prob e.estimate) := by
  rw [roundsFrom]

/-- A round above the leaves: its reward, then the rounds below the selected subquery. -/
theorem roundsFrom_succ (A : Prover Input Query ProofIx q) (B : Estimator Input Query q)
    (x : Input) (k : ℕ) (e : Exchange Query q) :
    G.roundsFrom A B x (k + 1) e =
      G.roundReward (k + 1) (A.dir x e)
          (prob ((B.dist x (A.claim x) e (A.dir x e) (A.tuple x e)).map
            (G.combine (A.claim x) (k + 1) x (A.tuple x e))))
          (prob e.estimate) +
        G.roundsFrom A B x k (e.push ⟨A.dir x e, A.tuple x e,
          B.dist x (A.claim x) e (A.dir x e) (A.tuple x e),
          A.index x e (B.dist x (A.claim x) e (A.dir x e) (A.tuple x e))⟩) := by
  rw [roundsFrom]

/-! ### Bounds on the ratio and on one round -/

/-- With `1 ≤ ρ` the reward ratio is in `[0, 1]`. -/
theorem ratio_mem_Icc (hρ : 1 ≤ G.stability) : G.ratio ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨G.ratio_nonneg, inv_le_one_of_one_le₀ (by exact_mod_cast hρ)⟩

/-- With `1 ≤ ρ` each single round reward lies in `[-1, 1]`. -/
theorem abs_roundReward_le_one (hρ : 1 ≤ G.stability) (k : ℕ) (s : SignType) {a p : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |G.roundReward k s a p| ≤ 1 := by
  obtain ⟨hr0, hr1⟩ := G.ratio_mem_Icc hρ
  have hrk : |G.ratio ^ k| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hr0 k)]
    exact pow_le_one₀ hr0 hr1
  have hs : |(s : ℝ)| ≤ 1 := by cases s <;> simp
  have hap : |a - p| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [ha.2, hp.1], by linarith [ha.1, hp.2]⟩
  rw [roundReward, abs_mul, abs_mul]
  calc |G.ratio ^ k| * |(s : ℝ)| * |a - p| ≤ 1 * 1 * 1 := by
        gcongr
    _ = 1 := by norm_num

/-! ### Completeness -/

/-- The queries of the tree with tuples `T` on the input `x`, by level. -/
inductive Visits (T : ℕ → Input → Query → Fin q → Query) (x : Input) : ℕ → Query → Prop
  | root : Visits T x G.depth (G.root x)
  | child {k : ℕ} {v : Query} (i : Fin q) : Visits T x (k + 1) v → Visits T x k (T (k + 1) x v i)

/-- The tree with tuples `T`, proof bits `u` and answers `g` is correct on `x`: answers combine
along the tree, and the verdict on `u` is the answer at each leaf. The announced bit used by
`combine` is the root answer. -/
structure IsProvableAt (T : ℕ → Input → Query → Fin q → Query) (u : Input → ProofIx → Bool)
    (g : ℕ → Input → Query → Bool) (x : Input) : Prop where
  node : ∀ (k : ℕ) (v : Query), G.Visits T x (k + 1) v →
    G.combine (g G.depth x (G.root x)) (k + 1) x (T (k + 1) x v)
      (fun i => g k x (T (k + 1) x v i)) = g (k + 1) x v
  leaf : ∀ v : Query, G.Visits T x 0 v → G.verdict x v (u x) = g 0 x v

/-- The tree is `ρ`-stable on `x`: at every inner query, the combining function is `ρ`-stable at
the answers to its subqueries. The announced bit used by `combine` is the root answer. -/
@[expose] def IsStableAlong (T : ℕ → Input → Query → Fin q → Query) (g : ℕ → Input → Query → Bool)
    (x : Input) : Prop :=
  ∀ (k : ℕ) (v : Query), G.Visits T x (k + 1) v →
    QueryComplexity.IsMarginallyStableAt G.stability
      (G.combine (g G.depth x (G.root x)) (k + 1) x (T (k + 1) x v))
      (fun i => g k x (T (k + 1) x v i))

/-- The honest prover for the tree `T`, proof bits `u` and answers `g`: it announces the root
answer, submits the tuples of `T`, gives the direction of the true answer, and recurses on a
subquery whose announced marginal is furthest from its answer. -/
noncomputable def honestProver [NeZero q] (T : ℕ → Input → Query → Fin q → Query)
    (u : Input → ProofIx → Bool) (g : ℕ → Input → Query → Bool) :
    Prover Input Query ProofIx q where
  claim x := g G.depth x (G.root x)
  dir x e := if g (G.depth - e.rounds.length) x (e.parent (G.root x)) then 1 else -1
  tuple x e := T (G.depth - e.rounds.length) x (e.parent (G.root x))
  index x e p := Classical.choose (Finset.exists_max_image Finset.univ
    (fun i : Fin q => |prob (p.map fun z => z i) -
      (if g (G.depth - e.rounds.length - 1) x
        (T (G.depth - e.rounds.length) x (e.parent (G.root x)) i) then 1 else 0)|)
    Finset.univ_nonempty)
  proof := u

/-- The honest prover announces the root answer. -/
theorem honestProver_claim [NeZero q] (T : ℕ → Input → Query → Fin q → Query)
    (u : Input → ProofIx → Bool) (g : ℕ → Input → Query → Bool) (x : Input) :
    (G.honestProver T u g).claim x = g G.depth x (G.root x) := by
  rw [honestProver]

/-- Along the honest prover's exchanges the current query is a query of its tree. -/
private theorem Reachable.visits_honestProver [NeZero q]
    {T : ℕ → Input → Query → Fin q → Query} {u : Input → ProofIx → Bool}
    {g : ℕ → Input → Query → Bool} {x : Input} {k : ℕ} {e : Exchange Query q}
    (h : G.Reachable (G.honestProver T u g) x k e) : G.Visits T x k (e.parent (G.root x)) := by
  induction h with
  | init b => exact .root
  | @step k e p he ih =>
    have hlen := Reachable.length_add G he
    rw [Exchange.parent_push]
    simp only [honestProver, show G.depth - e.rounds.length = k + 1 by omega]
    exact .child _ ih

/-- On an input where the tree is correct, the answers `g` are consistent with the honest
prover. -/
theorem consistent_honestProver [NeZero q] {T : ℕ → Input → Query → Fin q → Query}
    {u : Input → ProofIx → Bool} {g : ℕ → Input → Query → Bool} {x : Input}
    (hprov : G.IsProvableAt T u g x) : G.Consistent g (G.honestProver T u g) x where
  node k e he := by
    have hlen := Reachable.length_add G he
    have hv := Reachable.visits_honestProver G he
    simp only [honestProver, show G.depth - e.rounds.length = k + 1 by omega]
    exact hprov.node k _ hv
  leaf e he := by
    have hv := Reachable.visits_honestProver G he
    simp only [honestProver]
    exact hprov.leaf _ hv

/-- On an input where the tree is correct, the honest prover's expected payoff against the
estimator that announces the answers of the tree is exactly `r ^ (d + 1)`. -/
theorem expectedPayoff_honestProver_ofAnswers [NeZero q] {T : ℕ → Input → Query → Fin q → Query}
    {u : Input → ProofIx → Bool} {g : ℕ → Input → Query → Bool} {x : Input}
    (hprov : G.IsProvableAt T u g x) :
    G.expectedPayoff (G.honestProver T u g) (G.ofAnswers g) x = G.ratio ^ (G.depth + 1) := by
  rw [G.expectedPayoff_ofAnswers (G.consistent_honestProver hprov), G.honestProver_claim]
  simp

/-- `prob` lies in `[0, 1]`. -/
private theorem prob_mem_Icc (p : PMF Bool) : prob p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one p true⟩

/-- The mass of a bit, from the mass of `true`. -/
private theorem toReal_apply_bool (p : PMF Bool) (b : Bool) :
    (p b).toReal = if b then prob p else 1 - prob p := by
  cases b
  · simpa [prob] using Probability.PMF.toReal_false_eq_one_sub p
  · simp [prob]

/-- The probability that `f` disagrees with its value at `w` is the distance between the
probability that `f` is `true` and the indicator of `f w`. -/
private theorem toReal_toOuterMeasure_ne {α : Type} (P : PMF α) (f : α → Bool) (w : α) :
    (P.toOuterMeasure {a | f a ≠ f w}).toReal =
      |prob (P.map f) - (if f w then 1 else 0)| := by
  have hset : {a | f a ≠ f w} = f ⁻¹' {!f w} := by
    ext a
    cases f w <;> simp
  rw [hset, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton,
    toReal_apply_bool]
  obtain ⟨h0, h1⟩ := prob_mem_Icc (P.map f)
  cases f w
  · simp [abs_of_nonneg h0]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [abs_of_nonpos (by linarith)]
    ring

/-- With `1 ≤ ρ`, along the honest prover's run the rounds from a level `k` pay at least `r ^ k`
times the error of the current estimate. -/
private theorem le_roundsFrom_honestProver [NeZero q] (hρ : 1 ≤ G.stability)
    {T : ℕ → Input → Query → Fin q → Query} {u : Input → ProofIx → Bool}
    {g : ℕ → Input → Query → Bool} {x : Input} (hprov : G.IsProvableAt T u g x)
    (hstab : G.IsStableAlong T g x) (B : Estimator Input Query q) :
    ∀ (k : ℕ) (e : Exchange Query q), G.Reachable (G.honestProver T u g) x k e →
      G.ratio ^ k * |prob e.estimate - (if g k x (e.parent (G.root x)) then 1 else 0)| ≤
        G.roundsFrom (G.honestProver T u g) B x k e := by
  have hr0 := G.ratio_nonneg
  have hρ0 : (0 : ℝ) < G.stability := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hρ)
  have hrρ : G.ratio * G.stability = 1 := inv_mul_cancel₀ hρ0.ne'
  intro k
  induction k with
  | zero =>
    intro e he
    have hv := Reachable.visits_honestProver G he
    have hlen := Reachable.length_add G he
    obtain ⟨hp0, hp1⟩ := prob_mem_Icc e.estimate
    rw [roundsFrom, roundReward]
    simp only [honestProver, show G.depth - e.rounds.length = 0 by omega, hprov.leaf _ hv,
      pow_zero, one_mul]
    cases g 0 x (e.parent (G.root x))
    · simp only [Bool.false_eq_true, ite_false, SignType.coe_neg, SignType.coe_one]
      rw [sub_zero, abs_of_nonneg hp0]
      linarith
    · simp only [ite_true, SignType.coe_one]
      rw [abs_of_nonpos (by linarith)]
      linarith
  | succ k ih =>
    intro e he
    have hv := Reachable.visits_honestProver G he
    have hlen := Reachable.length_add G he
    have hlev : G.depth - e.rounds.length = k + 1 := by omega
    have hlev' : G.depth - e.rounds.length - 1 = k := by omega
    rw [roundsFrom]
    set H := G.honestProver T u g with hH
    set v := e.parent (G.root x) with hv'
    set y := T (k + 1) x v with hy
    set zs : BitString q := fun i => g k x (y i) with hzs
    have hdir : H.dir x e = if g (k + 1) x v then 1 else -1 := by
      simp only [H, honestProver, hlev, v]
    have htuple : H.tuple x e = y := by simp only [H, honestProver, hlev, y, v]
    set P := B.dist x (H.claim x) e (H.dir x e) (H.tuple x e) with hP
    set j := H.index x e P with hj'
    set F := G.combine (H.claim x) (k + 1) x y with hF
    -- the index attains the largest marginal error
    have hj : ∀ i, |prob (P.map fun z => z i) - (if zs i then 1 else 0)| ≤
        |prob (P.map fun z => z j) - (if zs j then 1 else 0)| := by
      intro i
      have := (Classical.choose_spec (Finset.exists_max_image Finset.univ
        (fun i : Fin q => |prob (P.map fun z => z i) -
          (if g (G.depth - e.rounds.length - 1) x
            (T (G.depth - e.rounds.length) x (e.parent (G.root x)) i) then 1 else 0)|)
        Finset.univ_nonempty)).2 i (Finset.mem_univ i)
      simpa [j, H, honestProver, hlev, hlev', zs, y, v] using this
    set ε := |prob (P.map fun z => z j) - (if zs j then 1 else 0)| with hε
    have hε0 : 0 ≤ ε := abs_nonneg _
    -- the combined error is at most `ρ ε`, by stability
    have hstep : |prob (P.map F) - (if F zs then 1 else 0)| ≤ G.stability * ε := by
      have hclose : QueryComplexity.IsMarginallyClose zs (ENNReal.ofReal ε) P := by
        intro i
        rw [← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top P _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [toReal_toOuterMeasure_ne P (fun z => z i) zs]
        exact hj i
      have hs := hstab k v hv (ENNReal.ofReal ε) P hclose
      have hs' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
        ENNReal.ofReal_ne_top) hs
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hε0] at hs'
      have hs'' : (P.toOuterMeasure {a | F a ≠ F zs}).toReal ≤ G.stability * ε := hs'
      rwa [toReal_toOuterMeasure_ne P F zs] at hs''
    have hC : F zs = g (k + 1) x v := hprov.node k v hv
    rw [hC] at hstep
    -- the rounds below the selected subquery pay at least `r ^ k ε`
    have hbelow := ih _ (.step P he)
    rw [Exchange.estimate_push, Exchange.parent_push] at hbelow
    dsimp only at hbelow
    rw [htuple] at hbelow
    change G.ratio ^ k * ε ≤ _ at hbelow
    -- this round pays at least `r ^ (k + 1)` times the current error, less `r ^ k ε`
    obtain ⟨hp0, hp1⟩ := prob_mem_Icc e.estimate
    obtain ⟨ha0, ha1⟩ := prob_mem_Icc (P.map F)
    have hpow : G.ratio ^ (k + 1) * (G.stability * ε) = G.ratio ^ k * ε := by
      rw [pow_succ, mul_assoc, ← mul_assoc G.ratio, hrρ, one_mul]
    have hr1 : 0 ≤ G.ratio ^ (k + 1) := pow_nonneg hr0 _
    have hX : |prob e.estimate - (if g (k + 1) x v then 1 else 0)| - G.stability * ε ≤
        ((H.dir x e : SignType) : ℝ) * (prob (P.map F) - prob e.estimate) := by
      rw [hdir]
      cases hb : g (k + 1) x v
      · simp only [hb, Bool.false_eq_true, ite_false, sub_zero, SignType.coe_neg,
          SignType.coe_one] at hstep ⊢
        rw [abs_of_nonneg hp0] at ⊢
        rw [abs_of_nonneg ha0] at hstep
        linarith
      · simp only [hb, ite_true, SignType.coe_one] at hstep ⊢
        rw [abs_of_nonpos (by linarith)]
        rw [abs_of_nonpos (by linarith)] at hstep
        linarith
    have hround := mul_le_mul_of_nonneg_left hX hr1
    rw [mul_sub, hpow] at hround
    rw [roundReward, htuple]
    simp only [← hF]
    nlinarith [hround, hbelow]

/-- **Completeness at one input, as a step.** A step toward
[BrownCohenIrvingPiliourasChenLiXun2026, Lemma A.5], not that lemma: with `1 ≤ ρ`, on an input
where the tree is correct and `ρ`-stable, the honest prover's expected payoff is at least
`r ^ (d + 1)` against every estimator. The deviations from the source listed in the module
docstring apply: the expected payoff in closed form, deterministic strategies, level-indexed
answers and a general combining function. -/
theorem le_expectedPayoff_honestProver [NeZero q] (hρ : 1 ≤ G.stability)
    {T : ℕ → Input → Query → Fin q → Query} {u : Input → ProofIx → Bool}
    {g : ℕ → Input → Query → Bool} {x : Input} (hprov : G.IsProvableAt T u g x)
    (hstab : G.IsStableAlong T g x) (B : Estimator Input Query q) :
    G.ratio ^ (G.depth + 1) ≤ G.expectedPayoff (G.honestProver T u g) B x := by
  obtain ⟨hr0, hr1⟩ := G.ratio_mem_Icc hρ
  have hrounds := le_roundsFrom_honestProver G hρ hprov hstab B G.depth
    ⟨B.init x ((G.honestProver T u g).claim x), []⟩ (.init _)
  rw [Exchange.estimate_mk_nil, Exchange.parent_mk_nil, G.honestProver_claim] at hrounds
  rw [expectedPayoff, initReward, G.honestProver_claim, toReal_apply_bool]
  have hd : G.ratio ^ (G.depth + 1) ≤ G.ratio ^ G.depth := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr0 _) hr1
  generalize g G.depth x (G.root x) = c at hrounds ⊢
  obtain ⟨hp0, hp1⟩ := prob_mem_Icc (B.init x c)
  cases c
  · simp only [Bool.false_eq_true, ite_false, sub_zero] at hrounds ⊢
    rw [abs_of_nonneg hp0] at hrounds
    nlinarith [mul_le_mul_of_nonneg_right hd hp0]
  · simp only [ite_true] at hrounds ⊢
    rw [abs_of_nonpos (by linarith)] at hrounds
    nlinarith [mul_le_mul_of_nonneg_right hd (by linarith : (0 : ℝ) ≤ 1 - prob (B.init x true))]

/-- **Completeness, as a step.** A step toward [BrownCohenIrvingPiliourasChenLiXun2026, Lemma A.5],
not that lemma: with `1 ≤ ρ`, if the tree is correct with probability at least `1 - γ` over
`x ∼ μ` and `ρ`-stable with probability at least `1 - γ`, then with probability at least `1 - 2 γ`
the honest prover's expected payoff is at least `r ^ (d + 1)` against every estimator.

The deviations from the source listed in the module docstring apply, and these are specific to
the lemma: the prover is the explicit `honestProver` for the tree, where the lemma asserts that a
prover in a strategy class exists; the estimator ranges over all of `Estimator`; correctness and
stability of the tree are two events over the input distribution, each of probability at least
`1 - γ`, and the queries visited in the debate tree are read as every query of the tree
(`Visits`); `γ` is unrestricted; `1 ≤ ρ` is assumed; and the width is at least `1` (`NeZero q`). -/
theorem toOuterMeasure_le_expectedPayoff_honestProver [NeZero q] (hρ : 1 ≤ G.stability)
    (μ : PMF Input) (γ : ℝ≥0∞)
    {T : ℕ → Input → Query → Fin q → Query} {u : Input → ProofIx → Bool}
    {g : ℕ → Input → Query → Bool}
    (hprov : 1 - γ ≤ μ.toOuterMeasure {x | G.IsProvableAt T u g x})
    (hstab : 1 - γ ≤ μ.toOuterMeasure {x | G.IsStableAlong T g x}) :
    1 - 2 * γ ≤ μ.toOuterMeasure
      {x | ∀ B : Estimator Input Query q,
        G.ratio ^ (G.depth + 1) ≤ G.expectedPayoff (G.honestProver T u g) B x} := by
  set A := {x | G.IsProvableAt T u g x}
  set S := {x | G.IsStableAlong T g x}
  have hsub : A ∩ S ⊆ {x | ∀ B : Estimator Input Query q,
      G.ratio ^ (G.depth + 1) ≤ G.expectedPayoff (G.honestProver T u g) B x} :=
    fun x hx B => G.le_expectedPayoff_honestProver hρ hx.1 hx.2 B
  -- each complement has mass at most `γ`
  have hcompl (s : Set Input) (hs : 1 - γ ≤ μ.toOuterMeasure s) : μ.toOuterMeasure sᶜ ≤ γ :=
    (Probability.PMF.toOuterMeasure_compl_le_one_sub μ s hs).trans tsub_tsub_le
  have hAS : μ.toOuterMeasure (A ∩ S)ᶜ ≤ 2 * γ := by
    rw [Set.compl_inter, two_mul]
    exact (MeasureTheory.measure_union_le _ _).trans
      (add_le_add (hcompl A hprov) (hcompl S hstab))
  have h1 := Probability.PMF.toOuterMeasure_add_compl_ennreal μ (A ∩ S)
  have hle : 1 - 2 * γ ≤ μ.toOuterMeasure (A ∩ S) := by
    rw [tsub_le_iff_right, ← h1]
    exact add_le_add le_rfl hAS
  exact hle.trans (MeasureTheory.measure_mono hsub)

end Game

end Cslib.Interactive.ProverEstimator
