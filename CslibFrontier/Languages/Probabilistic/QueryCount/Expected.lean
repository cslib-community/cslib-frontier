/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Expected query cost

`OracleComp.expectedCost h cost program` is the expected total cost of the calls of `program` when
each call `q` is answered by an independent sample of `h q` and costs `cost q`. It is the
average-case companion of the worst-case budget `OracleComp.IsCostBounded`: a budget of `n` bounds
the expected cost by `n` (`OracleComp.expectedCost_le_of_isCostBounded`). Unlike a budget, the
expected cost depends on the answers, so it is taken with respect to the distributions `h`, as in
`OracleComp.evalWith`.

The expected cost is defined by recursion on the tree of calls. It is additive under sequencing,
weighting the continuation by the output distribution of the first program (Wald's identity,
`OracleComp.expectedCost_bind`), linear in the cost, and monotone in it. Replacing each call by a
program over another interface turns the expected cost into the expected cost of the original calls,
each priced at the expected cost of its replacement (`OracleComp.expectedCost_interpret`).

With a cost that is `1` on the reads of one position of an oracle and `0` elsewhere, the expected
cost is the expected number of times a program reads that position, which is how the smoothness of
a local decoder is measured.

`Cslib.DataStructure.RandomizedSpec.expectedCost` is the stateful counterpart, for calls to a
randomized data structure whose answers depend on its state, with its own Wald identity
(`RandomizedSpec.expectedCost_bind`) and budget bound
(`RandomizedSpec.expectedCost_le_of_isCostBounded`).

## Main definitions

* `Cslib.OracleComp.expectedCost`: the expected total cost of the calls.

## Main results

* `Cslib.OracleComp.expectedCost_bind`, `Cslib.OracleComp.expectedCost_bind_congr`,
  `Cslib.OracleComp.expectedCost_bind_of_zero`, `Cslib.OracleComp.expectedCost_comm_independent`:
  Wald's identity, support-guarded continuation congruence, zero-cost prefix elimination, and
  commutativity of independent oracle computations.
* `Cslib.OracleComp.expectedCost_le_of_isCostBounded`: a budget bounds the expected cost.
* `Cslib.OracleComp.expectedCost_sum`, `Cslib.OracleComp.expectedCost_const_mul`,
  `Cslib.OracleComp.expectedCost_mono`, `Cslib.OracleComp.expectedCost_foldlM_congr`: linearity,
  scaling, monotonicity, and `List.foldlM` congruence in the cost.
* `Cslib.OracleComp.expectedCost_interpret`: the expected cost of a program run through a handler.
-/

public section

open scoped ENNReal

namespace Cslib.OracleComp

universe u v

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α β : Type v}

/-- The expected total cost of the calls of `program` when each call `q` is answered by an
independent sample of `h q` and costs `cost q`. -/
noncomputable def expectedCost (h : (q : ι) → PMF (spec q)) (cost : ι → ℝ≥0∞) :
    OracleComp spec α → ℝ≥0∞
  | .pure _ => 0
  | .liftBind q cont => cost q + ∑' a, h q a * expectedCost h cost (cont a)

section Basic

variable (h : (q : ι) → PMF (spec q)) (cost : ι → ℝ≥0∞)

/-- Returning a value makes no call. -/
@[simp] theorem expectedCost_pure (a : α) :
    expectedCost h cost (pure a : OracleComp spec α) = 0 := by
  rw [expectedCost.eq_def]; rfl

/-- A call costs its cost, followed by the expected cost of the continuation at its answer. -/
theorem expectedCost_query_bind (q : ι) (cont : spec q → OracleComp spec α) :
    expectedCost h cost (query q >>= cont) =
      cost q + ∑' a, h q a * expectedCost h cost (cont a) := by
  rw [expectedCost.eq_def]; rfl

/-- A single call costs its cost. -/
@[simp] theorem expectedCost_query (q : ι) :
    expectedCost h cost (query (spec := spec) q) = cost q := by
  rw [← bind_pure (query q), expectedCost_query_bind]
  simp

/-- **Wald's identity** for oracle programs: the expected cost of a sequence is the expected cost
of the first program plus the expected cost of the continuation at its result. -/
theorem expectedCost_bind (program : OracleComp spec α) (next : α → OracleComp spec β) :
    expectedCost h cost (program >>= next) =
      expectedCost h cost program +
        ∑' a, evalWith h program a * expectedCost h cost (next a) := by
  induction program using OracleComp.induction with
  | pure a =>
    rw [pure_bind, evalWith_pure, expectedCost_pure, zero_add, Probability.PMF.tsum_pure_mul]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, bind_assoc, expectedCost_query_bind, expectedCost_query_bind,
      evalWith_bind, evalWith_query, add_assoc]
    congr 1
    simp only [ih, mul_add, tsum_add, PMF.bind_apply, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_right, mul_assoc]
    exact congrArg (_ + ·) tsum_comm

/-- Sequencing `program` with two continuations whose expected costs agree on every supported
output yields the same total expected cost. -/
theorem expectedCost_bind_congr {γ : Type v} (program : OracleComp spec α)
    {f : α → OracleComp spec β} {g : α → OracleComp spec γ}
    (hfg : ∀ a ∈ (evalWith h program).support,
      expectedCost h cost (f a) = expectedCost h cost (g a)) :
    expectedCost h cost (program >>= f) = expectedCost h cost (program >>= g) := by
  rw [expectedCost_bind, expectedCost_bind]
  exact congrArg (_ + ·) (Probability.PMF.tsum_mul_congr_support _ hfg)

/-- If `program` has zero expected cost and `next` has constant expected cost `c` on every
supported output of `program`, then `program >>= next` has expected cost `c`. -/
theorem expectedCost_bind_of_zero (program : OracleComp spec α) (next : α → OracleComp spec β)
    {c : ℝ≥0∞} (hp : expectedCost h cost program = 0)
    (hnext : ∀ a ∈ (evalWith h program).support, expectedCost h cost (next a) = c) :
    expectedCost h cost (program >>= next) = c := by
  rw [expectedCost_bind, hp, zero_add]
  exact Probability.PMF.tsum_mul_eq_const_of_support _ hnext

/-- Swapping two independent oracle computations `pB` and `pT` preserves `expectedCost`. -/
theorem expectedCost_comm_independent {τ δ : Type v}
    (pB : OracleComp spec β) (pT : OracleComp spec τ) (cont : τ → β → OracleComp spec δ) :
    expectedCost h cost (pB >>= fun b' => pT >>= fun tr => cont tr b') =
      expectedCost h cost (pT >>= fun tr => pB >>= cont tr) := by
  simp only [expectedCost_bind, mul_add, tsum_add, Probability.PMF.tsum_mul_const]
  rw [add_left_comm]
  congr 2
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _

/-- Postprocessing the result makes no call. -/
@[simp] theorem expectedCost_map (f : α → β) (program : OracleComp spec α) :
    expectedCost h cost (f <$> program) = expectedCost h cost program := by
  rw [← bind_pure_comp, expectedCost_bind]
  simp

/-- A budget bounds the expected cost, whatever the distributions of the answers. -/
theorem expectedCost_le_of_isCostBounded {cost : ι → ℕ} {program : OracleComp spec α} {n : ℕ}
    (hb : IsCostBounded cost program n) :
    expectedCost h (fun q => (cost q : ℝ≥0∞)) program ≤ n := by
  induction hb with
  | pure => simp
  | liftBind q cont n _ ih =>
    rw [expectedCost_query_bind, Nat.cast_add, add_comm (n : ℝ≥0∞)]
    exact add_le_add le_rfl (Cslib.Probability.PMF.tsum_mul_le_of_forall_le (h q) ih)

/-- A program whose calls all cost nothing under one cost has zero expected cost under every cost
that vanishes on the same calls. -/
theorem expectedCost_eq_zero_of_isCostBounded {cost' : ι → ℕ} {program : OracleComp spec α}
    (hb : IsCostBounded cost' program 0) (hcost : ∀ q, cost' q = 0 → cost q = 0) :
    expectedCost h cost program = 0 := by
  induction program using OracleComp.induction with
  | pure => rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    obtain ⟨hle, hcont⟩ := IsCostBounded.liftBind_iff.mp hb
    simp [expectedCost_query_bind, hcost q (by omega), ih _ ((hcont _).mono (by omega))]

end Basic

section Cost

variable (h : (q : ι) → PMF (spec q))

/-- Calls that cost nothing have zero expected cost. -/
@[simp] theorem expectedCost_zero (program : OracleComp spec α) :
    expectedCost h 0 program = 0 :=
  expectedCost_eq_zero_of_isCostBounded h 0
    (IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0) (fun _ => rfl) program)
    fun _ _ => rfl

/-- The expected cost is additive in the cost. -/
theorem expectedCost_add (cost cost' : ι → ℝ≥0∞) (program : OracleComp spec α) :
    expectedCost h (cost + cost') program =
      expectedCost h cost program + expectedCost h cost' program := by
  induction program using OracleComp.induction with
  | pure => simp
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    simp only [expectedCost_query_bind, ih, mul_add, tsum_add, Pi.add_apply]; ring

/-- The expected cost of a finite sum of costs is the sum of the expected costs. -/
theorem expectedCost_sum {κ : Type*} (s : Finset κ) (cost : κ → ι → ℝ≥0∞)
    (program : OracleComp spec α) :
    expectedCost h (∑ k ∈ s, cost k) program = ∑ k ∈ s, expectedCost h (cost k) program := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, expectedCost_add, ih]

/-- The expected cost is monotone in the cost. -/
theorem expectedCost_mono {cost cost' : ι → ℝ≥0∞} (hcost : cost ≤ cost')
    (program : OracleComp spec α) : expectedCost h cost program ≤ expectedCost h cost' program := by
  induction program using OracleComp.induction with
  | pure => simp
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, expectedCost_query_bind, expectedCost_query_bind]
    exact add_le_add (hcost q) (tsum_le_tsum fun a => mul_le_mul_right (ih a) _)

/-- Scaling a cost function by a constant `c` scales the expected cost by `c`. -/
theorem expectedCost_const_mul (c : ℝ≥0∞) (cost : ι → ℝ≥0∞) (program : OracleComp spec α) :
    expectedCost h (fun q => c * cost q) program = c * expectedCost h cost program := by
  induction program using OracleComp.induction with
  | pure => simp
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, expectedCost_query_bind, expectedCost_query_bind, mul_add,
      ← ENNReal.tsum_mul_left]
    exact congrArg (_ + ·) (tsum_congr fun a => by rw [ih a, mul_left_comm])

/-- Two cost functions whose single-step expected costs agree across all elements of `l` yield the
same expected cost for `l.foldlM f init`. -/
theorem expectedCost_foldlM_congr {γ : Type*} {c₁ c₂ : ι → ℝ≥0∞}
    {f : α → γ → OracleComp spec α} :
    ∀ (l : List γ) (init : α),
      (∀ a, ∀ b ∈ l, expectedCost h c₁ (f a b) = expectedCost h c₂ (f a b)) →
      expectedCost h c₁ (l.foldlM f init) = expectedCost h c₂ (l.foldlM f init)
  | [], _, _ => by simp
  | b :: l, init, hf => by
    rw [List.foldlM_cons, expectedCost_bind, expectedCost_bind, hf init b List.mem_cons_self]
    exact congrArg (_ + ·) (tsum_congr fun a' => congrArg (_ * ·)
      (expectedCost_foldlM_congr l a' fun a b' hb' => hf a b' (List.mem_cons_of_mem b hb')))

end Cost

/-- The expected cost of a program whose calls were replaced by programs over another interface is
the expected cost of the original calls, each priced at the expected cost of its replacement and
answered with the distribution of its replacement. -/
theorem expectedCost_interpret {κ : Type u} {target : OracleSpec.{u, v} κ}
    (handler : (q : ι) → OracleComp target (spec q)) (h : (q : κ) → PMF (target q))
    (cost : κ → ℝ≥0∞) (program : OracleComp spec α) :
    expectedCost h cost (interpret handler program) =
      expectedCost (fun q => evalWith h (handler q)) (fun q => expectedCost h cost (handler q))
        program := by
  induction program using OracleComp.induction with
  | pure => rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, expectedCost_bind,
      expectedCost_query_bind]
    simp only [ih]

end Cslib.OracleComp

namespace Cslib.ProbOracleComp

open OracleComp

variable {Query α : Type} {spec : Query → Type}

/-- Private coins are free: a closed sampler has zero expected cost under every cost of the external
queries. -/
@[simp] theorem expectedCost_sample (h : (q : ℕ ⊕ Query) → PMF (probOracleSpec spec q))
    (cost : Query → ℝ≥0∞) (program : ProbComp α) :
    expectedCost h (Sum.elim 0 cost) (sample (spec := spec) program) = 0 :=
  expectedCost_eq_zero_of_isCostBounded h _ (IsQueryBounded.sample program)
    fun | .inl _, _ => rfl | .inr _, hq => by simp at hq

end Cslib.ProbOracleComp
