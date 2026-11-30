/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.MinPlus
import CslibFrontier.Algorithms.ShortestPaths.Power
import CslibFrontier.Algorithms.ShortestPaths.Potential
import Mathlib.Computability.Language
import Mathlib.Data.Fin.VecNotation

/-!
# All-pairs shortest paths, algebraic semiring paths, and certifying potential duality

Kernel-checked runs of:
* Floyd–Warshall, repeated squaring, and the `(min, +)` tripartite reduction over
  `MinTropical (WithTop ℤ)` with a negative edge and exact query counts;
* Boolean transitive closure (`BoolSemiring`, Warshall's algorithm) via `fwStep`,
  `(1 + W) ^ (n - 1)`, and `kleeneClosure`, instantiated with `Relation.ReflTransGen`;
* All-pairs widest paths (`Bottleneck (WithBot (WithTop ℕ))`) via `fwStep` and `(1 + W) ^ (n - 1)`,
  instantiated with `IsLUB`;
* Lehmann's Kleene-star matrix closure (`kleeneClosure`) over the non-zero-closed Kleene algebra
  `Language Bool`;
* Certifying Bellman–Ford / Gallai potential duality (`ArcGraph.findNegCycleOrPotential`) and
  Johnson's non-negative reweighting (`ArcGraph.reweight`) on both a feasible graph with negative
  edges and a negative-cycle graph.
-/

namespace CslibFrontierTests.ShortestPaths

open MinTropical Cslib.Query Cslib.Algorithms.ShortestPaths

/-- Weights in `ℤ ∪ {∞}`, with `0 = ∞` (no edge) and `1 = 0`. -/
abbrev T := MinTropical (WithTop ℤ)

/-- The honest oracle: an addition query is a minimum, a multiplication query adds weights. -/
def oracle : {ι : Type} → ArithQuery T ι → ι
  | _, .add a b => a + b
  | _, .sub a _ => a
  | _, .mul a b => a * b

theorem oracle_add (a b : T) : oracle (.add a b) = a + b := rfl
theorem oracle_mul (a b : T) : oracle (.mul a b) = a * b := rfl

/-- The finite weight `x`. -/
def w (x : ℤ) : T := trop (x : WithTop ℤ)

instance : DecidableEq (Matrix (Fin 3) (Fin 3) T) :=
  inferInstanceAs (DecidableEq (Fin 3 → Fin 3 → T))

/-- Edges `0 → 1` (weight `4`), `0 → 2` (`5`), `1 → 2` (`-2`) and `2 → 1` (`3`); the only cycle
`1 → 2 → 1` has weight `1`. -/
def W₃ : Matrix (Fin 3) (Fin 3) T := Matrix.of ![![0, w 4, w 5], ![0, 0, w (-2)], ![0, w 3, 0]]

/-- Its shortest distances: `0 → 2` goes through `1` with weight `2`. -/
def D₃ : Matrix (Fin 3) (Fin 3) T :=
  Matrix.of ![![w 0, w 4, w 2], ![0, w 0, w (-2)], ![0, w 3, w 0]]

/-- Changing `2 → 1` to weight `1` makes `1 → 2 → 1` a negative cycle. -/
def Wneg : Matrix (Fin 3) (Fin 3) T := Matrix.of ![![0, w 4, w 5], ![0, 0, w (-2)], ![0, w 1, 0]]

/-! ### Negative-cycle detection -/

example : NoNegCycle W₃ := by decide +kernel
example : ¬ NoNegCycle Wneg := by decide +kernel

/-! ### Runs and query counts -/

example : (floydWarshall 3 W₃).eval oracle = D₃ := by decide +kernel
example : (floydWarshall 3 W₃).countQueries oracle = 54 := by decide +kernel

example : (apspBySquaring (schoolbookMatMul 3 3 3) W₃).eval oracle = D₃ := by decide +kernel
/-- One squaring (`⌈log₂ 2⌉ = 1`) of `27` multiplications and `18` additions. -/
example : (apspBySquaring (schoolbookMatMul 3 3 3) W₃).countQueries oracle = 45 := by decide +kernel

example : (schoolbookMatMul 3 3 3 W₃ W₃).eval oracle = W₃ * W₃ := by decide +kernel
/-- The (min,+) product through Floyd–Warshall on the `9`-vertex tripartite graph. -/
example : (minPlusViaAPSP (floydWarshall (3 * 3)) W₃ Wneg).eval oracle = W₃ * Wneg := by
  decide +kernel

/-! ### The general theorems, instantiated -/

example : IsShortestDistances W₃ D₃ := by
  have h := isShortestDistances_floydWarshall oracle oracle_add oracle_mul
    (show NoNegCycle W₃ by decide +kernel)
  rwa [show (floydWarshall 3 W₃).eval oracle = D₃ by decide +kernel] at h

example : IsShortestDistances W₃ ((1 + W₃) ^ 2) :=
  isShortestDistances_one_add_pow (by decide +kernel) (by simp)

example (n : ℕ) (W : Matrix (Fin n) (Fin n) T) (hW : NoNegCycle W) :
    IsShortestDistances W ((apspBySquaring (schoolbookMatMul n n n) W).eval oracle) :=
  isShortestDistances_apspBySquaring_schoolbook oracle oracle_add oracle_mul hW

example (n : ℕ) (A B : Matrix (Fin n) (Fin n) T) :
    (minPlusViaAPSP (floydWarshall (3 * n)) A B).eval oracle = A * B :=
  eval_minPlusViaAPSP_floydWarshall oracle oracle_add oracle_mul A B

example (n : ℕ) (A B : Matrix (Fin n) (Fin n) T) :
    (minPlusViaAPSP (floydWarshall (3 * n)) A B).cost oracle (ArithQuery.weight 1 1) =
      54 * n ^ 3 := by
  rw [cost_minPlusViaAPSP_floydWarshall]
  ring

example (W : Matrix (Fin 9) (Fin 9) T) :
    (apspBySquaring (schoolbookMatMul 9 9 9) W).cost oracle (ArithQuery.weight 1 1) = 3 * 1377 := by
  rw [cost_apspBySquaring_schoolbook]
  decide

/-! ### Boolean reachability semiring (`BoolSemiring`, Warshall transitive closure) -/

instance {n : ℕ} : DecidableEq (Matrix (Fin n) (Fin n) BoolSemiring) :=
  inferInstanceAs (DecidableEq (Fin n → Fin n → BoolSemiring))

/-- Asymmetric 4-vertex digraph: `0 → 1`, `1 → 2`, `2 → 1` (cycle), and isolated vertex `3`. -/
def reachRel : Fin 4 → Fin 4 → Bool
  | 0, 1 => true
  | 1, 2 => true
  | 2, 1 => true
  | _, _ => false

/-- Expected reflexive-transitive closure of `reachRel`. -/
def reachExpected : Matrix (Fin 4) (Fin 4) BoolSemiring :=
  Matrix.of
    ![![1, 1, 1, 0],
      ![0, 1, 1, 0],
      ![0, 1, 1, 0],
      ![0, 0, 0, 1]]

example :
    (List.finRange 4).foldl fwStep (withOneDiag (adjMatrix reachRel)) = reachExpected := by
  decide +kernel

example : (1 + adjMatrix reachRel) ^ 3 = reachExpected := by decide +kernel

example : kleeneClosure (List.finRange 4) (adjMatrix reachRel) = reachExpected := by
  decide +kernel

/-- Reachable pair `0 →* 2` certified via Warshall's theorem. -/
example : Relation.ReflTransGen (fun u v => reachRel u v = true) 0 2 :=
  (foldl_fwStep_adjMatrix_eq_true_iff_reflTransGen reachRel List.mem_finRange 0 2).mp
    (by decide +kernel)

/-- Asymmetric non-reachable pair `2 ↛* 0` certified via Warshall's theorem. -/
example : ¬ Relation.ReflTransGen (fun u v => reachRel u v = true) 2 0 := fun h =>
  Bool.false_ne_true <|
    (show (((List.finRange 4).foldl fwStep (withOneDiag (adjMatrix reachRel))) 2 0).val = false by
      decide +kernel).symm.trans
      ((foldl_fwStep_adjMatrix_eq_true_iff_reflTransGen reachRel List.mem_finRange 2 0).mpr h)

/-- Disconnected vertex `0 ↛* 3` certified via matrix powering. -/
example : ¬ Relation.ReflTransGen (fun u v => reachRel u v = true) 0 3 := fun h =>
  Bool.false_ne_true <|
    (show (((1 + adjMatrix reachRel) ^ 3 : Matrix _ _ _) 0 3).val = false by
      decide +kernel).symm.trans
      ((one_add_pow_adjMatrix_eq_true_iff_reflTransGen reachRel (k := 3) (by decide) 0 3).mpr h)

/-! ### Widest-path / bottleneck semiring (`Bottleneck (WithBot (WithTop ℕ))`) -/

abbrev Cap := WithBot (WithTop ℕ)
abbrev BCap := Bottleneck Cap

def cap (n : ℕ) : BCap := ⟨((n : WithTop ℕ) : Cap)⟩

instance {n : ℕ} : DecidableEq (Matrix (Fin n) (Fin n) BCap) :=
  inferInstanceAs (DecidableEq (Fin n → Fin n → BCap))

/-- 4-vertex capacity network where multi-hop paths beat direct narrow edges:
`0 → 2` direct has capacity `3`, while `0 → 1 → 2` has bottleneck `min(8, 6) = 6`;
`0 → 3` direct has capacity `4`, while `0 → 1 → 2 → 3` has bottleneck `min(8, 6, 5) = 5`. -/
def capW : Matrix (Fin 4) (Fin 4) BCap :=
  Matrix.of
    ![![0, cap 8, cap 3, cap 4],
      ![0, 0, cap 6, 0],
      ![0, 0, 0, cap 5],
      ![0, 0, 0, 0]]

/-- Expected widest-path capacity matrix of `capW`. -/
def capExpected : Matrix (Fin 4) (Fin 4) BCap :=
  Matrix.of
    ![![1, cap 8, cap 6, cap 5],
      ![0, 1, cap 6, cap 5],
      ![0, 0, 1, cap 5],
      ![0, 0, 0, 1]]

example : (List.finRange 4).foldl fwStep (withOneDiag capW) = capExpected := by decide +kernel

example : (1 + capW) ^ 3 = capExpected := by decide +kernel

example : kleeneClosure (List.finRange 4) capW = capExpected := by decide +kernel

/-- Widest capacity from `0` to `2` is `6` (via `0 → 1 → 2`), beating the direct edge of `3`. -/
example : IsLUB {x : Cap | ∃ l : List (Fin 4), l.getLastD 0 = 2 ∧ (walkWeight capW 0 l).val = x}
    (cap 6).val := by
  have h := isLUB_foldl_fwStep_bottleneck capW List.mem_finRange 0 2
  rwa [show ((List.finRange 4).foldl fwStep (withOneDiag capW) 0 2).val = (cap 6).val by
    decide +kernel] at h

/-- Widest capacity from `0` to `3` is `5` (via `0 → 1 → 2 → 3`), beating the direct edge of `4`. -/
example : IsLUB {x : Cap | ∃ l : List (Fin 4), l.getLastD 0 = 3 ∧ (walkWeight capW 0 l).val = x}
    (cap 5).val := by
  have h := isLUB_one_add_pow_bottleneck capW (k := 3) (by decide) 0 3
  have hval : (((1 + capW) ^ 3 : Matrix (Fin 4) (Fin 4) BCap) 0 3).val = (cap 5).val := by
    decide +kernel
  rwa [hval] at h

/-- Reverse direction `3 → 0` has no walk, so its widest-path capacity is `⊥`. -/
example : IsLUB {x : Cap | ∃ l : List (Fin 4), l.getLastD 3 = 0 ∧ (walkWeight capW 3 l).val = x}
    ⊥ := by
  have h := isLUB_foldl_fwStep_bottleneck capW List.mem_finRange 3 0
  rwa [show ((List.finRange 4).foldl fwStep (withOneDiag capW) 3 0).val = ⊥ by
    decide +kernel] at h

/-! ### Non-zero-closed `KleeneAlgebra (Language Bool)` (Lehmann's closure) -/

/-- Two-state NFA transition matrix over `Language Bool`: self-loop on `false` at `0` and
transition `0 → 1` on `true` (accepting `false* · true`). -/
def langW : Matrix (Fin 2) (Fin 2) (Language Bool) :=
  Matrix.of
    ![![{[false]}, {[true]}],
      ![0, 0]]

/-- Lehmann's `kleeneClosure` over `Language Bool` contains `false^k · true` for every `k`,
exercising non-trivial `(D 0 0)∗ ≠ 1`. -/
example (k : ℕ) :
    List.replicate k false ++ [true] ∈ kleeneClosure (List.finRange 2) langW 0 1 := by
  have hwalk := walkWeight_le_kleeneClosure List.mem_finRange langW 0 (List.replicate k 0 ++ [1])
  have hlast : (List.replicate k (0 : Fin 2) ++ [1]).getLastD 0 = 1 := by simp
  rw [hlast] at hwalk
  refine hwalk ?_
  clear hwalk hlast
  induction k with
  | zero =>
    change [true] ∈ langW 0 1 * 1
    simp only [mul_one, langW, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  | succ k ih =>
    have hcons : List.replicate (k + 1) (0 : Fin 2) ++ [1] = 0 :: (List.replicate k 0 ++ [1]) := rfl
    rw [hcons, walkWeight_cons]
    refine ⟨[false], ?_, List.replicate k false ++ [true], ih, rfl⟩
    simp only [langW, Matrix.of_apply, Matrix.cons_val_zero]
    rfl

/-! ### Certifying Gallai Bellman–Ford and Johnson reweighting -/

/-- Weighted arc list with negative edge `1 → 2` (`-2`) and no negative cycles (`1 → 2 → 1` has
weight `1`). -/
def potArcs : List (WeightedArc (Fin 3) ℤ) :=
  [⟨0, 1, 4⟩, ⟨0, 2, 5⟩, ⟨1, 2, -2⟩, ⟨2, 1, 3⟩]

/-- Changing `2 → 1` to weight `1` creates the negative 2-cycle `1 → 2 → 1` of weight `-1`. -/
def negArcs : List (WeightedArc (Fin 3) ℤ) :=
  [⟨0, 1, 4⟩, ⟨0, 2, 5⟩, ⟨1, 2, -2⟩, ⟨2, 1, 1⟩]

/-- On `potArcs`, certifying Bellman–Ford returns a feasible potential making every Johnson
reweighted arc nonnegative. -/
example :
    (WeightedArc.graph.findNegCycleOrPotential (List.finRange 3) potArcs).elim
      (fun _ => false)
      (fun π => potArcs.all fun e => decide (0 ≤ (WeightedArc.graph.reweight π).weight e)) =
      true := by
  decide +kernel

/-- General theorem instantiation: `findNegCycleOrPotential` certifies Johnson nonnegativity on
`potArcs` and walk telescoping on `0 → 1 → 2`. -/
example :
    ∃ π : Fin 3 → ℤ,
      WeightedArc.graph.findNegCycleOrPotential (List.finRange 3) potArcs = Sum.inr π ∧
        (∀ e ∈ potArcs, 0 ≤ (WeightedArc.graph.reweight π).weight e) ∧
        (WeightedArc.graph.reweight π).walkWeight [⟨0, 1, 4⟩, ⟨1, 2, -2⟩] =
          2 + π 0 - π 2 := by
  cases h : WeightedArc.graph.findNegCycleOrPotential (List.finRange 3) potArcs with
  | inl _ =>
    exact absurd
      (show (WeightedArc.graph.findNegCycleOrPotential (List.finRange 3) potArcs).isLeft = true from
        by rw [h]; rfl)
      (by decide +kernel)
  | inr π =>
    refine ⟨π, rfl,
      ArcGraph.reweight_nonneg_of_findNegCycleOrPotential_eq_inr
        (p := (· ∈ potArcs)) List.mem_finRange (fun _ ha => ha) (fun _ ha => ha) h, ?_⟩
    have hw : WeightedArc.graph.IsWalk (· ∈ potArcs) 0 2 [⟨0, 1, 4⟩, ⟨1, 2, -2⟩] := by decide
    have ht := ArcGraph.walkWeight_reweight π hw
    simpa [ArcGraph.walkWeight, WeightedArc.graph] using ht

/-- On `negArcs`, certifying Bellman–Ford returns an explicit simple negative-weight cycle of
weight `-1`. -/
example :
    (WeightedArc.graph.findNegCycleOrPotential (List.finRange 3) negArcs).elim
      (fun cyc => decide (WeightedArc.graph.IsSimpleCycle (· ∈ negArcs) cyc) &&
        decide (WeightedArc.graph.walkWeight cyc = -1))
      (fun _ => false) = true := by
  decide +kernel

end CslibFrontierTests.ShortestPaths
