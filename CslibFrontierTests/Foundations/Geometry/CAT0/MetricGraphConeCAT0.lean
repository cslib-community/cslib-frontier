/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.MetricGraphConeCAT0
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for `Geometry.CAT0.MetricGraphConeCAT0`

Strict `module` client checks (ordinary `import`) for
`Cslib.CAT0.MetricGraphCone`, `Cslib.CAT0.MetricGraphCone.ofVertex`,
`Cslib.CAT0.MetricGraphCone.dist_ofVertex`, and `Cslib.CAT0.completeCAT0Space_metricGraphCone`:

1. Non-vacuous cyclic witness: the 4-cycle `c4Graph` on `Fin 4` contains a genuine simple 4-cycle
   (`c4Cycle_isCycle`), every simple cycle has length at least `4`, and at the critical edge length
   `ℓ = π / 2` (`4 * (π / 2) = 2 * π`), `completeCAT0Space_metricGraphCone` produces a
   `Cslib.CompleteCAT0Space` with exact Euclidean-cone distances (`√2` on adjacent rays, `2` on
   antipodal rays) and verified Bruhat–Tits midpoint inequality.
2. Disconnected / isolated-vertex witness: `c4PlusIsolatedGraph` on `Fin 5` pairs a 4-cycle with
   an isolated vertex `4`, verifying `G.edist 0 4 = ⊤` maps to angular distance `π` (`dist = r + s`)
   while still satisfying `completeCAT0Space_metricGraphCone`, plus apex (`r = 0`) and empty-graph
   checks.
3. Typeclass-minimality and universe-polymorphism witness: `OpaqueFin4 : Type 1` carries
   `[Finite OpaqueFin4]` with no `Fintype`, `DecidableEq`, or `DecidableRel` instances, verifying
   that `MetricGraphCone` and `MetricGraphCone.ofVertex` take arbitrary `(G : SimpleGraph V)` at
   any universe level and that the metric/CAT(0) theorems require only `[Finite V]`.
-/

public section

namespace CslibFrontierTests.Foundations.Geometry.CAT0.MetricGraphConeCAT0

open Cslib Cslib.CAT0

/-! ### 1. Non-vacuous 4-cycle witness at the critical edge length `ℓ = π / 2` -/

/-- Adjacency predicate for the 4-cycle graph `0 - 1 - 2 - 3 - 0` on `Fin 4`. -/
def c4Adj (u v : Fin 4) : Bool :=
  (u + 1 == v) || (v + 1 == u)

/-- The 4-cycle simple graph `0 - 1 - 2 - 3 - 0` on `Fin 4`. -/
def c4Graph : SimpleGraph (Fin 4) where
  Adj u v := c4Adj u v = true
  symm := ⟨fun u v h => by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨fun u h => by fin_cases u <;> revert h <;> decide⟩

instance : DecidableRel c4Graph.Adj := fun u v => inferInstanceAs (Decidable (c4Adj u v = true))

/-- Explicit closed walk `0 → 1 → 2 → 3 → 0` in `c4Graph`, witnessing that `c4Graph` is not
acyclic (so the cycle hypothesis of `completeCAT0Space_metricGraphCone` is non-vacuous). -/
def c4Cycle : c4Graph.Walk 0 0 :=
  .cons (v := 1) (by decide)
    (.cons (v := 2) (by decide)
      (.cons (v := 3) (by decide)
        (.cons (v := 0) (by decide) .nil)))

theorem c4Cycle_isCycle : c4Cycle.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨by decide⟩, by decide, by decide⟩

/-- Parity invariant on `c4Graph`: every edge flips `(v.val % 2)`. -/
theorem c4Graph_adj_parity {u v : Fin 4} (h : c4Graph.Adj u v) : u.val % 2 ≠ v.val % 2 := by
  fin_cases u <;> fin_cases v <;> revert h <;> decide

theorem c4Graph_walk_even_of_closed :
    ∀ {u v : Fin 4} (p : c4Graph.Walk u v), (u.val + p.length) % 2 = v.val % 2
  | _, _, .nil => by simp only [SimpleGraph.Walk.length_nil, add_zero]
  | _, _, .cons h q => by
    have hpar := c4Graph_adj_parity h
    have ih := c4Graph_walk_even_of_closed q
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- Every simple cycle in `c4Graph` has combinatorial length at least `4`. -/
theorem four_le_length_of_isCycle_c4Graph (u : Fin 4) (p : c4Graph.Walk u u) (hp : p.IsCycle) :
    4 ≤ p.length := by
  have h3 : 3 ≤ p.length := hp.three_le_length
  have heven := c4Graph_walk_even_of_closed p
  omega

theorem c4Graph_girth_half_pi (u : Fin 4) (p : c4Graph.Walk u u) (hp : p.IsCycle) :
    2 * Real.pi ≤ (p.length : ℝ) * (Real.pi / 2) := by
  have h4 : (4 : ℝ) ≤ (p.length : ℝ) :=
    Nat.cast_le.mpr (four_le_length_of_isCycle_c4Graph u p hp)
  have hmul : (4 : ℝ) * (Real.pi / 2) ≤ (p.length : ℝ) * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  linarith

noncomputable instance instCompleteCAT0C4 :
    CompleteCAT0Space (MetricGraphCone c4Graph (Real.pi / 2) (by positivity)) :=
  completeCAT0Space_metricGraphCone c4Graph (by positivity) c4Graph_girth_half_pi

theorem edist_eq_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.edist u v = 1 := by
  refine le_antisymm ?_ ?_
  · simpa only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, Nat.zero_add,
      Nat.cast_one] using SimpleGraph.edist_le h.toWalk
  · exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr fun h0 =>
      h.ne (SimpleGraph.edist_eq_zero_iff.mp h0))

theorem dist_ofVertex_unit_of_adj_half_pi {V : Type*} [Finite V] (G : SimpleGraph V)
    {u v : V} (h : G.Adj u v) :
    dist (MetricGraphCone.ofVertex G (ℓ := Real.pi / 2) (by positivity) u 1)
         (MetricGraphCone.ofVertex G (ℓ := Real.pi / 2) (by positivity) v 1) =
      Real.sqrt 2 := by
  rw [MetricGraphCone.dist_ofVertex (hr := by norm_num) (hs := by norm_num),
    edist_eq_one_of_adj h]
  have hne : ((1 : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top 1
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ite_eq_right hne]
  have htoNat : (((1 : ℕ) : ℕ∞)).toNat = 1 := rfl
  rw [htoNat, Nat.cast_one, one_mul, min_eq_right (by linarith [Real.pi_pos]), Real.cos_pi_div_two]
  norm_num

theorem c4_edist_zero_two : c4Graph.edist 0 2 = 2 := by
  let w : c4Graph.Walk 0 2 := .cons (v := 1) (by decide) (.cons (v := 2) (by decide) .nil)
  have hle : c4Graph.edist 0 2 ≤ 2 := by
    simpa only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, Nat.reduceAdd,
      Nat.cast_ofNat] using SimpleGraph.edist_le w
  refine le_antisymm hle ?_
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hle)
  rw [← hp]
  have hpar := c4Graph_walk_even_of_closed p
  have hne : p.length ≠ 0 := fun h0 =>
    absurd (SimpleGraph.Walk.eq_of_length_eq_zero h0) (by decide)
  have hge : 2 ≤ p.length := by omega
  exact_mod_cast hge

/-- Adjacent unit-radius rays in `MetricGraphCone c4Graph (π / 2)` are at distance `√2`. -/
theorem c4Cone_dist_adj :
    dist (MetricGraphCone.ofVertex c4Graph (ℓ := Real.pi / 2) (by positivity) 0 1)
         (MetricGraphCone.ofVertex c4Graph (ℓ := Real.pi / 2) (by positivity) 1 1) =
      Real.sqrt 2 :=
  dist_ofVertex_unit_of_adj_half_pi c4Graph (by decide)

/-- Antipodal unit-radius rays in `MetricGraphCone c4Graph (π / 2)` are at distance `2`, and their
CAT(0) midpoint lies at distance at most `1` from an adjacent unit-radius ray. -/
theorem c4Cone_dist_antipodal_and_mid :
    let hℓ : 0 < Real.pi / 2 := by positivity
    let p0 := MetricGraphCone.ofVertex c4Graph hℓ 0 1
    let p1 := MetricGraphCone.ofVertex c4Graph hℓ 1 1
    let p2 := MetricGraphCone.ofVertex c4Graph hℓ 2 1
    dist p0 p2 = 2 ∧ dist p1 (mid p0 p2) ^ 2 ≤ 1 := by
  intro hℓ p0 p1 p2
  have hd02 : dist p0 p2 = 2 := by
    dsimp only [p0, p2]
    rw [MetricGraphCone.dist_ofVertex (hr := by norm_num) (hs := by norm_num), c4_edist_zero_two]
    have hne : ((2 : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top 2
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, ite_eq_right hne]
    have htoNat : (((2 : ℕ) : ℕ∞)).toNat = 2 := rfl
    rw [htoNat, Nat.cast_ofNat]
    have hmul : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    rw [hmul, min_self, Real.cos_pi,
      show (1 : ℝ) ^ 2 + 1 ^ 2 - 2 * 1 * 1 * -1 = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hd10 : dist p1 p0 = Real.sqrt 2 := by
    rw [dist_comm]
    exact c4Cone_dist_adj
  have hd12 : dist p1 p2 = Real.sqrt 2 :=
    dist_ofVertex_unit_of_adj_half_pi c4Graph (by decide)
  refine ⟨hd02, ?_⟩
  have hcn := dist_mid_sq_le p0 p2 p1
  rw [hd10, hd12, hd02, Real.sq_sqrt (by norm_num)] at hcn
  linarith

/-! ### 2. Disconnected graph with an isolated vertex -/

/-- Adjacency predicate for a 4-cycle on `0, 1, 2, 3` plus an isolated vertex `4`. -/
def c4PlusIsolatedAdj (u v : Fin 5) : Bool :=
  (u.val < 4) && (v.val < 4) && (((u.val + 1) % 4 == v.val) || ((v.val + 1) % 4 == u.val))

/-- Simple graph on `Fin 5` consisting of a 4-cycle on `0..3` and an isolated vertex `4`. -/
def c4PlusIsolatedGraph : SimpleGraph (Fin 5) where
  Adj u v := c4PlusIsolatedAdj u v = true
  symm := ⟨fun u v h => by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨fun u h => by fin_cases u <;> revert h <;> decide⟩

instance : DecidableRel c4PlusIsolatedGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (c4PlusIsolatedAdj u v = true))

theorem c4PlusIsolated_adj_parity {u v : Fin 5} (h : c4PlusIsolatedGraph.Adj u v) :
    u.val < 4 ∧ v.val < 4 ∧ u.val % 2 ≠ v.val % 2 := by
  fin_cases u <;> fin_cases v <;> revert h <;> decide

theorem c4PlusIsolated_walk_parity :
    ∀ {u v : Fin 5} (p : c4PlusIsolatedGraph.Walk u v), (u.val + p.length) % 2 = v.val % 2
  | _, _, .nil => by simp only [SimpleGraph.Walk.length_nil, add_zero]
  | _, _, .cons h q => by
    have hp := (c4PlusIsolated_adj_parity h).2.2
    have ih := c4PlusIsolated_walk_parity q
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem c4PlusIsolated_girth (u : Fin 5) (p : c4PlusIsolatedGraph.Walk u u) (hp : p.IsCycle) :
    2 * Real.pi ≤ (p.length : ℝ) * (Real.pi / 2) := by
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hev := c4PlusIsolated_walk_parity p
  have h4nat : 4 ≤ p.length := by omega
  have h4 : (4 : ℝ) ≤ (p.length : ℝ) := by exact_mod_cast h4nat
  have hmul : (4 : ℝ) * (Real.pi / 2) ≤ (p.length : ℝ) * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  linarith

theorem c4PlusIsolated_completeCAT0_and_isolated_dist :
    let hℓ : 0 < Real.pi / 2 := by positivity
    CompleteCAT0Space (MetricGraphCone c4PlusIsolatedGraph (Real.pi / 2) hℓ) ∧
      dist (MetricGraphCone.ofVertex c4PlusIsolatedGraph hℓ 0 3)
           (MetricGraphCone.ofVertex c4PlusIsolatedGraph hℓ 4 4) = 7 := by
  intro hℓ
  refine ⟨completeCAT0Space_metricGraphCone c4PlusIsolatedGraph hℓ c4PlusIsolated_girth, ?_⟩
  rw [MetricGraphCone.dist_ofVertex (hr := by norm_num) (hs := by norm_num)]
  have htop : c4PlusIsolatedGraph.edist 0 4 = ⊤ := by
    rw [SimpleGraph.edist_eq_top_of_not_reachable]
    rintro ⟨p⟩
    have hw : ∀ {a b : Fin 5}, c4PlusIsolatedGraph.Walk a b → a.val < 4 → b.val < 4 := by
      intro a b w' ha
      induction w' with
      | nil => exact ha
      | cons h' _ ih => exact ih (c4PlusIsolated_adj_parity h').2.1
    have h4lt : (4 : Fin 5).val < 4 := hw p (by decide)
    omega
  rw [htop, ite_eq_left rfl, Real.cos_pi,
    show (3 : ℝ) ^ 2 + 4 ^ 2 - 2 * 3 * 4 * -1 = (7 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Cone apex (`r = 0`) identifies all vertices across disconnected components, and empty graphs
still form a `CompleteCAT0Space`. Also verifies existential `@dist X instM.toDist` packaging. -/
theorem apex_empty_and_existential_packaging :
    let hℓ : 0 < Real.pi / 2 := by positivity
    (dist (MetricGraphCone.ofVertex c4PlusIsolatedGraph hℓ 0 0)
          (MetricGraphCone.ofVertex c4PlusIsolatedGraph hℓ 4 0) = 0) ∧
    (dist (MetricGraphCone.ofVertex c4PlusIsolatedGraph hℓ 0 0)
          (MetricGraphCone.ofVertex c4PlusIsolatedGraph hℓ 4 5) = 5) ∧
    CompleteCAT0Space (MetricGraphCone (⊥ : SimpleGraph (Fin 0)) 1 one_pos) ∧
    (∃ (X : Type) (instM : MetricSpace X), @CompleteCAT0Space X instM ∧
      ∃ ι : Fin 4 → X, @dist X instM.toDist (ι 0) (ι 1) = Real.sqrt 2 ∧
        @dist X instM.toDist (ι 0) (ι 2) = 2) := by
  intro hℓ
  refine ⟨?_, ?_, completeCAT0Space_metricGraphCone (⊥ : SimpleGraph (Fin 0)) one_pos
    (fun u => Fin.elim0 u), ?_⟩
  · rw [MetricGraphCone.dist_ofVertex (hr := le_rfl) (hs := le_rfl),
      show (0 : ℝ) ^ 2 + 0 ^ 2 - 2 * 0 * 0 * Real.cos _ = 0 by ring, Real.sqrt_zero]
  · rw [MetricGraphCone.dist_ofVertex (hr := le_rfl) (hs := by norm_num),
      show (0 : ℝ) ^ 2 + 5 ^ 2 - 2 * 0 * 5 * Real.cos _ = (5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · refine ⟨MetricGraphCone c4Graph (Real.pi / 2) hℓ,
      instMetricSpaceMetricGraphCone c4Graph (Real.pi / 2) hℓ,
      completeCAT0Space_metricGraphCone c4Graph hℓ c4Graph_girth_half_pi,
      fun v => MetricGraphCone.ofVertex c4Graph hℓ v 1,
      c4Cone_dist_adj, c4Cone_dist_antipodal_and_mid.1⟩

/-! ### 3. Typeclass-minimality and universe-polymorphism checks -/

/-- `MetricGraphCone` and `MetricGraphCone.ofVertex` require zero finiteness or decidability
typeclasses on `V` or `G`, and work at arbitrary universe levels. -/
noncomputable def arbitraryGraphRay {V : Type*} (G : SimpleGraph V) (v : V) :
    MetricGraphCone G 1 one_pos :=
  MetricGraphCone.ofVertex G one_pos v 1

/-- Universe-lifted wrapper around `Fin 4` equipped only with `Prop`-valued `[Finite OpaqueFin4]`
(no `Fintype`, `DecidableEq`, or `DecidableRel` instances). -/
structure OpaqueFin4 : Type 1 where
  /-- Underlying `Fin 4` index. -/
  val : Fin 4

instance : Finite OpaqueFin4 :=
  Finite.of_injective OpaqueFin4.val fun ⟨_⟩ ⟨_⟩ h => congrArg OpaqueFin4.mk h

/-- Pullback of the 4-cycle graph to `OpaqueFin4`. -/
def opaqueC4Graph : SimpleGraph OpaqueFin4 :=
  c4Graph.comap OpaqueFin4.val

/-- Graph homomorphism from `opaqueC4Graph` to `c4Graph`. -/
def opaqueC4Hom : opaqueC4Graph →g c4Graph where
  toFun := OpaqueFin4.val
  map_rel' h := h

theorem opaqueC4_completeCAT0_and_adj_dist :
    let hℓ : 0 < Real.pi / 2 := by positivity
    CompleteCAT0Space (MetricGraphCone opaqueC4Graph (Real.pi / 2) hℓ) ∧
      dist (MetricGraphCone.ofVertex opaqueC4Graph hℓ ⟨0⟩ 1)
           (MetricGraphCone.ofVertex opaqueC4Graph hℓ ⟨1⟩ 1) = Real.sqrt 2 := by
  intro hℓ
  refine ⟨completeCAT0Space_metricGraphCone opaqueC4Graph hℓ fun u p hp => ?_, ?_⟩
  · have hinj : Function.Injective opaqueC4Hom := fun ⟨_⟩ ⟨_⟩ h => congrArg OpaqueFin4.mk h
    have hcyc : (p.map opaqueC4Hom).IsCycle := hp.map hinj
    rw [← SimpleGraph.Walk.length_map opaqueC4Hom p]
    exact c4Graph_girth_half_pi u.val (p.map opaqueC4Hom) hcyc
  · exact dist_ofVertex_unit_of_adj_half_pi opaqueC4Graph (by decide : c4Graph.Adj 0 1)

end CslibFrontierTests.Foundations.Geometry.CAT0.MetricGraphConeCAT0
