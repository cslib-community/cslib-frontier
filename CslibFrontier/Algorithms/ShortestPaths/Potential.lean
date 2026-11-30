/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Abel

/-!
# Graph Potentials, Johnson Reweighting, and Certifying Bellman–Ford / Gallai Duality

Develops the shared arc-graph theory behind Bellman–Ford negative-cycle detection [Bellman1958],
Gallai's potential–negative-cycle alternative [Gallai1958] ([Schrijver2003]), Johnson's edge
reweighting [Johnson1977] ([CLRS2009], Section 25.3, Lemma 25.1), and residual-network
cycle/potential finding in minimum-cost flows.

## Model

A weighted directed multigraph is an `ArcGraph V E W` with vertex type `V`, arc identifier type `E`,
endpoint maps `src, dst : E → V`, and weights `weight : E → W`. Separating arc identifiers `E`
from vertex pairs `V × V` accommodates parallel edges, self-loops, and tagged residual steps
(`ResArc V` in `MinCostFlow`, `WeightedArc V W` in `BellmanFord`).

Active edges are selected by a predicate `p : E → Prop` (with finite active arc list `arcs : List E`
and vertex enumeration `vs : List V` for the executable algorithm).

* **Reweighting and potentials:** for `π : V → W`, `G.reweight π` assigns each arc `e` the
  reweighted cost `G.weight e + π (G.src e) - π (G.dst e)`. Along any walk from `u` to `v`, the
  reweighted sum telescopes to `G.walkWeight arcs + π u - π v` (`ArcGraph.walkWeight_reweight`,
  [CLRS2009], Lemma 25.1), so cycle weights and relative walk weights between fixed endpoints are
  invariant. A potential `π` is feasible (`IsFeasiblePotential G p π`) iff
  `π (G.dst e) ≤ π (G.src e) + G.weight e` for every active arc `e`, equivalently iff every
  reweighted active arc has nonnegative weight (`isFeasiblePotential_iff_reweight_nonneg`).
* **Certifying Bellman–Ford / Gallai alternative (`findNegCycleOrPotential`):** runs `|vs| - 1`
  synchronous relaxation rounds from `(0, [])` at every vertex, tracking `(bestWeight, arcTrail)`.
  If no active arc relaxes on the next pass, the estimates form a feasible potential `π`; otherwise
  simple-cycle peeling (`peelNegCycle`) on the improved trail extracts an explicit simple directed
  cycle of negative weight (`findNegCycleOrPotential_spec`).

## Main definitions

* `Cslib.Algorithms.ShortestPaths.ArcGraph`, `WeightedArc`, `WeightedArc.graph`: weighted directed
  multigraphs and concrete weighted arcs.
* `Cslib.Algorithms.ShortestPaths.ArcGraph.walkWeight`, `ArcGraph.IsWalk`,
  `ArcGraph.IsSimpleCycle`: arc walks, simple directed cycles, and walk weights.
* `Cslib.Algorithms.ShortestPaths.ArcGraph.IsFeasiblePotential`, `ArcGraph.reweight`: feasible
  vertex potentials and Johnson's reweighting.
* `Cslib.Algorithms.ShortestPaths.CycleSplit`, `ArcGraph.splitAtDst`,
  `ArcGraph.extractSimpleCycleTo`, `ArcGraph.peelNegCycle`: simple-cycle extraction and peeling.
* `Cslib.Algorithms.ShortestPaths.ArcGraph.dpStep`, `ArcGraph.dpRelax`,
  `ArcGraph.findNegCycleOrPotential`: certifying Bellman–Ford / Gallai solver.

## Main results

* `Cslib.Algorithms.ShortestPaths.ArcGraph.walkWeight_reweight`,
  `ArcGraph.walkWeight_reweight_cycle`, `ArcGraph.walkWeight_reweight_le_iff`,
  `ArcGraph.isFeasiblePotential_iff_reweight_nonneg`: Johnson's reweighting telescoping, cycle
  invariance, shortest-path preservation, and nonnegativity ([CLRS2009], Lemma 25.1; [Johnson1977]).
* `Cslib.Algorithms.ShortestPaths.ArcGraph.exists_nodup_walk_le`: cycle removal for walks without
  reachable negative cycles.
* `Cslib.Algorithms.ShortestPaths.ArcGraph.findNegCycleOrPotential_spec`: certifying Bellman–Ford
  returns either a negative simple cycle or a feasible potential.
* `ArcGraph.exists_isFeasiblePotential_iff_not_exists_negSimpleCycle`,
  `ArcGraph.exists_isFeasiblePotential_iff_not_exists_negClosedWalk`: Gallai's potential /
  negative-cycle duality theorem ([Gallai1958], [Schrijver2003], locators not re-verified against
  primary PDF).

## References

* [R. Bellman, *On a Routing Problem*][Bellman1958]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009], Section 25.3 (Lemma 25.1).
* [T. Gallai, *Maximum-Minimum Sätze über Graphen*][Gallai1958]
* [D. B. Johnson, *Efficient Algorithms for Shortest Paths in Sparse Networks*][Johnson1977]
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003]
-/

public section

namespace Cslib.Algorithms.ShortestPaths

/-! ### Weighted directed multigraphs, walks, and simple cycles -/

/-- A directed arc-weighted multigraph with vertex type `V`, arc identifier type `E`, endpoint
maps `src` and `dst`, and edge weights in `W`. Supports parallel arcs and self-loops. -/
structure ArcGraph (V E W : Type*) where
  /-- Tail (source) vertex of an arc. -/
  src : E → V
  /-- Head (destination) vertex of an arc. -/
  dst : E → V
  /-- Weight (cost) of an arc. -/
  weight : E → W

/-- A concrete weighted directed arc `(src, dst, weight)`. -/
@[ext]
structure WeightedArc (V W : Type*) where
  /-- Tail vertex of the arc. -/
  src : V
  /-- Head vertex of the arc. -/
  dst : V
  /-- Weight of the arc. -/
  weight : W
  deriving @[expose] DecidableEq

/-- The canonical `ArcGraph` on `WeightedArc V W`. -/
@[expose] def WeightedArc.graph {V W : Type*} : ArcGraph V (WeightedArc V W) W where
  src := WeightedArc.src
  dst := WeightedArc.dst
  weight := WeightedArc.weight

/-- A decomposition `pre ++ cyc ++ post` of an arc walk extracting a simple directed cycle `cyc`. -/
structure CycleSplit (E : Type*) where
  /-- Prefix walk before the extracted cycle. -/
  pre : List E
  /-- Nonempty simple directed cycle. -/
  cyc : List E
  /-- Suffix walk after the extracted cycle. -/
  post : List E

namespace ArcGraph

section Walks

variable {V E W : Type*}

/-- Total weight of a list of arcs in `G`. -/
@[expose] def walkWeight [AddCommMonoid W] (G : ArcGraph V E W) (arcs : List E) : W :=
  (arcs.map G.weight).sum

@[simp] theorem walkWeight_nil [AddCommMonoid W] (G : ArcGraph V E W) :
    G.walkWeight [] = 0 := rfl

@[simp] theorem walkWeight_cons [AddCommMonoid W] (G : ArcGraph V E W) (a : E) (as : List E) :
    G.walkWeight (a :: as) = G.weight a + G.walkWeight as := by
  simp [walkWeight]

@[simp] theorem walkWeight_append [AddCommMonoid W] (G : ArcGraph V E W) (as bs : List E) :
    G.walkWeight (as ++ bs) = G.walkWeight as + G.walkWeight bs := by
  simp [walkWeight]

/-- A walk from `u` to `v` in `G` whose arcs satisfy `p`. -/
@[expose] def IsWalk (G : ArcGraph V E W) (p : E → Prop) : V → V → List E → Prop
  | u, v, [] => u = v
  | u, v, a :: rest => G.src a = u ∧ p a ∧ G.IsWalk p (G.dst a) v rest

/-- A nonempty simple directed cycle in `G` whose arcs satisfy `p` (distinct start vertices,
allowing self-loops `[a]` and 2-cycles `[a, b]`). -/
@[expose] def IsSimpleCycle (G : ArcGraph V E W) (p : E → Prop) : List E → Prop
  | [] => False
  | a :: rest => G.IsWalk p (G.src a) (G.src a) (a :: rest) ∧ ((a :: rest).map G.src).Nodup

instance instDecidableIsWalk [DecidableEq V] (G : ArcGraph V E W) (p : E → Prop)
    [DecidablePred p] (u v : V) : ∀ arcs : List E, Decidable (G.IsWalk p u v arcs)
  | [] => inferInstanceAs (Decidable (u = v))
  | a :: rest =>
    let _ := instDecidableIsWalk G p (G.dst a) v rest
    inferInstanceAs (Decidable (G.src a = u ∧ p a ∧ G.IsWalk p (G.dst a) v rest))

instance instDecidableIsSimpleCycle [DecidableEq V] (G : ArcGraph V E W) (p : E → Prop)
    [DecidablePred p] : ∀ arcs : List E, Decidable (G.IsSimpleCycle p arcs)
  | [] => inferInstanceAs (Decidable False)
  | a :: rest =>
    let _ := instDecidableIsWalk G p (G.src a) (G.src a) (a :: rest)
    inferInstanceAs (Decidable (G.IsWalk p (G.src a) (G.src a) (a :: rest) ∧
      ((a :: rest).map G.src).Nodup))

theorem isWalk_append {G : ArcGraph V E W} {p : E → Prop} {u w : V} :
    ∀ {as bs : List E},
      G.IsWalk p u w (as ++ bs) ↔ ∃ v, G.IsWalk p u v as ∧ G.IsWalk p v w bs
  | [], bs => by
    simp only [List.nil_append, IsWalk]
    exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨_, huv, h⟩ => huv ▸ h⟩
  | a :: as, bs => by
    simp only [List.cons_append, IsWalk, isWalk_append]
    exact ⟨fun ⟨hsrc, hpa, v, has, hbs⟩ => ⟨v, ⟨hsrc, hpa, has⟩, hbs⟩,
      fun ⟨v, ⟨hsrc, hpa, has⟩, hbs⟩ => ⟨hsrc, hpa, v, has, hbs⟩⟩

theorem isWalk_split_append {G : ArcGraph V E W} {p : E → Prop} {u w : V} :
    ∀ {as : List E} {b : E},
      G.IsWalk p u w (as ++ [b]) ↔ G.IsWalk p u (G.src b) as ∧ p b ∧ G.dst b = w
  | [], b => by simp only [List.nil_append, IsWalk, eq_comm]
  | a :: as, b => by
    simp only [List.cons_append, IsWalk, isWalk_split_append]
    tauto

theorem IsWalk.mem {G : ArcGraph V E W} {p : E → Prop} {u v : V} :
    ∀ {arcs : List E}, G.IsWalk p u v arcs → ∀ a ∈ arcs, p a
  | [], _, _, ha => by simp at ha
  | _ :: _, ⟨_, hp, hr⟩, a, ha =>
    (List.mem_cons.mp ha).elim (fun h => h ▸ hp) (hr.mem a)

theorem IsSimpleCycle.nodup {G : ArcGraph V E W} {p : E → Prop} {arcs : List E}
    (h : G.IsSimpleCycle p arcs) : arcs.Nodup := by
  cases arcs with
  | nil => exact h.elim
  | cons _ _ => exact List.Nodup.of_map G.src h.2

theorem IsSimpleCycle.ne_nil {G : ArcGraph V E W} {p : E → Prop} {arcs : List E}
    (h : G.IsSimpleCycle p arcs) : arcs ≠ [] := by
  cases arcs with
  | nil => exact h.elim
  | cons _ _ => exact List.cons_ne_nil _ _

theorem IsSimpleCycle.mem {G : ArcGraph V E W} {p : E → Prop} {arcs : List E}
    (h : G.IsSimpleCycle p arcs) {a : E} (ha : a ∈ arcs) : p a := by
  cases arcs with
  | nil => exact h.elim
  | cons _ _ => exact h.1.mem a ha

end Walks

/-! ### Feasible potentials and Johnson's reweighting -/

section Potentials

variable {V E W : Type*}

/-- A vertex potential `π : V → W` is **feasible** for active arcs `p` in `G` if
`π (G.dst e) ≤ π (G.src e) + G.weight e` for every active arc `e`. -/
@[expose] def IsFeasiblePotential [AddMonoid W] [LE W] (G : ArcGraph V E W) (p : E → Prop)
    (π : V → W) : Prop :=
  ∀ e, p e → π (G.dst e) ≤ π (G.src e) + G.weight e

/-- **Johnson's reweighting** ([Johnson1977], [CLRS2009], Section 25.3): shift each arc weight by
`π (G.src e) - π (G.dst e)`. -/
@[expose] def reweight [AddCommGroup W] (G : ArcGraph V E W) (π : V → W) : ArcGraph V E W where
  src := G.src
  dst := G.dst
  weight e := G.weight e + π (G.src e) - π (G.dst e)

@[simp] theorem reweight_src [AddCommGroup W] (G : ArcGraph V E W) (π : V → W) (e : E) :
    (G.reweight π).src e = G.src e := rfl

@[simp] theorem reweight_dst [AddCommGroup W] (G : ArcGraph V E W) (π : V → W) (e : E) :
    (G.reweight π).dst e = G.dst e := rfl

@[simp] theorem reweight_weight [AddCommGroup W] (G : ArcGraph V E W) (π : V → W) (e : E) :
    (G.reweight π).weight e = G.weight e + π (G.src e) - π (G.dst e) := rfl

theorem isWalk_reweight_iff [AddCommGroup W] (G : ArcGraph V E W) (π : V → W) (p : E → Prop)
    {u v : V} : ∀ {arcs : List E}, (G.reweight π).IsWalk p u v arcs ↔ G.IsWalk p u v arcs
  | [] => Iff.rfl
  | _ :: _ => by simp only [IsWalk, reweight_src, reweight_dst, isWalk_reweight_iff]

/-- A potential `π` is feasible iff every active arc has nonnegative reweighted cost. -/
theorem isFeasiblePotential_iff_reweight_nonneg [AddCommGroup W] [PartialOrder W]
    [IsOrderedAddMonoid W] (G : ArcGraph V E W) (p : E → Prop) (π : V → W) :
    G.IsFeasiblePotential p π ↔ ∀ e, p e → 0 ≤ (G.reweight π).weight e := by
  refine forall₂_congr fun e _ => ?_
  simp only [reweight_weight, sub_nonneg, add_comm (G.weight e)]

/-- **Walk telescoping** ([CLRS2009], Lemma 25.1; [Johnson1977]): reweighting by `π` shifts the
weight of every walk from `u` to `v` by `π u - π v`. -/
theorem walkWeight_reweight [AddCommGroup W] {G : ArcGraph V E W} {p : E → Prop} (π : V → W) :
    ∀ {u v : V} {arcs : List E}, G.IsWalk p u v arcs →
      (G.reweight π).walkWeight arcs = G.walkWeight arcs + π u - π v
  | u, v, [], huv => by
    subst huv
    simp
  | u, v, a :: rest, ⟨hsrc, _, hrest⟩ => by
    have ih := walkWeight_reweight π hrest
    simp only [walkWeight_cons, reweight_weight, ih, hsrc]
    abel

/-- **Cycle weight invariance** ([CLRS2009], Lemma 25.1): reweighting by any potential `π` leaves
every closed walk's weight unchanged. -/
theorem walkWeight_reweight_cycle [AddCommGroup W] {G : ArcGraph V E W} {p : E → Prop}
    (π : V → W) {u : V} {arcs : List E} (h : G.IsWalk p u u arcs) :
    (G.reweight π).walkWeight arcs = G.walkWeight arcs := by
  rw [walkWeight_reweight π h, add_sub_cancel_right]

/-- **Shortest-path preservation** ([CLRS2009], Lemma 25.1): reweighting by `π` preserves the
weight ordering of all walks sharing endpoints `u` and `v`. -/
theorem walkWeight_reweight_le_iff [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
    {G : ArcGraph V E W} {p : E → Prop} (π : V → W) {u v : V} {arcs₁ arcs₂ : List E}
    (h₁ : G.IsWalk p u v arcs₁) (h₂ : G.IsWalk p u v arcs₂) :
    (G.reweight π).walkWeight arcs₁ ≤ (G.reweight π).walkWeight arcs₂ ↔
      G.walkWeight arcs₁ ≤ G.walkWeight arcs₂ := by
  rw [walkWeight_reweight π h₁, walkWeight_reweight π h₂, sub_le_sub_iff_right,
    add_le_add_iff_right]

/-- A feasible potential satisfies `π v ≤ π u + G.walkWeight arcs` along every walk from `u` to `v`.
-/
theorem le_add_walkWeight_of_isFeasiblePotential [AddCommMonoid W] [PartialOrder W]
    [IsOrderedAddMonoid W] {G : ArcGraph V E W} {p : E → Prop} {π : V → W}
    (hπ : G.IsFeasiblePotential p π) :
    ∀ {u v : V} {arcs : List E}, G.IsWalk p u v arcs → π v ≤ π u + G.walkWeight arcs
  | u, v, [], huv => by
    subst huv
    simp
  | u, v, a :: rest, ⟨hsrc, hpa, hrest⟩ => by
    have ih := le_add_walkWeight_of_isFeasiblePotential hπ hrest
    have ha := hπ a hpa
    rw [hsrc] at ha
    rw [walkWeight_cons, ← add_assoc]
    exact ih.trans (add_le_add ha le_rfl)

/-- **Weak potential–cycle duality:** if `G` admits a feasible potential, every closed walk has
nonnegative weight. -/
theorem nonneg_walkWeight_of_isFeasiblePotential [AddCommMonoid W] [PartialOrder W]
    [IsOrderedCancelAddMonoid W] {G : ArcGraph V E W} {p : E → Prop} {π : V → W}
    (hπ : G.IsFeasiblePotential p π) {u : V} {arcs : List E} (h : G.IsWalk p u u arcs) :
    0 ≤ G.walkWeight arcs :=
  (le_add_iff_nonneg_right (π u)).mp (le_add_walkWeight_of_isFeasiblePotential hπ h)

end Potentials

/-! ### Simple cycle extraction and cycle peeling -/

section CycleExtraction

variable {V E W : Type*} [DecidableEq V]

/-- Split `arcs` right after the first arc whose `dst` equals `target`. -/
@[expose] def splitAtDst (G : ArcGraph V E W) (target : V) : List E → List E × List E
  | [] => ([], [])
  | b :: rest =>
    if G.dst b = target then ([b], rest)
    else
      let p := G.splitAtDst target rest
      (b :: p.1, p.2)

private theorem splitAtDst_spec {G : ArcGraph V E W} {p : E → Prop} {target u₀ v : V} :
    ∀ {arcs : List E},
      G.IsWalk p u₀ v arcs → u₀ ≠ target → (arcs.map G.src ++ [v]).Nodup →
      target ∈ arcs.map G.src ++ [v] →
        let q := G.splitAtDst target arcs
        q.1 ≠ [] ∧ q.1 ++ q.2 = arcs ∧ G.IsWalk p u₀ target q.1 ∧
          G.IsWalk p target v q.2 ∧ target ∉ q.1.map G.src
  | [], huv, hne, _, hmem => by
    simp only [IsWalk, List.map_nil, List.nil_append, List.mem_singleton] at huv hmem
    exact absurd (huv.trans hmem.symm) hne
  | b :: rest, ⟨hsrc, hpb, hrest⟩, hne, hnodup, hmem => by
    simp only [splitAtDst]
    by_cases hbd : G.dst b = target
    · simp only [hbd, ↓reduceIte]
      refine ⟨List.cons_ne_nil b [], rfl, ⟨hsrc, hpb, hbd⟩, hbd ▸ hrest, ?_⟩
      simp [hsrc, Ne.symm hne]
    · simp only [hbd, ↓reduceIte]
      simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_cons, hsrc]
        at hnodup hmem
      have ih := splitAtDst_spec (G := G) (p := p) hrest hbd hnodup.2
        (hmem.resolve_left (Ne.symm hne))
      dsimp only at ih ⊢
      refine ⟨List.cons_ne_nil b _, congrArg (b :: ·) ih.2.1, ⟨hsrc, hpb, ih.2.2.1⟩,
        ih.2.2.2.1, ?_⟩
      simp [hsrc, Ne.symm hne, ih.2.2.2.2]

/-- Extract a simple directed cycle `(pre, cyc, post)` from an arc walk ending at `v`, scanning
right-to-left, or `none` when `arcs.map G.src ++ [v]` has no duplicate vertices. -/
@[expose] def extractSimpleCycleTo (G : ArcGraph V E W) (v : V) : List E → Option (CycleSplit E)
  | [] => none
  | a :: rest =>
    match G.extractSimpleCycleTo v rest with
    | some r => some ⟨a :: r.pre, r.cyc, r.post⟩
    | none =>
      if G.src a ∈ rest.map G.src ++ [v] then
        if G.src a = G.dst a then
          some ⟨[], [a], rest⟩
        else
          let (q1, q2) := G.splitAtDst (G.src a) rest
          some ⟨[], a :: q1, q2⟩
      else none

private theorem extractSimpleCycleTo_none {G : ArcGraph V E W} {p : E → Prop} {u v : V} :
    ∀ {arcs : List E},
      G.IsWalk p u v arcs → G.extractSimpleCycleTo v arcs = none →
        (arcs.map G.src ++ [v]).Nodup
  | [], _, _ => by simp
  | a :: rest, ⟨hsrc, _, hrest⟩, hres => by
    simp only [extractSimpleCycleTo] at hres
    cases hex : G.extractSimpleCycleTo v rest with
    | some r => rw [hex] at hres; cases hres
    | none =>
      rw [hex] at hres
      dsimp only at hres
      split_ifs at hres with hm
      · simpa [List.nodup_cons, hm] using extractSimpleCycleTo_none hrest hex

private theorem extractSimpleCycleTo_some {G : ArcGraph V E W} {p : E → Prop} {u v : V} :
    ∀ {arcs : List E} {r : CycleSplit E},
      G.IsWalk p u v arcs → G.extractSimpleCycleTo v arcs = some r →
        r.cyc ≠ [] ∧ r.pre ++ r.cyc ++ r.post = arcs ∧
          (∃ x, G.IsWalk p u x r.pre ∧ G.IsWalk p x x r.cyc ∧ (r.cyc.map G.src).Nodup) ∧
          G.IsWalk p u v (r.pre ++ r.post) ∧ (r.pre ++ r.post).length < arcs.length
  | [], r, _, hres => by simp [extractSimpleCycleTo] at hres
  | a :: rest, r, ⟨hsrc, hpa, hrest⟩, hres => by
    simp only [extractSimpleCycleTo] at hres
    cases hex : G.extractSimpleCycleTo v rest with
    | some r' =>
      rw [hex] at hres
      obtain ⟨rfl⟩ := Option.some.inj hres
      obtain ⟨hne', heq', ⟨x, hpre', hwx, hnd'⟩, hw', hlt'⟩ :=
        extractSimpleCycleTo_some hrest hex
      refine ⟨hne', by simp [← heq'], ⟨x, ⟨hsrc, hpa, hpre'⟩, hwx, hnd'⟩,
        ⟨hsrc, hpa, hw'⟩, by simpa using hlt'⟩
    | none =>
      rw [hex] at hres
      dsimp only at hres
      have hnd_rest : (rest.map G.src ++ [v]).Nodup := extractSimpleCycleTo_none hrest hex
      split_ifs at hres with hmem had
      · obtain ⟨rfl⟩ := Option.some.inj hres
        refine ⟨List.cons_ne_nil a [], rfl,
          ⟨G.src a, hsrc.symm, ⟨rfl, hpa, had.symm⟩, by simp⟩, ?_, by simp⟩
        rwa [List.nil_append, ← hsrc, had]
      · obtain ⟨rfl⟩ := Option.some.inj hres
        obtain ⟨hq_ne, hq_eq, hw_q1, hw_q2, hnotin⟩ :=
          splitAtDst_spec hrest (Ne.symm had) hnd_rest hmem
        rw [← hq_eq, List.map_append, List.append_assoc] at hnd_rest
        refine ⟨List.cons_ne_nil a _, by simp [hq_eq],
          ⟨G.src a, hsrc.symm, ⟨rfl, hpa, hw_q1⟩,
            List.nodup_cons.mpr ⟨hnotin, (List.nodup_append.mp hnd_rest).1⟩⟩,
          hsrc ▸ hw_q2, ?_⟩
        have hlen := congrArg List.length hq_eq
        have hpos := List.length_pos_iff_ne_nil.mpr hq_ne
        simp only [List.nil_append, List.length_cons, List.length_append] at hlen ⊢
        omega

/-- Structural-fuel helper for `peelNegCycle`. -/
@[expose] def peelNegCycleAux [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W) (v : V) :
    ℕ → List E → List E
  | 0, _ => []
  | fuel + 1, arcs =>
    match G.extractSimpleCycleTo v arcs with
    | none => []
    | some r =>
      if G.walkWeight r.cyc < 0 then r.cyc
      else G.peelNegCycleAux v fuel (r.pre ++ r.post)

/-- Peel simple cycles from `arcs` (ending at `v`) until returning the first negative-weight
simple cycle. -/
@[expose] def peelNegCycle [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W) (v : V)
    (arcs : List E) : List E :=
  G.peelNegCycleAux v arcs.length arcs

private theorem peelNegCycleAux_spec [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    (G : ArcGraph V E W) {p : E → Prop} {u v : V} {bound : W}
    (hbound : ∀ w arcs, G.IsWalk p w v arcs → (arcs.map G.src ++ [v]).Nodup →
      bound ≤ G.walkWeight arcs) :
    ∀ (fuel : ℕ) {arcs : List E},
      arcs.length ≤ fuel → G.IsWalk p u v arcs → G.walkWeight arcs < bound →
        let cyc := G.peelNegCycleAux v fuel arcs
        G.IsSimpleCycle p cyc ∧ G.walkWeight cyc < 0
  | 0, arcs, hlen, hw, hlt => by
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact absurd hlt (not_lt.mpr (hbound u [] hw (by simp)))
  | fuel + 1, arcs, hlen, hw, hlt => by
    unfold peelNegCycleAux
    cases h : G.extractSimpleCycleTo v arcs with
    | none =>
      dsimp only
      have hnd := extractSimpleCycleTo_none hw h
      exact absurd hlt (not_lt.mpr (hbound u arcs hw hnd))
    | some r =>
      dsimp only
      obtain ⟨hne, heq, ⟨x, _, hx, hnd⟩, hw', hlt_len⟩ := extractSimpleCycleTo_some hw h
      split_ifs with hneg
      · obtain ⟨c, cs, hcyc⟩ := List.exists_cons_of_ne_nil hne
        rw [hcyc] at hx hnd hneg ⊢
        exact ⟨⟨hx.1 ▸ hx, hnd⟩, hneg⟩
      · have hsplit_cost :
            G.walkWeight arcs = G.walkWeight r.cyc + G.walkWeight (r.pre ++ r.post) := by
          rw [← heq, walkWeight_append, walkWeight_append, walkWeight_append, add_assoc,
            add_left_comm (G.walkWeight r.pre), ← add_assoc]
        have hge : 0 ≤ G.walkWeight r.cyc := not_lt.mp hneg
        have hlt' : G.walkWeight (r.pre ++ r.post) < bound := by
          calc G.walkWeight (r.pre ++ r.post)
              ≤ G.walkWeight r.cyc + G.walkWeight (r.pre ++ r.post) := le_add_of_nonneg_left hge
            _ = G.walkWeight arcs := hsplit_cost.symm
            _ < bound := hlt
        exact peelNegCycleAux_spec G hbound fuel (by omega) hw' hlt'

private theorem peelNegCycle_spec [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    (G : ArcGraph V E W) {p : E → Prop} {u v : V} {bound : W}
    (hbound : ∀ w arcs, G.IsWalk p w v arcs → (arcs.map G.src ++ [v]).Nodup →
      bound ≤ G.walkWeight arcs)
    {arcs : List E} (hw : G.IsWalk p u v arcs) (hlt : G.walkWeight arcs < bound) :
    G.IsSimpleCycle p (G.peelNegCycle v arcs) ∧ G.walkWeight (G.peelNegCycle v arcs) < 0 :=
  peelNegCycleAux_spec G hbound arcs.length le_rfl hw hlt

omit [DecidableEq V] in
/-- **Cycle removal for arc walks.** If no negative-weight cycle is reachable from `u`, every walk
from `u` to `v` can be shortened to a walk with distinct visited vertices and no larger weight. -/
theorem exists_nodup_walk_le [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    {G : ArcGraph V E W} {p : E → Prop} {u v : V}
    (hneg : ∀ x pre cyc, G.IsWalk p u x pre → G.IsWalk p x x cyc → 0 ≤ G.walkWeight cyc)
    {arcs : List E} (hw : G.IsWalk p u v arcs) :
    ∃ arcs' : List E, G.IsWalk p u v arcs' ∧ (arcs'.map G.src ++ [v]).Nodup ∧
      G.walkWeight arcs' ≤ G.walkWeight arcs := by
  classical
  induction arcs using (_root_.measure List.length).wf.induction with
  | h arcs ih =>
    cases hex : G.extractSimpleCycleTo v arcs with
    | none => exact ⟨arcs, hw, extractSimpleCycleTo_none hw hex, le_rfl⟩
    | some r =>
      obtain ⟨_, heq, ⟨x, hpre, hcyc, _⟩, hw', hlt⟩ := extractSimpleCycleTo_some hw hex
      obtain ⟨arcs', hwa', hnd', hle'⟩ := ih (r.pre ++ r.post) hlt hw'
      have hge : 0 ≤ G.walkWeight r.cyc := hneg x r.pre r.cyc hpre hcyc
      have hsplit : G.walkWeight arcs = G.walkWeight r.cyc + G.walkWeight (r.pre ++ r.post) := by
        rw [← heq, walkWeight_append, walkWeight_append, walkWeight_append, add_assoc,
          add_left_comm (G.walkWeight r.pre), ← add_assoc]
      refine ⟨arcs', hwa', hnd', hle'.trans ?_⟩
      rw [hsplit]
      exact le_add_of_nonneg_left hge

end CycleExtraction

/-! ### Certifying Bellman–Ford and Gallai's potential / negative-cycle alternative -/

section CertifyingBellmanFord

variable {V E W : Type*} [DecidableEq V]

private theorem foldl_inv {α β : Type*} {P : β → Prop} {f : β → α → β} :
    ∀ (l : List α) {init : β}, P init → (∀ b, P b → ∀ a ∈ l, P (f b a)) →
      P (l.foldl f init)
  | [], _, hinit, _ => hinit
  | a :: rest, _, hinit, hf =>
    foldl_inv rest (hf _ hinit a List.mem_cons_self)
      fun b hb x hx => hf b hb x (List.mem_cons_of_mem a hx)

/-- Synchronous one-round Bellman–Ford relaxation storing `(bestWeight, arcTrail)` per vertex. -/
@[expose] def dpStep [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W) (arcs : List E)
    (prev : V → W × List E) (v : V) : W × List E :=
  arcs.foldl
    (fun best a =>
      if G.dst a = v ∧ (prev (G.src a)).1 + G.weight a < best.1 then
        ((prev (G.src a)).1 + G.weight a, (prev (G.src a)).2 ++ [a])
      else best)
    (prev v)

/-- `k`-round synchronous Bellman–Ford relaxation from `(0, [])` at every vertex. -/
@[expose] def dpRelax [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W) (arcs : List E)
    (k : ℕ) : V → W × List E :=
  (G.dpStep arcs)^[k] (fun _ => (0, []))

private def DpInv [AddCommMonoid W] (G : ArcGraph V E W) (p : E → Prop) (k : ℕ)
    (st : V → W × List E) : Prop :=
  ∀ v, (∃ u, G.IsWalk p u v (st v).2) ∧ G.walkWeight (st v).2 = (st v).1 ∧ (st v).2.length ≤ k

private theorem dpStep_preserves [AddCommMonoid W] [LinearOrder W] {G : ArcGraph V E W}
    {p : E → Prop} {arcs : List E} (harcs : ∀ a ∈ arcs, p a) {k : ℕ} {st : V → W × List E}
    (hst : DpInv G p k st) : DpInv G p (k + 1) (G.dpStep arcs st) := by
  intro v
  unfold dpStep
  refine foldl_inv (P := fun best : W × List E =>
      (∃ u, G.IsWalk p u v best.2) ∧ G.walkWeight best.2 = best.1 ∧ best.2.length ≤ k + 1)
    arcs ?_ ?_
  · obtain ⟨⟨u, hw⟩, hc, hl⟩ := hst v
    exact ⟨⟨u, hw⟩, hc, Nat.le_succ_of_le hl⟩
  · intro best ih a ha
    split_ifs with h
    · obtain ⟨hdst, _⟩ := h
      obtain ⟨⟨u, hw⟩, hc, _⟩ := hst (G.src a)
      refine ⟨⟨u, isWalk_split_append.mpr ⟨hw, harcs a ha, hdst⟩⟩, ?_, ?_⟩
      · simp [hc]
      · simp only [List.length_append, List.length_singleton]
        exact Nat.succ_le_succ (hst (G.src a)).2.2
    · exact ih

private theorem dpRelax_inv [AddCommMonoid W] [LinearOrder W] {G : ArcGraph V E W} {p : E → Prop}
    {arcs : List E} (harcs : ∀ a ∈ arcs, p a) (k : ℕ) :
    DpInv G p k (G.dpRelax arcs k) := by
  induction k with
  | zero => exact fun v => ⟨⟨v, by simp [dpRelax, IsWalk]⟩, rfl, le_rfl⟩
  | succ k ih =>
    rw [dpRelax, Function.iterate_succ_apply']
    exact dpStep_preserves harcs ih

private theorem dpStep_foldl_le_init [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W)
    (prev : V → W × List E) (v : V) (l : List E) (init : W × List E) :
    (l.foldl
      (fun best a =>
        if G.dst a = v ∧ (prev (G.src a)).1 + G.weight a < best.1 then
          ((prev (G.src a)).1 + G.weight a, (prev (G.src a)).2 ++ [a])
        else best)
      init).1 ≤ init.1 :=
  foldl_inv (P := fun best : W × List E => best.1 ≤ init.1) l le_rfl
    fun _ hb _ _ => by
      split_ifs with h
      · exact h.2.le.trans hb
      · exact hb

private theorem dpStep_foldl_le_of_mem [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W)
    (prev : V → W × List E) {v : V} {a : E} (ha_dst : G.dst a = v) :
    ∀ (l : List E) (init : W × List E), a ∈ l →
      (l.foldl
        (fun best b =>
          if G.dst b = v ∧ (prev (G.src b)).1 + G.weight b < best.1 then
            ((prev (G.src b)).1 + G.weight b, (prev (G.src b)).2 ++ [b])
          else best)
        init).1 ≤ (prev (G.src a)).1 + G.weight a
  | [], _, ha => by simp at ha
  | b :: bs, init, ha => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · refine (dpStep_foldl_le_init G prev v bs _).trans ?_
      split_ifs with h
      · exact le_rfl
      · exact not_lt.mp fun hc => h ⟨ha_dst, hc⟩
    · exact dpStep_foldl_le_of_mem G prev ha_dst bs _ ha'

private theorem dpRelax_le_walkWeight [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    {G : ArcGraph V E W} {p : E → Prop} {arcs : List E}
    (hall : ∀ a, p a → a ∈ arcs) :
    ∀ (k : ℕ) {u v : V} (l : List E),
      G.IsWalk p u v l → l.length ≤ k → (G.dpRelax arcs k v).1 ≤ G.walkWeight l
  | 0, _, _, l, _, hlen => by
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    rfl
  | k + 1, u, v, l, hw, hlen => by
    rcases List.eq_nil_or_concat l with rfl | ⟨l₀, a, rfl⟩
    · have hk : ∀ m, (G.dpRelax arcs m v).1 ≤ 0 := fun m => by
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [dpRelax, Function.iterate_succ_apply']
          exact (dpStep_foldl_le_init G (G.dpRelax arcs m) v arcs (G.dpRelax arcs m v)).trans ihm
      exact hk (k + 1)
    · rw [List.concat_eq_append] at hw hlen ⊢
      obtain ⟨hw₀, ha_pos, ha_dst⟩ := isWalk_split_append.mp hw
      have hl₀ : l₀.length ≤ k := by simpa using hlen
      have ih := dpRelax_le_walkWeight hall k l₀ hw₀ hl₀
      have hstep : (G.dpRelax arcs (k + 1) v).1 ≤ (G.dpRelax arcs k (G.src a)).1 + G.weight a := by
        rw [dpRelax, Function.iterate_succ_apply']
        exact dpStep_foldl_le_of_mem G (G.dpRelax arcs k) ha_dst arcs _ (hall a ha_pos)
      rw [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero]
      exact hstep.trans (add_le_add ih le_rfl)

/-- **Certifying Bellman–Ford / Gallai solver:** run `|vs| - 1` synchronous relaxation rounds from
`(0, [])` at every vertex and return either an explicit negative-weight simple directed cycle
(`Sum.inl cyc`) or a feasible vertex potential (`Sum.inr π`). -/
@[expose] def findNegCycleOrPotential [AddCommMonoid W] [LinearOrder W] (G : ArcGraph V E W)
    (vs : List V) (arcs : List E) : List E ⊕ (V → W) :=
  let d := G.dpRelax arcs (vs.length - 1)
  match arcs.find? fun a => decide ((d (G.src a)).1 + G.weight a < (d (G.dst a)).1) with
  | none => Sum.inr fun v => (d v).1
  | some a => Sum.inl (G.peelNegCycle (G.dst a) ((d (G.src a)).2 ++ [a]))

/-- **Correctness of certifying Bellman–Ford / Gallai solver:** given a vertex enumeration `vs`
covering `V` and an arc list `arcs` matching `p`, `findNegCycleOrPotential` returns either a
negative simple directed cycle or a feasible vertex potential. -/
theorem findNegCycleOrPotential_spec [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    {G : ArcGraph V E W} {p : E → Prop} {vs : List V} {arcs : List E}
    (hvs : ∀ v, v ∈ vs) (harcs : ∀ a ∈ arcs, p a) (hall : ∀ a, p a → a ∈ arcs) :
    match G.findNegCycleOrPotential vs arcs with
    | Sum.inl cyc => G.IsSimpleCycle p cyc ∧ G.walkWeight cyc < 0
    | Sum.inr π => G.IsFeasiblePotential p π := by
  dsimp only [findNegCycleOrPotential]
  set d := G.dpRelax arcs (vs.length - 1)
  cases hfind : arcs.find? (fun a => decide ((d (G.src a)).1 + G.weight a < (d (G.dst a)).1)) with
  | none =>
    intro e he
    have hnone := List.find?_eq_none.mp hfind e (hall e he)
    exact not_lt.mp (by simpa only [decide_eq_true_eq] using hnone)
  | some a =>
    have ha_lt : (d (G.src a)).1 + G.weight a < (d (G.dst a)).1 := by
      simpa only [decide_eq_true_eq] using List.find?_some hfind
    obtain ⟨⟨u, hw_src⟩, hcost_src, _⟩ := dpRelax_inv (G := G) harcs (vs.length - 1) (G.src a)
    have htrail : G.IsWalk p u (G.dst a) ((d (G.src a)).2 ++ [a]) :=
      isWalk_split_append.mpr ⟨hw_src, harcs a (List.mem_of_find?_eq_some hfind), rfl⟩
    have htrail_cost : G.walkWeight ((d (G.src a)).2 ++ [a]) < (d (G.dst a)).1 := by
      rwa [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero, hcost_src]
    have hbound : ∀ w q, G.IsWalk p w (G.dst a) q → (q.map G.src ++ [G.dst a]).Nodup →
        (d (G.dst a)).1 ≤ G.walkWeight q := fun w q hwq hnd => by
      have hq_len := (hnd.subperm fun x _ => hvs x).length_le
      simp only [List.length_append, List.length_map, List.length_singleton] at hq_len
      exact dpRelax_le_walkWeight hall (vs.length - 1) q hwq (by omega)
    exact peelNegCycle_spec G hbound htrail htrail_cost

/-- **Johnson's non-negative reweighting from certifying Bellman–Ford:** whenever
`findNegCycleOrPotential` returns a potential `Sum.inr π`, every active arc has nonnegative
reweighted cost `0 ≤ (G.reweight π).weight e`. -/
theorem reweight_nonneg_of_findNegCycleOrPotential_eq_inr [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] {G : ArcGraph V E W} {p : E → Prop} {vs : List V} {arcs : List E}
    (hvs : ∀ v, v ∈ vs) (harcs : ∀ a ∈ arcs, p a) (hall : ∀ a, p a → a ∈ arcs) {π : V → W}
    (h : G.findNegCycleOrPotential vs arcs = Sum.inr π) :
    ∀ e, p e → 0 ≤ (G.reweight π).weight e := by
  have hspec := findNegCycleOrPotential_spec (G := G) hvs harcs hall
  rw [h] at hspec
  exact (isFeasiblePotential_iff_reweight_nonneg G p π).mp hspec

omit [DecidableEq V] in
/-- **Gallai's potential / negative-cycle alternative** ([Gallai1958], [Schrijver2003]): a finite
weighted digraph admits a feasible vertex potential if and only if it contains no negative-weight
simple directed cycle. -/
theorem exists_isFeasiblePotential_iff_not_exists_negSimpleCycle [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] {G : ArcGraph V E W} {p : E → Prop} {vs : List V} {arcs : List E}
    (hvs : ∀ v, v ∈ vs) (harcs : ∀ a ∈ arcs, p a) (hall : ∀ a, p a → a ∈ arcs) :
    (∃ π : V → W, G.IsFeasiblePotential p π) ↔
      ¬ ∃ cyc : List E, G.IsSimpleCycle p cyc ∧ G.walkWeight cyc < 0 := by
  classical
  constructor
  · rintro ⟨π, hπ⟩ ⟨cyc, hcyc, hlt⟩
    cases cyc with
    | nil => exact hcyc.elim
    | cons a rest =>
      exact (nonneg_walkWeight_of_isFeasiblePotential hπ hcyc.1).not_gt hlt
  · intro hno
    have hspec := findNegCycleOrPotential_spec (G := G) hvs harcs hall
    rcases hfind : G.findNegCycleOrPotential vs arcs with cyc | π <;> rw [hfind] at hspec
    · exact absurd ⟨cyc, hspec⟩ hno
    · exact ⟨π, hspec⟩

omit [DecidableEq V] in
/-- **Gallai's alternative (closed-walk form):** a finite weighted digraph admits a feasible vertex
potential if and only if it contains no negative-weight closed walk. -/
theorem exists_isFeasiblePotential_iff_not_exists_negClosedWalk [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] {G : ArcGraph V E W} {p : E → Prop} {vs : List V} {arcs : List E}
    (hvs : ∀ v, v ∈ vs) (harcs : ∀ a ∈ arcs, p a) (hall : ∀ a, p a → a ∈ arcs) :
    (∃ π : V → W, G.IsFeasiblePotential p π) ↔
      ¬ ∃ (u : V) (w : List E), G.IsWalk p u u w ∧ G.walkWeight w < 0 := by
  constructor
  · rintro ⟨π, hπ⟩ ⟨u, w, hw, hlt⟩
    exact (nonneg_walkWeight_of_isFeasiblePotential hπ hw).not_gt hlt
  · intro hno
    refine (exists_isFeasiblePotential_iff_not_exists_negSimpleCycle (G := G) hvs harcs hall).mpr ?_
    rintro ⟨cyc, hcyc, hlt⟩
    cases cyc with
    | nil => exact hcyc.elim
    | cons a rest => exact hno ⟨G.src a, a :: rest, hcyc.1, hlt⟩

end CertifyingBellmanFord

end ArcGraph

end Cslib.Algorithms.ShortestPaths
