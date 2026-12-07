/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OracleProtocol
public import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.BussKernel
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic OR-packing and sparsification lower bounds for Vertex Cover

This module constructs a polynomial-time quadratic OR-packing from `IndependentSet` into
`IndependentSet` and `VertexCover`, and establishes conditional quadratic lower bounds and matching
upper bounds for sparsification, compression, kernelization, and oracle communication protocols
([Dell and van Melkebeek, Section 1.2, Theorem 2][DellVanMelkebeek2014], via polynomial
equivalence relations as in [Bodlaender, Jansen, and Kratsch][BodlaenderJansenKratsch2014] and the
bounded-communication collapse to `coNP ⊆ NP/poly` and `PH = Σ₃` from
`CslibFrontier.Computability.Complexity.Parameterized.OracleProtocol`, building on
[Fortnow and Santhanam][FortnowSanthanam2011] and [Yap][Yap1983]).

## Construction

Whereas [Dell and van Melkebeek, Section 3.1, Lemma 3][DellVanMelkebeek2014] pack `OR(3-SAT)` into
`d`-uniform hypergraph vertex cover for all `d ≥ 2`, for ordinary graphs (`d = 2`) we pack
`IndependentSet` directly into `IndependentSet` and compose with `IndependentSet.toVertexCover`:

Two `IndependentSet` instances are related by `Cslib.Complexity.indepSetEquiv` when they have the
same number `m` of distinct declared vertices and the same capped target `q = min (m + 1) target`
(`Cslib.Complexity.isPolyEquivalence_indepSetEquiv`). Given `L` pairwise equivalent instances with
`1 ≤ q ≤ m` and `r = ceilRoot 2 L` (the least integer with `L ≤ r ^ 2`), `packIndependentSet`
constructs a graph on `2 * q * r * m` vertices partitioned into `2 * q` cliques `L_0, …, L_{q-1}`
and `R_0, …, R_{q-1}` of size `r * m`:

* Vertices of `L_a` are indexed by `(i, u) ∈ Fin r × Fin m`; non-edges across distinct `L_a, L_{a'}`
  enforce a shared row `i` and distinct vertices `u_a ≠ u_{a'}`.
* Vertices of `R_b` are indexed by `(j, v) ∈ Fin r × Fin m`; non-edges across distinct `R_b, R_{b'}`
  enforce a shared column `j`.
* Between `L_a` and `R_a`, non-edges enforce `u_a = v_a`.
* Between `L_a` and `R_b` (`a ≠ b`), edges copy the adjacency relation of grid instance `(i, j)`,
  forcing `{u_0, …, u_{q-1}}` to be an independent set in instance `(i, j)`.

Applying `IndependentSet.toVertexCover` yields `packVertexCover` on `2 * q * r * m` vertices with
cover target `2 * q * r * m - 2 * q`, bounding both `|V|` and `k` by `O(r * (n + 1) ^ 2)`.

## Main definitions

* `Cslib.Complexity.ceilRoot`: least `r ≤ L` with `L ≤ r ^ d`, polynomial-time in unary.
* `Cslib.Complexity.indepSetCap`, `Cslib.Complexity.indepSetEquivKey`,
  `Cslib.Complexity.indepSetEquiv`: polynomial equivalence relation equating `|V|` and capped
  target.
* `Cslib.Complexity.packIndependentSet`, `Cslib.Complexity.packVertexCover`: polynomial-time
  quadratic OR-packing into `IndependentSet` and `VertexCover`.
* `Cslib.Complexity.vertexCoverMatrixCode`: adjacency-matrix bit-string encoding of length
  `|V| ^ 2 + |V| + 3`.

## Main results

* `Cslib.Complexity.packIndependentSet_mem_iff`, `Cslib.Complexity.packVertexCover_mem_iff`,
  `Cslib.Complexity.computableInPolyTime_packIndependentSet`,
  `Cslib.Complexity.computableInPolyTime_packVertexCover`: exact OR-packing correctness and
  polynomial-time computability.
* `Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_vertices`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expCompression_VertexCover_vertices`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expKernel_VertexCover_vertices`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expCompression_VertexCover_param`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expKernel_VertexCover_param`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_IndependentSet_vertices`: for every
  real `e < 2`, any `O(|V| ^ e)` or `O(k ^ e)` oracle communication protocol, compression, or
  kernelization collapses `coNP ⊆ NP/poly` (and `PH = Σ₃` via
  `Cslib.Complexity.PH_eq_SigmaP_three_of_expOracleProtocol_VertexCover_vertices` and
  `Cslib.Complexity.PH_eq_SigmaP_three_of_expOracleProtocol_VertexCover_param`).
* `Cslib.Complexity.VertexCover_hasExpCompression_two`,
  `Cslib.Complexity.VertexCover_hasExpOracleProtocol_two`,
  `Cslib.Complexity.VertexCover_hasExpKernel_six`: tight `O(|V| ^ 2)` compression and oracle
  protocol upper bounds (sharpness at `e = 2`) plus concrete `O(k ^ 6)` Buss kernel witness.

## References

* [H. L. Bodlaender, B. M. P. Jansen, and S. Kratsch, *Kernelization lower bounds by
  cross-composition*][BodlaenderJansenKratsch2014]
* [H. Dell and D. van Melkebeek, *Satisfiability allows no nontrivial sparsification unless the
  polynomial-time hierarchy collapses*][DellVanMelkebeek2014]
* [L. Fortnow and R. Santhanam, *Infeasibility of instance compression and succinct PCPs for
  NP*][FortnowSanthanam2011]
* [C. K. Yap, *Some consequences of non-uniform conditions on uniform classes*][Yap1983]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Ceiling `d`-th root in unary -/

/-- The smallest natural number `r ≤ L` with `L ≤ r ^ d` (defaulting to `L`). -/
@[expose] def ceilRoot (d L : ℕ) : ℕ :=
  ((List.range (L + 1)).find? fun r => decide (L ≤ r ^ d)).getD L

/-- Computing `ceilRoot d` in unary is polynomial-time for any fixed degree `d`. -/
@[fun_prop]
theorem computableInPolyTime_ceilRoot (d : ℕ) :
    ComputableInPolyTime (ceilRoot d) encUnary encUnary := by
  unfold ceilRoot
  have hrange : ComputableInPolyTime (fun L : ℕ => List.range (L + 1)) encUnary
      (encList encUnary) :=
    range.comp (unary_add.comp (id'.prod (const 1)))
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2 ^ d))
      (encProd encUnary encUnary) encBool :=
    unary_le' (fst _ _) ((unary_pow d).comp (snd _ _))
  exact optionGetDWithInput (findWithInput hrange htest) id'

theorem ceilRoot_le (d L : ℕ) : ceilRoot d L ≤ L := by
  unfold ceilRoot
  cases h : (List.range (L + 1)).find? fun r => decide (L ≤ r ^ d) with
  | none => exact le_rfl
  | some r =>
    have hmem := List.mem_of_find?_eq_some h
    rw [List.mem_range] at hmem
    simp only [Option.getD_some]
    omega

theorem le_ceilRoot_pow {d L : ℕ} (hd : 1 ≤ d) : L ≤ (ceilRoot d L) ^ d := by
  unfold ceilRoot
  cases h : (List.range (L + 1)).find? fun r => decide (L ≤ r ^ d) with
  | none =>
    simp only [Option.getD_none]
    exact Nat.le_self_pow (by omega) L
  | some r =>
    have hsat := List.find?_some h
    simpa only [Option.getD_some, decide_eq_true_eq] using hsat

theorem ceilRoot_pos {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) : 1 ≤ ceilRoot d L := by
  by_contra h0
  have heq : ceilRoot d L = 0 := by omega
  have hle := le_ceilRoot_pow (d := d) (L := L) hd
  rw [heq, zero_pow (by omega)] at hle
  omega

/-- Splitting `List.range n` around an element `u < n`. -/
private theorem range_split {n u : ℕ} (hu : u < n) :
    List.range n = List.range u ++ u :: (List.range (n - (u + 1))).map (· + (u + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : u = n
    · subst h
      simp [List.range_succ]
    · have hu' : u < n := by omega
      have hsub : n + 1 - (u + 1) = (n - (u + 1)) + 1 := by omega
      rw [List.range_succ, ih hu', hsub, List.range_succ, List.map_append, List.map_singleton]
      simp only [List.append_assoc, List.cons_append]
      congr 2
      have : n - (u + 1) + (u + 1) = n := by omega
      rw [this]

theorem ceilRoot_pow_eq {d s : ℕ} (hd : 1 ≤ d) : ceilRoot d (s ^ d) = s := by
  unfold ceilRoot
  have hs_le : s ≤ s ^ d := Nat.le_self_pow (by omega) s
  have hfind : ((List.range (s ^ d + 1)).find? fun r => decide (s ^ d ≤ r ^ d)) = some s := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simp, List.range s, (List.range (s ^ d + 1 - (s + 1))).map (· + (s + 1)),
      range_split (Nat.lt_succ_of_le hs_le), fun r hr => ?_⟩
    rw [List.mem_range] at hr
    have hlt := Nat.pow_lt_pow_left hr (by omega : d ≠ 0)
    simp [hlt]
  rw [hfind]
  rfl

/-! ### Polynomial equivalence relation and indexed characterization of `IndependentSet` -/

/-- Capped target `min (|V| + 1) m` of an `IndependentSet` instance, in unary. -/
@[expose] def indepSetCap (x : IndependentSetInstance) : ℕ :=
  min (x.graph.distinctVertices.length + 1) x.m

@[fun_prop]
theorem computableInPolyTime_indepSetCap :
    ComputableInPolyTime indepSetCap encIndependentSetInstance encUnary := by
  unfold indepSetCap
  exact binary_min_unary'
    (unary_add.comp (((length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))).prod (const 1)))
    (by fun_prop)

/-- Polynomial-time unary key encoding `(distinctVertices.length, indepSetCap x)` injectively. -/
@[expose] def indepSetEquivKey (x : IndependentSetInstance) : ℕ :=
  x.graph.distinctVertices.length * (x.graph.distinctVertices.length + 2) + indepSetCap x

@[fun_prop]
theorem computableInPolyTime_indepSetEquivKey :
    ComputableInPolyTime indepSetEquivKey encIndependentSetInstance encUnary := by
  unfold indepSetEquivKey
  have hn : ComputableInPolyTime
      (fun x : IndependentSetInstance => x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  exact unary_add.comp
    ((unary_mul.comp (hn.prod (unary_add.comp (hn.prod (const 2))))).prod
      computableInPolyTime_indepSetCap)

/-- Equivalence relation on `IndependentSet` instances equating vertex count and capped target. -/
@[expose] def indepSetEquiv (p : IndependentSetInstance × IndependentSetInstance) : Bool :=
  decide (indepSetEquivKey p.1 = indepSetEquivKey p.2)

theorem isPolyEquivalence_indepSetEquiv :
    IsPolyEquivalence encIndependentSetInstance indepSetEquiv :=
  IsPolyEquivalence.of_key computableInPolyTime_indepSetEquivKey

theorem indepSetEquiv_eq_true_iff {x y : IndependentSetInstance} :
    indepSetEquiv (x, y) = true ↔
      x.graph.distinctVertices.length = y.graph.distinctVertices.length ∧
        indepSetCap x = indepSetCap y := by
  simp only [indepSetEquiv, decide_eq_true_eq]
  unfold indepSetEquivKey
  constructor
  · intro h
    have hx : indepSetCap x ≤ x.graph.distinctVertices.length + 1 := Nat.min_le_left _ _
    have hy : indepSetCap y ≤ y.graph.distinctVertices.length + 1 := Nat.min_le_left _ _
    set m₁ := x.graph.distinctVertices.length
    set m₂ := y.graph.distinctVertices.length
    have hm : m₁ = m₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : m₁ + 1 ≤ m₂ := hlt
        nlinarith
      · have : m₂ + 1 ≤ m₁ := hgt
        nlinarith
    exact ⟨hm, by rw [hm] at h; omega⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- **Indexed characterization of `IndependentSet`.** An instance `(G, q)` is in `IndependentSet`
iff there is an injective map `f : Fin q → ℕ` into `Fin |V|` whose chosen distinct vertices are
pairwise non-adjacent under `G.adjBool`. -/
theorem mem_IndependentSet_iff_exists_fin (x : IndependentSetInstance) :
    x ∈ IndependentSet ↔
      ∃ f : Fin x.m → ℕ, (∀ a, f a < x.graph.distinctVertices.length) ∧ Function.Injective f ∧
        ∀ a b, a ≠ b →
          x.graph.adjBool
            (x.graph.distinctVertices.getD (f a) 0)
            (x.graph.distinctVertices.getD (f b) 0) = false := by
  classical
  rw [IndependentSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hInd, hCard⟩
    let e : Fin x.m ≃ S := (Fintype.equivFinOfCardEq (by simp [hCard])).symm
    let f : Fin x.m → ℕ := fun a => (x.graph.vertexEquiv.symm (e a).val).val
    refine ⟨f, fun a => (x.graph.vertexEquiv.symm (e a).val).isLt, fun a b hab => ?_,
      fun a b hab => ?_⟩
    · have hfin : x.graph.vertexEquiv.symm (e a).val = x.graph.vertexEquiv.symm (e b).val :=
        Fin.ext hab
      exact e.injective (Subtype.ext (x.graph.vertexEquiv.symm.injective hfin))
    · have hget (c : Fin x.m) :
          x.graph.distinctVertices.getD (f c) 0 = ((e c).val : ℕ) := by
        have := x.graph.vertexEquiv_apply (x.graph.vertexEquiv.symm (e c).val)
        simpa [f] using this.symm
      rw [hget a, hget b, Graph.adjBool_eq_false_iff]
      have hne : (e a).val ≠ (e b).val := fun h => hab (e.injective (Subtype.ext h))
      exact hInd (e a).property (e b).property hne
  · rintro ⟨f, hflt, hfinj, hnonadj⟩
    let g : Fin x.m → {v // v ∈ x.graph.vertices} := fun a => x.graph.vertexEquiv ⟨f a, hflt a⟩
    have hginj : Function.Injective g := fun a b hab => by
      have := x.graph.vertexEquiv.injective hab
      exact hfinj (congrArg Fin.val this)
    refine ⟨Finset.univ.image g, ?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      have hab : a ≠ b := fun h => huv (by rw [h])
      have hna := hnonadj a b hab
      rw [Graph.adjBool_eq_false_iff] at hna
      have hga : (g a : ℕ) = x.graph.distinctVertices.getD (f a) 0 :=
        x.graph.vertexEquiv_apply ⟨f a, hflt a⟩
      have hgb : (g b : ℕ) = x.graph.distinctVertices.getD (f b) 0 :=
        x.graph.vertexEquiv_apply ⟨f b, hflt b⟩
      simpa only [Graph.induced_adj, hga, hgb] using hna
    · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]

/-! ### Quadratic OR-packing into `IndependentSet` and `VertexCover` -/

namespace QuadraticPack

/-- Left vertex identifier `(a, i, u) ∈ [0, q) × [0, r) × [0, m)`. -/
@[expose] def leftV (r m a i u : ℕ) : ℕ := (a * r + i) * m + u

/-- Right vertex identifier `(b, j, v) ∈ [0, q) × [0, r) × [0, m)`. -/
@[expose] def rightV (q r m b j v : ℕ) : ℕ := q * r * m + (b * r + j) * m + v

private theorem leftV_lt {q r m a i u : ℕ} (ha : a < q) (hi : i < r) (hu : u < m) :
    leftV r m a i u < q * r * m := by
  unfold leftV
  have h1 : a * r + i + 1 ≤ q * r := by nlinarith
  have h2 : (a * r + i) * m + u < (a * r + i + 1) * m := by nlinarith
  have h3 : (a * r + i + 1) * m ≤ q * r * m := Nat.mul_le_mul_right m h1
  omega

private theorem rightV_ge (q r m b j v : ℕ) : q * r * m ≤ rightV q r m b j v := by
  unfold rightV; omega

private theorem rightV_lt {q r m b j v : ℕ} (hb : b < q) (hj : j < r) (hv : v < m) :
    rightV q r m b j v < 2 * (q * r * m) := by
  unfold rightV
  have h := leftV_lt hb hj hv
  unfold leftV at h
  omega

private theorem leftV_inj {r m a₁ i₁ u₁ a₂ i₂ u₂ : ℕ}
    (hi₁ : i₁ < r) (hu₁ : u₁ < m) (hi₂ : i₂ < r) (hu₂ : u₂ < m)
    (h : leftV r m a₁ i₁ u₁ = leftV r m a₂ i₂ u₂) :
    a₁ = a₂ ∧ i₁ = i₂ ∧ u₁ = u₂ := by
  unfold leftV at h
  have hpair : a₁ * r + i₁ = a₂ * r + i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hu : u₁ = u₂ := by rw [hpair] at h; omega
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hi : i₁ = i₂ := by rw [ha] at hpair; omega
  exact ⟨ha, hi, hu⟩

private theorem rightV_inj {q r m b₁ j₁ v₁ b₂ j₂ v₂ : ℕ}
    (hj₁ : j₁ < r) (hv₁ : v₁ < m) (hj₂ : j₂ < r) (hv₂ : v₂ < m)
    (h : rightV q r m b₁ j₁ v₁ = rightV q r m b₂ j₂ v₂) :
    b₁ = b₂ ∧ j₁ = j₂ ∧ v₁ = v₂ := by
  unfold rightV at h
  exact leftV_inj hj₁ hv₁ hj₂ hv₂ (by unfold leftV; omega)

/-- Enumerate all triples `(a, (i, u))` with `a < q`, `i < r`, `u < m`. -/
@[expose] def triples (q r m : ℕ) : List (ℕ × (ℕ × ℕ)) :=
  (List.range q).flatMap fun a =>
    (List.range r).flatMap fun i =>
      (List.range m).map fun u => (a, (i, u))

private theorem mem_triples_iff {q r m a i u : ℕ} :
    (a, (i, u)) ∈ triples q r m ↔ a < q ∧ i < r ∧ u < m := by
  simp only [triples, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a', ha', i', hi', u', hu', h⟩
    obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ i' = i ∧ u' = u := by simpa using h
    exact ⟨ha', hi', hu'⟩
  · rintro ⟨ha, hi, hu⟩
    exact ⟨a, ha, i, hi, u, hu, rfl⟩

/-- Edges among left vertices enforcing a single choice per clique, common row `i`, and distinct
vertices `u`. -/
@[expose] def leftEdges (q r m : ℕ) : List (ℕ × ℕ) :=
  (triples q r m).flatMap fun ⟨a₁, i₁, u₁⟩ =>
    ((triples q r m).filter fun ⟨a₂, i₂, u₂⟩ =>
      decide (a₁ = a₂) || decide (i₁ ≠ i₂) || decide (u₁ = u₂)).map fun ⟨a₂, i₂, u₂⟩ =>
      (leftV r m a₁ i₁ u₁, leftV r m a₂ i₂ u₂)

/-- Edges among right vertices enforcing a single choice per clique and common column `j`. -/
@[expose] def rightEdges (q r m : ℕ) : List (ℕ × ℕ) :=
  (triples q r m).flatMap fun ⟨b₁, j₁, v₁⟩ =>
    ((triples q r m).filter fun ⟨b₂, j₂, _⟩ =>
      decide (b₁ = b₂) || decide (j₁ ≠ j₂)).map fun ⟨b₂, j₂, v₂⟩ =>
      (rightV q r m b₁ j₁ v₁, rightV q r m b₂ j₂ v₂)

/-- Cross edges between left and right vertices enforcing `u_a = v_a` on matching slots and
non-adjacency in grid instance `(i, j)` across distinct slots. -/
@[expose] def crossEdges (l : List IndependentSetInstance) (q r m : ℕ) : List (ℕ × ℕ) :=
  let x₀ := l.headD default
  (triples q r m).flatMap fun ⟨a, i, u⟩ =>
    ((triples q r m).filter fun ⟨b, j, v⟩ =>
      if decide (a = b) then decide (u ≠ v)
      else
        let x := l.getD (i * r + j) x₀
        x.graph.adjBool
          (x.graph.distinctVertices.getD u 0)
          (x.graph.distinctVertices.getD v 0)).map fun ⟨b, j, v⟩ =>
      (leftV r m a i u, rightV q r m b j v)

/-- The packed `IndependentSet` graph for `l` with parameters `(q, r, m)`. -/
@[expose] def packedGraph (l : List IndependentSetInstance) (q r m : ℕ) : Graph :=
  ⟨List.range (2 * (q * r * m)), leftEdges q r m ++ rightEdges q r m ++ crossEdges l q r m⟩

private theorem mem_leftEdges_iff {q r m : ℕ} {e : ℕ × ℕ} :
    e ∈ leftEdges q r m ↔
      ∃ a₁ i₁ u₁ a₂ i₂ u₂, a₁ < q ∧ i₁ < r ∧ u₁ < m ∧ a₂ < q ∧ i₂ < r ∧ u₂ < m ∧
        (a₁ = a₂ ∨ i₁ ≠ i₂ ∨ u₁ = u₂) ∧
        e = (leftV r m a₁ i₁ u₁, leftV r m a₂ i₂ u₂) := by
  simp only [leftEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.or_eq_true,
    decide_eq_true_eq, Prod.exists, mem_triples_iff]
  constructor
  · rintro ⟨a₁, i₁, u₁, ⟨ha₁, hi₁, hu₁⟩, a₂, i₂, u₂, ⟨⟨ha₂, hi₂, hu₂⟩, hcond⟩, rfl⟩
    exact ⟨a₁, i₁, u₁, a₂, i₂, u₂, ha₁, hi₁, hu₁, ha₂, hi₂, hu₂, by tauto, rfl⟩
  · rintro ⟨a₁, i₁, u₁, a₂, i₂, u₂, ha₁, hi₁, hu₁, ha₂, hi₂, hu₂, hcond, rfl⟩
    exact ⟨a₁, i₁, u₁, ⟨ha₁, hi₁, hu₁⟩, a₂, i₂, u₂, ⟨⟨ha₂, hi₂, hu₂⟩, by tauto⟩, rfl⟩

private theorem mem_rightEdges_iff {q r m : ℕ} {e : ℕ × ℕ} :
    e ∈ rightEdges q r m ↔
      ∃ b₁ j₁ v₁ b₂ j₂ v₂, b₁ < q ∧ j₁ < r ∧ v₁ < m ∧ b₂ < q ∧ j₂ < r ∧ v₂ < m ∧
        (b₁ = b₂ ∨ j₁ ≠ j₂) ∧
        e = (rightV q r m b₁ j₁ v₁, rightV q r m b₂ j₂ v₂) := by
  simp only [rightEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.or_eq_true,
    decide_eq_true_eq, Prod.exists, mem_triples_iff]
  constructor
  · rintro ⟨b₁, j₁, v₁, ⟨hb₁, hj₁, hv₁⟩, b₂, j₂, v₂, ⟨⟨hb₂, hj₂, hv₂⟩, hcond⟩, rfl⟩
    exact ⟨b₁, j₁, v₁, b₂, j₂, v₂, hb₁, hj₁, hv₁, hb₂, hj₂, hv₂, hcond, rfl⟩
  · rintro ⟨b₁, j₁, v₁, b₂, j₂, v₂, hb₁, hj₁, hv₁, hb₂, hj₂, hv₂, hcond, rfl⟩
    exact ⟨b₁, j₁, v₁, ⟨hb₁, hj₁, hv₁⟩, b₂, j₂, v₂, ⟨⟨hb₂, hj₂, hv₂⟩, hcond⟩, rfl⟩

private theorem mem_crossEdges_iff {l : List IndependentSetInstance} {q r m : ℕ} {e : ℕ × ℕ} :
    e ∈ crossEdges l q r m ↔
      ∃ a i u b j v, a < q ∧ i < r ∧ u < m ∧ b < q ∧ j < r ∧ v < m ∧
        (if a = b then u ≠ v
         else
           let x := l.getD (i * r + j) (l.headD default)
           x.graph.adjBool
             (x.graph.distinctVertices.getD u 0)
             (x.graph.distinctVertices.getD v 0) = true) ∧
        e = (leftV r m a i u, rightV q r m b j v) := by
  simp only [crossEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists,
    mem_triples_iff]
  constructor
  · rintro ⟨a, i, u, ⟨ha, hi, hu⟩, b, j, v, ⟨⟨hb, hj, hv⟩, hcond⟩, rfl⟩
    refine ⟨a, i, u, b, j, v, ha, hi, hu, hb, hj, hv, ?_, rfl⟩
    by_cases hab : a = b
    · simp only [hab, decide_true, ↓reduceIte, decide_eq_true_eq] at hcond ⊢
      exact hcond
    · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
      exact hcond
  · rintro ⟨a, i, u, b, j, v, ha, hi, hu, hb, hj, hv, hcond, rfl⟩
    refine ⟨a, i, u, ⟨ha, hi, hu⟩, b, j, v, ⟨⟨hb, hj, hv⟩, ?_⟩, rfl⟩
    by_cases hab : a = b
    · simp only [hab, decide_true, ↓reduceIte, decide_eq_true_eq] at hcond ⊢
      exact hcond
    · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
      exact hcond

private theorem leftEdges_lt {q r m u v : ℕ} (h : (u, v) ∈ leftEdges q r m) :
    u < q * r * m ∧ v < q * r * m := by
  obtain ⟨_, _, _, _, _, _, ha₁, hi₁, hu₁, ha₂, hi₂, hu₂, _, he⟩ := mem_leftEdges_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨leftV_lt ha₁ hi₁ hu₁, leftV_lt ha₂ hi₂ hu₂⟩

private theorem rightEdges_ge {q r m u v : ℕ} (h : (u, v) ∈ rightEdges q r m) :
    q * r * m ≤ u ∧ q * r * m ≤ v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he⟩ := mem_rightEdges_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨rightV_ge .., rightV_ge ..⟩

private theorem crossEdges_bounds {l : List IndependentSetInstance} {q r m u v : ℕ}
    (h : (u, v) ∈ crossEdges l q r m) : u < q * r * m ∧ q * r * m ≤ v := by
  obtain ⟨_, _, _, _, _, _, ha, hi, hu, _, _, _, _, he⟩ := mem_crossEdges_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨leftV_lt ha hi hu, rightV_ge ..⟩

private theorem adj_left_left {l : List IndependentSetInstance} {q r m a₁ i₁ u₁ a₂ i₂ u₂ : ℕ}
    (ha₁ : a₁ < q) (hi₁ : i₁ < r) (hu₁ : u₁ < m) (ha₂ : a₂ < q) (hi₂ : i₂ < r) (hu₂ : u₂ < m) :
    (packedGraph l q r m).toSimpleGraph.Adj (leftV r m a₁ i₁ u₁) (leftV r m a₂ i₂ u₂) ↔
      leftV r m a₁ i₁ u₁ ≠ leftV r m a₂ i₂ u₂ ∧ (a₁ = a₂ ∨ i₁ ≠ i₂ ∨ u₁ = u₂) := by
  have hmem {a i u a' i' u' : ℕ} (ha : a < q) (hi : i < r) (hu : u < m)
      (ha' : a' < q) (hi' : i' < r) (hu' : u' < m)
      (h : (leftV r m a i u, leftV r m a' i' u') ∈ (packedGraph l q r m).edges) :
      a = a' ∨ i ≠ i' ∨ u = u' := by
    rcases by simpa only [packedGraph, List.mem_append] using h with (hl' | hr') | hc'
    · obtain ⟨_, _, _, _, _, _, _, hi₁', hu₁', _, hi₂', hu₂', hc, he⟩ := mem_leftEdges_iff.1 hl'
      obtain ⟨rfl, rfl, rfl⟩ := leftV_inj hi hu hi₁' hu₁' (Prod.mk.inj he).1
      obtain ⟨rfl, rfl, rfl⟩ := leftV_inj hi' hu' hi₂' hu₂' (Prod.mk.inj he).2
      exact hc
    · exact absurd (rightEdges_ge hr').1 (Nat.not_le.2 (leftV_lt ha hi hu))
    · exact absurd (crossEdges_bounds hc').2 (Nat.not_le.2 (leftV_lt ha' hi' hu'))
  rw [Graph.toSimpleGraph_adj]
  refine and_congr_right fun _ => ⟨fun h => h.elim (hmem ha₁ hi₁ hu₁ ha₂ hi₂ hu₂) fun h' => ?_,
    fun hc => Or.inl (List.mem_append_left _ (List.mem_append_left _ (mem_leftEdges_iff.2
      ⟨a₁, i₁, u₁, a₂, i₂, u₂, ha₁, hi₁, hu₁, ha₂, hi₂, hu₂, hc, rfl⟩)))⟩
  exact (hmem ha₂ hi₂ hu₂ ha₁ hi₁ hu₁ h').imp Eq.symm fun h'' => h''.imp Ne.symm Eq.symm

private theorem adj_right_right {l : List IndependentSetInstance} {q r m b₁ j₁ v₁ b₂ j₂ v₂ : ℕ}
    (hb₁ : b₁ < q) (hj₁ : j₁ < r) (hv₁ : v₁ < m) (hb₂ : b₂ < q) (hj₂ : j₂ < r) (hv₂ : v₂ < m) :
    (packedGraph l q r m).toSimpleGraph.Adj
        (rightV q r m b₁ j₁ v₁) (rightV q r m b₂ j₂ v₂) ↔
      rightV q r m b₁ j₁ v₁ ≠ rightV q r m b₂ j₂ v₂ ∧ (b₁ = b₂ ∨ j₁ ≠ j₂) := by
  have hmem {b j v b' j' v' : ℕ} (hj : j < r) (hv : v < m) (hj' : j' < r) (hv' : v' < m)
      (h : (rightV q r m b j v, rightV q r m b' j' v') ∈ (packedGraph l q r m).edges) :
      b = b' ∨ j ≠ j' := by
    rcases by simpa only [packedGraph, List.mem_append] using h with (hl' | hr') | hc'
    · exact absurd (leftEdges_lt hl').1 (Nat.not_lt.2 (rightV_ge ..))
    · obtain ⟨_, _, _, _, _, _, _, hj₁', hv₁', _, hj₂', hv₂', hc, he⟩ := mem_rightEdges_iff.1 hr'
      obtain ⟨rfl, rfl, rfl⟩ := rightV_inj hj hv hj₁' hv₁' (Prod.mk.inj he).1
      obtain ⟨rfl, rfl, rfl⟩ := rightV_inj hj' hv' hj₂' hv₂' (Prod.mk.inj he).2
      exact hc
    · exact absurd (crossEdges_bounds hc').1 (Nat.not_lt.2 (rightV_ge ..))
  rw [Graph.toSimpleGraph_adj]
  refine and_congr_right fun _ => ⟨fun h => h.elim (hmem hj₁ hv₁ hj₂ hv₂)
      fun h' => (hmem hj₂ hv₂ hj₁ hv₁ h').imp Eq.symm Ne.symm,
    fun hc => Or.inl (List.mem_append_left _ (List.mem_append_right _ (mem_rightEdges_iff.2
      ⟨b₁, j₁, v₁, b₂, j₂, v₂, hb₁, hj₁, hv₁, hb₂, hj₂, hv₂, hc, rfl⟩)))⟩

private theorem adj_left_right {l : List IndependentSetInstance} {q r m a i u b j v : ℕ}
    (ha : a < q) (hi : i < r) (hu : u < m) (hb : b < q) (hj : j < r) (hv : v < m) :
    (packedGraph l q r m).toSimpleGraph.Adj (leftV r m a i u) (rightV q r m b j v) ↔
      (if a = b then u ≠ v
       else
         let x := l.getD (i * r + j) (l.headD default)
         x.graph.adjBool
           (x.graph.distinctVertices.getD u 0)
           (x.graph.distinctVertices.getD v 0) = true) := by
  have hlt := leftV_lt ha hi hu
  have hge := rightV_ge q r m b j v
  rw [Graph.toSimpleGraph_adj, and_iff_right (Nat.ne_of_lt (hlt.trans_le hge))]
  simp only [packedGraph, List.mem_append]
  refine ⟨?_, fun hc => Or.inl (Or.inr (mem_crossEdges_iff.2
    ⟨a, i, u, b, j, v, ha, hi, hu, hb, hj, hv, hc, rfl⟩))⟩
  rintro (((h | h) | h) | ((h | h) | h))
  · exact absurd (leftEdges_lt h).2 (Nat.not_lt.2 hge)
  · exact absurd (rightEdges_ge h).1 (Nat.not_le.2 hlt)
  · obtain ⟨_, _, _, _, _, _, _, hi', hu', _, hj', hv', hc, he⟩ := mem_crossEdges_iff.1 h
    obtain ⟨rfl, rfl, rfl⟩ := leftV_inj hi hu hi' hu' (Prod.mk.inj he).1
    obtain ⟨rfl, rfl, rfl⟩ := rightV_inj hj hv hj' hv' (Prod.mk.inj he).2
    exact hc
  · exact absurd (leftEdges_lt h).1 (Nat.not_lt.2 hge)
  · exact absurd (rightEdges_ge h).2 (Nat.not_le.2 hlt)
  · exact absurd (crossEdges_bounds h).1 (Nat.not_lt.2 hge)

private theorem decode_block {q r m w : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (hw : w < q * r * m) :
    ∃ a i u, a < q ∧ i < r ∧ u < m ∧ w = leftV r m a i u := by
  let qm := w / m
  refine ⟨qm / r, qm % r, w % m, ?_, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩
  · have hqm : qm < q * r := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  · unfold leftV
    rw [mul_comm (qm / r) r, Nat.div_add_mod qm r, mul_comm qm m, Nat.div_add_mod w m]

/-- Every vertex `< 2 * (q * r * m)` decodes uniquely to a left or right triple. -/
private theorem decode_vertex {q r m w : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hw : w < 2 * (q * r * m)) :
    (∃ a i u, a < q ∧ i < r ∧ u < m ∧ w = leftV r m a i u) ∨
    (∃ b j v, b < q ∧ j < r ∧ v < m ∧ w = rightV q r m b j v) := by
  by_cases hlt : w < q * r * m
  · exact Or.inl (decode_block hr hm hlt)
  · obtain ⟨b, j, v, hb, hj, hv, hEq⟩ := decode_block (q := q) hr hm (w := w - q * r * m) (by omega)
    exact Or.inr ⟨b, j, v, hb, hj, hv, by unfold rightV; unfold leftV at hEq; omega⟩

private theorem div_leftV {r m a i u : ℕ} (hi : i < r) (hu : u < m) :
    (leftV r m a i u / m) / r = a := by
  unfold leftV
  have h1 : ((a * r + i) * m + u) / m = a * r + i := by
    rw [mul_comm (a * r + i) m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, add_zero]
  have h2 : (a * r + i) / r = a := by
    rw [mul_comm a r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero]
  rw [h1, h2]

private theorem div_rightV {q r m b j v : ℕ} (hj : j < r) (hv : v < m) :
    ((rightV q r m b j v - q * r * m) / m) / r = b := by
  have hsub : rightV q r m b j v - q * r * m = leftV r m b j v := by
    unfold rightV leftV; omega
  rw [hsub, div_leftV hj hv]

/-- Slot index in `[0, 2 * q)` of a vertex in `packedGraph l q r m`. -/
private def vertexSlot (q r m w : ℕ) : ℕ :=
  if w < q * r * m then (w / m) / r else q + ((w - q * r * m) / m) / r

private theorem vertexSlot_leftV {q r m a i u : ℕ} (ha : a < q) (hi : i < r) (hu : u < m) :
    vertexSlot q r m (leftV r m a i u) = a := by
  simp only [vertexSlot, leftV_lt ha hi hu, ↓reduceIte, div_leftV hi hu]

private theorem vertexSlot_rightV {q r m b j v : ℕ} (hj : j < r) (hv : v < m) :
    vertexSlot q r m (rightV q r m b j v) = q + b := by
  simp only [vertexSlot, Nat.not_lt.2 (rightV_ge q r m b j v), ↓reduceIte, div_rightV hj hv]

/-- An independent set of size `2 * q` in `packedGraph l q r m` chooses one vertex from each left
clique `L_a` and each right clique `R_b`. -/
private theorem exists_slot_representatives {l : List IndependentSetInstance} {q r m : ℕ}
    {S : Finset ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hSV : ∀ w ∈ S, w ∈ (packedGraph l q r m).vertices)
    (hInd : (packedGraph l q r m).toSimpleGraph.IsIndepSet (S : Set ℕ))
    (hCard : S.card = 2 * q) :
    (∀ a < q, ∃ i u, i < r ∧ u < m ∧ leftV r m a i u ∈ S) ∧
    (∀ b < q, ∃ j v, j < r ∧ v < m ∧ rightV q r m b j v ∈ S) := by
  classical
  have hslot_lt : ∀ w ∈ S, vertexSlot q r m w < 2 * q := fun w hw => by
    rcases decode_vertex hr hm (List.mem_range.1 (hSV w hw)) with
        ⟨a, i, u, ha, hi, hu, rfl⟩ | ⟨b, j, v, hb, hj, hv, rfl⟩
    · rw [vertexSlot_leftV ha hi hu]
      omega
    · rw [vertexSlot_rightV hj hv]
      omega
  have hslot_inj : Set.InjOn (vertexSlot q r m) S := by
    intro w₁ hw₁ w₂ hw₂ hseq
    by_contra hne
    have hna := hInd hw₁ hw₂ hne
    rcases decode_vertex hr hm (List.mem_range.1 (hSV w₁ hw₁)) with
        ⟨a₁, i₁, u₁, ha₁, hi₁, hu₁, rfl⟩ | ⟨b₁, j₁, v₁, hb₁, hj₁, hv₁, rfl⟩ <;>
      rcases decode_vertex hr hm (List.mem_range.1 (hSV w₂ hw₂)) with
        ⟨a₂, i₂, u₂, ha₂, hi₂, hu₂, rfl⟩ | ⟨b₂, j₂, v₂, hb₂, hj₂, hv₂, rfl⟩
    · rw [vertexSlot_leftV ha₁ hi₁ hu₁, vertexSlot_leftV ha₂ hi₂ hu₂] at hseq
      exact hna ((adj_left_left ha₁ hi₁ hu₁ ha₂ hi₂ hu₂).2 ⟨hne, Or.inl hseq⟩)
    · rw [vertexSlot_leftV ha₁ hi₁ hu₁, vertexSlot_rightV hj₂ hv₂] at hseq
      omega
    · rw [vertexSlot_rightV hj₁ hv₁, vertexSlot_leftV ha₂ hi₂ hu₂] at hseq
      omega
    · rw [vertexSlot_rightV hj₁ hv₁, vertexSlot_rightV hj₂ hv₂] at hseq
      exact hna ((adj_right_right hb₁ hj₁ hv₁ hb₂ hj₂ hv₂).2 ⟨hne, Or.inl (by omega)⟩)
  have himg : S.image (vertexSlot q r m) = Finset.range (2 * q) :=
    Finset.eq_of_subset_of_card_le
      (fun s hs => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hs
        exact Finset.mem_range.2 (hslot_lt w hw))
      (by rw [Finset.card_image_of_injOn hslot_inj, Finset.card_range, hCard])
  have hpick : ∀ s < 2 * q, ∃ w ∈ S, vertexSlot q r m w = s := fun s hs =>
    Finset.mem_image.1 (himg.symm ▸ Finset.mem_range.2 hs)
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨w, hw, hsw⟩ := hpick a (by omega)
    rcases decode_vertex hr hm (List.mem_range.1 (hSV w hw)) with
        ⟨a', i, u, ha', hi, hu, rfl⟩ | ⟨_, j, v, _, hj, hv, rfl⟩
    · rw [vertexSlot_leftV ha' hi hu] at hsw
      subst hsw
      exact ⟨i, u, hi, hu, hw⟩
    · rw [vertexSlot_rightV hj hv] at hsw
      omega
  · obtain ⟨w, hw, hsw⟩ := hpick (q + b) (by omega)
    rcases decode_vertex hr hm (List.mem_range.1 (hSV w hw)) with
        ⟨a', i, u, ha', hi, hu, rfl⟩ | ⟨b', j, v, _, hj, hv, rfl⟩
    · rw [vertexSlot_leftV ha' hi hu] at hsw
      omega
    · rw [vertexSlot_rightV hj hv] at hsw
      obtain rfl : b' = b := by omega
      exact ⟨j, v, hj, hv, hw⟩

/-- Soundness of `packedGraph`: a `(2 * q)`-independent set projects to a `q`-independent set in
some member of `l`. -/
private theorem exists_mem_of_packedGraph_mem {l : List IndependentSetInstance} {q r m : ℕ}
    (hl : l ≠ []) (hq : 1 ≤ q) (hqm : q ≤ m) (hr : 1 ≤ r)
    (heq : ∀ x ∈ l, x.graph.distinctVertices.length = m ∧ x.m = q)
    (hpack : (⟨packedGraph l q r m, 2 * q⟩ : IndependentSetInstance) ∈ IndependentSet) :
    ∃ x ∈ l, x ∈ IndependentSet := by
  obtain ⟨S, hSV, hInd, hCard⟩ := mem_IndependentSet_iff.1 hpack
  obtain ⟨hexL, hexR⟩ := exists_slot_representatives hr (le_trans hq hqm) hSV hInd hCard
  choose iL uL hiL huL hLS using fun a : Fin q => hexL a.val a.isLt
  choose jR vR hjR hvR hRS using fun b : Fin q => hexR b.val b.isLt
  let a0 : Fin q := ⟨0, hq⟩
  have hnoL {a b : Fin q} (hab : a ≠ b) : ¬ (iL a ≠ iL b ∨ uL a = uL b) := fun hc => by
    have hneV : leftV r m a.val (iL a) (uL a) ≠ leftV r m b.val (iL b) (uL b) := fun h =>
      hab (Fin.ext (leftV_inj (hiL a) (huL a) (hiL b) (huL b) h).1)
    exact hInd (hLS a) (hLS b) hneV
      ((adj_left_left a.isLt (hiL a) (huL a) b.isLt (hiL b) (huL b)).2 ⟨hneV, Or.inr hc⟩)
  have hi_eq (a : Fin q) : iL a = iL a0 :=
    if ha0 : a = a0 then ha0 ▸ rfl else Classical.not_not.1 fun h => hnoL ha0 (Or.inl h)
  have hu_inj : Function.Injective uL := fun a b hab =>
    Classical.byContradiction fun hne => hnoL hne (Or.inr hab)
  have hj_eq (b : Fin q) : jR b = jR a0 := by
    by_cases hb0 : b = a0
    · rw [hb0]
    · by_contra hne
      have hneV : rightV q r m b.val (jR b) (vR b) ≠ rightV q r m a0.val (jR a0) (vR a0) :=
        fun h => hb0 (Fin.ext (rightV_inj (hjR b) (hvR b) (hjR a0) (hvR a0) h).1)
      exact hInd (hRS b) (hRS a0) hneV ((adj_right_right b.isLt (hjR b) (hvR b)
        a0.isLt (hjR a0) (hvR a0)).2 ⟨hneV, Or.inr hne⟩)
  have huv_eq (a : Fin q) : uL a = vR a := by
    by_contra hne
    have hneV : leftV r m a.val (iL a) (uL a) ≠ rightV q r m a.val (jR a) (vR a) :=
      Nat.ne_of_lt ((leftV_lt a.isLt (hiL a) (huL a)).trans_le (rightV_ge q r m _ _ _))
    exact hInd (hLS a) (hRS a) hneV
      ((adj_left_right a.isLt (hiL a) (huL a) a.isLt (hjR a) (hvR a)).2 (by simp [hne]))
  let idx := iL a0 * r + jR a0
  have hxmem : l.getD idx (l.headD default) ∈ l := by
    by_cases hlt : idx < l.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      cases l with | nil => exact absurd rfl hl | cons x xs => simp
  obtain ⟨hxm, hxq⟩ := heq _ hxmem
  refine ⟨_, hxmem, (mem_IndependentSet_iff_exists_fin _).2
    ⟨fun a => uL ⟨a.val, hxq ▸ a.isLt⟩, fun a => hxm ▸ huL _,
      fun a b hab => Fin.ext (congrArg (Fin.val (n := q)) (hu_inj hab)), fun a b hab => ?_⟩⟩
  let fa : Fin q := ⟨a.val, hxq ▸ a.isLt⟩
  let fb : Fin q := ⟨b.val, hxq ▸ b.isLt⟩
  have hfab : fa.val ≠ fb.val := fun h => hab (Fin.ext h)
  have hneV : leftV r m fa.val (iL fa) (uL fa) ≠ rightV q r m fb.val (jR fb) (vR fb) :=
    Nat.ne_of_lt ((leftV_lt fa.isLt (hiL fa) (huL fa)).trans_le (rightV_ge q r m _ _ _))
  have hnotAdj := mt (adj_left_right fa.isLt (hiL fa) (huL fa) fb.isLt (hjR fb) (hvR fb)).2
    (hInd (hLS fa) (hRS fb) hneV)
  simp only [hfab, ↓reduceIte, hi_eq fa, hj_eq fb, ← huv_eq fb] at hnotAdj
  exact Bool.eq_false_iff.2 hnotAdj

/-- Completeness of `packedGraph`: a `q`-independent set in any member of `l` lifts to a
`(2 * q)`-independent set in `packedGraph l q r m`. -/
private theorem packedGraph_mem_of_exists_mem {l : List IndependentSetInstance} {q r m : ℕ}
    (hr : 1 ≤ r) (hLr : l.length ≤ r ^ 2)
    (heq : ∀ x ∈ l, x.graph.distinctVertices.length = m ∧ x.m = q)
    (hex : ∃ x ∈ l, x ∈ IndependentSet) :
    (⟨packedGraph l q r m, 2 * q⟩ : IndependentSetInstance) ∈ IndependentSet := by
  classical
  obtain ⟨x, hxl, hxInd⟩ := hex
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 hxl
  have hidx_r2 : idx < r * r := by have := sq r; omega
  let i0 := idx / r
  let j0 := idx % r
  have hi0 : i0 < r := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hj0 : j0 < r := Nat.mod_lt idx (by omega)
  have hxget : l.getD (i0 * r + j0) (l.headD default) = x := by
    have hgrid : i0 * r + j0 = idx := by rw [mul_comm i0 r]; exact Nat.div_add_mod idx r
    rw [hgrid, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some,
      hidx_eq]
  obtain ⟨hxm, hxq⟩ := heq x hxl
  obtain ⟨f, hflt, hfinj, hnonadj⟩ := (mem_IndependentSet_iff_exists_fin x).1 hxInd
  let u : Fin q → ℕ := fun a => f ⟨a.val, hxq.symm ▸ a.isLt⟩
  have hu_lt (a : Fin q) : u a < m := hxm ▸ hflt _
  have hu_inj : Function.Injective u := fun a b hab =>
    Fin.ext (congrArg (Fin.val (n := x.m)) (hfinj hab))
  have hnoCross (a b : Fin q) :
      ¬ (packedGraph l q r m).toSimpleGraph.Adj
          (leftV r m a.val i0 (u a)) (rightV q r m b.val j0 (u b)) := by
    rw [adj_left_right a.isLt hi0 (hu_lt a) b.isLt hj0 (hu_lt b)]
    split_ifs with hab
    · obtain rfl : a = b := Fin.ext hab; exact fun h => h rfl
    · rw [hxget]
      have hfa := hnonadj ⟨a.val, hxq.symm ▸ a.isLt⟩ ⟨b.val, hxq.symm ▸ b.isLt⟩
        fun h => hab (congrArg (Fin.val (n := x.m)) h)
      exact fun h => Bool.false_ne_true (hfa.symm.trans h)
  let S₁ : Finset ℕ := Finset.univ.image fun a : Fin q => leftV r m a.val i0 (u a)
  let S₂ : Finset ℕ := Finset.univ.image fun b : Fin q => rightV q r m b.val j0 (u b)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun w hw₁ hw₂ => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hw₁
    obtain ⟨b, _, hEq⟩ := Finset.mem_image.1 hw₂
    exact Nat.ne_of_lt ((leftV_lt a.isLt hi0 (hu_lt a)).trans_le (rightV_ge q r m _ _ _)) hEq.symm
  have hinj₁ : Function.Injective (fun a : Fin q => leftV r m a.val i0 (u a)) := fun a b h =>
    Fin.ext (leftV_inj hi0 (hu_lt a) hi0 (hu_lt b) h).1
  have hinj₂ : Function.Injective (fun b : Fin q => rightV q r m b.val j0 (u b)) := fun a b h =>
    Fin.ext (rightV_inj hj0 (hu_lt a) hj0 (hu_lt b) h).1
  refine mem_IndependentSet_iff.2 ⟨S₁ ∪ S₂, fun w hw => ?_, ?_, ?_⟩
  · simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
    simp only [packedGraph, List.mem_range]
    rcases hw with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have := leftV_lt a.isLt hi0 (hu_lt a); omega
    · exact rightV_lt b.isLt hj0 (hu_lt b)
  · intro w₁ hw₁ w₂ hw₂ hne
    simp only [S₁, S₂, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hw₁ hw₂
    rcases hw₁ with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases hw₂ with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · rw [adj_left_left a.isLt hi0 (hu_lt a) a'.isLt hi0 (hu_lt a')]
      rintro ⟨_, h | h | h⟩
      · exact hne (congrArg (fun c : Fin q => leftV r m c.val i0 (u c)) (Fin.ext h))
      · exact h rfl
      · exact hne (congrArg (fun c : Fin q => leftV r m c.val i0 (u c)) (hu_inj h))
    · exact hnoCross a b'
    · exact fun h => hnoCross a' b h.symm
    · rw [adj_right_right b.isLt hj0 (hu_lt b) b'.isLt hj0 (hu_lt b')]
      rintro ⟨_, h | h⟩
      · exact hne (congrArg (fun c : Fin q => rightV q r m c.val j0 (u c)) (Fin.ext h))
      · exact h rfl
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj₁,
      Finset.card_image_of_injective _ hinj₂, Finset.card_univ, Fintype.card_fin]
    exact (two_mul q).symm

/-- **Core correctness of the quadratic packing graph** when `1 ≤ q ≤ m` and every entry of `l`
has `m` distinct vertices and target `q`. -/
private theorem packedGraph_mem_IndependentSet_iff {l : List IndependentSetInstance} {q r m : ℕ}
    (hl : l ≠ []) (hq : 1 ≤ q) (hqm : q ≤ m) (hr : 1 ≤ r) (hLr : l.length ≤ r ^ 2)
    (heq : ∀ x ∈ l, x.graph.distinctVertices.length = m ∧ x.m = q) :
    (⟨packedGraph l q r m, 2 * q⟩ : IndependentSetInstance) ∈ IndependentSet ↔
      ∃ x ∈ l, x ∈ IndependentSet :=
  ⟨exists_mem_of_packedGraph_mem hl hq hqm hr heq, packedGraph_mem_of_exists_mem hr hLr heq⟩

end QuadraticPack

/-- **Quadratic OR-packing of `IndependentSet` into `IndependentSet`.**
On a nonempty list of equivalent instances with common `(m, q)`:
- if `q = 0`, outputs the trivial yes-instance `(⟨[], []⟩, 0)`;
- if `q > m`, outputs the trivial no-instance `(⟨[], []⟩, 1)`;
- if `1 ≤ q ≤ m`, outputs `(packedGraph l q (ceilRoot 2 l.length) m, 2 * q)`. -/
@[expose] def packIndependentSet (l : List IndependentSetInstance) : IndependentSetInstance :=
  let x₀ := l.headD default
  let m := x₀.graph.distinctVertices.length
  let q := indepSetCap x₀
  if q = 0 then ⟨⟨[], []⟩, 0⟩
  else if m < q then ⟨⟨[], []⟩, 1⟩
  else ⟨QuadraticPack.packedGraph l q (ceilRoot 2 l.length) m, 2 * q⟩

/-- **Quadratic OR-packing of `IndependentSet` into `VertexCover`.** -/
@[expose] def packVertexCover (l : List IndependentSetInstance) : VertexCoverInstance :=
  IndependentSet.toVertexCover (packIndependentSet l)

/-- An instance requesting strictly more vertices than `distinctVertices.length` is not in
`IndependentSet`. -/
private theorem not_mem_IndependentSet_of_distinctVertices_lt {x : IndependentSetInstance}
    (hgt : x.graph.distinctVertices.length < x.m) : x ∉ IndependentSet := by
  intro hxInd
  obtain ⟨S, hSV, _, hcard⟩ := mem_IndependentSet_iff.1 hxInd
  have hle := Finset.card_le_card (s := S) (t := x.graph.vertices.toFinset)
    fun v hv => List.mem_toFinset.2 (hSV v hv)
  rw [← Graph.length_distinctVertices, hcard] at hle
  omega

/-- If `x` and `y` have equal `distinctVertices.length` and `indepSetCap`, with
`indepSetCap y ≤ y.graph.distinctVertices.length`, then `x.m = indepSetCap y`. -/
private theorem m_eq_indepSetCap_of_eq {x y : IndependentSetInstance}
    (hxm : x.graph.distinctVertices.length = y.graph.distinctVertices.length)
    (hxq : indepSetCap x = indepSetCap y)
    (hqm : indepSetCap y ≤ y.graph.distinctVertices.length) :
    x.m = indepSetCap y := by
  have hxq' : min (y.graph.distinctVertices.length + 1) x.m = indepSetCap y := by
    simpa only [indepSetCap, hxm] using hxq
  omega

/-- Correctness of `packIndependentSet` on nonempty lists of `indepSetEquiv`-related instances. -/
theorem packIndependentSet_mem_iff {l : List IndependentSetInstance} (hl : l ≠ [])
    (hrel : ∀ x ∈ l, ∀ y ∈ l, indepSetEquiv (x, y) = true) :
    packIndependentSet l ∈ IndependentSet ↔ ∃ x ∈ l, x ∈ IndependentSet := by
  have hx₀ : l.headD default ∈ l := by
    cases l with
    | nil => exact absurd rfl hl
    | cons x xs => simp
  have hall : ∀ x ∈ l,
      x.graph.distinctVertices.length = (l.headD default).graph.distinctVertices.length ∧
        indepSetCap x = indepSetCap (l.headD default) := fun x hx =>
    indepSetEquiv_eq_true_iff.1 (hrel x hx _ hx₀)
  unfold packIndependentSet
  dsimp only
  split_ifs with hq0 hmq
  · refine ⟨fun _ => ⟨l.headD default, hx₀, ?_⟩, fun _ => ?_⟩
    · have hm0 : (l.headD default).m = 0 := by
        unfold indepSetCap at hq0
        omega
      rw [mem_IndependentSet_iff]
      exact ⟨∅, by simp, ⟨fun _ hv => by simp at hv, by rw [hm0]; simp⟩⟩
    · rw [mem_IndependentSet_iff]
      exact ⟨∅, by simp, ⟨fun _ hv => by simp at hv, by simp⟩⟩
  · refine ⟨fun h => ?_, fun ⟨x, hx, hxInd⟩ => ?_⟩
    · rw [mem_IndependentSet_iff] at h
      obtain ⟨S, hSV, _, hcard⟩ := h
      have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun v hv => by
        simpa using hSV v hv
      simp [hS0] at hcard
    · obtain ⟨hxm, hxq⟩ := hall x hx
      exact (not_mem_IndependentSet_of_distinctVertices_lt
        (by unfold indepSetCap at hxq hmq; omega) hxInd).elim
  · have hq1 : 1 ≤ indepSetCap (l.headD default) := by omega
    have hqm : indepSetCap (l.headD default) ≤ (l.headD default).graph.distinctVertices.length := by
      omega
    have hr1 : 1 ≤ ceilRoot 2 l.length := ceilRoot_pos (by omega) (List.length_pos_iff.2 hl)
    have hLr : l.length ≤ (ceilRoot 2 l.length) ^ 2 := le_ceilRoot_pow (by omega)
    exact QuadraticPack.packedGraph_mem_IndependentSet_iff hl hq1 hqm hr1 hLr fun x hx =>
      ⟨(hall x hx).1, m_eq_indepSetCap_of_eq (hall x hx).1 (hall x hx).2 hqm⟩

/-- Correctness of `packVertexCover` on nonempty lists of `indepSetEquiv`-related instances. -/
theorem packVertexCover_mem_iff {l : List IndependentSetInstance} (hl : l ≠ [])
    (hrel : ∀ x ∈ l, ∀ y ∈ l, indepSetEquiv (x, y) = true) :
    packVertexCover l ∈ VertexCover ↔ ∃ x ∈ l, x ∈ IndependentSet :=
  (IndependentSet.toVertexCover_mem_iff _).trans (packIndependentSet_mem_iff hl hrel)

/-- Vertex-count bound for `packIndependentSet`. -/
theorem packIndependentSet_vertices_le (l : List IndependentSetInstance) :
    (packIndependentSet l).graph.distinctVertices.length ≤
      2 * ceilRoot 2 l.length * ((l.headD default).graph.distinctVertices.length + 1) ^ 2 := by
  unfold packIndependentSet
  dsimp only
  split_ifs with hq0 hmq
  · simp [Graph.length_distinctVertices]
  · simp [Graph.length_distinctVertices]
  · simp only [QuadraticPack.packedGraph, Graph.length_distinctVertices, List.toFinset_range,
      Finset.card_range]
    have hqm : indepSetCap (l.headD default) ≤ (l.headD default).graph.vertices.toFinset.card := by
      rw [← Graph.length_distinctVertices]
      omega
    set m := (l.headD default).graph.vertices.toFinset.card
    set q := indepSetCap (l.headD default)
    set r := ceilRoot 2 l.length
    have hqm' : q ≤ m := hqm
    have h1 : q * m ≤ (m + 1) ^ 2 := by nlinarith
    change 2 * (q * r * m) ≤ 2 * r * (m + 1) ^ 2
    calc 2 * (q * r * m) = 2 * r * (q * m) := by ring
      _ ≤ 2 * r * (m + 1) ^ 2 := Nat.mul_le_mul_left _ h1

/-- Vertex-count bound for `packVertexCover` (same underlying graph as `packIndependentSet`). -/
theorem packVertexCover_vertices_le (l : List IndependentSetInstance) :
    (packVertexCover l).graph.distinctVertices.length ≤
      2 * ceilRoot 2 l.length * ((l.headD default).graph.distinctVertices.length + 1) ^ 2 :=
  packIndependentSet_vertices_le l

/-- Parameter bound for `packVertexCover`: the cover target is at most the vertex count + 1,
and in particular at most `2 * r * (m + 1) ^ 2` when `1 ≤ r` or `1 ≤ m`. -/
theorem packVertexCover_k_le (l : List IndependentSetInstance) :
    (packVertexCover l).k ≤
      2 * ceilRoot 2 l.length * ((l.headD default).graph.distinctVertices.length + 1) ^ 2 + 1 := by
  unfold packVertexCover IndependentSet.toVertexCover
  dsimp only
  have hV := packIndependentSet_vertices_le l
  rw [Graph.length_distinctVertices] at hV
  split_ifs <;> omega

/-! ### Polynomial-time computability of the quadratic packing -/

section PolyTime

private theorem computableInPolyTime_triples :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => QuadraticPack.triples p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encUnary)
      (encList (encProd encUnary (encProd encUnary encUnary))) := by
  let encIn := encProd (encProd encUnary encUnary) encUnary
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary := (fst _ _).fst'
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encUnary := (fst _ _).snd'
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encUnary := snd _ _
  unfold QuadraticPack.triples
  refine flatMapWithInput (range.comp hq) ?_
  refine flatMapWithInput (range.comp (hr.comp (fst _ _))) ?_
  refine mapWithInput (range.comp (hm.comp ((fst _ _).comp (fst _ _)))) ?_
  exact ((snd _ _).comp ((fst _ _).comp (fst _ _))).prod (((snd _ _).comp (fst _ _)).prod (snd _ _))

private theorem computableInPolyTime_unaryNe {α : Type} {encA : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f encA encUnary)
    (hg : ComputableInPolyTime g encA encUnary) :
    ComputableInPolyTime (fun s => decide (f s ≠ g s)) encA encBool :=
  ComputableInPolyTime.of_enc_eq (ite' (decide_eq' hf hg) (const false) (const true))
    fun s => congrArg encBool (by by_cases h : f s = g s <;> simp [h])

private theorem computableInPolyTime_leftV_comp {α : Type} {encA : α ↪ List Bool}
    {fr fm : α → ℕ} {fp : α → ℕ × ℕ × ℕ}
    (hr : ComputableInPolyTime fr encA encUnary) (hm : ComputableInPolyTime fm encA encUnary)
    (hp : ComputableInPolyTime fp encA (encProd encUnary (encProd encUnary encUnary))) :
    ComputableInPolyTime
      (fun s => QuadraticPack.leftV (fr s) (fm s) (fp s).1 (fp s).2.1 (fp s).2.2) encA encNat :=
  unary_to_binary.comp (unary_add.comp
    ((unary_mul.comp ((unary_add.comp
      ((unary_mul.comp (hp.fst'.prod hr)).prod hp.snd'.fst')).prod hm)).prod hp.snd'.snd'))

private theorem computableInPolyTime_rightV_comp {α : Type} {encA : α ↪ List Bool}
    {fq fr fm : α → ℕ} {fp : α → ℕ × ℕ × ℕ}
    (hq : ComputableInPolyTime fq encA encUnary) (hr : ComputableInPolyTime fr encA encUnary)
    (hm : ComputableInPolyTime fm encA encUnary)
    (hp : ComputableInPolyTime fp encA (encProd encUnary (encProd encUnary encUnary))) :
    ComputableInPolyTime
      (fun s => QuadraticPack.rightV (fq s) (fr s) (fm s) (fp s).1 (fp s).2.1 (fp s).2.2)
      encA encNat :=
  have hB := unary_mul.comp ((unary_mul.comp (hq.prod hr)).prod hm)
  unary_to_binary.comp (unary_add.comp ((unary_add.comp (hB.prod
    (unary_mul.comp ((unary_add.comp
      ((unary_mul.comp (hp.fst'.prod hr)).prod hp.snd'.fst')).prod hm)))).prod hp.snd'.snd'))

private theorem computableInPolyTime_tripleEdgeMap
    {pred : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Bool}
    {mkV : ((ℕ × ℕ) × ℕ) → (ℕ × ℕ × ℕ) → ℕ}
    (hpred : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => pred p.1 p.2)
      (encProd (encProd encUnary (encProd encUnary encUnary))
        (encProd encUnary (encProd encUnary encUnary))) encBool)
    (hmkV : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => mkV p.1 p.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary)
        (encProd encUnary (encProd encUnary encUnary))) encNat) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => (QuadraticPack.triples p.1.1 p.1.2 p.2).flatMap fun p₁ =>
        ((QuadraticPack.triples p.1.1 p.1.2 p.2).filter (pred p₁)).map fun p₂ =>
          (mkV p p₁, mkV p p₂))
      (encProd (encProd encUnary encUnary) encUnary) (encList (encProd encNat encNat)) := by
  refine flatMapWithInput computableInPolyTime_triples ?_
  refine mapWithInput (filterWithInput (computableInPolyTime_triples.comp (fst _ _))
    (hpred.comp ((fst _ _).snd'.prod (snd _ _)))) ?_
  exact (hmkV.comp (fst _ _)).prod (hmkV.comp ((fst _ _).fst'.prod (snd _ _)))

private theorem computableInPolyTime_leftEdges :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => QuadraticPack.leftEdges p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encUnary) (encList (encProd encNat encNat)) :=
  let encT := encProd encUnary (encProd encUnary encUnary)
  have hp1 : ComputableInPolyTime Prod.fst (encProd encT encT) encT := fst _ _
  have hp2 : ComputableInPolyTime Prod.snd (encProd encT encT) encT := snd _ _
  computableInPolyTime_tripleEdgeMap
    (bool_or' (bool_or' (decide_eq' hp1.fst' hp2.fst')
      (computableInPolyTime_unaryNe hp1.snd'.fst' hp2.snd'.fst'))
      (decide_eq' hp1.snd'.snd' hp2.snd'.snd'))
    (computableInPolyTime_leftV_comp (fst _ _).fst'.snd' (fst _ _).snd' (snd _ _))

private theorem computableInPolyTime_rightEdges :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => QuadraticPack.rightEdges p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encUnary) (encList (encProd encNat encNat)) :=
  computableInPolyTime_tripleEdgeMap
    (bool_or' (decide_eq' (fst _ _).fst' (snd _ _).fst')
      (computableInPolyTime_unaryNe (fst _ _).snd'.fst' (snd _ _).snd'.fst'))
    (computableInPolyTime_rightV_comp
      (fst _ _).fst'.fst' (fst _ _).fst'.snd' (fst _ _).snd' (snd _ _))

private theorem computableInPolyTime_getD_headD {α : Type} {encA : α ↪ List Bool}
    {fl : α → List IndependentSetInstance} {fi : α → ℕ}
    (hl : ComputableInPolyTime fl encA (encList encIndependentSetInstance))
    (hi : ComputableInPolyTime fi encA encUnary) :
    ComputableInPolyTime (fun s => (fl s).getD (fi s) ((fl s).headD default))
      encA encIndependentSetInstance := by
  refine (ite' (unary_lt' hi ((length_list encIndependentSetInstance).comp hl))
    (listGetDWithInput hl hi default)
    ((headD (encA := encIndependentSetInstance) default).comp hl)).of_enc_eq fun s =>
    congrArg encIndependentSetInstance ?_
  split_ifs with h
  · rw [decide_eq_true_eq] at h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · rw [Bool.not_eq_true, decide_eq_false_iff_not, not_lt] at h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

private theorem computableInPolyTime_crossEdges :
    ComputableInPolyTime
      (fun p : List IndependentSetInstance × ((ℕ × ℕ) × ℕ) =>
        QuadraticPack.crossEdges p.1 p.2.1.1 p.2.1.2 p.2.2)
      (encProd (encList encIndependentSetInstance) (encProd (encProd encUnary encUnary) encUnary))
      (encList (encProd encNat encNat)) := by
  let encL := encList encIndependentSetInstance
  let encQRM := encProd (encProd encUnary encUnary) encUnary
  let encIn := encProd encL encQRM
  let encT := encProd encUnary (encProd encUnary encUnary)
  let encS := encProd (encProd encIn encT) encT
  unfold QuadraticPack.crossEdges
  have htr : ComputableInPolyTime
      (fun p : List IndependentSetInstance × ((ℕ × ℕ) × ℕ) =>
        QuadraticPack.triples p.2.1.1 p.2.1.2 p.2.2) encIn (encList encT) :=
    computableInPolyTime_triples.comp (snd _ _)
  refine flatMapWithInput htr ?_
  have hflt : ComputableInPolyTime
      (fun q : (List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ) =>
        (QuadraticPack.triples q.1.2.1.1 q.1.2.1.2 q.1.2.2).filter fun ⟨b, j, v⟩ =>
          if decide (q.2.1 = b) then decide (q.2.2.2 ≠ v)
          else
            let x := q.1.1.getD (q.2.2.1 * q.1.2.1.2 + j) (q.1.1.headD default)
            x.graph.adjBool
              (x.graph.distinctVertices.getD q.2.2.2 0)
              (x.graph.distinctVertices.getD v 0))
      (encProd encIn encT) (encList encT) := by
    refine filterWithInput (htr.comp (fst _ _)) ?_
    let S := ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)
    have hl : ComputableInPolyTime (fun s : S => s.1.1.1) encS encL := (fst _ _).fst'.fst'
    have hr : ComputableInPolyTime (fun s : S => s.1.1.2.1.2) encS encUnary :=
      (fst _ _).fst'.snd'.fst'.snd'
    have hp1 : ComputableInPolyTime (fun s : S => s.1.2) encS encT := (fst _ _).snd'
    have hp2 : ComputableInPolyTime (fun s : S => s.2) encS encT := snd _ _
    have hidx := unary_add.comp ((unary_mul.comp (hp1.snd'.fst'.prod hr)).prod hp2.snd'.fst')
    have hG := encIndependentSetInstance_graph_polyTime (computableInPolyTime_getD_headD hl hidx)
    have hdV := Graph.computableInPolyTime_distinctVertices.comp hG
    exact ite' (decide_eq' hp1.fst' hp2.fst')
      (computableInPolyTime_unaryNe hp1.snd'.snd' hp2.snd'.snd')
      (Graph.computableInPolyTime_adjBool_comp hG
        (listGetDWithInput hdV hp1.snd'.snd' 0) (listGetDWithInput hdV hp2.snd'.snd' 0))
  refine mapWithInput hflt ?_
  have hqrm : ComputableInPolyTime
      (fun s : ((List IndependentSetInstance × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        s.1.1.2) encS encQRM := (fst _ _).fst'.snd'
  exact (computableInPolyTime_leftV_comp hqrm.fst'.snd' hqrm.snd' (fst _ _).snd').prod
    (computableInPolyTime_rightV_comp hqrm.fst'.fst' hqrm.fst'.snd' hqrm.snd' (snd _ _))

/-- Computing `(q, r, m)` for the head instance and degree-`d` ceiling root of a list of
`IndependentSetInstance`s in unary polynomial time. -/
private theorem computableInPolyTime_headPackParams (d : ℕ) :
    ComputableInPolyTime
      (fun l : List IndependentSetInstance =>
        ((indepSetCap (l.headD default), ceilRoot d l.length),
          (l.headD default).graph.distinctVertices.length))
      (encList encIndependentSetInstance)
      (encProd (encProd encUnary encUnary) encUnary) := by
  have hx₀ : ComputableInPolyTime (fun l : List IndependentSetInstance => l.headD default)
      (encList encIndependentSetInstance) encIndependentSetInstance :=
    headD (encA := encIndependentSetInstance) default
  have hq := computableInPolyTime_indepSetCap.comp hx₀
  have hr := (computableInPolyTime_ceilRoot d).comp (length_list encIndependentSetInstance)
  have hm := (length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp
      (encIndependentSetInstance_graph_polyTime hx₀))
  exact (hq.prod hr).prod hm

/-- `packIndependentSet` is computable in polynomial time. -/
theorem computableInPolyTime_packIndependentSet :
    ComputableInPolyTime packIndependentSet (encList encIndependentSetInstance)
      encIndependentSetInstance := by
  let encL := encList encIndependentSetInstance
  let encUU := encProd encUnary encUnary
  have hqrm := computableInPolyTime_headPackParams 2
  have hq := (fst encUnary encUnary).comp ((fst encUU encUnary).comp hqrm)
  have hr := (snd encUnary encUnary).comp ((fst encUU encUnary).comp hqrm)
  have hm := (snd encUU encUnary).comp hqrm
  have hB : ComputableInPolyTime
      (fun l : List IndependentSetInstance =>
        indepSetCap (l.headD default) * ceilRoot 2 l.length *
          (l.headD default).graph.distinctVertices.length) encL encUnary :=
    unary_mul.comp ((unary_mul.comp (hq.prod hr)).prod hm)
  have hV : ComputableInPolyTime
      (fun l : List IndependentSetInstance =>
        List.range (2 * (indepSetCap (l.headD default) * ceilRoot 2 l.length *
          (l.headD default).graph.distinctVertices.length))) encL (encList encNat) :=
    ((map unary_to_binary).comp (range.comp (unary_mul.comp ((const 2).prod hB)))).of_enc_eq
      fun _ => by simp
  have hE : ComputableInPolyTime
      (fun l : List IndependentSetInstance =>
        QuadraticPack.leftEdges (indepSetCap (l.headD default)) (ceilRoot 2 l.length)
            (l.headD default).graph.distinctVertices.length ++
          QuadraticPack.rightEdges (indepSetCap (l.headD default)) (ceilRoot 2 l.length)
            (l.headD default).graph.distinctVertices.length ++
          QuadraticPack.crossEdges l (indepSetCap (l.headD default)) (ceilRoot 2 l.length)
            (l.headD default).graph.distinctVertices.length)
      encL (encList (encProd encNat encNat)) :=
    (listAppend (encProd encNat encNat)).comp
      (((listAppend (encProd encNat encNat)).comp
        ((computableInPolyTime_leftEdges.comp hqrm).prod
          (computableInPolyTime_rightEdges.comp hqrm))).prod
        (computableInPolyTime_crossEdges.comp (id'.prod hqrm)))
  have hG : ComputableInPolyTime
      (fun l : List IndependentSetInstance =>
        QuadraticPack.packedGraph l (indepSetCap (l.headD default)) (ceilRoot 2 l.length)
          (l.headD default).graph.distinctVertices.length) encL encGraph :=
    encGraph_mk_polyTime hV hE
  have h2q : ComputableInPolyTime
      (fun l : List IndependentSetInstance => 2 * indepSetCap (l.headD default)) encL encNat :=
    unary_to_binary.comp (unary_mul.comp ((const 2).prod hq))
  have hbody := encIndependentSetInstance_mk_polyTime hG h2q
  have heq : packIndependentSet = fun l =>
      if decide (indepSetCap (l.headD default) = 0) then ⟨⟨[], []⟩, 0⟩
      else if decide
        ((l.headD default).graph.distinctVertices.length < indepSetCap (l.headD default))
        then ⟨⟨[], []⟩, 1⟩
      else ⟨QuadraticPack.packedGraph l (indepSetCap (l.headD default)) (ceilRoot 2 l.length)
        (l.headD default).graph.distinctVertices.length, 2 * indepSetCap (l.headD default)⟩ := by
    funext l
    simp only [packIndependentSet, decide_eq_true_eq]
  rw [heq]
  exact ite' (decide_eq' hq (const 0)) (const _) (ite' (unary_lt' hm hq) (const _) hbody)

/-- `packVertexCover` is computable in polynomial time. -/
theorem computableInPolyTime_packVertexCover :
    ComputableInPolyTime packVertexCover (encList encIndependentSetInstance)
      encVertexCoverInstance :=
  IndependentSet.computableInPolyTime_toVertexCover.comp computableInPolyTime_packIndependentSet

end PolyTime

/-! ### Conditional `O(|V| ^ (2 - ε))` and `O(k ^ (2 - ε))` lower bounds -/

/-- For any nonempty list `l` of `IndependentSetInstance`s encoded in at most `n` bits each, the
head instance has at most `n` distinct vertices. -/
private theorem head_distinctVertices_le_of_mem_len {l : List IndependentSetInstance} {n : ℕ}
    (hl : l ≠ []) (hlen : ∀ a ∈ l, (encIndependentSetInstance a).length ≤ n) :
    (l.headD default).graph.distinctVertices.length ≤ n := by
  have hx₀ : l.headD default ∈ l := by
    cases l with
    | nil => exact absurd rfl hl
    | cons x xs => simp
  have h1 := (l.headD default).graph.length_distinctVertices_le
  have h2 : (encGraph (l.headD default).graph).length ≤
      (encIndependentSetInstance (l.headD default)).length := by
    rw [encIndependentSetInstance_apply]
    exact length_le_encProd_left encGraph encNat ((l.headD default).graph, (l.headD default).m)
  exact (h1.trans h2).trans (hlen _ hx₀)

private theorem packIndependentSet_vertices_le_of_pow {n s : ℕ} {l : List IndependentSetInstance}
    (hs : 1 ≤ s) (hlen : l.length = s ^ 2)
    (hl : ∀ a ∈ l, (encIndependentSetInstance a).length ≤ n) :
    (packIndependentSet l).graph.distinctVertices.length ≤ 2 * s * (n + 1) ^ 2 := by
  have hlne : l ≠ [] := List.ne_nil_of_length_pos (hlen ▸ Nat.pow_pos (by omega))
  have hm := head_distinctVertices_le_of_mem_len hlne hl
  have hV := packIndependentSet_vertices_le l
  rw [hlen, ceilRoot_pow_eq (by omega)] at hV
  exact hV.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2))

private theorem packVertexCover_k_le_of_pow {n s : ℕ} {l : List IndependentSetInstance}
    (hs : 1 ≤ s) (hlen : l.length = s ^ 2)
    (hl : ∀ a ∈ l, (encIndependentSetInstance a).length ≤ n) :
    (packVertexCover l).k ≤ 3 * s * (n + 1) ^ 2 := by
  have hV := packIndependentSet_vertices_le_of_pow hs hlen hl
  have hlne : l ≠ [] := List.ne_nil_of_length_pos (hlen ▸ Nat.pow_pos (by omega))
  have hm := head_distinctVertices_le_of_mem_len hlne hl
  have hk := packVertexCover_k_le l
  rw [hlen, ceilRoot_pow_eq (by omega)] at hk
  have h1 : 1 ≤ s * (n + 1) ^ 2 := Nat.mul_pos hs (Nat.one_le_pow 2 _ (Nat.succ_pos n))
  have h2 : 2 * s * ((l.headD default).graph.distinctVertices.length + 1) ^ 2 ≤
      2 * s * (n + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2)
  exact hk.trans (by nlinarith [hV])

private theorem polyBounded_packIndependentSet_vertices :
    PolyBounded
      (fun l : List IndependentSetInstance => (encList encIndependentSetInstance l).length)
      (fun l => (packIndependentSet l).graph.distinctVertices.length) := by
  have h1 : PolyBounded
      (fun l : List IndependentSetInstance => (encList encIndependentSetInstance l).length)
      (fun l => 2 * (encList encIndependentSetInstance l).length *
        ((encList encIndependentSetInstance l).length + 1) ^ 2) := by growth_poly
  refine h1.mono fun l => (packIndependentSet_vertices_le l).trans ?_
  have hr : ceilRoot 2 l.length ≤ (encList encIndependentSetInstance l).length :=
    (ceilRoot_le 2 l.length).trans (length_le_length_encList _ l)
  have hm : (l.headD default).graph.distinctVertices.length ≤
      (encList encIndependentSetInstance l).length := by
    cases l with
    | nil =>
      have : (default : IndependentSetInstance).graph.distinctVertices.length = 0 := by decide
      simp [this]
    | cons x xs =>
      refine head_distinctVertices_le_of_mem_len (List.cons_ne_nil x xs) fun a ha => ?_
      exact SizedListEncoding.length_elem_le
        (encA := encIndependentSetInstance) (encL := encList encIndependentSetInstance)
        (x :: xs) a ha
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr)
    (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2)

/-- **Quadratic sparsification lower bound for `VertexCover` parameterized by `|V|` (oracle
protocols)** ([Dell and van Melkebeek, Section 1.2, Theorem 2][DellVanMelkebeek2014]): for every
real `e < 2`, any oracle communication protocol for `VertexCover` of cost `O(|V| ^ e)` bits
collapses `coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_vertices {e : ℝ} (he : e < 2)
    (h : HasExpOracleProtocol encVertexCoverInstance
      (fun x => x.graph.distinctVertices.length) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expOracleProtocol_packing (d := 2) (by omega) (by exact_mod_cast he)
    IndependentSet_npHard isPolyEquivalence_indepSetEquiv computableInPolyTime_packVertexCover
    (fun _ hl hrel => packVertexCover_mem_iff hl hrel) (K := 2) (E := 2)
    (fun _ _ _ hs hlen hl _ => packIndependentSet_vertices_le_of_pow hs hlen hl) h encC

/-- **Quadratic compression lower bound for `VertexCover` parameterized by `|V|`**
([Dell and van Melkebeek, Section 1.2, Theorem 2][DellVanMelkebeek2014]): for every real `e < 2`,
any compression of `VertexCover` into bit-size `O(|V| ^ e)` collapses `coNP ⊆ NP/poly`. Matches
`VertexCover_hasExpCompression_two` at `e = 2`. -/
theorem coNP_subset_NPPoly_of_expCompression_VertexCover_vertices {e : ℝ} (he : e < 2)
    (h : HasExpCompression encVertexCoverInstance
      (fun x => x.graph.distinctVertices.length) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expCompression_packing (d := 2) (by omega) (by exact_mod_cast he)
    IndependentSet_npHard isPolyEquivalence_indepSetEquiv computableInPolyTime_packVertexCover
    polyBounded_packIndependentSet_vertices (fun _ hl hrel => packVertexCover_mem_iff hl hrel)
    (K := 2) (E := 2) (fun _ _ _ hs hlen hl _ => packIndependentSet_vertices_le_of_pow hs hlen hl)
    h encC

/-- **Quadratic kernelization lower bound for `VertexCover` parameterized by `|V|`**
([Dell and van Melkebeek, Section 1.2, Theorem 2][DellVanMelkebeek2014]). -/
theorem coNP_subset_NPPoly_of_expKernel_VertexCover_vertices {e : ℝ} (he : e < 2)
    (h : HasExpKernel encVertexCoverInstance
      (fun x => x.graph.distinctVertices.length) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_vertices he h.hasExpOracleProtocol encC

/-- **Quadratic oracle-protocol lower bound for `VertexCover` parameterized by target `k`**
([Dell and van Melkebeek, Section 1.2, Theorem 2][DellVanMelkebeek2014]): for every real `e < 2`,
any oracle communication protocol for `VertexCover` of cost `O(k ^ e)` bits collapses
`coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param {e : ℝ} (he : e < 2)
    (h : HasExpOracleProtocol encVertexCoverInstance (fun x => x.k) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expOracleProtocol_packing (d := 2) (by omega) (by exact_mod_cast he)
    IndependentSet_npHard isPolyEquivalence_indepSetEquiv computableInPolyTime_packVertexCover
    (fun _ hl hrel => packVertexCover_mem_iff hl hrel) (K := 3) (E := 2)
    (fun _ _ _ hs hlen hl _ => packVertexCover_k_le_of_pow hs hlen hl) h encC

/-- **Quadratic compression lower bound for `VertexCover` parameterized by target `k`**
([Dell and van Melkebeek, Section 1.2, Theorem 2][DellVanMelkebeek2014]): for every real `e < 2`,
any compression of `VertexCover` of bit-size `O(k ^ e)` collapses `coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_expCompression_VertexCover_param {e : ℝ} (he : e < 2)
    (h : HasExpCompression encVertexCoverInstance (fun x => x.k) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  have hκPoly : PolyBounded
      (fun l : List IndependentSetInstance => (encList encIndependentSetInstance l).length)
      (fun l => (packVertexCover l).k) :=
    (polyBounded_packIndependentSet_vertices.add (PolyBounded.const 1)).mono fun l => by
      unfold packVertexCover IndependentSet.toVertexCover
      rw [← Graph.length_distinctVertices]
      dsimp only
      split_ifs <;> omega
  exact coNP_subset_NPPoly_of_expCompression_packing (d := 2) (by omega) (by exact_mod_cast he)
    IndependentSet_npHard isPolyEquivalence_indepSetEquiv computableInPolyTime_packVertexCover
    hκPoly (fun _ hl hrel => packVertexCover_mem_iff hl hrel) (K := 3) (E := 2)
    (fun _ _ _ hs hlen hl _ => packVertexCover_k_le_of_pow hs hlen hl) h encC

/-- **Quadratic kernelization lower bound for `VertexCover` parameterized by target `k`**
([Dell and van Melkebeek, Section 1.2, Theorem 2][DellVanMelkebeek2014]). -/
theorem coNP_subset_NPPoly_of_expKernel_VertexCover_param {e : ℝ} (he : e < 2)
    (h : HasExpKernel encVertexCoverInstance (fun x => x.k) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param he h.hasExpOracleProtocol encC

/-- **Quadratic sparsification lower bound for `IndependentSet` parameterized by `|V|`.** -/
theorem coNP_subset_NPPoly_of_expOracleProtocol_IndependentSet_vertices {e : ℝ} (he : e < 2)
    (h : HasExpOracleProtocol encIndependentSetInstance
      (fun x => x.graph.distinctVertices.length) IndependentSet e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expOracleProtocol_packing (d := 2) (by omega) (by exact_mod_cast he)
    IndependentSet_npHard isPolyEquivalence_indepSetEquiv computableInPolyTime_packIndependentSet
    (fun _ hl hrel => packIndependentSet_mem_iff hl hrel) (K := 2) (E := 2)
    (fun _ _ _ hs hlen hl _ => packIndependentSet_vertices_le_of_pow hs hlen hl) h encC

/-- Polynomial-hierarchy collapse `PH = Σ₃` ([Yap][Yap1983]) from any `O(|V| ^ e)` (`e < 2`)
oracle communication protocol for `VertexCover`. -/
theorem PH_eq_SigmaP_three_of_expOracleProtocol_VertexCover_vertices {e : ℝ} (he : e < 2)
    (h : HasExpOracleProtocol encVertexCoverInstance
      (fun x => x.graph.distinctVertices.length) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly
    (coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_vertices he h)

/-- Polynomial-hierarchy collapse `PH = Σ₃` ([Yap][Yap1983]) from any `O(k ^ e)` (`e < 2`) oracle
communication protocol for `VertexCover`. -/
theorem PH_eq_SigmaP_three_of_expOracleProtocol_VertexCover_param {e : ℝ} (he : e < 2)
    (h : HasExpOracleProtocol encVertexCoverInstance (fun x => x.k) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly
    (coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param he h)

/-! ### Matching upper bounds (non-vacuity and sharpness at exponent `2`) -/

/-- Adjacency-matrix bit-string representation of a `VertexCover` instance of length
`|V| ^ 2 + |V| + 3`: unary prefix encoding `(q, |V|)` with `q = min (|V| + 1) k`, followed by the
`|V| × |V|` adjacency bits on `distinctVertices`. -/
@[expose] def vertexCoverMatrixCode (x : VertexCoverInstance) : List Bool :=
  let vs := x.graph.distinctVertices
  let n := vs.length
  let q := min (n + 1) x.k
  List.replicate q true ++ [false] ++ List.replicate (n + 1 - q) true ++ [false] ++
    (List.range n).flatMap fun u =>
      (List.range n).map fun v => x.graph.adjBool (vs.getD u 0) (vs.getD v 0)

theorem length_vertexCoverMatrixCode (x : VertexCoverInstance) :
    (vertexCoverMatrixCode x).length =
      x.graph.distinctVertices.length ^ 2 + x.graph.distinctVertices.length + 3 := by
  unfold vertexCoverMatrixCode
  dsimp only
  have hq : min (x.graph.distinctVertices.length + 1) x.k ≤ x.graph.distinctVertices.length + 1 :=
    Nat.min_le_left _ _
  have hflat : ((List.range x.graph.distinctVertices.length).flatMap fun u =>
      (List.range x.graph.distinctVertices.length).map fun v =>
        x.graph.adjBool (x.graph.distinctVertices.getD u 0)
          (x.graph.distinctVertices.getD v 0)).length =
      x.graph.distinctVertices.length * x.graph.distinctVertices.length := by
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  simp only [List.length_append, List.length_replicate, List.length_singleton, hflat, sq]
  omega

private theorem replicate_true_append_false_inj : ∀ {a b : ℕ} {r₁ r₂ : List Bool},
    List.replicate a true ++ false :: r₁ = List.replicate b true ++ false :: r₂ →
      a = b ∧ r₁ = r₂
  | 0, 0, _, _, h => ⟨rfl, by simpa using h⟩
  | 0, b + 1, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, b + 1, _, _, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hab, hr⟩ := replicate_true_append_false_inj h
    exact ⟨hab ▸ rfl, hr⟩

private theorem matrixCode_decode_eq {x y : VertexCoverInstance}
    (heq : vertexCoverMatrixCode x = vertexCoverMatrixCode y) :
    let n := x.graph.distinctVertices.length
    min (n + 1) x.k = min (y.graph.distinctVertices.length + 1) y.k ∧
    n = y.graph.distinctVertices.length ∧
    ∀ u v, u < n → v < n →
      x.graph.adjBool (x.graph.distinctVertices.getD u 0) (x.graph.distinctVertices.getD v 0) =
      y.graph.adjBool (y.graph.distinctVertices.getD u 0) (y.graph.distinctVertices.getD v 0) := by
  set n₁ := x.graph.distinctVertices.length
  set n₂ := y.graph.distinctVertices.length
  set q₁ := min (n₁ + 1) x.k
  set q₂ := min (n₂ + 1) y.k
  have hq₁ : q₁ ≤ n₁ + 1 := Nat.min_le_left _ _
  have hq₂ : q₂ ≤ n₂ + 1 := Nat.min_le_left _ _
  have h1 : List.replicate q₁ true ++ false ::
      (List.replicate (n₁ + 1 - q₁) true ++ false ::
        ((List.range n₁).flatMap fun u => (List.range n₁).map fun v =>
          x.graph.adjBool (x.graph.distinctVertices.getD u 0)
            (x.graph.distinctVertices.getD v 0))) =
      List.replicate q₂ true ++ false ::
      (List.replicate (n₂ + 1 - q₂) true ++ false ::
        ((List.range n₂).flatMap fun u => (List.range n₂).map fun v =>
          y.graph.adjBool (y.graph.distinctVertices.getD u 0)
            (y.graph.distinctVertices.getD v 0))) := by
    dsimp only [vertexCoverMatrixCode] at heq
    simpa only [n₁, n₂, q₁, q₂, List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append] using heq
  obtain ⟨hq_eq, hrest₁⟩ := replicate_true_append_false_inj h1
  obtain ⟨hr_eq, hadj_eq⟩ := replicate_true_append_false_inj hrest₁
  have hn_eq : n₁ = n₂ := by omega
  refine ⟨hq_eq, hn_eq, fun u v hu hv => ?_⟩
  have hidx (G : Graph) :
      ((List.range n₁).flatMap fun u' => (List.range n₁).map fun v' =>
          G.adjBool (G.distinctVertices.getD u' 0) (G.distinctVertices.getD v' 0)).getD
        (u * n₁ + v) false =
      G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0) := by
    let row : ℕ → List Bool := fun u' => (List.range n₁).map fun v' =>
      G.adjBool (G.distinctVertices.getD u' 0) (G.distinctVertices.getD v' 0)
    change ((List.range n₁).flatMap row).getD (u * n₁ + v) false = _
    rw [range_split hu, List.flatMap_append, List.flatMap_cons]
    have hprefLen : ((List.range u).flatMap row).length = u * n₁ := by
      simp [row, List.length_flatMap, List.map_const']
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hprefLen,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [row]; omega),
      List.getElem?_map, List.getElem?_range hv]
    rfl
  rw [← hn_eq] at hadj_eq
  rw [← hidx x.graph, ← hidx y.graph]
  exact congrArg (fun L : List Bool => L.getD (u * n₁ + v) false) hadj_eq

/-- Two `VertexCover` instances with the same `vertexCoverMatrixCode` have identical membership in
`VertexCover`. -/
theorem mem_VertexCover_iff_of_matrixCode_eq {x y : VertexCoverInstance}
    (heq : vertexCoverMatrixCode x = vertexCoverMatrixCode y) :
    x ∈ VertexCover ↔ y ∈ VertexCover := by
  obtain ⟨hq_eq, hn_eq, hadj⟩ := matrixCode_decode_eq heq
  set n₁ := x.graph.distinctVertices.length
  set n₂ := y.graph.distinctVertices.length
  let e : {v // v ∈ x.graph.vertices} ≃ {v // v ∈ y.graph.vertices} :=
    x.graph.vertexEquiv.symm.trans ((finCongr hn_eq).trans y.graph.vertexEquiv)
  have he_adj (u v : {v // v ∈ x.graph.vertices}) :
      x.graph.induced.Adj u v ↔ y.graph.induced.Adj (e u) (e v) := by
    have hxV (w : {v // v ∈ x.graph.vertices}) :
        w.val = x.graph.distinctVertices.getD (x.graph.vertexEquiv.symm w).val 0 := by
      simpa using x.graph.vertexEquiv_apply (x.graph.vertexEquiv.symm w)
    have hyV (w : {v // v ∈ x.graph.vertices}) :
        (e w).val = y.graph.distinctVertices.getD (x.graph.vertexEquiv.symm w).val 0 := by
      simpa [e] using y.graph.vertexEquiv_apply (finCongr hn_eq (x.graph.vertexEquiv.symm w))
    rw [Graph.induced_adj, Graph.induced_adj, ← Graph.adjBool_eq_true_iff,
      ← Graph.adjBool_eq_true_iff, hxV u, hxV v, hyV u, hyV v,
      hadj _ _ (x.graph.vertexEquiv.symm u).isLt (x.graph.vertexEquiv.symm v).isLt]
  by_cases hkx : x.k ≤ n₁
  · have hky : y.k = x.k := by
      have : min (n₂ + 1) y.k = x.k := hq_eq.symm.trans (Nat.min_eq_right (by omega))
      omega
    simp only [VertexCover, Set.mem_ofPred_eq, hky]
    refine ⟨fun ⟨S, hS, hc⟩ => ⟨S.map e.toEmbedding, fun u v huv => ?_, by simp [hc]⟩,
      fun ⟨S, hS, hc⟩ => ⟨S.map e.symm.toEmbedding, fun u v huv => ?_, by simp [hc]⟩⟩
    · have huv' : x.graph.induced.Adj (e.symm u) (e.symm v) :=
        (he_adj _ _).2 (by simpa using huv)
      exact (hS huv').imp (fun h => Finset.mem_map.2 ⟨_, h, by simp⟩)
        (fun h => Finset.mem_map.2 ⟨_, h, by simp⟩)
    · exact (hS ((he_adj u v).1 huv)).imp (fun h => Finset.mem_map.2 ⟨_, h, by simp⟩)
        (fun h => Finset.mem_map.2 ⟨_, h, by simp⟩)
  · have hky : ¬ y.k ≤ n₂ := by
      have : min (n₂ + 1) y.k = n₁ + 1 := hq_eq.symm.trans (Nat.min_eq_left (by omega))
      omega
    exact iff_of_false
      (fun h => hkx (by
        simpa [n₁, Graph.length_distinctVertices] using (mem_VertexCover_iff_exists_card_le.1 h).1))
      (fun h => hky (by
        simpa [n₂, Graph.length_distinctVertices] using (mem_VertexCover_iff_exists_card_le.1 h).1))

theorem computableInPolyTime_vertexCoverMatrixCode :
    ComputableInPolyTime vertexCoverMatrixCode encVertexCoverInstance encBits := by
  let encIn := encVertexCoverInstance
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph) encIn encGraph := by
    fun_prop
  have hvs : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices)
      encIn (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encIn encUnary := (length_list encNat).comp hvs
  have hq : ComputableInPolyTime
      (fun x : VertexCoverInstance => min (x.graph.distinctVertices.length + 1) x.k)
      encIn encUnary :=
    binary_min_unary' (unary_add.comp (hn.prod (const 1))) (by fun_prop)
  have hrep1 : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        List.replicate (min (x.graph.distinctVertices.length + 1) x.k) true)
      encIn encBits :=
    (ComputableInPolyTime.of_eq (f := encUnary) (encIn := encUnary) (encOut := encBits)
      fun _ => rfl).comp hq
  have hrep2 : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        List.replicate (x.graph.distinctVertices.length + 1 -
          min (x.graph.distinctVertices.length + 1) x.k) true)
      encIn encBits :=
    (ComputableInPolyTime.of_eq (f := encUnary) (encIn := encUnary) (encOut := encBits)
      fun _ => rfl).comp (unary_sub.comp ((unary_add.comp (hn.prod (const 1))).prod hq))
  have hmatList : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (List.range x.graph.distinctVertices.length).flatMap fun u =>
          (List.range x.graph.distinctVertices.length).map fun v =>
            x.graph.adjBool (x.graph.distinctVertices.getD u 0)
              (x.graph.distinctVertices.getD v 0))
      encIn (encList encBool) := by
    refine flatMapWithInput (range.comp hn) ?_
    refine mapWithInput (range.comp (hn.comp (fst encIn encUnary))) ?_
    have hG' : ComputableInPolyTime (fun p : (VertexCoverInstance × ℕ) × ℕ => p.1.1.graph)
        (encProd (encProd encIn encUnary) encUnary) encGraph :=
      hG.comp ((fst encIn encUnary).comp (fst (encProd encIn encUnary) encUnary))
    have hvs' : ComputableInPolyTime
        (fun p : (VertexCoverInstance × ℕ) × ℕ => p.1.1.graph.distinctVertices)
        (encProd (encProd encIn encUnary) encUnary) (encList encNat) :=
      hvs.comp ((fst encIn encUnary).comp (fst (encProd encIn encUnary) encUnary))
    exact Graph.computableInPolyTime_adjBool_comp hG'
      (listGetDWithInput hvs'
        ((snd encIn encUnary).comp (fst (encProd encIn encUnary) encUnary)) 0)
      (listGetDWithInput hvs' (snd (encProd encIn encUnary) encUnary) 0)
  have hmatBits : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (List.range x.graph.distinctVertices.length).flatMap fun u =>
          (List.range x.graph.distinctVertices.length).map fun v =>
            x.graph.adjBool (x.graph.distinctVertices.getD u 0)
              (x.graph.distinctVertices.getD v 0))
      encIn encBits :=
    (bits_encList_polyTime encBool).2.comp hmatList
  unfold vertexCoverMatrixCode
  exact bitsAppend
    (bitsAppend (bitsAppend (bitsAppend hrep1 (const [false])) hrep2) (const [false])) hmatBits

/-- **Tight quadratic compression upper bound for `VertexCover` parameterized by `|V|`.**
Witnesses non-vacuity and sharpness of the `O(|V| ^ (2 - ε))` lower bound. -/
theorem VertexCover_hasExpCompression_two :
    HasExpCompression encVertexCoverInstance (fun x => x.graph.distinctVertices.length)
      VertexCover 2 := by
  refine ⟨vertexCoverMatrixCode '' VertexCover, vertexCoverMatrixCode,
    fun n => n ^ 2 + n + 3, 3, ?_, fun n => ?_⟩
  · obtain ⟨t, s, ht, hs, hcomp⟩ := computableInPolyTime_vertexCoverMatrixCode
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 (ht.add hs)
    have hmono (x : VertexCoverInstance) :
        c * ((encVertexCoverInstance x).length + 1) ^ d ≤
          c * ((encVertexCoverInstance x).length + x.graph.distinctVertices.length + 1) ^ d :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
    refine ⟨⟨fun m => c * (m + 1) ^ d, by fun_prop,
        hcomp.mono (fun x => le_trans (by have := hcd (encVertexCoverInstance x).length; omega)
          (hmono x)) (fun x => le_trans (by have := hcd (encVertexCoverInstance x).length; omega)
          (hmono x))⟩,
      fun x => ⟨fun ⟨_, hy, hxy⟩ => (mem_VertexCover_iff_of_matrixCode_eq hxy).1 hy,
        fun hx => ⟨x, hx, rfl⟩⟩,
      fun x => by simp [length_vertexCoverMatrixCode]⟩
  · rw [Real.rpow_two]
    have hnat : n ^ 2 + n + 3 ≤ 3 * (n + 1) ^ 2 := by nlinarith
    exact_mod_cast hnat

/-- **Tight quadratic oracle communication protocol for `VertexCover` parameterized by `|V|`.** -/
theorem VertexCover_hasExpOracleProtocol_two :
    HasExpOracleProtocol encVertexCoverInstance (fun x => x.graph.distinctVertices.length)
      VertexCover 2 := by
  have hκ : PolyBounded (fun x : VertexCoverInstance => (encVertexCoverInstance x).length)
      (fun x => x.graph.distinctVertices.length) := by
    refine PolyBounded.self.mono fun x => ?_
    have h1 := x.graph.length_distinctVertices_le
    have h2 : (encGraph x.graph).length ≤ (encVertexCoverInstance x).length := by
      rw [encVertexCoverInstance_apply]
      exact length_le_encProd_left encGraph encNat (x.graph, x.k)
    exact h1.trans h2
  exact VertexCover_hasExpCompression_two.hasExpOracleProtocol_of_polyBounded_param hκ

/-- **Concrete polynomial-exponent kernel witness for `VertexCover` parameterized by `k`**,
obtained directly from Buss's kernel. -/
theorem VertexCover_hasExpKernel_six :
    HasExpKernel encVertexCoverInstance (fun x => x.k) VertexCover 6 :=
  ⟨VertexCover.bussKernel, fun k => 40 * (k + 1) ^ 6, 40, VertexCover.isKernelization_bussKernel,
    fun k => by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast le_rfl⟩

end Cslib.Complexity
