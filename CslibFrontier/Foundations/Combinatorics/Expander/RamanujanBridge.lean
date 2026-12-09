/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.AlonBoppana
public import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteRamanujan
public import CslibFrontier.Foundations.Combinatorics.Expander.Multigraph
public import CslibFrontier.Foundations.Combinatorics.Expander.Reindex
public import CslibFrontier.Logics.Propositional.ParitySystem.Tseitin
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Order.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure-1P Spectral Ramanujan Bridge: Alon–Boppana, MSS, Cheeger, Mixing, and Tseitin

This module unites the pure-1P spectral expander stack — `AlonBoppana` (Nilli's algebraic lower
bound), `MarcusSpielmanSrivastava` / `GodsilAndStrictRamanujan` / `BipartiteRamanujan` (infinite
`d`-regular bipartite Ramanujan families), `Cheeger` (`edgeExpansion`), `BipartiteRotation`
(bipartite expander mixing), `Expander.Multigraph` (`minBalancedCut`, connectedness), and
`ParitySystem.Tseitin` (unsatisfiable constant-degree parity systems) — into a single canonical
consumer interface:

1. **Unconditional vertex-count & logarithmic Alon–Boppana bounds (`Cslib.RotationMap`):**
   - `alonBoppana_secondEigenvalue_ge_of_pow_le`: discharges `EdgeBallSeparated` by an elementary
     shell-volume bound (`|B_r(u)| < |D|^(r + 1)`), giving
     `2 √(|D| - 1) - (2 √(|D| - 1) - 1) / (k + 1) ≤ |D| * G.secondEigenvalue` whenever
     `2 ≤ |D|` and `|D| ^ (2 * k + 4) ≤ |V|`.
   - `alonBoppana_secondEigenvalue_ge_log`: explicit logarithmic form
     `2 √(|D| - 1) - 4 (2 √(|D| - 1) - 1) / log_|D|(|V|) ≤ |D| * G.secondEigenvalue` once
     `|D| ^ 8 ≤ |V|`.
   - `eventually_alonBoppana_secondEigenvalue_ge`: asymptotic Alon–Boppana `lim inf` lower bound
     for any family of `|D|`-regular rotation maps with `|V_r| → ∞`.
   - `card_incidence_edgeEnds_of_isSimple` and `secondEigenvalue_reindex`, `edgeExpansion_reindex`,
     `isSimple_reindex`, `connected_toSimpleGraph_reindex`: transport and exact multigraph degree.
2. **Strict spectral gap, Cheeger `edgeExpansion`, connectedness, and balanced cuts for
   `IsRamanujan` (`Cslib.BipartiteRamanujan`):**
   - `two_mul_sqrt_sub_one_lt`, `nontrivialSingularValue_lt_one_of_isRamanujan`,
     `secondEigenvalue_toRotationMap_lt_one_of_isRamanujan`: strict spectral gap for `3 ≤ |D|`.
   - `le_edgeExpansion_of_isRamanujan`, `edgeExpansion_pos_of_isRamanujan`,
     `connected_toSimpleGraph_of_isRamanujan`, `le_minBalancedCut_of_isRamanujan`: Cheeger edge
     expansion `h(G) ≥ (|D| - 2 √(|D| - 1)) / 2`, unconditional connectedness of every `d`-regular
     (`d ≥ 3`) Ramanujan bipartite multigraph, and Ben-Sasson–Wigderson balanced cut
     `e(G) ≥ (|D| - 2 √(|D| - 1)) |V| / 6`, with explicit numerical bounds for `d = 3` (`> 1 / 12`)
     and `d = 4` (`> 1 / 4`), plus the Ramanujan bipartite independent-set bound
     `mul_card_le_of_isRamanujan_of_interedges_empty`.
3. **Two-sided Alon–Boppana ↔ MSS Ramanujan sandwich & exact optimality limit:**
   - `alonBoppana_ramanujan_sandwich_of_pow_le`, `alonBoppana_ramanujan_sandwich_log`, and
     `tendsto_card_mul_secondEigenvalue_of_isRamanujan` /
     `tendsto_card_mul_nontrivialSingularValue_of_isRamanujan`: for any growing `IsRamanujan`
     family of degree `d ≥ 2`, `d * λ₂(G_r) → 2 √(d - 1)` and `d * σ₂(B_r) → 2 √(d - 1)`.
   - `ramanujanTower` and `tendsto_mul_secondEigenvalue_ramanujanTower`: instantiates the exact
     optimality limit on the infinite MSS `2`-lift tower (`3 ≤ d`).
4. **Consumer-ready infinite families & constant-degree Ramanujan Tseitin bridge:**
   - `exists_ramanujan_family_edgeExpansion` and `exists_ramanujan_simpleGraph_family`: arbitrary
     size `|V| ≥ N₀` connected simple `d`-regular (`d ≥ 3`) bipartite Ramanujan graphs bundling
     Cheeger edge expansion, balanced cuts, and bipartite expander mixing.
   - `ramanujan_tseitin_properties` and `ramanujan_tseitin_unsat_family`: constant-degree `d ≥ 3`
     connected simple bipartite Ramanujan Tseitin parity systems (`ParitySystem.tseitin`) that are
     globally unsatisfiable while every proper vertex subset is satisfiable and every balanced cut
     has boundary at least `(d - 2 √(d - 1)) |V| / 6`.

## Main definitions

* `Cslib.BipartiteRamanujan.ramanujanTower`: the `r`-th connected simple `d`-regular (`3 ≤ d`)
  strict Ramanujan `BipartiteRotationMap` on `2 * d * 2 ^ r` vertices from MSS `2`-lifts.

## Main results

* `Cslib.RotationMap.alonBoppana_secondEigenvalue_ge_of_pow_le`,
  `Cslib.RotationMap.alonBoppana_secondEigenvalue_ge_log`,
  `Cslib.RotationMap.eventually_alonBoppana_secondEigenvalue_ge`: unconditional vertex-count,
  logarithmic, and asymptotic Alon–Boppana lower bounds.
* `Cslib.BipartiteRamanujan.le_edgeExpansion_of_isRamanujan`,
  `Cslib.BipartiteRamanujan.connected_toSimpleGraph_of_isRamanujan`,
  `Cslib.BipartiteRamanujan.le_minBalancedCut_of_isRamanujan`: Cheeger expansion, connectedness,
  and balanced-cut bounds for `IsRamanujan`.
* `Cslib.BipartiteRamanujan.alonBoppana_ramanujan_sandwich_log`,
  `Cslib.BipartiteRamanujan.tendsto_card_mul_secondEigenvalue_of_isRamanujan`,
  `Cslib.BipartiteRamanujan.tendsto_mul_secondEigenvalue_ramanujanTower`: two-sided Alon–Boppana
  sandwich and exact optimality limit `d * λ₂(G_r) → 2 √(d - 1)`.
* `Cslib.BipartiteRamanujan.exists_ramanujan_family_edgeExpansion`,
  `Cslib.BipartiteRamanujan.exists_ramanujan_simpleGraph_family`,
  `Cslib.BipartiteRamanujan.ramanujan_tseitin_unsat_family`: consumer-ready Ramanujan expander
  and Tseitin families of arbitrary size `N₀`.

## References

* N. Alon, *Eigenvalues and expanders*, Combinatorica 6(2):83–96 (1986)
* A. Nilli, *On the second eigenvalue of a graph*, Discrete Mathematics 91(2):207–210 (1991)
* [S. Hoory, N. Linial, and A. Wigderson, *Expander graphs and their applications*,
  Sections 2 and 5][HooryLinialWigderson2006]
* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families I: Bipartite Ramanujan
  Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
* [E. Ben-Sasson and A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
* [A. Urquhart, *Hard examples for resolution*][Urquhart1987]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.RotationMap

open Finset Filter
open scoped BigOperators Topology

/-! ### Section 1: Vertex-Count, Logarithmic, and Asymptotic Alon–Boppana Bounds -/

section AlonBoppanaVolume

private theorem reachableIn_trans {V D : Type*} (G : RotationMap V D)
    {r₁ r₂ : ℕ} {u v w : V} (h₁ : G.ReachableIn r₁ u v) (h₂ : G.ReachableIn r₂ v w) :
    G.ReachableIn (r₁ + r₂) u w := by
  induction r₂ generalizing w with
  | zero =>
    rw [reachableIn_zero] at h₂
    subst h₂
    simpa only [Nat.add_zero] using h₁
  | succ r₂ ih =>
    rcases h₂ with h₂ | ⟨x, i, hx, hxi⟩
    · exact Or.inl (ih h₂)
    · exact Or.inr ⟨x, i, ih hx, hxi⟩

private theorem reachableIn_symm {V D : Type*} (G : RotationMap V D)
    {r : ℕ} {u v : V} (h : G.ReachableIn r u v) : G.ReachableIn r v u := by
  induction r generalizing v with
  | zero =>
    rw [reachableIn_zero] at h ⊢
    exact h.symm
  | succ r ih =>
    rcases h with h | ⟨w, i, hw, hwi⟩
    · exact Or.inl (ih h)
    · have h1 : G.ReachableIn 1 v w := by
        refine Or.inr ⟨v, (G.rot (w, i)).2, rfl, ?_⟩
        rw [← hwi]
        exact G.neighbor_neighbor_rot w i
      have htr := reachableIn_trans G h1 (ih hw)
      rwa [Nat.add_comm] at htr

private def exactShell {V D : Type*} [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (u : V) : ℕ → Finset V
  | 0 => {u}
  | r + 1 => ((exactShell G u r) ×ˢ (univ : Finset D)).image fun p => G.neighbor p.1 p.2

private theorem card_exactShell_le {V D : Type*} [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (u : V) :
    ∀ r : ℕ, #(exactShell G u r) ≤ Fintype.card D ^ r
  | 0 => by simp only [exactShell, card_singleton, pow_zero, le_rfl]
  | r + 1 => by
    have ih := card_exactShell_le G u r
    refine card_image_le.trans ?_
    rw [card_product, card_univ, pow_succ]
    exact Nat.mul_le_mul_right _ ih

private theorem reachableIn_mem_biUnion_exactShell {V D : Type*} [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (u : V) :
    ∀ (r : ℕ) {v : V}, G.ReachableIn r u v → v ∈ (range (r + 1)).biUnion (exactShell G u)
  | 0, _, h => by
    rw [reachableIn_zero] at h
    subst h
    exact mem_biUnion.2 ⟨0, mem_range.2 (Nat.zero_lt_succ 0), mem_singleton_self u⟩
  | r + 1, v, h => by
    rcases h with h | ⟨w, i, hw, hwi⟩
    · obtain ⟨j, hj, hvj⟩ := mem_biUnion.1 (reachableIn_mem_biUnion_exactShell G u r h)
      exact mem_biUnion.2 ⟨j, mem_range.2 (Nat.lt_succ_of_lt (mem_range.1 hj)), hvj⟩
    · obtain ⟨j, hj, hwj⟩ := mem_biUnion.1 (reachableIn_mem_biUnion_exactShell G u r hw)
      refine mem_biUnion.2 ⟨j + 1, mem_range.2 (Nat.succ_lt_succ (mem_range.1 hj)), ?_⟩
      exact mem_image.2 ⟨(w, i), mem_product.2 ⟨hwj, mem_univ i⟩, hwi⟩

private theorem sum_pow_lt_pow_succ {d : ℕ} (hd : 2 ≤ d) :
    ∀ r : ℕ, ∑ j ∈ range (r + 1), d ^ j < d ^ (r + 1)
  | 0 => by simp only [zero_add, range_one, sum_singleton, pow_zero, pow_one]; omega
  | r + 1 => by
    have ih := sum_pow_lt_pow_succ hd r
    rw [sum_range_succ, pow_succ d (r + 1)]
    have hmul : 2 * d ^ (r + 1) ≤ d ^ (r + 1) * d := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ hd
    omega

private theorem exists_edgeBallSeparated_of_pow_le {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (hd : 2 ≤ Fintype.card D) (k : ℕ)
    (hcard : Fintype.card D ^ (2 * k + 4) ≤ Fintype.card V) :
    ∃ u₀ w₀ u₁ w₁ : V,
      (∃ i : D, G.neighbor u₀ i = w₀) ∧ (∃ i : D, G.neighbor u₁ i = w₁) ∧
      G.EdgeBallSeparated u₀ w₀ u₁ w₁ k := by
  classical
  have hDpos : 0 < Fintype.card D := by omega
  have hVpos : 0 < Fintype.card V := lt_of_lt_of_le (Nat.pow_pos hDpos) hcard
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.1 hVpos
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.1 hDpos
  let B : Finset V := (range (2 * k + 4)).biUnion (exactShell G u₀)
  have hB_lt : #B < Fintype.card V := by
    have hsum : #B ≤ ∑ j ∈ range (2 * k + 4), Fintype.card D ^ j :=
      card_biUnion_le.trans (sum_le_sum fun j _ => card_exactShell_le G u₀ j)
    exact (hsum.trans_lt (sum_pow_lt_pow_succ hd (2 * k + 3))).trans_le hcard
  have hex : ∃ u₁ : V, u₁ ∉ B := by
    by_contra hno
    push Not at hno
    have hle : Fintype.card V ≤ #B := by
      simpa only [card_univ] using card_le_card (show (univ : Finset V) ⊆ B from fun v _ => hno v)
    omega
  obtain ⟨u₁, hu₁⟩ := hex
  refine ⟨u₀, G.neighbor u₀ i₀, u₁, G.neighbor u₁ i₀, ⟨i₀, rfl⟩, ⟨i₀, rfl⟩, fun v hv₀ hv₁ => ?_⟩
  have hr₀ : G.ReachableIn (k + 2) u₀ v := by
    rcases hv₀ with h | h
    · exact Or.inl h
    · have hstep : G.ReachableIn 1 u₀ (G.neighbor u₀ i₀) := Or.inr ⟨u₀, i₀, rfl, rfl⟩
      have htr := reachableIn_trans G hstep h
      rwa [Nat.add_comm] at htr
  have hr₁ : G.ReachableIn (k + 1) v u₁ := by
    rcases hv₁ with h | h
    · exact Or.inl (reachableIn_symm G h)
    · have hrev : G.ReachableIn 1 (G.neighbor u₁ i₀) u₁ :=
        Or.inr ⟨G.neighbor u₁ i₀, (G.rot (u₁, i₀)).2, rfl, G.neighbor_neighbor_rot u₁ i₀⟩
      exact reachableIn_trans G (reachableIn_symm G h) hrev
  have htot : G.ReachableIn (2 * k + 3) u₀ u₁ := by
    have htr := reachableIn_trans G hr₀ hr₁
    rwa [show k + 2 + (k + 1) = 2 * k + 3 by omega] at htr
  exact hu₁ (reachableIn_mem_biUnion_exactShell G u₀ (2 * k + 3) htot)

/-- **Unconditional vertex-count Alon–Boppana bound** (Nilli 1991, Alon 1986; cf.
[Hoory, Linial, and Wigderson, Section 5][HooryLinialWigderson2006]): on any `|D|`-regular
multigraph (`2 ≤ |D|`) with `|D| ^ (2 * k + 4) ≤ |V|`, the second eigenvalue satisfies
`2 √(|D| - 1) - (2 √(|D| - 1) - 1) / (k + 1) ≤ |D| * G.secondEigenvalue`. -/
theorem alonBoppana_secondEigenvalue_ge_of_pow_le {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (hd : 2 ≤ Fintype.card D) (k : ℕ)
    (hcard : Fintype.card D ^ (2 * k + 4) ≤ Fintype.card V) :
    2 * Real.sqrt ((Fintype.card D : ℝ) - 1) -
      (2 * Real.sqrt ((Fintype.card D : ℝ) - 1) - 1) / ((k : ℝ) + 1) ≤
      (Fintype.card D : ℝ) * G.secondEigenvalue := by
  obtain ⟨u₀, w₀, u₁, w₁, he₀, he₁, hsep⟩ :=
    exists_edgeBallSeparated_of_pow_le G hd k hcard
  exact G.alonBoppana_secondEigenvalue_ge hd k u₀ w₀ u₁ w₁ he₀ he₁ hsep

/-- **Logarithmic Alon–Boppana bound**: on any `|D|`-regular multigraph (`2 ≤ |D|`) with
`|D| ^ 8 ≤ |V|`,
`2 √(|D| - 1) - 4 (2 √(|D| - 1) - 1) / log_|D|(|V|) ≤ |D| * G.secondEigenvalue`. -/
theorem alonBoppana_secondEigenvalue_ge_log {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (hd : 2 ≤ Fintype.card D)
    (hcard : Fintype.card D ^ 8 ≤ Fintype.card V) :
    2 * Real.sqrt ((Fintype.card D : ℝ) - 1) -
      4 * (2 * Real.sqrt ((Fintype.card D : ℝ) - 1) - 1) /
        Real.logb (Fintype.card D : ℝ) (Fintype.card V : ℝ) ≤
      (Fintype.card D : ℝ) * G.secondEigenvalue := by
  set d : ℕ := Fintype.card D
  set n : ℕ := Fintype.card V
  have hd1 : 1 < d := by omega
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by omega)) hcard
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  set L : ℕ := Nat.log d n
  have hL8 : 8 ≤ L := (Nat.le_log_iff_pow_le hd1 hn_pos.ne').2 hcard
  set k : ℕ := (L - 4) / 2
  have hpow : d ^ (2 * k + 4) ≤ n :=
    (Nat.pow_le_pow_right (by omega) (show 2 * k + 4 ≤ L by omega)).trans
      (Nat.pow_log_le_self d hn_pos.ne')
  have hbase := G.alonBoppana_secondEigenvalue_ge_of_pow_le hd k hpow
  have hlog_ge8 : (8 : ℝ) ≤ Real.logb (d : ℝ) (n : ℝ) := by
    have hcast : ((d : ℝ) ^ 8) ≤ (n : ℝ) := by exact_mod_cast hcard
    have h1 := Real.logb_le_logb_of_le hd_gt1 (by positivity) hcast
    rwa [Real.logb_pow, Real.logb_self_eq_one hd_gt1, mul_one] at h1
  have hlog_lt : Real.logb (d : ℝ) (n : ℝ) < (L : ℝ) + 1 := by
    have hlt : (n : ℝ) < (d : ℝ) ^ (L + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self hd1 n
    have h1 := Real.logb_lt_logb hd_gt1 hn_posR hlt
    rw [Real.logb_pow, Real.logb_self_eq_one hd_gt1, mul_one] at h1
    simpa only [Nat.cast_add, Nat.cast_one] using h1
  have hk_ge : Real.logb (d : ℝ) (n : ℝ) / 4 ≤ (k : ℝ) + 1 := by
    have h2k : (L : ℝ) - 3 ≤ 2 * ((k : ℝ) + 1) := by
      have : L ≤ 2 * (k + 1) + 3 := by omega
      have hR : (L : ℝ) ≤ 2 * ((k : ℝ) + 1) + 3 := by exact_mod_cast this
      linarith
    linarith
  have hnum_nn : 0 ≤ 2 * Real.sqrt ((d : ℝ) - 1) - 1 := by
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h1 : (1 : ℝ) ≤ Real.sqrt ((d : ℝ) - 1) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (d : ℝ) - 1 by linarith)
    linarith
  have hlog_pos : 0 < Real.logb (d : ℝ) (n : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiv :
      (2 * Real.sqrt ((d : ℝ) - 1) - 1) / ((k : ℝ) + 1) ≤
        4 * (2 * Real.sqrt ((d : ℝ) - 1) - 1) / Real.logb (d : ℝ) (n : ℝ) := by
    rw [div_le_div_iff₀ hk_pos hlog_pos]
    nlinarith [mul_le_mul_of_nonneg_left hk_ge hnum_nn]
  linarith

/-- **Asymptotic Alon–Boppana theorem**: for any family of `|D|`-regular multigraphs (`2 ≤ |D|`)
whose vertex counts tend to `∞`, `|D| * λ₂(G_r)` is eventually at least `2 √(|D| - 1) - ε` for
every `ε > 0`. -/
theorem eventually_alonBoppana_secondEigenvalue_ge {ι D : Type*} {V : ι → Type*}
    [∀ r, Fintype (V r)] [Fintype D] (hd : 2 ≤ Fintype.card D)
    (G : ∀ r, RotationMap (V r) D) {l : Filter ι}
    (hcard : Tendsto (fun r => Fintype.card (V r)) l atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in l,
      2 * Real.sqrt ((Fintype.card D : ℝ) - 1) - ε ≤
        (Fintype.card D : ℝ) * (G r).secondEigenvalue := by
  set c : ℝ := 2 * Real.sqrt ((Fintype.card D : ℝ) - 1) - 1
  obtain ⟨k, hk⟩ := exists_nat_gt (c / ε)
  have hce : c / ((k : ℝ) + 1) ≤ ε := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hk_pos]
    have h1 : c < (k : ℝ) * ε := (div_lt_iff₀ hε).1 hk
    nlinarith
  refine (hcard.eventually_ge_atTop (Fintype.card D ^ (2 * k + 4))).mono fun r hr => ?_
  have hab := (G r).alonBoppana_secondEigenvalue_ge_of_pow_le hd k hr
  linarith

end AlonBoppanaVolume

/-! ### Section 2: Reindex Preservation & Exact Multigraph Incidence for Simple Rotation Maps -/

section ReindexAndSimple

/-- Vertex reindexing preserves `secondEigenvalue`. -/
@[simp]
theorem secondEigenvalue_reindex {V W D : Type*} [Fintype V] [Fintype W] [Fintype D]
    (G : RotationMap V D) (e : V ≃ W) :
    (G.reindex e).secondEigenvalue = G.secondEigenvalue := by
  have he (f : W → ℝ) : (𝔼 v, f (e v)) = 𝔼 w, f w :=
    Fintype.expect_equiv e _ _ fun _ => rfl
  have hs (f : V → ℝ) : (𝔼 w, f (e.symm w)) = 𝔼 v, f v :=
    Fintype.expect_equiv e.symm _ _ fun _ => rfl
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : Subsingleton W := e.symm.injective.subsingleton
    rw [secondEigenvalue_eq_zero_of_subsingleton, secondEigenvalue_eq_zero_of_subsingleton]
  · have : Nontrivial W := e.injective.nontrivial
    refine le_antisymm ?_ ?_
    · refine ((G.reindex e).secondEigenvalue_le_iff).2 fun f hf => ?_
      have h := G.expect_mul_walk_le_secondEigenvalue_mul (f := f ∘ e)
        (by simpa only [Function.comp_def, he] using hf)
      have hlhs : (𝔼 w : W, f w * (G.reindex e).walk f w) =
          𝔼 v : V, (f ∘ e) v * G.walk (f ∘ e) v := by
        rw [← he (fun w => f w * (G.reindex e).walk f w)]
        exact Finset.expect_congr rfl fun v _ => by
          simp only [walk_reindex, Function.comp_apply, Equiv.symm_apply_apply]
      rw [hlhs, ← he (fun w => f w ^ 2)]
      exact h
    · refine (G.secondEigenvalue_le_iff).2 fun f hf => ?_
      have h := (G.reindex e).expect_mul_walk_le_secondEigenvalue_mul (f := f ∘ e.symm)
        (by simpa only [Function.comp_def, hs] using hf)
      have hlhs : (𝔼 v : V, f v * G.walk f v) =
          𝔼 w : W, (f ∘ e.symm) w * (G.reindex e).walk (f ∘ e.symm) w := by
        rw [← hs (fun v => f v * G.walk f v)]
        exact Finset.expect_congr rfl fun w _ => by
          have hcomp : (f ∘ e.symm) ∘ e = f := funext fun v => by
            simp only [Function.comp_apply, Equiv.symm_apply_apply]
          simp only [walk_reindex, hcomp, Function.comp_apply]
      rw [hlhs, ← hs (fun v => f v ^ 2)]
      exact h

private theorem card_interedges_reindex {V W D : Type*} [Fintype V] [Fintype W] [Fintype D]
    [DecidableEq V] [DecidableEq W] (G : RotationMap V D) (e : V ≃ W) (S : Finset W) :
    #((G.reindex e).interedges S Sᶜ) = #(G.interedges (S.map e.symm.toEmbedding)
      (S.map e.symm.toEmbedding)ᶜ) := by
  refine Finset.card_bij (fun p _ => (e.symm p.1, p.2))
    (fun p hp => ?_) (fun p _ q _ h => ?_) (fun p hp => ?_)
  · rw [mem_interedges] at hp ⊢
    refine ⟨Finset.mem_map.2 ⟨p.1, hp.1, rfl⟩, mem_compl.2 fun hc => ?_⟩
    obtain ⟨w, hw, hweq⟩ := Finset.mem_map.1 hc
    have hEq : (G.reindex e).neighbor p.1 p.2 = w := by
      simpa only [neighbor_reindex, Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using
        congrArg e hweq.symm
    exact (mem_compl.1 hp.2) (hEq ▸ hw)
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.symm.injective h.1) h.2
  · rw [mem_interedges] at hp
    obtain ⟨w, hw, hweq⟩ := Finset.mem_map.1 hp.1
    refine ⟨(w, p.2), mem_interedges.2 ⟨hw, mem_compl.2 fun hc => ?_⟩, Prod.ext hweq rfl⟩
    refine (mem_compl.1 hp.2) (Finset.mem_map.2 ⟨(G.reindex e).neighbor w p.2, hc, ?_⟩)
    simp only [neighbor_reindex, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    exact congrArg (fun v => G.neighbor v p.2) hweq

/-- Vertex reindexing preserves `edgeExpansion`. -/
@[simp]
theorem edgeExpansion_reindex {V W D : Type*} [Fintype V] [Fintype W] [Fintype D]
    [DecidableEq V] [DecidableEq W] (G : RotationMap V D) (e : V ≃ W) :
    (G.reindex e).edgeExpansion = G.edgeExpansion := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : Subsingleton W := e.symm.injective.subsingleton
    rw [edgeExpansion_eq_zero_of_subsingleton, edgeExpansion_eq_zero_of_subsingleton]
  · have : Nontrivial W := e.injective.nontrivial
    have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e
    refine le_antisymm ?_ ?_
    · refine G.le_edgeExpansion_iff.2 fun S hS => ?_
      let T : Finset W := S.map e.toEmbedding
      have hT : 2 * #T ≤ Fintype.card W := by
        simpa only [T, card_map, hcard] using hS
      have hbd := (G.reindex e).edgeExpansion_mul_card_le hT
      have hmap : T.map e.symm.toEmbedding = S := by
        ext v
        simp only [T, Finset.mem_map, Equiv.toEmbedding_apply]
        exact ⟨by rintro ⟨w, ⟨u, hu, rfl⟩, h⟩; rw [← h, e.symm_apply_apply]; exact hu,
          fun hv => ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩⟩
      rw [card_interedges_reindex, hmap] at hbd
      simpa only [T, card_map] using hbd
    · refine (G.reindex e).le_edgeExpansion_iff.2 fun S hS => ?_
      have hS' : 2 * #(S.map e.symm.toEmbedding) ≤ Fintype.card V := by
        simpa only [card_map, hcard] using hS
      have hbd := G.edgeExpansion_mul_card_le hS'
      rw [card_interedges_reindex]
      simpa only [card_map] using hbd

/-- Vertex reindexing preserves `IsSimple`. -/
theorem isSimple_reindex {V W D : Type*} {G : RotationMap V D}
    (hG : G.IsSimple) (e : V ≃ W) : (G.reindex e).IsSimple :=
  ⟨fun w i h => hG.neighbor_ne (e.symm w) i
      (e.injective (by simpa only [neighbor_reindex, Equiv.apply_symm_apply] using h)),
   fun w _ _ h => hG.neighbor_injective (e.symm w) (e.injective h)⟩

/-- Vertex reindexing preserves connectedness of the underlying simple graph. -/
theorem connected_toSimpleGraph_reindex {V W D : Type*} {G : RotationMap V D}
    (hG : G.toSimpleGraph.Connected) (e : V ≃ W) :
    (G.reindex e).toSimpleGraph.Connected := by
  refine hG.map ⟨e, ?_⟩ e.surjective
  rintro u v ⟨hne, i, hi⟩
  refine ⟨fun h => hne (e.injective h), i, ?_⟩
  simp only [neighbor_reindex, Equiv.symm_apply_apply, hi]

/-- On a simple `D`-regular rotation map, every vertex has exact multigraph incidence degree
`|D|`. -/
theorem card_incidence_edgeEnds_of_isSimple {V D : Type*} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] {G : RotationMap V D} (hG : G.IsSimple) (v : V) :
    #(Multigraph.incidence G.edgeEnds v) = Fintype.card D := by
  refine le_antisymm (G.card_incidence_edgeEnds_le v) ?_
  let f : D → G.edges := fun i => ⟨s((v, i), G.rot (v, i)), G.mk_mem_edges (v, i)⟩
  have hmem : ∀ i : D, f i ∈ Multigraph.incidence G.edgeEnds v := fun i => by
    rw [Multigraph.mem_incidence_of_ends_eq (show G.edgeEnds (f i) = s(v, G.neighbor v i) from rfl)]
    exact ⟨Or.inl rfl, (hG.neighbor_ne v i).symm⟩
  have hinj : Function.Injective f := fun i j h => by
    have hEq : s((v, i), G.rot (v, i)) = s((v, j), G.rot (v, j)) := congrArg Subtype.val h
    rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact congrArg Prod.snd h1
    · exact False.elim (hG.neighbor_ne v j (congrArg Prod.fst h1).symm)
  calc Fintype.card D = #(univ.image f) := by
        rw [card_image_of_injective _ hinj, card_univ]
    _ ≤ #(Multigraph.incidence G.edgeEnds v) :=
        card_le_card fun e he => by
          obtain ⟨i, -, rfl⟩ := mem_image.1 he
          exact hmem i

end ReindexAndSimple

end Cslib.RotationMap

namespace Cslib.BipartiteRamanujan

open Finset Filter Cslib.RotationMap Cslib.BipartiteRotationMap
open scoped BigOperators Topology

/-! ### Section 3: Strict Spectral Gap, Cheeger Expansion, Connectedness & Independent Sets -/

section SpectralGapAndCheeger

/-- Strict Ramanujan spectral gap for every degree `d ≥ 3`: `2 √(d - 1) < d`. -/
theorem two_mul_sqrt_sub_one_lt {d : ℕ} (hd : 3 ≤ d) :
    2 * Real.sqrt ((d : ℝ) - 1) < (d : ℝ) := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsq : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 < (d : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  nlinarith [Real.sqrt_nonneg ((d : ℝ) - 1)]

/-- Every `|D|`-regular (`3 ≤ |D|`) Ramanujan bipartite multigraph has strict singular-value gap
`σ₂(B) < 1`. -/
theorem nontrivialSingularValue_lt_one_of_isRamanujan {L R D : Type*} [Fintype L] [Fintype R]
    [Fintype D] (hd : 3 ≤ Fintype.card D) {B : BipartiteRotationMap L R D}
    (hB : IsRamanujan B) :
    B.nontrivialSingularValue < 1 := by
  have hd_pos : (0 : ℝ) < (Fintype.card D : ℝ) := Nat.cast_pos.2 (by omega)
  exact hB.trans_lt ((div_lt_one hd_pos).2 (two_mul_sqrt_sub_one_lt hd))

/-- Every `|D|`-regular (`3 ≤ |D|`) Ramanujan bipartite multigraph has strict second-eigenvalue gap
`λ₂(B.toRotationMap) < 1`. -/
theorem secondEigenvalue_toRotationMap_lt_one_of_isRamanujan {L R D : Type*} [Fintype L]
    [Fintype R] [Fintype D] (hd : 3 ≤ Fintype.card D) {B : BipartiteRotationMap L R D}
    (hB : IsRamanujan B) :
    B.toRotationMap.secondEigenvalue < 1 := by
  have : Nonempty D := Fintype.card_pos_iff.1 (by omega)
  exact (secondEigenvalue_toRotationMap_le_nontrivialSingularValue B).trans_lt
    (nontrivialSingularValue_lt_one_of_isRamanujan hd hB)

/-- Unnormalized upper spectral bound for `IsRamanujan`, matching `AlonBoppana`:
`|D| * λ₂(B.toRotationMap) ≤ 2 √(|D| - 1)`. -/
theorem card_mul_secondEigenvalue_le_of_isRamanujan {L R D : Type*} [Fintype L] [Fintype R]
    [Fintype D] [Nonempty D] {B : BipartiteRotationMap L R D} (hB : IsRamanujan B) :
    (Fintype.card D : ℝ) * B.toRotationMap.secondEigenvalue ≤
      2 * Real.sqrt ((Fintype.card D : ℝ) - 1) := by
  have hd_pos : (0 : ℝ) < (Fintype.card D : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hmul := mul_le_mul_of_nonneg_left (secondEigenvalue_toRotationMap_le_of_isRamanujan hB)
    hd_pos.le
  rwa [mul_div_cancel₀ _ hd_pos.ne'] at hmul

/-- **Cheeger edge-expansion lower bound for `IsRamanujan`**: on any nonempty `|D|`-regular
Ramanujan bipartite multigraph, `(|D| - 2 √(|D| - 1)) / 2 ≤ h(B.toRotationMap)`. -/
theorem le_edgeExpansion_of_isRamanujan {L R D : Type*} [Fintype L] [Fintype R] [Fintype D]
    [DecidableEq L] [DecidableEq R] [Nonempty L] [Nonempty D]
    {B : BipartiteRotationMap L R D} (hB : IsRamanujan B) :
    ((Fintype.card D : ℝ) - 2 * Real.sqrt ((Fintype.card D : ℝ) - 1)) / 2 ≤
      B.toRotationMap.edgeExpansion := by
  have hR_pos : 0 < Fintype.card R := B.card_left_eq_card_right ▸ Fintype.card_pos
  obtain ⟨u⟩ := ‹Nonempty L›
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 hR_pos
  have : Nontrivial (L ⊕ R) := ⟨⟨Sum.inl u, Sum.inr v, Sum.inl_ne_inr⟩⟩
  have hcheeg := B.toRotationMap.card_mul_one_sub_secondEigenvalue_div_two_le_edgeExpansion
  have hmul := card_mul_secondEigenvalue_le_of_isRamanujan hB
  linarith

/-- Positive Cheeger edge expansion for every nonempty `|D|`-regular (`3 ≤ |D|`) Ramanujan
bipartite multigraph. -/
theorem edgeExpansion_pos_of_isRamanujan {L R D : Type*} [Fintype L] [Fintype R] [Fintype D]
    [DecidableEq L] [DecidableEq R] [Nonempty L] (hd : 3 ≤ Fintype.card D)
    {B : BipartiteRotationMap L R D} (hB : IsRamanujan B) :
    0 < B.toRotationMap.edgeExpansion := by
  have : Nonempty D := Fintype.card_pos_iff.1 (by omega)
  have hgap := two_mul_sqrt_sub_one_lt hd
  linarith [le_edgeExpansion_of_isRamanujan hB]

/-- Every nonempty `|D|`-regular (`3 ≤ |D|`) Ramanujan bipartite multigraph is **connected**
(without assuming simplicity). -/
theorem connected_toSimpleGraph_of_isRamanujan {L R D : Type*} [Fintype L] [Fintype R]
    [Fintype D] [Nonempty L] (hd : 3 ≤ Fintype.card D)
    {B : BipartiteRotationMap L R D} (hB : IsRamanujan B) :
    B.toRotationMap.toSimpleGraph.Connected := by
  classical
  exact B.toRotationMap.connected_toSimpleGraph_of_edgeExpansion_pos
    (edgeExpansion_pos_of_isRamanujan hd hB)

/-- **Ben-Sasson–Wigderson balanced-cut lower bound for `IsRamanujan`**:
`(|D| - 2 √(|D| - 1)) |V| / 6 ≤ e(B.toRotationMap.edgeEnds)`. -/
theorem le_minBalancedCut_of_isRamanujan {L R D : Type*} [Fintype L] [Fintype R] [Fintype D]
    [DecidableEq L] [DecidableEq R] [DecidableEq D] [Nonempty L] [Nonempty D]
    {B : BipartiteRotationMap L R D} (hB : IsRamanujan B) :
    ((Fintype.card D : ℝ) - 2 * Real.sqrt ((Fintype.card D : ℝ) - 1)) *
        (Fintype.card (L ⊕ R) : ℝ) / 6 ≤
      Cslib.Multigraph.minBalancedCut B.toRotationMap.edgeEnds := by
  have h1 := le_edgeExpansion_of_isRamanujan hB
  have h2 := B.toRotationMap.edgeExpansion_mul_card_div_three_le_minBalancedCut
  have hV : (0 : ℝ) ≤ (Fintype.card (L ⊕ R) : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem lt_ramanujan_gap_of_sq_lt {a d c : ℝ} (ha : 0 ≤ a)
    (hsq : 4 * a < (d - 2 * c) ^ 2) (hnn : 0 ≤ d - 2 * c) :
    c < (d - 2 * Real.sqrt a) / 2 := by
  have hsq' : (2 * Real.sqrt a) ^ 2 < (d - 2 * c) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha]
    linarith
  have hlt : 2 * Real.sqrt a < d - 2 * c := by nlinarith [Real.sqrt_nonneg a]
  linarith

/-- Explicit numerical Cheeger gap for cubic (`d = 3`) Ramanujan graphs:
`1 / 12 < (3 - 2 √2) / 2`. -/
theorem one_div_twelve_lt_ramanujan_gap_three :
    (1 : ℝ) / 12 < (3 - 2 * Real.sqrt 2) / 2 :=
  lt_ramanujan_gap_of_sq_lt (by norm_num) (by norm_num) (by norm_num)

/-- Explicit numerical Cheeger gap for `4`-regular Ramanujan graphs:
`1 / 4 < (4 - 2 √3) / 2`. -/
theorem one_div_four_lt_ramanujan_gap_four :
    (1 : ℝ) / 4 < (4 - 2 * Real.sqrt 3) / 2 :=
  lt_ramanujan_gap_of_sq_lt (by norm_num) (by norm_num) (by norm_num)

private theorem lt_edgeExpansion_of_isRamanujan_of_card_eq {L R D : Type*} [Fintype L]
    [Fintype R] [Fintype D] [DecidableEq L] [DecidableEq R] [Nonempty L]
    {d : ℕ} (hd0 : 0 < d) (hd : Fintype.card D = d) {B : BipartiteRotationMap L R D}
    (hB : IsRamanujan B) {c : ℝ}
    (hc : c < ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) / 2) :
    c < B.toRotationMap.edgeExpansion := by
  have : Nonempty D := Fintype.card_pos_iff.1 (by omega)
  have h := le_edgeExpansion_of_isRamanujan hB
  rw [hd] at h
  exact hc.trans_le h

/-- Every nonempty cubic (`|D| = 3`) Ramanujan bipartite multigraph has Cheeger edge expansion
strictly greater than `1 / 12`. -/
theorem one_div_twelve_lt_edgeExpansion_of_isRamanujan {L R D : Type*} [Fintype L] [Fintype R]
    [Fintype D] [DecidableEq L] [DecidableEq R] [Nonempty L] (hd : Fintype.card D = 3)
    {B : BipartiteRotationMap L R D} (hB : IsRamanujan B) :
    (1 : ℝ) / 12 < B.toRotationMap.edgeExpansion :=
  lt_edgeExpansion_of_isRamanujan_of_card_eq (by decide) hd hB <| by
    simpa only [Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num] using
      one_div_twelve_lt_ramanujan_gap_three

/-- Every nonempty `4`-regular (`|D| = 4`) Ramanujan bipartite multigraph has Cheeger edge
expansion strictly greater than `1 / 4`. -/
theorem one_div_four_lt_edgeExpansion_of_isRamanujan {L R D : Type*} [Fintype L] [Fintype R]
    [Fintype D] [DecidableEq L] [DecidableEq R] [Nonempty L] (hd : Fintype.card D = 4)
    {B : BipartiteRotationMap L R D} (hB : IsRamanujan B) :
    (1 : ℝ) / 4 < B.toRotationMap.edgeExpansion :=
  lt_edgeExpansion_of_isRamanujan_of_card_eq (by decide) hd hB <| by
    simpa only [Nat.cast_ofNat, show (4 : ℝ) - 1 = 3 by norm_num] using
      one_div_four_lt_ramanujan_gap_four

/-- **Bipartite independent-set (zero-interedge) bound for `IsRamanujan`**: if there are no edges
between `U ⊆ L` and `W ⊆ R`, then `|D|² |U| |W| ≤ 4 (|D| - 1) |L|²`. -/
theorem mul_card_le_of_isRamanujan_of_interedges_empty {L R D : Type*} [Fintype L] [Fintype R]
    [Fintype D] [DecidableEq R] [Nonempty D] {B : BipartiteRotationMap L R D}
    (hB : IsRamanujan B) {U : Finset L} {W : Finset R} (hempty : B.interedges U W = ∅) :
    (Fintype.card D : ℝ) ^ 2 * (#U : ℝ) * #W ≤
      4 * ((Fintype.card D : ℝ) - 1) * (Fintype.card L : ℝ) ^ 2 := by
  rcases (Fintype.card L).eq_zero_or_pos with hL0 | hLpos
  · have : IsEmpty L := Fintype.card_eq_zero_iff.1 hL0
    simp [Subsingleton.elim U ∅]
  have hL : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.2 hLpos
  have hd1 : (0 : ℝ) ≤ (Fintype.card D : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card D := Nat.one_le_cast.2 Fintype.card_pos
    linarith
  have hem := abs_card_interedges_sub_le_mul_sqrt_of_isRamanujan hB U W
  rw [hempty, card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hem
  have hmul : (Fintype.card D : ℝ) * #U * #W ≤
      2 * Real.sqrt ((Fintype.card D : ℝ) - 1) * Real.sqrt ((#U : ℝ) * #W) * Fintype.card L := by
    rwa [div_le_iff₀ hL] at hem
  have hsq := pow_le_pow_left₀ (by positivity) hmul 2
  have hrhs :
      (2 * Real.sqrt ((Fintype.card D : ℝ) - 1) * Real.sqrt ((#U : ℝ) * #W) *
          Fintype.card L) ^ 2 =
        (4 * ((Fintype.card D : ℝ) - 1) * (Fintype.card L : ℝ) ^ 2) * ((#U : ℝ) * #W) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd1, Real.sq_sqrt (by positivity)]
    ring
  rw [hrhs] at hsq
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (#U : ℝ) * #W by positivity) with hUW | hUW
  · have hzero : (Fintype.card D : ℝ) ^ 2 * (#U : ℝ) * #W = 0 := by
      rw [mul_assoc, ← hUW, mul_zero]
    rw [hzero]
    positivity
  · have hleft : ((Fintype.card D : ℝ) * #U * #W) ^ 2 =
        ((Fintype.card D : ℝ) ^ 2 * (#U : ℝ) * #W) * ((#U : ℝ) * #W) := by ring
    rw [hleft] at hsq
    exact le_of_mul_le_mul_right hsq hUW

end SpectralGapAndCheeger

/-! ### Section 4: Two-Sided Alon–Boppana ↔ Ramanujan Sandwich & Exact Optimality Limit -/

section AlonBoppanaSandwich

/-- **Finite-size Alon–Boppana ↔ Ramanujan sandwich (integer radius form)**: on any `|D|`-regular
(`2 ≤ |D|`) Ramanujan bipartite multigraph with `|D| ^ (2 * k + 4) ≤ |L ⊕ R|`,
`2 √(|D| - 1) - (2 √(|D| - 1) - 1) / (k + 1) ≤ |D| * λ₂(B.toRotationMap) ≤ 2 √(|D| - 1)`. -/
theorem alonBoppana_ramanujan_sandwich_of_pow_le {L R D : Type*} [Fintype L] [Fintype R]
    [Fintype D] (hd : 2 ≤ Fintype.card D) {B : BipartiteRotationMap L R D}
    (hB : IsRamanujan B) (k : ℕ)
    (hcard : Fintype.card D ^ (2 * k + 4) ≤ Fintype.card (L ⊕ R)) :
    2 * Real.sqrt ((Fintype.card D : ℝ) - 1) -
        (2 * Real.sqrt ((Fintype.card D : ℝ) - 1) - 1) / ((k : ℝ) + 1) ≤
      (Fintype.card D : ℝ) * B.toRotationMap.secondEigenvalue ∧
    (Fintype.card D : ℝ) * B.toRotationMap.secondEigenvalue ≤
      2 * Real.sqrt ((Fintype.card D : ℝ) - 1) := by
  have : Nonempty D := Fintype.card_pos_iff.1 (by omega)
  exact ⟨B.toRotationMap.alonBoppana_secondEigenvalue_ge_of_pow_le hd k hcard,
    card_mul_secondEigenvalue_le_of_isRamanujan hB⟩

/-- **Logarithmic Alon–Boppana ↔ Ramanujan sandwich**: on any `|D|`-regular (`2 ≤ |D|`) Ramanujan
bipartite multigraph with `|D| ^ 8 ≤ |L ⊕ R|`,
`2 √(|D| - 1) - 4 (2 √(|D| - 1) - 1) / log_|D|(|L ⊕ R|) ≤ |D| * λ₂ ≤ 2 √(|D| - 1)`. -/
theorem alonBoppana_ramanujan_sandwich_log {L R D : Type*} [Fintype L] [Fintype R]
    [Fintype D] (hd : 2 ≤ Fintype.card D) {B : BipartiteRotationMap L R D}
    (hB : IsRamanujan B)
    (hcard : Fintype.card D ^ 8 ≤ Fintype.card (L ⊕ R)) :
    2 * Real.sqrt ((Fintype.card D : ℝ) - 1) -
        4 * (2 * Real.sqrt ((Fintype.card D : ℝ) - 1) - 1) /
          Real.logb (Fintype.card D : ℝ) (Fintype.card (L ⊕ R) : ℝ) ≤
      (Fintype.card D : ℝ) * B.toRotationMap.secondEigenvalue ∧
    (Fintype.card D : ℝ) * B.toRotationMap.secondEigenvalue ≤
      2 * Real.sqrt ((Fintype.card D : ℝ) - 1) := by
  have : Nonempty D := Fintype.card_pos_iff.1 (by omega)
  exact ⟨B.toRotationMap.alonBoppana_secondEigenvalue_ge_log hd hcard,
    card_mul_secondEigenvalue_le_of_isRamanujan hB⟩

/-- **Exact Alon–Boppana optimality limit for any growing `IsRamanujan` family**: if
`B_r : BipartiteRotationMap (L r) (R r) D` (`2 ≤ |D|`) satisfies `IsRamanujan (B r)` for all `r`
and `|L r ⊕ R r| → ∞`, then `|D| * λ₂((B r).toRotationMap) → 2 √(|D| - 1)`. -/
theorem tendsto_card_mul_secondEigenvalue_of_isRamanujan {ι D : Type*} {L R : ι → Type*}
    [∀ r, Fintype (L r)] [∀ r, Fintype (R r)] [Fintype D] (hd : 2 ≤ Fintype.card D)
    (B : ∀ r, BipartiteRotationMap (L r) (R r) D) (hB : ∀ r, IsRamanujan (B r))
    {l : Filter ι}
    (hcard : Tendsto (fun r => Fintype.card (L r ⊕ R r)) l atTop) :
    Tendsto (fun r => (Fintype.card D : ℝ) * (B r).toRotationMap.secondEigenvalue) l
      (nhds (2 * Real.sqrt ((Fintype.card D : ℝ) - 1))) := by
  have : Nonempty D := Fintype.card_pos_iff.1 (by omega)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hε : 0 < (2 * Real.sqrt ((Fintype.card D : ℝ) - 1) - a) / 2 := by linarith
    refine (eventually_alonBoppana_secondEigenvalue_ge hd (fun r => (B r).toRotationMap)
      hcard hε).mono fun r hr => ?_
    linarith
  · exact Eventually.of_forall fun r =>
      (card_mul_secondEigenvalue_le_of_isRamanujan (hB r)).trans_lt hb

/-- **Exact Alon–Boppana optimality limit for singular values `σ₂`**: under the same hypotheses,
`|D| * σ₂(B r) → 2 √(|D| - 1)`. -/
theorem tendsto_card_mul_nontrivialSingularValue_of_isRamanujan {ι D : Type*} {L R : ι → Type*}
    [∀ r, Fintype (L r)] [∀ r, Fintype (R r)] [Fintype D] (hd : 2 ≤ Fintype.card D)
    (B : ∀ r, BipartiteRotationMap (L r) (R r) D) (hB : ∀ r, IsRamanujan (B r))
    {l : Filter ι}
    (hcard : Tendsto (fun r => Fintype.card (L r ⊕ R r)) l atTop) :
    Tendsto (fun r => (Fintype.card D : ℝ) * (B r).nontrivialSingularValue) l
      (nhds (2 * Real.sqrt ((Fintype.card D : ℝ) - 1))) := by
  have : Nonempty D := Fintype.card_pos_iff.1 (by omega)
  refine (tendsto_card_mul_secondEigenvalue_of_isRamanujan hd B hB hcard).congr' ?_
  refine (hcard.eventually_ge_atTop 4).mono fun r hr => ?_
  have hsum : Fintype.card (L r) + Fintype.card (R r) = Fintype.card (L r ⊕ R r) :=
    Fintype.card_sum.symm
  have hLR : Fintype.card (L r) = Fintype.card (R r) := (B r).card_left_eq_card_right
  have : Nontrivial (L r) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  dsimp only
  rw [secondEigenvalue_toRotationMap_eq_nontrivialSingularValue]

/-- The `r`-th `d`-regular (`3 ≤ d`) connected simple bipartite strict Ramanujan rotation map on
`2 * (d * 2 ^ r)` vertices (`d * 2 ^ r` vertices per side), chosen from the Marcus–Spielman–
Srivastava iterated `2`-lift tower (`exists_strict_bipartiteRotation_ramanujan_family`). -/
noncomputable def ramanujanTower (d : ℕ) (hd3 : 3 ≤ d) (r : ℕ) :
    BipartiteRotationMap (Fin (d * 2 ^ r)) (Fin (d * 2 ^ r)) (Fin d) :=
  (exists_strict_bipartiteRotation_ramanujan_family hd3 r).choose

/-- Every level of `ramanujanTower` is simple. -/
theorem ramanujanTower_isSimple {d : ℕ} (hd3 : 3 ≤ d) (r : ℕ) :
    (ramanujanTower d hd3 r).toRotationMap.IsSimple :=
  (exists_strict_bipartiteRotation_ramanujan_family hd3 r).choose_spec.1

/-- Every level of `ramanujanTower` is connected. -/
theorem ramanujanTower_connected {d : ℕ} (hd3 : 3 ≤ d) (r : ℕ) :
    (ramanujanTower d hd3 r).toRotationMap.toSimpleGraph.Connected :=
  (exists_strict_bipartiteRotation_ramanujan_family hd3 r).choose_spec.2.1

/-- Every level of `ramanujanTower` satisfies `IsRamanujan`. -/
theorem ramanujanTower_isRamanujan {d : ℕ} (hd3 : 3 ≤ d) (r : ℕ) :
    IsRamanujan (ramanujanTower d hd3 r) :=
  (exists_strict_bipartiteRotation_ramanujan_family hd3 r).choose_spec.2.2.1

/-- Every level of `ramanujanTower` satisfies the strict unnormalized Ramanujan spectral bound
`d * λ₂ < 2 √(d - 1)`. -/
theorem ramanujanTower_mul_secondEigenvalue_lt {d : ℕ} (hd3 : 3 ≤ d) (r : ℕ) :
    (d : ℝ) * (ramanujanTower d hd3 r).toRotationMap.secondEigenvalue <
      2 * Real.sqrt ((d : ℝ) - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hlt := (exists_strict_bipartiteRotation_ramanujan_family hd3 r).choose_spec.2.2.2.2
  have hmul := mul_lt_mul_of_pos_left hlt hd_pos
  rwa [mul_div_cancel₀ _ hd_pos.ne'] at hmul

/-- Every level of `ramanujanTower` has Cheeger edge expansion at least `(d - 2 √(d - 1)) / 2`. -/
theorem ramanujanTower_le_edgeExpansion {d : ℕ} (hd3 : 3 ≤ d) (r : ℕ) :
    ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) / 2 ≤
      (ramanujanTower d hd3 r).toRotationMap.edgeExpansion := by
  have : Nonempty (Fin (d * 2 ^ r)) := Fin.pos_iff_nonempty.1 (mul_pos (by omega) (by positivity))
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 (by omega)
  simpa only [Fintype.card_fin] using
    le_edgeExpansion_of_isRamanujan (ramanujanTower_isRamanujan hd3 r)

private theorem tendsto_card_ramanujanTower {d : ℕ} (hd3 : 3 ≤ d) :
    Tendsto (fun r => Fintype.card (Fin (d * 2 ^ r) ⊕ Fin (d * 2 ^ r))) atTop atTop := by
  refine Filter.tendsto_atTop_atTop.2 fun N => ⟨N, fun r hr => ?_⟩
  rw [Fintype.card_sum, Fintype.card_fin]
  have hpow : r < 2 ^ r := Nat.lt_two_pow_self
  nlinarith

/-- **Logarithmic Alon–Boppana ↔ MSS Ramanujan sandwich on `ramanujanTower`**: whenever
`d ^ 8 ≤ 2 * (d * 2 ^ r)`, the unnormalized second eigenvalue is trapped strictly below
`2 √(d - 1)` and above `2 √(d - 1) - 4 (2 √(d - 1) - 1) / log_d(2 d · 2^r)`. -/
theorem ramanujanTower_alonBoppana_sandwich_log {d : ℕ} (hd3 : 3 ≤ d) {r : ℕ}
    (hr : d ^ 8 ≤ 2 * (d * 2 ^ r)) :
    2 * Real.sqrt ((d : ℝ) - 1) -
        4 * (2 * Real.sqrt ((d : ℝ) - 1) - 1) /
          Real.logb (d : ℝ) ((2 * (d * 2 ^ r) : ℕ) : ℝ) ≤
      (d : ℝ) * (ramanujanTower d hd3 r).toRotationMap.secondEigenvalue ∧
    (d : ℝ) * (ramanujanTower d hd3 r).toRotationMap.secondEigenvalue <
      2 * Real.sqrt ((d : ℝ) - 1) := by
  have hcard : Fintype.card (Fin d) ^ 8 ≤ Fintype.card (Fin (d * 2 ^ r) ⊕ Fin (d * 2 ^ r)) := by
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, two_mul] at *
    omega
  have hlo := (alonBoppana_ramanujan_sandwich_log (by rw [Fintype.card_fin]; omega)
    (ramanujanTower_isRamanujan hd3 r) hcard).1
  rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, ← two_mul] at hlo
  exact ⟨hlo, ramanujanTower_mul_secondEigenvalue_lt hd3 r⟩

/-- **Exact Alon–Boppana ↔ MSS Optimality Limit Theorem**: for every degree `d ≥ 3`, the
unnormalized second eigenvalues of the Marcus–Spielman–Srivastava bipartite Ramanujan tower
converge to the exact Alon–Boppana barrier `2 √(d - 1)`. -/
theorem tendsto_mul_secondEigenvalue_ramanujanTower {d : ℕ} (hd3 : 3 ≤ d) :
    Tendsto (fun r => (d : ℝ) * (ramanujanTower d hd3 r).toRotationMap.secondEigenvalue)
      atTop (nhds (2 * Real.sqrt ((d : ℝ) - 1))) := by
  simpa only [Fintype.card_fin] using
    tendsto_card_mul_secondEigenvalue_of_isRamanujan (by rw [Fintype.card_fin]; omega)
      (ramanujanTower d hd3) (ramanujanTower_isRamanujan hd3) (tendsto_card_ramanujanTower hd3)

/-- **Exact Alon–Boppana ↔ MSS Optimality Limit Theorem (singular values `σ₂`)**: for every
degree `d ≥ 3`, `d * σ₂(ramanujanTower d hd3 r) → 2 √(d - 1)`. -/
theorem tendsto_mul_nontrivialSingularValue_ramanujanTower {d : ℕ} (hd3 : 3 ≤ d) :
    Tendsto (fun r => (d : ℝ) * (ramanujanTower d hd3 r).nontrivialSingularValue)
      atTop (nhds (2 * Real.sqrt ((d : ℝ) - 1))) := by
  simpa only [Fintype.card_fin] using
    tendsto_card_mul_nontrivialSingularValue_of_isRamanujan (by rw [Fintype.card_fin]; omega)
      (ramanujanTower d hd3) (ramanujanTower_isRamanujan hd3) (tendsto_card_ramanujanTower hd3)

end AlonBoppanaSandwich

/-! ### Section 5: Consumer-Ready Infinite Ramanujan Families & Tseitin Bridge -/

section InfiniteFamiliesAndTseitin

/-- **Consumer-ready infinite family of connected simple `d`-regular bipartite Ramanujan graphs**
(`BipartiteRotationMap` interface): for every `d ≥ 3` and every size threshold `N₀`, there exists
`N` with `0 < N` and `N₀ ≤ 2 * N` and a connected simple
`B : BipartiteRotationMap (Fin N) (Fin N) (Fin d)` satisfying `IsRamanujan B`, strict
`d * λ₂ < 2 √(d - 1)`, Cheeger edge expansion `h ≥ (d - 2 √(d - 1)) / 2`, balanced-cut lower bound
`e ≥ (d - 2 √(d - 1)) (2 N) / 6`, and bipartite expander mixing with error
`2 √(d - 1) √(|U| |W|)`. -/
theorem exists_ramanujan_family_edgeExpansion {d : ℕ} (hd3 : 3 ≤ d) (N₀ : ℕ) :
    ∃ (N : ℕ) (B : BipartiteRotationMap (Fin N) (Fin N) (Fin d)),
      0 < N ∧ N₀ ≤ 2 * N ∧
      B.toRotationMap.IsSimple ∧
      B.toRotationMap.toSimpleGraph.Connected ∧
      IsRamanujan B ∧
      (d : ℝ) * B.toRotationMap.secondEigenvalue < 2 * Real.sqrt ((d : ℝ) - 1) ∧
      ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) / 2 ≤ B.toRotationMap.edgeExpansion ∧
      ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * ((2 * N : ℕ) : ℝ) / 6 ≤
        Cslib.Multigraph.minBalancedCut B.toRotationMap.edgeEnds ∧
      (∀ U W : Finset (Fin N),
        |(#(B.interedges U W) : ℝ) - (d : ℝ) * #U * #W / (N : ℝ)| ≤
          2 * Real.sqrt ((d : ℝ) - 1) * Real.sqrt ((#U : ℝ) * #W)) := by
  let N : ℕ := d * 2 ^ N₀
  let B := ramanujanTower d hd3 N₀
  have hNpos : 0 < N := mul_pos (by omega) (by positivity)
  have hN0 : N₀ ≤ 2 * N := by
    have : N₀ < 2 ^ N₀ := Nat.lt_two_pow_self
    dsimp only [N]
    nlinarith
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hNpos
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 (by omega)
  have hcut := le_minBalancedCut_of_isRamanujan (ramanujanTower_isRamanujan hd3 N₀)
  rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, ← two_mul] at hcut
  refine ⟨N, B, hNpos, hN0, ramanujanTower_isSimple hd3 N₀, ramanujanTower_connected hd3 N₀,
    ramanujanTower_isRamanujan hd3 N₀, ramanujanTower_mul_secondEigenvalue_lt hd3 N₀,
    ramanujanTower_le_edgeExpansion hd3 N₀, hcut, fun U W => ?_⟩
  simpa only [Fintype.card_fin] using
    abs_card_interedges_sub_le_mul_sqrt_of_isRamanujan (ramanujanTower_isRamanujan hd3 N₀) U W

/-- **Consumer-ready infinite family of connected `d`-regular bipartite Ramanujan `SimpleGraph`s**
on `Fin n` (`N₀ ≤ n`), paired with a simple `RotationMap (Fin n) (Fin d)` realizing `G` and
certifying strict spectral gap, Cheeger `edgeExpansion`, and direct `SimpleGraph.interedges`
boundary expansion `|∂_G S| ≥ (d - 2 √(d - 1)) |S| / 2`. -/
theorem exists_ramanujan_simpleGraph_family {d : ℕ} (hd3 : 3 ≤ d) (N₀ : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (R : RotationMap (Fin n) (Fin d)),
      N₀ ≤ n ∧
      R.IsSimple ∧ R.toSimpleGraph = G ∧
      G.IsRegularOfDegree d ∧ G.Connected ∧
      Cslib.Ramanujan.IsRamanujanBipartite G d ∧
      (d : ℝ) * R.secondEigenvalue < 2 * Real.sqrt ((d : ℝ) - 1) ∧
      ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) / 2 ≤ R.edgeExpansion ∧
      (∀ S : Finset (Fin n), 2 * #S ≤ n →
        ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * (#S : ℝ) / 2 ≤ #(G.interedges S Sᶜ)) := by
  classical
  obtain ⟨N, B, _, hN0, hsimp, hconn, hram, hlt, hcheeg, -, -⟩ :=
    exists_ramanujan_family_edgeExpansion hd3 N₀
  let e : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, two_mul])
  let R : RotationMap (Fin (2 * N)) (Fin d) := B.toRotationMap.reindex e
  have hR_simp : R.IsSimple := isSimple_reindex hsimp e
  have hR_conn : R.toSimpleGraph.Connected := connected_toSimpleGraph_reindex hconn e
  have hR_reg : R.toSimpleGraph.IsRegularOfDegree d := by
    simpa only [Fintype.card_fin] using hR_simp.isRegularOfDegree
  have hR_lam : (d : ℝ) * R.secondEigenvalue < 2 * Real.sqrt ((d : ℝ) - 1) := by
    simpa only [R, secondEigenvalue_reindex] using hlt
  have hR_cheeg : ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) / 2 ≤ R.edgeExpansion := by
    simpa only [R, edgeExpansion_reindex] using hcheeg
  let col : R.toSimpleGraph.Coloring Bool :=
    SimpleGraph.Coloring.mk (fun w => (e.symm w).isLeft) fun {x y} hxy => by
      obtain ⟨_, i, hi⟩ := hxy
      have hi' : B.toRotationMap.neighbor (e.symm x) i = e.symm y := by
        simpa only [R, neighbor_reindex, Equiv.symm_apply_apply] using congrArg e.symm hi
      rcases hx : e.symm x with u | v <;> rcases hy : e.symm y with u' | v' <;>
        simp only [hx, hy, RotationMap.neighbor, BipartiteRotationMap.toRotationMap,
          Sum.isLeft_inl, Sum.isLeft_inr] at hi' ⊢
      · cases hi'
      · decide
      · decide
      · cases hi'
  have hR_bip : Cslib.Ramanujan.IsRamanujanBipartite R.toSimpleGraph d := by
    rw [isRamanujanBipartite_iff_secondEigenvalue_le R.toSimpleGraph (by omega) R hR_simp rfl]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
    exact ⟨⟨col⟩, (le_div_iff₀' hd_pos).2 hR_lam.le⟩
  refine ⟨2 * N, R.toSimpleGraph, inferInstance, R, hN0, hR_simp, rfl, hR_reg, hR_conn,
    hR_bip, hR_lam, hR_cheeg, fun S hS => ?_⟩
  rw [hR_simp.card_interedges S Sᶜ]
  have hbd := R.edgeExpansion_mul_card_le (by simpa only [Fintype.card_fin] using hS)
  have hSnn : (0 : ℝ) ≤ (#S : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hR_cheeg hSnn]

/-- **Ramanujan Tseitin parity-system properties**: for any nonempty `|D|`-regular (`3 ≤ |D|`)
Ramanujan bipartite multigraph `B` and odd-charge vector `χ`, `B.toRotationMap.edgeEnds` is
connected with bounded incidence `≤ |D|` and balanced-cut lower bound
`(|D| - 2 √(|D| - 1)) |L ⊕ R| / 6`, its Tseitin parity system `ParitySystem.tseitin` is globally
unsatisfiable, every proper vertex subset is satisfiable, and every balanced vertex cut has large
edge boundary. -/
theorem ramanujan_tseitin_properties {L R D : Type*} [Fintype L] [Fintype R] [Fintype D]
    [DecidableEq L] [DecidableEq R] [DecidableEq D] [Nonempty L]
    (hd : 3 ≤ Fintype.card D) {B : BipartiteRotationMap L R D} (hB : IsRamanujan B)
    {χ : L ⊕ R → Bool} (hodd : Cslib.parityOn univ χ = true) :
    (Cslib.Multigraph.toSimpleGraph B.toRotationMap.edgeEnds).Connected ∧
    (∀ v, #(Cslib.Multigraph.incidence B.toRotationMap.edgeEnds v) ≤ Fintype.card D) ∧
    (((Fintype.card D : ℝ) - 2 * Real.sqrt ((Fintype.card D : ℝ) - 1)) *
        (Fintype.card (L ⊕ R) : ℝ) / 6 ≤
      Cslib.Multigraph.minBalancedCut B.toRotationMap.edgeEnds) ∧
    (∀ a, ¬ (Cslib.Logic.PL.ParitySystem.tseitin B.toRotationMap.edgeEnds χ).Holds a) ∧
    (∀ S : Finset (L ⊕ R), S ≠ univ →
      ∃ σ, ∀ v ∈ S,
        Cslib.parityOn (Cslib.Multigraph.incidence B.toRotationMap.edgeEnds v) σ = χ v) ∧
    (∀ S : Finset (L ⊕ R),
      Fintype.card (L ⊕ R) ≤ 3 * #S → 3 * #S ≤ 2 * Fintype.card (L ⊕ R) →
        ((Fintype.card D : ℝ) - 2 * Real.sqrt ((Fintype.card D : ℝ) - 1)) *
            (Fintype.card (L ⊕ R) : ℝ) / 6 ≤
          #(Cslib.Multigraph.edgeCut B.toRotationMap.edgeEnds S)) := by
  have : Nonempty D := Fintype.card_pos_iff.1 (by omega)
  have hconn : (Cslib.Multigraph.toSimpleGraph B.toRotationMap.edgeEnds).Connected := by
    rw [B.toRotationMap.toSimpleGraph_edgeEnds]
    exact connected_toSimpleGraph_of_isRamanujan hd hB
  have hcut := le_minBalancedCut_of_isRamanujan hB
  refine ⟨hconn, B.toRotationMap.card_incidence_edgeEnds_le, hcut,
    Cslib.Logic.PL.ParitySystem.not_holds_tseitin hodd,
    fun S hS => Cslib.Logic.PL.Tseitin.exists_forall_mem_parityOn_incidence_eq hconn χ hS,
    fun S h₁ h₂ => ?_⟩
  have hle : (Cslib.Multigraph.minBalancedCut B.toRotationMap.edgeEnds : ℝ) ≤
      #(Cslib.Multigraph.edgeCut B.toRotationMap.edgeEnds S) := by
    exact_mod_cast Cslib.Multigraph.minBalancedCut_le_card_edgeCut B.toRotationMap.edgeEnds h₁ h₂
  exact hcut.trans hle

private theorem parityOn_univ_decide_eq {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) :
    Cslib.parityOn (univ : Finset V) (fun v => decide (v = v₀)) = true := by
  rw [Cslib.parityOn_eq_sum]
  rw [Finset.sum_eq_single v₀ (fun v _ hv => by simp only [hv, decide_false]; rfl)
    (fun h => (h (mem_univ v₀)).elim)]
  simp only [decide_true]

/-- **Constant-degree Ramanujan Tseitin family**: for every `d ≥ 3` and every `N₀ : ℕ`, there
exists `N` (`0 < N`, `N₀ ≤ 2 * N`), a connected simple `d`-regular bipartite Ramanujan graph
`B : BipartiteRotationMap (Fin N) (Fin N) (Fin d)`, and an odd-charge vector
`χ : Fin N ⊕ Fin N → Bool` whose Tseitin parity system (`ParitySystem.tseitin`) has exact equation
arity `d` at every vertex, explicit Cheeger edge expansion `≥ (d - 2 √(d - 1)) / 2`, global
unsatisfiability, satisfiability of every proper subsystem, and balanced-cut boundary at least
`(d - 2 √(d - 1)) (2 N) / 6`. -/
theorem ramanujan_tseitin_unsat_family {d : ℕ} (hd3 : 3 ≤ d) (N₀ : ℕ) :
    ∃ (N : ℕ) (B : BipartiteRotationMap (Fin N) (Fin N) (Fin d)) (χ : Fin N ⊕ Fin N → Bool),
      0 < N ∧ N₀ ≤ 2 * N ∧
      B.toRotationMap.IsSimple ∧
      B.toRotationMap.toSimpleGraph.Connected ∧
      IsRamanujan B ∧
      ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) / 2 ≤ B.toRotationMap.edgeExpansion ∧
      (∀ v, #(Cslib.Multigraph.incidence B.toRotationMap.edgeEnds v) = d) ∧
      Cslib.parityOn univ χ = true ∧
      (∀ a, ¬ (Cslib.Logic.PL.ParitySystem.tseitin B.toRotationMap.edgeEnds χ).Holds a) ∧
      (∀ S : Finset (Fin N ⊕ Fin N), S ≠ univ →
        ∃ σ, ∀ v ∈ S,
          Cslib.parityOn (Cslib.Multigraph.incidence B.toRotationMap.edgeEnds v) σ = χ v) ∧
      (∀ S : Finset (Fin N ⊕ Fin N),
        2 * N ≤ 3 * #S → 3 * #S ≤ 4 * N →
          ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * ((2 * N : ℕ) : ℝ) / 6 ≤
            #(Cslib.Multigraph.edgeCut B.toRotationMap.edgeEnds S)) := by
  obtain ⟨N, B, hNpos, hN0, hsimp, hconn, hram, -, hcheeg, -, -⟩ :=
    exists_ramanujan_family_edgeExpansion hd3 N₀
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hNpos
  let v₀ : Fin N ⊕ Fin N := Sum.inl ⟨0, hNpos⟩
  let χ : Fin N ⊕ Fin N → Bool := fun v => decide (v = v₀)
  have hodd : Cslib.parityOn univ χ = true := parityOn_univ_decide_eq v₀
  obtain ⟨-, -, -, hunsat, hprop, hbal⟩ :=
    ramanujan_tseitin_properties (by rw [Fintype.card_fin]; omega) hram hodd
  refine ⟨N, B, χ, hNpos, hN0, hsimp, hconn, hram, hcheeg, fun v => ?_, hodd, hunsat, hprop,
    fun S h₁ h₂ => ?_⟩
  · simpa only [Fintype.card_fin] using card_incidence_edgeEnds_of_isSimple hsimp v
  · have hcard : Fintype.card (Fin N ⊕ Fin N) = 2 * N := by
      rw [Fintype.card_sum, Fintype.card_fin, two_mul]
    have hbd := hbal S (by omega) (by omega)
    simpa only [Fintype.card_fin, hcard] using hbd

end InfiniteFamiliesAndTseitin

end Cslib.BipartiteRamanujan
