/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.BoundedDepthCountTwo
public import CslibFrontier.Logics.Propositional.Tseitin
-- `import all`: reads private `DMFormula` normalization/depth helpers (`listDepth`, `mkOr`,
-- `mkAnd`, `mkImp`, `flattenOr`, `disjuncts`, `IsNormal`, `disjuncts_mkOr_of_isNormal`,
-- `depth_lt_of_mem_or`, `depth_le_listDepth`, `depth_or_cons`, `depth_and_cons`,
-- `Formula.toDM`, `Formula.isNormal_toDM`, `Formula.disjuncts_toDM_clause`) and unexposed
-- `depth`/`subSize` bodies from `BoundedDepthPHP`, and private
-- `exists_forall_pow_lt_two_pow_floor_div` from `BoundedDepthCountTwo`.
import all CslibFrontier.Logics.Propositional.Frege.BoundedDepthPHP
import all CslibFrontier.Logics.Propositional.Frege.BoundedDepthCountTwo
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Logics.Propositional.Frege.TseitinUpperBound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stretched-exponential `AC⁰`-Frege lower bounds and `AC⁰`-Frege `<_{exp}` Frege separation on
bounded-width Tseitin formulas

This module establishes unconditional stretched-exponential bounded-depth Frege (`AC⁰`-Frege)
lower bounds (`2 ^ (n ^ Ω(1 / 4 ^ d))`) and matching polynomial-size ordinary non-extended `Frege`
(and `ExtendedFrege`) upper bounds on **bounded-width** unsatisfiable `CNF.tseitinFormula`
families over the planar `(2n + 1) × (2n + 1)` 2D grid (`4-CNF`) and the degree-3 vertex-split
2-layer grid (`3-CNF`), closing the bounded-width CNF gap above `BoundedDepthPHP.lean` and
`BoundedDepthCountTwo.lean` (cf. [BenSasson2002], [BeameEtAl1996], [Tseitin1983]):

1. **The `(2n + 1) × (2n + 1)` 2D grid Tseitin family (`gridTseitinCNF n`, `4-CNF`):**
   - `gridEnds m` is the standard `m × m` 2D grid graph (`Fin m × Fin m`, max degree `≤ 4`), with
     odd diagonal charge `gridCharge n (r, c) := decide (r = c)` (`2n + 1` odd-charged vertices),
     so every clause of `gridTseitinCNF n` has width `≤ 4` (`width_le_four_gridTseitinCNF`).
2. **The degree-3 subdivided grid Tseitin family (`grid3TseitinCNF n`, `3-CNF`):**
   - `grid3Ends m` splits every vertex `(r, c)` of the `m × m` grid into a horizontal vertex
     `(r, c, false)` and a vertical vertex `(r, c, true)` linked by a bridge edge, giving a
     simple graph of max degree `≤ 3` (`card_incidence_grid3Ends_le`) whose Tseitin CNF
     `grid3TseitinCNF n` is an unsatisfiable **`3-CNF`** (`width_le_three_grid3TseitinCNF`).
3. **Depth-1 `OR` diagonal L-routing reduction from `Count₂(2n + 1)`:**
   - Routing every `CountEdge (2n + 1)` edge `{u, v}` (`u < v`) along the L-path
     `(u, u) → (u, v) → (v, v)` assigns each horizontal edge `(r, c)` (`r ≤ c`) the depth-1
     disjunction `H(r, c) = ⋁_{v > c} x_{r, v}` and each vertical edge `(r, c)` (`r < c`) the
     depth-1 disjunction `V(r, c) = ⋁_{u ≤ r} x_{u, c}` (and `⊥` in the lower triangle).
   - Every substituted Tseitin clause follows in constant alternation depth and polynomial symbol
     size from `CNF.countTwo (2 * n + 1)`: at strictly upper-triangle vertices `(r, c)` (`r < c`),
     `atMostOne` at `r` and `c` implies `((x ∨ A) ⊕ A) ⊕ (B ⊕ (x ∨ B)) = x ⊕ x = 0`, while at
     diagonal vertices `(u, u)`, `atLeastOne u` and `atMostOne u` yield `H(u, u) ⊕ V(u - 1, u) = 1`.
   - Crucially, `Frege.altDepth_subst_le` shows substituting depth-`≤ 1` formulas increases
     `Formula.altDepth` by at most `+1` globally (independent of depth `d`), and structural
     `DMFormula` substitution preserves `PHP.DMFrege.IsProof` with exact depth overhead `+2`.
4. **Unconditional stretched-exponential lower bounds and `3-CNF` / `4-CNF` separations:**
   - **Unbounded-fan-in `DMFrege`:** `2 ^ (⌊n ^ (1 / (2 * 4 ^ (d + 2)))⌋ / 512) ≤ proofSize L`
     for both `gridTseitinCNF n` and `grid3TseitinCNF n`.
   - **Canonical Hilbert `Frege`:** `∃ K₀, ∀ d, ∃ n₀, ∀ n ≥ n₀`,
     `2 ^ (⌊n ^ (1 / (2 * 4 ^ (d + K₀)))⌋ / 512) ≤ Frege.proofSize L` for both `gridTseitinCNF n`
     and `grid3TseitinCNF n`.
   - **Polynomial ordinary `Frege` / `EF` upper bounds (`TseitinUpperBound.lean`):** both
     `gridTseitinCNF n` and `grid3TseitinCNF n` admit polynomial total-symbol-size `Frege`
     refutations (`exists_polynomiallyBounded_frege_gridTseitin`,
     `exists_polynomiallyBounded_frege_grid3Tseitin`), yielding the unconditional exponential
     separation `AC⁰-Frege <_{exp} Frege` on a **`3-CNF`** family
     (`not_exists_polynomiallyBounded_bdFrege_simulates_grid3Tseitin`) and on the `4-CNF` 2D grid
     (`not_exists_polynomiallyBounded_bdFrege_simulates_gridTseitin`).

## Scope note

The stretched-exponential lower bounds proved here have exponent `1 / (2 * 4 ^ (d + O(1)))`
(matching the single-switching `1 / (2 * 4 ^ d)` exponent of `BoundedDepthCountTwo.lean`,
following Ben-Sasson's constant-depth reduction approach [BenSasson2002]). Sharpening the
depth dependence on grids to Håstad's linear-in-`1/d` exponent `2 ^ (n ^ Ω(1 / d))` via a direct
grid multi-switching lemma remains an open future enhancement.

## Main definitions

* `Cslib.Logic.PL.Tseitin.GridVertex`, `.GridEdge`, `.gridEnds`, `.gridCharge`, `.gridTseitinCNF`:
  `(2n + 1) × (2n + 1)` 2D grid graph and its unsatisfiable `4-CNF` Tseitin formula.
* `Cslib.Logic.PL.Tseitin.Grid3Vertex`, `.Grid3Edge`, `.grid3Ends`, `.grid3Charge`,
  `.grid3TseitinCNF`: degree-3 subdivided grid graph and its unsatisfiable `3-CNF` Tseitin formula.

## Main results

* `Cslib.Logic.PL.Tseitin.width_le_four_gridTseitinCNF`,
  `Cslib.Logic.PL.Tseitin.width_le_three_grid3TseitinCNF`: constant clause widths `≤ 4` and `≤ 3`.
* `Cslib.Logic.PL.Tseitin.two_pow_le_proofSize_of_gridTseitin_dmFrege_refutation`,
  `Cslib.Logic.PL.Tseitin.two_pow_le_proofSize_of_grid3Tseitin_dmFrege_refutation`:
  stretched-exponential `DMFrege` lower bounds at exact depth `d + 2`.
* `Cslib.Logic.PL.Frege.altDepth_subst_le`: substituting depth-`≤ 1` formulas increases
  `Formula.altDepth` by at most `1`.
* `Cslib.Logic.PL.Frege.exists_two_pow_le_symbolSize_of_gridTseitin_refutation`,
  `Cslib.Logic.PL.Frege.exists_two_pow_le_symbolSize_of_grid3Tseitin_refutation`:
  stretched-exponential canonical bounded-depth `Frege` lower bounds.
* `Cslib.Logic.PL.Frege.exists_polynomiallyBounded_frege_gridTseitin`,
  `Cslib.Logic.PL.Frege.exists_polynomiallyBounded_frege_grid3Tseitin`:
  polynomial total-symbol-size ordinary `Frege` refutations.
* `Cslib.Logic.PL.Frege.not_exists_polynomiallyBounded_bdFrege_simulates_gridTseitin`,
  `Cslib.Logic.PL.Frege.not_exists_polynomiallyBounded_bdFrege_simulates_grid3Tseitin`:
  unconditional exponential separations `AC⁰-Frege <_{exp} Frege` on `4-CNF` 2D grid and `3-CNF`
  subdivided grid Tseitin formulas.

## References

* [E. Ben-Sasson, *Hard Examples for the Bounded Depth Frege Proof System*][BenSasson2002]
* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset Cslib.Logic.PL Cslib.Logic.PL.PHP

/-! ### Part 1: The `(2n + 1) × (2n + 1)` 2D grid graph and `4-CNF` Tseitin formula -/

/-- Vertices of the `m × m` 2D grid graph. -/
abbrev GridVertex (m : ℕ) : Type := Fin m × Fin m

/-- Edges of the `m × m` 2D grid graph: `Sum.inl (r, c)` is the horizontal edge between
`(r, c)` and `(r, c + 1)`, and `Sum.inr (r, c)` is the vertical edge between `(r, c)` and
`(r + 1, c)`. -/
abbrev GridEdge (m : ℕ) : Type := (Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m)

/-- Endpoint map of the `m × m` 2D grid graph. -/
@[expose] def gridEnds (m : ℕ) : GridEdge m → Sym2 (GridVertex m)
  | .inl (r, c) => s((r, ⟨c.val, by omega⟩), (r, ⟨c.val + 1, by omega⟩))
  | .inr (r, c) => s((⟨r.val, by omega⟩, c), (⟨r.val + 1, by omega⟩, c))

/-- Odd diagonal charge on the `(2n + 1) × (2n + 1)` 2D grid: charge `true` on `(u, u)` and
`false` off the diagonal. -/
@[expose] def gridCharge (n : ℕ) (v : GridVertex (2 * n + 1)) : Bool :=
  decide (v.1 = v.2)

/-- Canonical `4-CNF` Tseitin formula on the `(2n + 1) × (2n + 1)` 2D grid graph with odd
diagonal charge. -/
@[expose] noncomputable def gridTseitinCNF (n : ℕ) : CNF (GridEdge (2 * n + 1)) :=
  CNF.tseitinFormula (gridEnds (2 * n + 1)) (gridCharge n)

private theorem gridEnds_not_isDiag (m : ℕ) (e : GridEdge m) : ¬ (gridEnds m e).IsDiag := by
  rcases e with ⟨r, c⟩ | ⟨r, c⟩ <;> simp [gridEnds, Fin.ext_iff]

private theorem mem_incidence_gridEnds_iff {m : ℕ} {v : GridVertex m} {e : GridEdge m} :
    e ∈ Multigraph.incidence (gridEnds m) v ↔ v ∈ gridEnds m e := by
  simp [Multigraph.incidence, gridEnds_not_isDiag]

/-- Explicit candidate list of at most 4 incident edges at a grid vertex `v = (r, c)`:
left, right, up, down. -/
private def gridIncList (m : ℕ) (v : GridVertex m) : List (GridEdge m) :=
  (if hL : 0 < v.2.val then [.inl (v.1, ⟨v.2.val - 1, by omega⟩)] else []) ++
  (if hR : v.2.val + 1 < m then [.inl (v.1, ⟨v.2.val, by omega⟩)] else []) ++
  (if hU : 0 < v.1.val then [.inr (⟨v.1.val - 1, by omega⟩, v.2)] else []) ++
  (if hD : v.1.val + 1 < m then [.inr (⟨v.1.val, by omega⟩, v.2)] else [])

private theorem length_gridIncList_le (m : ℕ) (v : GridVertex m) :
    (gridIncList m v).length ≤ 4 := by
  unfold gridIncList
  simp only [List.length_append]
  split_ifs <;> simp

private theorem mem_dite_singleton_nil {α : Type*} {p : Prop} [Decidable p]
    (a : p → α) (x : α) :
    x ∈ (if h : p then [a h] else []) ↔ ∃ h : p, x = a h := by
  split_ifs with h
  · simp [h]
  · simp [h]

private theorem fin_adj_iff_prev_or_self {m : ℕ} {a : Fin m} {a' : Fin (m - 1)} :
    (a = ⟨a'.val, by omega⟩ ∨ a = ⟨a'.val + 1, by omega⟩) ↔
      (∃ _ : 0 < a.val, a' = ⟨a.val - 1, by omega⟩) ∨
      (∃ _ : a.val + 1 < m, a' = ⟨a.val, by omega⟩) := by
  constructor
  · rintro (h | h)
    · have hv : a.val = a'.val := congrArg Fin.val h
      have hlt : a'.val < m - 1 := a'.isLt
      exact Or.inr ⟨by omega, Fin.ext hv.symm⟩
    · have hv : a.val = a'.val + 1 := congrArg Fin.val h
      exact Or.inl ⟨by omega, Fin.ext (by dsimp only; omega)⟩
  · rintro (⟨hL, h⟩ | ⟨hR, h⟩)
    · have hv : a'.val = a.val - 1 := congrArg Fin.val h
      exact Or.inr (Fin.ext (by dsimp only; omega))
    · have hv : a'.val = a.val := congrArg Fin.val h
      exact Or.inl (Fin.ext hv.symm)

private theorem fin_adj_and_left_iff {m : ℕ} {P : Prop} {a : Fin m} {a' : Fin (m - 1)} :
    ((P ∧ a = ⟨a'.val, by omega⟩) ∨ (P ∧ a = ⟨a'.val + 1, by omega⟩)) ↔
      (∃ _ : 0 < a.val, P ∧ a' = ⟨a.val - 1, by omega⟩) ∨
      (∃ _ : a.val + 1 < m, P ∧ a' = ⟨a.val, by omega⟩) := by
  constructor
  · rintro (⟨hP, h⟩ | ⟨hP, h⟩)
    · exact (fin_adj_iff_prev_or_self.mp (Or.inl h)).elim
        (fun ⟨hk, h'⟩ => Or.inl ⟨hk, hP, h'⟩) (fun ⟨hk, h'⟩ => Or.inr ⟨hk, hP, h'⟩)
    · exact (fin_adj_iff_prev_or_self.mp (Or.inr h)).elim
        (fun ⟨hk, h'⟩ => Or.inl ⟨hk, hP, h'⟩) (fun ⟨hk, h'⟩ => Or.inr ⟨hk, hP, h'⟩)
  · rintro (⟨hk, hP, h⟩ | ⟨hk, hP, h⟩)
    · exact (fin_adj_iff_prev_or_self.mpr (Or.inl ⟨hk, h⟩)).elim
        (fun h' => Or.inl ⟨hP, h'⟩) (fun h' => Or.inr ⟨hP, h'⟩)
    · exact (fin_adj_iff_prev_or_self.mpr (Or.inr ⟨hk, h⟩)).elim
        (fun h' => Or.inl ⟨hP, h'⟩) (fun h' => Or.inr ⟨hP, h'⟩)

private theorem fin_adj_and_right_iff {m : ℕ} {P : Prop} {a : Fin m} {a' : Fin (m - 1)} :
    ((a = ⟨a'.val, by omega⟩ ∧ P) ∨ (a = ⟨a'.val + 1, by omega⟩ ∧ P)) ↔
      (∃ _ : 0 < a.val, a' = ⟨a.val - 1, by omega⟩ ∧ P) ∨
      (∃ _ : a.val + 1 < m, a' = ⟨a.val, by omega⟩ ∧ P) := by
  simpa only [and_comm] using fin_adj_and_left_iff (P := P) (a := a) (a' := a')

private theorem mem_incidence_gridEnds_iff_mem_gridIncList {m : ℕ} {v : GridVertex m}
    {e : GridEdge m} :
    e ∈ Multigraph.incidence (gridEnds m) v ↔ e ∈ gridIncList m v := by
  rw [mem_incidence_gridEnds_iff]
  rcases v with ⟨r, c⟩
  rcases e with ⟨r', c'⟩ | ⟨r', c'⟩
  · simp only [gridEnds, Sym2.mem_iff, Prod.mk.injEq, gridIncList, List.mem_append,
      mem_dite_singleton_nil, Sum.inl.injEq, reduceCtorEq, exists_false, or_false,
      eq_comm (a := r')]
    exact fin_adj_and_left_iff
  · simp only [gridEnds, Sym2.mem_iff, Prod.mk.injEq, gridIncList, List.mem_append,
      mem_dite_singleton_nil, Sum.inr.injEq, reduceCtorEq, exists_false, false_or, or_false,
      eq_comm (a := c')]
    exact fin_adj_and_right_iff

/-- Every vertex of the `m × m` 2D grid has degree at most `4`. -/
theorem card_incidence_gridEnds_le (m : ℕ) (v : GridVertex m) :
    #(Multigraph.incidence (gridEnds m) v) ≤ 4 := by
  have hsub : Multigraph.incidence (gridEnds m) v ⊆ (gridIncList m v).toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (mem_incidence_gridEnds_iff_mem_gridIncList.mp he)
  exact (Finset.card_le_card hsub).trans
    ((List.toFinset_card_le _).trans (length_gridIncList_le m v))

private theorem parityOn_eq_decide_card_mod_two {ι : Type*} (s : Finset ι)
    (f : ι → Bool) :
    parityOn s f = decide (#{v ∈ s | f v = true} % 2 = 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [parityOn]
  | @insert a t hat ih =>
    rw [parityOn_insert hat, ih, Finset.filter_insert]
    cases hfa : f a
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.true_xor, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [hat])]
      rcases Nat.mod_two_eq_zero_or_one #{v ∈ t | f v = true} with h | h
      · have h1 : (#{v ∈ t | f v = true} + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h1 : (#{v ∈ t | f v = true} + 1) % 2 = 0 := by omega
        simp [h, h1]

private theorem parityOn_toFinset_eq_foldr {α : Type*} [DecidableEq α] (f : α → Bool)
    (l : List α) (hnd : l.Nodup) :
    parityOn l.toFinset f = l.foldr (fun e acc => f e ^^ acc) false := by
  induction l with
  | nil => simp [parityOn]
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, parityOn_insert (by simp [hat]), ih ht, List.foldr_cons]

private theorem foldr_xor_append {α : Type*} (f : α → Bool) (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldr (fun e acc => f e ^^ acc) false =
      ((l₁.foldr (fun e acc => f e ^^ acc) false) ^^
        (l₂.foldr (fun e acc => f e ^^ acc) false)) := by
  induction l₁ with
  | nil => simp only [List.nil_append, List.foldr_nil, Bool.false_xor]
  | cons a t ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    cases f a <;> cases t.foldr (fun e acc => f e ^^ acc) false <;>
      cases l₂.foldr (fun e acc => f e ^^ acc) false <;> rfl

/-- The total diagonal charge on the `(2n + 1) × (2n + 1)` 2D grid is odd (`true`). -/
theorem parityOn_gridCharge (n : ℕ) : parityOn Finset.univ (gridCharge n) = true := by
  rw [parityOn_eq_decide_card_mod_two]
  have hcard : #{v : GridVertex (2 * n + 1) | gridCharge n v = true} = 2 * n + 1 := by
    have heq : Finset.univ.filter (fun v : GridVertex (2 * n + 1) => gridCharge n v = true) =
        Finset.univ.image (fun u : Fin (2 * n + 1) => (u, u)) := by
      ext ⟨r, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridCharge, decide_eq_true_eq,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro rfl; exact ⟨r, rfl, rfl⟩
      · rintro ⟨u, rfl, rfl⟩; rfl
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_fin]
  rw [hcard]
  have : (2 * n + 1) % 2 = 1 := by omega
  simp [this]

/-- The `4-CNF` 2D grid Tseitin formula `gridTseitinCNF n` is unsatisfiable for every `n`. -/
theorem not_satisfiable_gridTseitinCNF (n : ℕ) : ¬ (gridTseitinCNF n).Satisfiable :=
  CNF.not_satisfiable_tseitinFormula (parityOn_gridCharge n)

/-- Every clause of `gridTseitinCNF n` has width at most `4` (`4-CNF`). -/
theorem width_le_four_gridTseitinCNF {n : ℕ} {c : Clause (GridEdge (2 * n + 1))}
    (hc : c ∈ gridTseitinCNF n) : c.length ≤ 4 :=
  CNF.length_le_of_mem_tseitinFormula (card_incidence_gridEnds_le (2 * n + 1)) hc

/-! ### Part 2: Degree-3 subdivided grid graph and `3-CNF` Tseitin formula -/

/-- Vertices of the degree-3 subdivided `m × m` grid: `(r, c, false)` carries the horizontal edges
and `(r, c, true)` carries the vertical edges, linked by a bridge edge. -/
abbrev Grid3Vertex (m : ℕ) : Type := Fin m × Fin m × Bool

/-- Edges of the degree-3 subdivided `m × m` grid: horizontal/vertical `GridEdge m` edges plus
one bridge edge `Sum.inr (r, c)` per cell. -/
abbrev Grid3Edge (m : ℕ) : Type := GridEdge m ⊕ (Fin m × Fin m)

/-- Endpoint map of the degree-3 subdivided `m × m` grid graph. -/
@[expose] def grid3Ends (m : ℕ) : Grid3Edge m → Sym2 (Grid3Vertex m)
  | .inl (.inl (r, c)) => s((r, ⟨c.val, by omega⟩, false), (r, ⟨c.val + 1, by omega⟩, false))
  | .inl (.inr (r, c)) => s((⟨r.val, by omega⟩, c, true), (⟨r.val + 1, by omega⟩, c, true))
  | .inr (r, c) => s((r, c, false), (r, c, true))

/-- Odd diagonal charge on the degree-3 subdivided `(2n + 1) × (2n + 1)` grid: charge `true` on
`(u, u, false)` and `false` elsewhere. -/
@[expose] def grid3Charge (n : ℕ) : Grid3Vertex (2 * n + 1) → Bool
  | (r, c, b) => decide (r = c ∧ b = false)

/-- Canonical `3-CNF` Tseitin formula on the degree-3 subdivided `(2n + 1) × (2n + 1)` grid. -/
@[expose] noncomputable def grid3TseitinCNF (n : ℕ) : CNF (Grid3Edge (2 * n + 1)) :=
  CNF.tseitinFormula (grid3Ends (2 * n + 1)) (grid3Charge n)

private theorem grid3Ends_not_isDiag (m : ℕ) (e : Grid3Edge m) : ¬ (grid3Ends m e).IsDiag := by
  rcases e with (⟨r, c⟩ | ⟨r, c⟩) | ⟨r, c⟩ <;> simp [grid3Ends, Fin.ext_iff]

private theorem mem_incidence_grid3Ends_iff {m : ℕ} {v : Grid3Vertex m} {e : Grid3Edge m} :
    e ∈ Multigraph.incidence (grid3Ends m) v ↔ v ∈ grid3Ends m e := by
  simp [Multigraph.incidence, grid3Ends_not_isDiag]

/-- Explicit candidate list of at most 3 incident edges at a degree-3 subdivided grid vertex. -/
private def grid3IncList (m : ℕ) (v : Grid3Vertex m) : List (Grid3Edge m) :=
  match v with
  | (r, c, false) =>
    (if hL : 0 < c.val then [.inl (.inl (r, ⟨c.val - 1, by omega⟩))] else []) ++
    (if hR : c.val + 1 < m then [.inl (.inl (r, ⟨c.val, by omega⟩))] else []) ++
    [.inr (r, c)]
  | (r, c, true) =>
    (if hU : 0 < r.val then [.inl (.inr (⟨r.val - 1, by omega⟩, c))] else []) ++
    (if hD : r.val + 1 < m then [.inl (.inr (⟨r.val, by omega⟩, c))] else []) ++
    [.inr (r, c)]

private theorem length_grid3IncList_le (m : ℕ) (v : Grid3Vertex m) :
    (grid3IncList m v).length ≤ 3 := by
  rcases v with ⟨r, c, b⟩
  cases b
  · unfold grid3IncList
    simp only [List.length_append, List.length_singleton]
    split_ifs <;> simp
  · unfold grid3IncList
    simp only [List.length_append, List.length_singleton]
    split_ifs <;> simp

private theorem mem_incidence_grid3Ends_iff_mem_grid3IncList {m : ℕ} {v : Grid3Vertex m}
    {e : Grid3Edge m} :
    e ∈ Multigraph.incidence (grid3Ends m) v ↔ e ∈ grid3IncList m v := by
  rw [mem_incidence_grid3Ends_iff]
  rcases v with ⟨r, c, b⟩
  cases b
  · rcases e with (⟨r', c'⟩ | ⟨r', c'⟩) | ⟨r', c'⟩
    · simp only [grid3Ends, Sym2.mem_iff, Prod.mk.injEq, and_true, grid3IncList, List.mem_append,
        mem_dite_singleton_nil, List.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false,
        eq_comm (a := r')]
      exact fin_adj_and_left_iff
    · simp [grid3Ends, grid3IncList]
    · simp [grid3Ends, grid3IncList, eq_comm]
  · rcases e with (⟨r', c'⟩ | ⟨r', c'⟩) | ⟨r', c'⟩
    · simp [grid3Ends, grid3IncList]
    · simp only [grid3Ends, Sym2.mem_iff, Prod.mk.injEq, and_true, grid3IncList, List.mem_append,
        mem_dite_singleton_nil, List.mem_singleton, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        or_false, eq_comm (a := c')]
      exact fin_adj_and_right_iff
    · simp [grid3Ends, grid3IncList, eq_comm]

/-- Every vertex of the subdivided `m × m` grid has degree at most `3`. -/
theorem card_incidence_grid3Ends_le (m : ℕ) (v : Grid3Vertex m) :
    #(Multigraph.incidence (grid3Ends m) v) ≤ 3 := by
  have hsub : Multigraph.incidence (grid3Ends m) v ⊆ (grid3IncList m v).toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (mem_incidence_grid3Ends_iff_mem_grid3IncList.mp he)
  exact (Finset.card_le_card hsub).trans
    ((List.toFinset_card_le _).trans (length_grid3IncList_le m v))

/-- The total charge on the degree-3 subdivided `(2n + 1) × (2n + 1)` grid is odd (`true`). -/
theorem parityOn_grid3Charge (n : ℕ) : parityOn Finset.univ (grid3Charge n) = true := by
  rw [parityOn_eq_decide_card_mod_two]
  have hcard : #{v : Grid3Vertex (2 * n + 1) | grid3Charge n v = true} = 2 * n + 1 := by
    have heq : Finset.univ.filter (fun v : Grid3Vertex (2 * n + 1) => grid3Charge n v = true) =
        Finset.univ.image (fun u : Fin (2 * n + 1) => (u, u, false)) := by
      ext ⟨r, c, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, grid3Charge, decide_eq_true_eq,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨r, rfl, rfl, rfl⟩
      · rintro ⟨u, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_fin]
  rw [hcard]
  have : (2 * n + 1) % 2 = 1 := by omega
  simp [this]

/-- The `3-CNF` subdivided grid Tseitin formula `grid3TseitinCNF n` is unsatisfiable for every
`n`. -/
theorem not_satisfiable_grid3TseitinCNF (n : ℕ) : ¬ (grid3TseitinCNF n).Satisfiable :=
  CNF.not_satisfiable_tseitinFormula (parityOn_grid3Charge n)

/-- Every clause of `grid3TseitinCNF n` has width at most `3` (`3-CNF`). -/
theorem width_le_three_grid3TseitinCNF {n : ℕ} {c : Clause (Grid3Edge (2 * n + 1))}
    (hc : c ∈ grid3TseitinCNF n) : c.length ≤ 3 :=
  CNF.length_le_of_mem_tseitinFormula (card_incidence_grid3Ends_le (2 * n + 1)) hc

/-! ### Part 3: Diagonal L-routing edge lists and semantic parity identities -/

/-- Horizontal edge list `H(r, c)` for `r ≤ c`: all `CountEdge (2 * n + 1)` edges `{r, v}` with
`c < v`, listed in increasing order of `v`. -/
private def hEdges (n : ℕ) (r : Fin (2 * n + 1)) (c : ℕ) : List (CountEdge (2 * n + 1)) :=
  (List.finRange (2 * n + 1)).filterMap fun v =>
    if h : r.val ≤ c ∧ c < v.val then
      some (countEdgeOfNe r v (by intro hEq; subst hEq; omega))
    else none

/-- Vertical edge list `V(r, c)` for `r < c`: all `CountEdge (2 * n + 1)` edges `{u, c}` with
`u ≤ r`, listed in decreasing order of `u`. -/
private def vEdges (n : ℕ) (r : ℕ) (c : Fin (2 * n + 1)) : List (CountEdge (2 * n + 1)) :=
  ((List.finRange (2 * n + 1)).reverse).filterMap fun u =>
    if h : r < c.val ∧ u.val ≤ r then
      some (countEdgeOfNe u c (by intro hEq; subst hEq; omega))
    else none

/-- Edge-list assignment for every edge of the `(2n + 1) × (2n + 1)` 2D grid. -/
private def gridEdgeList (n : ℕ) : GridEdge (2 * n + 1) → List (CountEdge (2 * n + 1))
  | .inl (r, c) => hEdges n r c.val
  | .inr (r, c) => vEdges n r.val c

/-- Edge-list assignment for every edge of the degree-3 subdivided `(2n + 1) × (2n + 1)` grid. -/
private def grid3EdgeList (n : ℕ) : Grid3Edge (2 * n + 1) → List (CountEdge (2 * n + 1))
  | .inl e => gridEdgeList n e
  | .inr (r, c) =>
    if hlt : r.val < c.val then [countEdgeOfNe r c (by intro hEq; subst hEq; omega)]
    else if hEq : r.val = c.val ∧ 0 < r.val then vEdges n (r.val - 1) c
    else []

private theorem length_hEdges_le (n : ℕ) (r : Fin (2 * n + 1)) (c : ℕ) :
    (hEdges n r c).length ≤ 2 * n + 1 := by
  unfold hEdges
  exact (List.length_filterMap_le _ _).trans (by simp)

private theorem length_vEdges_le (n : ℕ) (r : ℕ) (c : Fin (2 * n + 1)) :
    (vEdges n r c).length ≤ 2 * n + 1 := by
  unfold vEdges
  exact (List.length_filterMap_le _ _).trans (by simp)

private theorem length_gridEdgeList_le (n : ℕ) (e : GridEdge (2 * n + 1)) :
    (gridEdgeList n e).length ≤ 2 * n + 1 := by
  rcases e with ⟨r, c⟩ | ⟨r, c⟩
  · exact length_hEdges_le n r c.val
  · exact length_vEdges_le n r.val c

private theorem length_grid3EdgeList_le (n : ℕ) (e : Grid3Edge (2 * n + 1)) :
    (grid3EdgeList n e).length ≤ 2 * n + 1 := by
  rcases e with e | ⟨r, c⟩
  · exact length_gridEdgeList_le n e
  · dsimp only [grid3EdgeList]
    split_ifs
    · simp
    · exact length_vEdges_le n (r.val - 1) c
    · simp

private theorem mem_hEdges_iff {n : ℕ} {r : Fin (2 * n + 1)} {c : ℕ}
    {e : CountEdge (2 * n + 1)} :
    e ∈ hEdges n r c ↔
      ∃ (v : Fin (2 * n + 1)) (h : r.val ≤ c ∧ c < v.val),
        e = countEdgeOfNe r v (by intro hEq; subst hEq; omega) := by
  unfold hEdges
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, hv⟩
    split_ifs at hv with h
    injection hv with he; exact ⟨v, h, he.symm⟩
  · rintro ⟨v, h, heq⟩
    rw [heq]
    exact ⟨v, by simp [h]⟩

private theorem mem_vEdges_iff {n : ℕ} {r : ℕ} {c : Fin (2 * n + 1)}
    {e : CountEdge (2 * n + 1)} :
    e ∈ vEdges n r c ↔
      ∃ (u : Fin (2 * n + 1)) (h : r < c.val ∧ u.val ≤ r),
        e = countEdgeOfNe u c (by intro hEq; subst hEq; omega) := by
  unfold vEdges
  simp only [List.mem_filterMap, List.mem_reverse, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, hu⟩
    split_ifs at hu with h
    injection hu with he; exact ⟨u, h, he.symm⟩
  · rintro ⟨u, h, heq⟩
    rw [heq]
    exact ⟨u, by simp [h]⟩

private theorem hEdges_of_gt {n : ℕ} {r : Fin (2 * n + 1)} {c : ℕ} (h : c < r.val) :
    hEdges n r c = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro e he
  obtain ⟨_, ⟨h1, _⟩, _⟩ := mem_hEdges_iff.mp he
  omega

private theorem hEdges_of_ge {n : ℕ} {r : Fin (2 * n + 1)} {c : ℕ} (h : 2 * n ≤ c) :
    hEdges n r c = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro e he
  obtain ⟨v, ⟨_, h2⟩, _⟩ := mem_hEdges_iff.mp he
  omega

private theorem vEdges_of_ge {n : ℕ} {r : ℕ} {c : Fin (2 * n + 1)} (h : c.val ≤ r) :
    vEdges n r c = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro e he
  obtain ⟨_, ⟨h1, _⟩, _⟩ := mem_vEdges_iff.mp he
  omega

private theorem finRange_split {m : ℕ} (c : Fin m) :
    List.finRange m =
      ((List.finRange m).take c.val) ++ [c] ++ ((List.finRange m).drop (c.val + 1)) := by
  have h1 := (List.take_append_drop c.val (List.finRange m)).symm
  have hlt : c.val < (List.finRange m).length := by simp
  have h2 : (List.finRange m).drop c.val = c :: (List.finRange m).drop (c.val + 1) := by
    rw [List.drop_eq_getElem_cons hlt, List.getElem_finRange]
    congr 1
  calc List.finRange m
      = (List.finRange m).take c.val ++ (List.finRange m).drop c.val := h1
    _ = (List.finRange m).take c.val ++ (c :: (List.finRange m).drop (c.val + 1)) := by rw [h2]
    _ = ((List.finRange m).take c.val) ++ [c] ++ ((List.finRange m).drop (c.val + 1)) := by simp

private theorem filterMap_finRange_split {α : Type*} {m : ℕ} (f : Fin m → Option α) (c : Fin m)
    (hlo : ∀ v : Fin m, v.val < c.val → f v = none) :
    (List.finRange m).filterMap f =
      (match f c with | some a => [a] | none => []) ++
        (List.finRange m).filterMap (fun v => if c.val < v.val then f v else none) := by
  have hsplit := finRange_split c
  have htake_none : ((List.finRange m).take c.val).filterMap f = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro v hv
    rw [List.mem_iff_getElem] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [List.length_take, List.length_finRange] at hj
    have hjc : j < c.val := by omega
    rw [List.getElem_take, List.getElem_finRange]
    exact hlo ⟨j, by omega⟩ hjc
  have htake_none2 : ((List.finRange m).take c.val).filterMap
      (fun v => if c.val < v.val then f v else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro v hv
    rw [List.mem_iff_getElem] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [List.length_take, List.length_finRange] at hj
    have hjc : j < c.val := by omega
    rw [List.getElem_take, List.getElem_finRange]
    simp [show ¬ c.val < j by omega]
  have hdrop_eq : ((List.finRange m).drop (c.val + 1)).filterMap f =
      ((List.finRange m).drop (c.val + 1)).filterMap (fun v =>
          if c.val < v.val then f v else none) := by
    refine List.filterMap_congr rfl fun v hv => ?_
    rw [List.mem_iff_getElem] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [List.getElem_drop, List.getElem_finRange]
    exact (ite_eq_left_iff.mpr fun h => absurd (by simp; omega) h).symm
  conv_lhs => rw [hsplit]
  conv_rhs => rw [hsplit]
  simp only [List.filterMap_append, htake_none, htake_none2, List.nil_append, List.filterMap_cons,
    List.filterMap_nil, lt_irrefl, ↓reduceIte, hdrop_eq]
  cases f c <;> simp

/-- Key step identity for horizontal L-routing lists: for `r < c`,
`hEdges n r (c - 1) = countEdgeOfNe r c _ :: hEdges n r c`. -/
private theorem hEdges_step {n : ℕ} {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    hEdges n r (c.val - 1) =
      countEdgeOfNe r c (by intro h; subst h; omega) :: hEdges n r c.val := by
  unfold hEdges
  rw [filterMap_finRange_split _ c (fun v hv => by simp [show ¬ c.val - 1 < v.val by omega])]
  have hc : r.val ≤ c.val - 1 ∧ c.val - 1 < c.val := by omega
  simp only [hc, ↓reduceDIte, List.singleton_append, List.cons.injEq, true_and]
  refine List.filterMap_congr rfl fun v _ => ?_
  by_cases h1 : c.val < v.val
  · have h2 : r.val ≤ c.val - 1 ∧ c.val - 1 < v.val := by omega
    have h3 : r.val ≤ c.val ∧ c.val < v.val := by omega
    simp [h1, h2, h3]
  · simp only [h1, ↓reduceIte, and_false, ↓reduceDIte]

private theorem filterMap_reverse_finRange_split {α : Type*} {m : ℕ} (f : Fin m → Option α)
    (r : Fin m) (hhi : ∀ u : Fin m, r.val < u.val → f u = none) :
    (List.finRange m).reverse.filterMap f =
      (match f r with | some a => [a] | none => []) ++
        (List.finRange m).reverse.filterMap (fun u => if u.val < r.val then f u else none) := by
  rw [List.filterMap_reverse, List.filterMap_reverse]
  have hsplit := finRange_split r
  have hdrop1 : ((List.finRange m).drop (r.val + 1)).filterMap f = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro u hu
    rw [List.mem_iff_getElem] at hu
    obtain ⟨j, hj, rfl⟩ := hu
    rw [List.getElem_drop, List.getElem_finRange]
    exact hhi ⟨r.val + 1 + j, by
      rw [List.length_drop, List.length_finRange] at hj; omega⟩ (by dsimp only; omega)
  have hdrop2 : ((List.finRange m).drop (r.val + 1)).filterMap
      (fun u => if u.val < r.val then f u else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro u hu
    rw [List.mem_iff_getElem] at hu
    obtain ⟨j, hj, rfl⟩ := hu
    rw [List.getElem_drop, List.getElem_finRange]
    simp [show ¬ r.val + 1 + j < r.val by omega]
  have htake_eq : ((List.finRange m).take r.val).filterMap f =
      ((List.finRange m).take r.val).filterMap (fun u => if u.val < r.val then f u else none) := by
    refine List.filterMap_congr rfl fun u hu => ?_
    rw [List.mem_iff_getElem] at hu
    obtain ⟨j, hj, rfl⟩ := hu
    rw [List.length_take, List.length_finRange] at hj
    rw [List.getElem_take, List.getElem_finRange]
    simp [show j < r.val by omega]
  conv_lhs => rw [hsplit]
  conv_rhs => rw [hsplit]
  simp only [List.filterMap_append, hdrop1, hdrop2, List.append_nil, List.filterMap_cons,
    List.filterMap_nil, lt_irrefl, ↓reduceIte, htake_eq, List.reverse_append]
  cases f r <;> simp

/-- Key step identity for vertical L-routing lists: for `r < c`,
`vEdges n r c = countEdgeOfNe r c _ :: (if 0 < r then vEdges n (r - 1) c else [])`. -/
private theorem vEdges_step {n : ℕ} {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    vEdges n r.val c =
      countEdgeOfNe r c (by intro h; subst h; omega) ::
        if 0 < r.val then vEdges n (r.val - 1) c else [] := by
  unfold vEdges
  rw [filterMap_reverse_finRange_split _ r (fun u hu => by simp [show ¬ u.val ≤ r.val by omega])]
  have hr : r.val < c.val ∧ r.val ≤ r.val := ⟨hrc, le_rfl⟩
  simp only [hr, ↓reduceDIte, List.singleton_append, List.cons.injEq, true_and]
  split_ifs with h0
  · refine List.filterMap_congr rfl fun u _ => ?_
    by_cases h1 : u.val < r.val
    · have h2 : r.val < c.val ∧ u.val ≤ r.val := ⟨hrc, h1.le⟩
      have h3 : r.val - 1 < c.val ∧ u.val ≤ r.val - 1 := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (r.val - 1 < c.val ∧ u.val ≤ r.val - 1) := by omega
      simp [h1, h3]
  · rw [List.filterMap_eq_nil_iff]
    intro u _
    have : ¬ u.val < r.val := by omega
    simp [this]

private theorem mem_hEdges_or_vEdges_diag {n : ℕ} (u v : Fin (2 * n + 1)) (huv : u ≠ v) :
    countEdgeOfNe u v huv ∈
      hEdges n u u.val ++ (if 0 < u.val then vEdges n (u.val - 1) u else []) := by
  rw [List.mem_append]
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · refine Or.inl (mem_hEdges_iff.mpr ⟨v, ⟨le_rfl, hlt⟩, rfl⟩)
  · have h0 : 0 < u.val := by omega
    simp only [h0, ↓reduceIte]
    refine Or.inr (mem_vEdges_iff.mpr ⟨v, ⟨by omega, by omega⟩, countEdgeOfNe_comm huv⟩)

private theorem hEdges_incident {n : ℕ} {r : Fin (2 * n + 1)} {c : ℕ}
    {e : CountEdge (2 * n + 1)} (he : e ∈ hEdges n r c) :
    e.val.1 = r ∨ e.val.2 = r := by
  obtain ⟨v, _, heq⟩ := mem_hEdges_iff.mp he
  rw [heq]; unfold countEdgeOfNe; split_ifs <;> simp

private theorem vEdges_incident {n : ℕ} {r : ℕ} {c : Fin (2 * n + 1)}
    {e : CountEdge (2 * n + 1)} (he : e ∈ vEdges n r c) :
    e.val.1 = c ∨ e.val.2 = c := by
  obtain ⟨u, _, heq⟩ := mem_vEdges_iff.mp he
  rw [heq]; unfold countEdgeOfNe; split_ifs <;> simp

private theorem hEdges_disjoint_vEdges_diag {n : ℕ} (u : Fin (2 * n + 1))
    {e₁ e₂ : CountEdge (2 * n + 1)}
    (h1 : e₁ ∈ hEdges n u u.val) (h2 : e₂ ∈ (if 0 < u.val then vEdges n (u.val - 1) u else [])) :
    e₁ ≠ e₂ := by
  obtain ⟨v, ⟨_, hv⟩, heq1⟩ := mem_hEdges_iff.mp h1
  split_ifs at h2 with h0
  · obtain ⟨w, ⟨_, hw⟩, heq2⟩ := mem_vEdges_iff.mp h2
    intro hEq
    rw [heq1, heq2] at hEq
    have hpair := (countEdgeOfNe_eq_iff _ _).mp hEq
    rcases hpair with ⟨rfl, rfl⟩ | ⟨h1', h2'⟩ <;> omega
  · cases h2

private theorem not_mem_hEdges_self {n : ℕ} {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    countEdgeOfNe r c (by intro h; subst h; omega) ∉ hEdges n r c.val := by
  intro hm
  obtain ⟨v, ⟨_, hv⟩, hEq⟩ := mem_hEdges_iff.mp hm
  have hpair := (countEdgeOfNe_eq_iff _ _).mp hEq
  rcases hpair with ⟨_, rfl⟩ | ⟨h1', h2'⟩ <;> omega

private theorem not_mem_vEdges_self {n : ℕ} {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    countEdgeOfNe r c (by intro h; subst h; omega) ∉
      (if 0 < r.val then vEdges n (r.val - 1) c else []) := by
  split_ifs with h0
  · intro hm
    obtain ⟨u, ⟨_, hu⟩, hEq⟩ := mem_vEdges_iff.mp hm
    have hpair := (countEdgeOfNe_eq_iff _ _).mp hEq
    rcases hpair with ⟨rfl, _⟩ | ⟨h1', h2'⟩ <;> omega
  · simp

/-- Evaluation of a disjunction of edge variables under a truth assignment `σ`. -/
private def evalList {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    (ls : List (CountEdge (2 * n + 1))) : Bool :=
  ls.any σ

private theorem evalList_nil {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool) :
    evalList σ [] = false := rfl

private theorem evalList_cons {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    (a : CountEdge (2 * n + 1)) (ls : List (CountEdge (2 * n + 1))) :
    evalList σ (a :: ls) = (σ a || evalList σ ls) := rfl

private theorem diag_xor_evalList_eq_true {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : ∀ u : Fin (2 * n + 1), ∀ e₁ e₂ : CountEdge (2 * n + 1),
      (e₁.val.1 = u ∨ e₁.val.2 = u) → (e₂.val.1 = u ∨ e₂.val.2 = u) → e₁ ≠ e₂ →
      ¬ (σ e₁ = true ∧ σ e₂ = true))
    (r : Fin (2 * n + 1))
    (hex : ∃ e, (e.val.1 = r ∨ e.val.2 = r) ∧ σ e = true) :
    (evalList σ (hEdges n r r.val) ^^
      evalList σ (if 0 < r.val then vEdges n (r.val - 1) r else [])) = true := by
  obtain ⟨e₀, he₀_inc, he₀_true⟩ := hex
  have hor : evalList σ (hEdges n r r.val) = true ∨
      evalList σ (if 0 < r.val then vEdges n (r.val - 1) r else []) = true := by
    have hmem : e₀ ∈ hEdges n r r.val ++ (if 0 < r.val then vEdges n (r.val - 1) r else []) := by
      rcases he₀_inc with h1 | h2
      · have hne : r ≠ e₀.val.2 := h1 ▸ e₀.property.ne
        have heq : countEdgeOfNe r e₀.val.2 hne = e₀ :=
          (countEdgeOfNe_eq_edge_iff hne e₀).mpr (Or.inl ⟨h1.symm, rfl⟩)
        exact heq ▸ mem_hEdges_or_vEdges_diag r e₀.val.2 hne
      · have hne : r ≠ e₀.val.1 := h2 ▸ e₀.property.ne.symm
        have heq : countEdgeOfNe r e₀.val.1 hne = e₀ :=
          (countEdgeOfNe_eq_edge_iff hne e₀).mpr (Or.inr ⟨h2.symm, rfl⟩)
        exact heq ▸ mem_hEdges_or_vEdges_diag r e₀.val.1 hne
    rcases List.mem_append.mp hmem with hm | hm
    · exact Or.inl (List.any_eq_true.mpr ⟨e₀, hm, he₀_true⟩)
    · exact Or.inr (List.any_eq_true.mpr ⟨e₀, hm, he₀_true⟩)
  have hnotBoth : ¬ (evalList σ (hEdges n r r.val) = true ∧
      evalList σ (if 0 < r.val then vEdges n (r.val - 1) r else []) = true) := by
    rintro ⟨h1, h2⟩
    obtain ⟨e₁, he₁, hs₁⟩ := List.any_eq_true.mp h1
    obtain ⟨e₂, he₂, hs₂⟩ := List.any_eq_true.mp h2
    have hne := hEdges_disjoint_vEdges_diag r he₁ he₂
    have hinc2 : e₂.val.1 = r ∨ e₂.val.2 = r := by
      split_ifs at he₂ with h0
      · exact vEdges_incident he₂
      · cases he₂
    exact hatMost r e₁ e₂ (hEdges_incident he₁) hinc2 hne ⟨hs₁, hs₂⟩
  cases h1 : evalList σ (hEdges n r r.val) <;>
    cases h2 : evalList σ (if 0 < r.val then vEdges n (r.val - 1) r else []) <;>
    (rw [h1, h2] at hor hnotBoth; simp at hor hnotBoth ⊢)

/-- Under any assignment `σ` satisfying `atMostOne` at every vertex, the parity of `evalList σ`
across all edges incident to any non-diagonal vertex of the 2D grid is `false` (`= gridCharge`). -/
private theorem parityOn_gridEnds_evalList {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : ∀ u : Fin (2 * n + 1), ∀ e₁ e₂ : CountEdge (2 * n + 1),
      (e₁.val.1 = u ∨ e₁.val.2 = u) → (e₂.val.1 = u ∨ e₂.val.2 = u) → e₁ ≠ e₂ →
      ¬ (σ e₁ = true ∧ σ e₂ = true))
    (v : GridVertex (2 * n + 1))
    (hdiag : v.1 = v.2 → ∃ e, (e.val.1 = v.1 ∨ e.val.2 = v.1) ∧ σ e = true) :
    parityOn (Multigraph.incidence (gridEnds (2 * n + 1)) v)
      (fun e => evalList σ (gridEdgeList n e)) = gridCharge n v := by
  rcases v with ⟨r, c⟩
  set f : GridEdge (2 * n + 1) → Bool := fun e => evalList σ (gridEdgeList n e)
  have hnodup : (gridIncList (2 * n + 1) (r, c)).Nodup := by
    unfold gridIncList
    have hd : ∀ (a b c' d : List (GridEdge (2 * n + 1))),
        a.Nodup → b.Nodup → c'.Nodup → d.Nodup →
        (∀ x ∈ a, x ∉ b ∧ x ∉ c' ∧ x ∉ d) →
        (∀ x ∈ b, x ∉ c' ∧ x ∉ d) →
        (∀ x ∈ c', x ∉ d) → (a ++ b ++ c' ++ d).Nodup := by
      intro a b c' d ha hb hc' hd' hab hbc hcd
      rw [List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨ha, hb, fun x hx y hy hEq => (hab x hx).1 (hEq ▸ hy)⟩, hc', ?_⟩, hd', ?_⟩
      · intro x hx y hy hEq
        rcases List.mem_append.mp hx with hxa | hxb
        · exact (hab x hxa).2.1 (hEq ▸ hy)
        · exact (hbc x hxb).1 (hEq ▸ hy)
      · intro x hx y hy hEq
        rcases List.mem_append.mp hx with hxab | hxc
        · rcases List.mem_append.mp hxab with hxa | hxb
          · exact (hab x hxa).2.2 (hEq ▸ hy)
          · exact (hbc x hxb).2 (hEq ▸ hy)
        · exact hcd x hxc (hEq ▸ hy)
    refine hd _ _ _ _ (by split_ifs <;> simp) (by split_ifs <;> simp)
      (by split_ifs <;> simp) (by split_ifs <;> simp) ?_ ?_ ?_
    · intro x hx
      simp only [mem_dite_singleton_nil] at hx
      obtain ⟨hL, rfl⟩ := hx
      refine ⟨?_, ?_, ?_⟩
      · simp only [mem_dite_singleton_nil, Sum.inl.injEq, Prod.mk.injEq, true_and, not_exists]
        intro _ hEq
        have := congrArg Fin.val hEq; dsimp only at *; omega
      · simp only [mem_dite_singleton_nil, reduceCtorEq, exists_false, not_false_eq_true]
      · simp only [mem_dite_singleton_nil, reduceCtorEq, exists_false, not_false_eq_true]
    · intro x hx
      simp only [mem_dite_singleton_nil] at hx
      obtain ⟨_, rfl⟩ := hx
      refine ⟨?_, ?_⟩
      · simp only [mem_dite_singleton_nil, reduceCtorEq, exists_false, not_false_eq_true]
      · simp only [mem_dite_singleton_nil, reduceCtorEq, exists_false, not_false_eq_true]
    · intro x hx
      simp only [mem_dite_singleton_nil] at hx
      obtain ⟨hU, rfl⟩ := hx
      simp only [mem_dite_singleton_nil, Sum.inr.injEq, Prod.mk.injEq, and_true, not_exists]
      intro _ hEq
      have := congrArg Fin.val hEq; dsimp only at *; omega
  have hset : Multigraph.incidence (gridEnds (2 * n + 1)) (r, c) =
      (gridIncList (2 * n + 1) (r, c)).toFinset := by
    ext e; rw [mem_incidence_gridEnds_iff_mem_gridIncList, List.mem_toFinset]
  rw [hset, parityOn_toFinset_eq_foldr f _ hnodup]
  unfold gridIncList
  rw [foldr_xor_append, foldr_xor_append, foldr_xor_append]
  have hL_val : (if hL : 0 < c.val then [(.inl (r, ⟨c.val - 1, by omega⟩) : GridEdge (2 * n + 1))]
      else []).foldr (fun e acc => f e ^^ acc) false =
      if 0 < c.val then evalList σ (hEdges n r (c.val - 1)) else false := by
    split_ifs <;> simp [f, gridEdgeList]
  have hR_val : (if hR : c.val + 1 < 2 * n + 1 then
      [(.inl (r, ⟨c.val, by omega⟩) : GridEdge (2 * n + 1))] else []).foldr
      (fun e acc => f e ^^ acc) false = evalList σ (hEdges n r c.val) := by
    split_ifs with hR
    · simp [f, gridEdgeList]
    · rw [hEdges_of_ge (by omega), evalList_nil]; simp
  have hU_val : (if hU : 0 < r.val then [(.inr (⟨r.val - 1, by omega⟩, c) : GridEdge (2 * n + 1))]
      else []).foldr (fun e acc => f e ^^ acc) false =
      if 0 < r.val then evalList σ (vEdges n (r.val - 1) c) else false := by
    split_ifs <;> simp [f, gridEdgeList]
  have hD_val : (if hD : r.val + 1 < 2 * n + 1 then
      [(.inr (⟨r.val, by omega⟩, c) : GridEdge (2 * n + 1))] else []).foldr
      (fun e acc => f e ^^ acc) false = evalList σ (vEdges n r.val c) := by
    split_ifs with hD
    · simp [f, gridEdgeList]
    · rw [vEdges_of_ge (by omega), evalList_nil]; simp
  rw [hL_val, hR_val, hU_val, hD_val]
  rcases lt_trichotomy r.val c.val with hrc | hrc | hrc
  · -- Strictly upper triangle `r < c`
    have hc0 : 0 < c.val := by omega
    simp only [hc0, ↓reduceIte, hEdges_step hrc, vEdges_step hrc, evalList_cons, gridCharge,
      show r ≠ c by intro h; subst h; omega, decide_false]
    set x := countEdgeOfNe r c (by intro h; subst h; omega)
    have hnotA : ¬ (σ x = true ∧ evalList σ (hEdges n r c.val) = true) := by
      rintro ⟨hx, hA⟩
      rw [evalList, List.any_eq_true] at hA
      obtain ⟨e, he, hse⟩ := hA
      have hne : x ≠ e := fun hEq => not_mem_hEdges_self hrc (by rw [← hEq] at he; exact he)
      have hxinc : x.val.1 = r ∨ x.val.2 = r := by
        unfold x countEdgeOfNe; split_ifs <;> simp
      exact hatMost r x e hxinc (hEdges_incident he) hne ⟨hx, hse⟩
    have hnotB : ¬ (σ x = true ∧
        evalList σ (if 0 < r.val then vEdges n (r.val - 1) c else []) = true) := by
      rintro ⟨hx, hB⟩
      rw [evalList, List.any_eq_true] at hB
      obtain ⟨e, he, hse⟩ := hB
      have hne : x ≠ e := fun hEq => not_mem_vEdges_self hrc (by rw [← hEq] at he; exact he)
      have hxinc : x.val.1 = c ∨ x.val.2 = c := by
        unfold x countEdgeOfNe; split_ifs <;> simp
      have heinc : e.val.1 = c ∨ e.val.2 = c := by
        split_ifs at he with h0
        · exact vEdges_incident he
        · cases he
      exact hatMost c x e hxinc heinc hne ⟨hx, hse⟩
    have hU_eq : (if 0 < r.val then evalList σ (vEdges n (r.val - 1) c) else false) =
        evalList σ (if 0 < r.val then vEdges n (r.val - 1) c else []) := by
      split_ifs <;> rfl
    rw [hU_eq]
    cases hx : σ x <;> cases hA : evalList σ (hEdges n r c.val) <;>
      cases hB : evalList σ (if 0 < r.val then vEdges n (r.val - 1) c else []) <;>
      (rw [hx, hA] at hnotA; rw [hx, hB] at hnotB; simp at hnotA hnotB ⊢)
  · -- Diagonal `r = c`
    have hrceq : r = c := Fin.ext hrc
    subst hrceq
    have hL0 : (if 0 < r.val then evalList σ (hEdges n r (r.val - 1)) else false) = false := by
      split_ifs with h0
      · rw [hEdges_of_gt (by omega), evalList_nil]
      · rfl
    have hD0 : evalList σ (vEdges n r.val r) = false := by rw [vEdges_of_ge le_rfl, evalList_nil]
    rw [hL0, hD0]
    simp only [Bool.false_xor, Bool.xor_false, gridCharge, decide_true]
    have hU_eq : (if 0 < r.val then evalList σ (vEdges n (r.val - 1) r) else false) =
        evalList σ (if 0 < r.val then vEdges n (r.val - 1) r else []) := by
      split_ifs <;> rfl
    rw [hU_eq]
    exact diag_xor_evalList_eq_true hatMost r (hdiag rfl)
  · -- Strictly lower triangle `c < r`
    have hL0 : (if 0 < c.val then evalList σ (hEdges n r (c.val - 1)) else false) = false := by
      split_ifs with h0
      · rw [hEdges_of_gt (by omega), evalList_nil]
      · rfl
    have hR0 : evalList σ (hEdges n r c.val) = false := by
      rw [hEdges_of_gt hrc, evalList_nil]
    have hU0 : (if 0 < r.val then evalList σ (vEdges n (r.val - 1) c) else false) = false := by
      split_ifs with h0
      · rw [vEdges_of_ge (by omega), evalList_nil]
      · rfl
    have hD0 : evalList σ (vEdges n r.val c) = false := by
      rw [vEdges_of_ge hrc.le, evalList_nil]
    rw [hL0, hR0, hU0, hD0]
    simp [gridCharge, show r ≠ c by intro h; subst h; omega]

private theorem incidence_grid3Ends_eq_toFinset (m : ℕ) (v : Grid3Vertex m) :
    Multigraph.incidence (grid3Ends m) v = (grid3IncList m v).toFinset := by
  ext e; rw [mem_incidence_grid3Ends_iff_mem_grid3IncList, List.mem_toFinset]

private theorem nodup_dite_pair_append_singleton {α : Type*} {p q : Prop}
    [Decidable p] [Decidable q]
    (a : p → α) (b : q → α) (c : α)
    (hab : ∀ (hp : p) (hq : q), a hp ≠ b hq) (hac : ∀ hp : p, a hp ≠ c)
    (hbc : ∀ hq : q, b hq ≠ c) :
    ((if hp : p then [a hp] else []) ++ (if hq : q then [b hq] else []) ++ [c]).Nodup := by
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨by split_ifs <;> simp, by split_ifs <;> simp, fun x hx y hy hEq => ?_⟩,
    by simp, fun x hx y hy hEq => ?_⟩
  · simp only [mem_dite_singleton_nil] at hx hy
    obtain ⟨hp, rfl⟩ := hx; obtain ⟨hq, rfl⟩ := hy
    exact hab hp hq hEq
  · simp only [List.mem_singleton] at hy; subst hy
    simp only [List.mem_append, mem_dite_singleton_nil] at hx
    rcases hx with ⟨hp, rfl⟩ | ⟨hq, rfl⟩
    · exact hac hp hEq
    · exact hbc hq hEq

private theorem nodup_grid3IncList (m : ℕ) (v : Grid3Vertex m) : (grid3IncList m v).Nodup := by
  rcases v with ⟨r, c, b⟩
  cases b
  · exact nodup_dite_pair_append_singleton _ _ _ (fun hL _ hEq => by
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at hEq
      have := congrArg Fin.val hEq; dsimp only at *; omega)
      (fun _ h => by cases h) (fun _ h => by cases h)
  · exact nodup_dite_pair_append_singleton _ _ _ (fun hU _ hEq => by
      simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true] at hEq
      have := congrArg Fin.val hEq; dsimp only at *; omega)
      (fun _ h => by cases h) (fun _ h => by cases h)

/-- Same parity identity on the degree-3 subdivided `(2n + 1) × (2n + 1)` grid. -/
private theorem parityOn_grid3Ends_evalList {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : ∀ u : Fin (2 * n + 1), ∀ e₁ e₂ : CountEdge (2 * n + 1),
      (e₁.val.1 = u ∨ e₁.val.2 = u) → (e₂.val.1 = u ∨ e₂.val.2 = u) → e₁ ≠ e₂ →
      ¬ (σ e₁ = true ∧ σ e₂ = true))
    (v : Grid3Vertex (2 * n + 1))
    (hdiag : v.1 = v.2.1 ∧ v.2.2 = false →
      ∃ e, (e.val.1 = v.1 ∨ e.val.2 = v.1) ∧ σ e = true) :
    parityOn (Multigraph.incidence (grid3Ends (2 * n + 1)) v)
      (fun e => evalList σ (grid3EdgeList n e)) = grid3Charge n v := by
  rcases v with ⟨r, c, b⟩
  set f : Grid3Edge (2 * n + 1) → Bool := fun e => evalList σ (grid3EdgeList n e)
  rw [incidence_grid3Ends_eq_toFinset, parityOn_toFinset_eq_foldr f _ (nodup_grid3IncList _ _)]
  cases b
  · -- Horizontal node `(r, c, false)`
    dsimp only [grid3IncList]
    rw [foldr_xor_append, foldr_xor_append]
    have hL_val : (if hL : 0 < c.val then
        [(.inl (.inl (r, ⟨c.val - 1, by omega⟩)) : Grid3Edge (2 * n + 1))] else []).foldr
        (fun e acc => f e ^^ acc) false =
        if 0 < c.val then evalList σ (hEdges n r (c.val - 1)) else false := by
      split_ifs <;> simp [f, grid3EdgeList, gridEdgeList]
    have hR_val : (if hR : c.val + 1 < 2 * n + 1 then
        [(.inl (.inl (r, ⟨c.val, by omega⟩)) : Grid3Edge (2 * n + 1))] else []).foldr
        (fun e acc => f e ^^ acc) false = evalList σ (hEdges n r c.val) := by
      split_ifs with hR
      · simp [f, grid3EdgeList, gridEdgeList]
      · rw [hEdges_of_ge (by omega), evalList_nil]; simp
    have hB_val : ([(.inr (r, c) : Grid3Edge (2 * n + 1))]).foldr (fun e acc => f e ^^ acc) false =
        evalList σ (grid3EdgeList n (.inr (r, c))) := by simp [f]
    rw [hL_val, hR_val, hB_val]
    rcases lt_trichotomy r.val c.val with hrc | hrc | hrc
    · have hc0 : 0 < c.val := by omega
      simp only [hc0, ↓reduceIte, hEdges_step hrc, grid3EdgeList, hrc, ↓reduceDIte,
        evalList_cons, evalList_nil, Bool.or_false, grid3Charge,
        show r ≠ c by intro h; subst h; omega, false_and, decide_false]
      set x := countEdgeOfNe r c (by intro h; subst h; omega)
      have hnotA : ¬ (σ x = true ∧ evalList σ (hEdges n r c.val) = true) := by
        rintro ⟨hx, hA⟩
        obtain ⟨e, he, hse⟩ := List.any_eq_true.mp hA
        have hne : x ≠ e := fun hEq => not_mem_hEdges_self hrc (by rw [← hEq] at he; exact he)
        have hxinc : x.val.1 = r ∨ x.val.2 = r := by unfold x countEdgeOfNe; split_ifs <;> simp
        exact hatMost r x e hxinc (hEdges_incident he) hne ⟨hx, hse⟩
      cases hx : σ x <;> cases hA : evalList σ (hEdges n r c.val) <;> simp [hx, hA] at hnotA ⊢
    · have hrceq : r = c := Fin.ext hrc
      subst hrceq
      have hL0 : (if 0 < r.val then evalList σ (hEdges n r (r.val - 1)) else false) = false := by
        split_ifs with h0
        · rw [hEdges_of_gt (by omega), evalList_nil]
        · rfl
      have hB_eq : grid3EdgeList n (.inr (r, r)) =
          if 0 < r.val then vEdges n (r.val - 1) r else [] := by
        unfold grid3EdgeList
        simp only [lt_irrefl, ↓reduceDIte, true_and]
        split_ifs <;> rfl
      rw [hL0, hB_eq]
      simp only [Bool.false_xor, grid3Charge, and_self, decide_true]
      exact diag_xor_evalList_eq_true hatMost r (hdiag ⟨rfl, rfl⟩)
    · have hL0 : (if 0 < c.val then evalList σ (hEdges n r (c.val - 1)) else false) = false := by
        split_ifs with h0
        · rw [hEdges_of_gt (by omega), evalList_nil]
        · rfl
      have hR0 : evalList σ (hEdges n r c.val) = false := by rw [hEdges_of_gt hrc, evalList_nil]
      have hB0 : grid3EdgeList n (.inr (r, c)) = [] := by
        unfold grid3EdgeList
        simp [show ¬ r.val < c.val by omega, show r.val ≠ c.val by omega]
      rw [hL0, hR0, hB0, evalList_nil]
      simp [grid3Charge, show r ≠ c by intro h; subst h; omega]
  · -- Vertical node `(r, c, true)`
    dsimp only [grid3IncList]
    rw [foldr_xor_append, foldr_xor_append]
    have hU_val : (if hU : 0 < r.val then
        [(.inl (.inr (⟨r.val - 1, by omega⟩, c)) : Grid3Edge (2 * n + 1))] else []).foldr
        (fun e acc => f e ^^ acc) false =
        if 0 < r.val then evalList σ (vEdges n (r.val - 1) c) else false := by
      split_ifs <;> simp [f, grid3EdgeList, gridEdgeList]
    have hD_val : (if hD : r.val + 1 < 2 * n + 1 then
        [(.inl (.inr (⟨r.val, by omega⟩, c)) : Grid3Edge (2 * n + 1))] else []).foldr
        (fun e acc => f e ^^ acc) false = evalList σ (vEdges n r.val c) := by
      split_ifs with hD
      · simp [f, grid3EdgeList, gridEdgeList]
      · rw [vEdges_of_ge (by omega), evalList_nil]; simp
    have hB_val : ([(.inr (r, c) : Grid3Edge (2 * n + 1))]).foldr (fun e acc => f e ^^ acc) false =
        evalList σ (grid3EdgeList n (.inr (r, c))) := by simp [f]
    rw [hU_val, hD_val, hB_val]
    have hcharge : grid3Charge n (r, c, true) = false := by simp [grid3Charge]
    rw [hcharge]
    rcases lt_trichotomy r.val c.val with hrc | hrc | hrc
    · simp only [vEdges_step hrc, grid3EdgeList, hrc, ↓reduceDIte, evalList_cons, evalList_nil,
        Bool.or_false]
      set x := countEdgeOfNe r c (by intro h; subst h; omega)
      have hU_eq : (if 0 < r.val then evalList σ (vEdges n (r.val - 1) c) else false) =
          evalList σ (if 0 < r.val then vEdges n (r.val - 1) c else []) := by
        split_ifs <;> rfl
      rw [hU_eq]
      have hnotB : ¬ (σ x = true ∧
          evalList σ (if 0 < r.val then vEdges n (r.val - 1) c else []) = true) := by
        rintro ⟨hx, hB⟩
        obtain ⟨e, he, hse⟩ := List.any_eq_true.mp hB
        have hne : x ≠ e := fun hEq => not_mem_vEdges_self hrc (by rw [← hEq] at he; exact he)
        have hxinc : x.val.1 = c ∨ x.val.2 = c := by unfold x countEdgeOfNe; split_ifs <;> simp
        have heinc : e.val.1 = c ∨ e.val.2 = c := by
          split_ifs at he with h0
          · exact vEdges_incident he
          · cases he
        exact hatMost c x e hxinc heinc hne ⟨hx, hse⟩
      cases hx : σ x <;>
        cases hB : evalList σ (if 0 < r.val then vEdges n (r.val - 1) c else []) <;>
        (rw [hx, hB] at hnotB; simp at hnotB ⊢)
    · have hrceq : r = c := Fin.ext hrc
      subst hrceq
      have hD0 : evalList σ (vEdges n r.val r) = false := by rw [vEdges_of_ge le_rfl, evalList_nil]
      have hB_eq : grid3EdgeList n (.inr (r, r)) =
          if 0 < r.val then vEdges n (r.val - 1) r else [] := by
        unfold grid3EdgeList; simp only [lt_irrefl, ↓reduceDIte, true_and]; split_ifs <;> rfl
      have hU_eq : (if 0 < r.val then evalList σ (vEdges n (r.val - 1) r) else false) =
          evalList σ (if 0 < r.val then vEdges n (r.val - 1) r else []) := by
        split_ifs <;> rfl
      rw [hD0, hB_eq, hU_eq, Bool.xor_false, Bool.xor_self]
    · have hU0 : (if 0 < r.val then evalList σ (vEdges n (r.val - 1) c) else false) = false := by
        split_ifs with h0
        · rw [vEdges_of_ge (by omega), evalList_nil]
        · rfl
      have hD0 : evalList σ (vEdges n r.val c) = false := by rw [vEdges_of_ge hrc.le, evalList_nil]
      have hB0 : grid3EdgeList n (.inr (r, c)) = [] := by
        unfold grid3EdgeList; simp [show ¬ r.val < c.val by omega, show r.val ≠ c.val by omega]
      rw [hU0, hD0, hB0, evalList_nil]; simp

/-! ### Part 4: Unbounded-fan-in `DMFrege` substitution and exact `d + 2` lower bounds -/

private def dmSubst {α β : Type*} (g : α → DMFormula β) : DMFormula α → DMFormula β
  | .lit v true => g v
  | .lit v false => (g v).neg
  | .or fs => .or (fs.map (dmSubst g))
  | .and fs => .and (fs.map (dmSubst g))

private theorem sum_map_le_mul {α : Type*} (f h : α → ℕ) (M : ℕ) (l : List α)
    (hl : ∀ x ∈ l, f x ≤ M * h x) : (l.map f).sum ≤ M * (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have ha := hl a (List.mem_cons_self ..)
    have ht := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    omega

private theorem subSize_dmSubst_le {α β : Type*} (g : α → DMFormula β) (M : ℕ) (hM : 1 ≤ M)
    (hg : ∀ a, (g a).subSize ≤ M) : ∀ f : DMFormula α, (dmSubst g f).subSize ≤ M * f.subSize
  | .lit v true => by simp [dmSubst, hg v]
  | .lit v false => by simp [dmSubst, hg v]
  | .or fs => by
    rw [dmSubst, DMFormula.subSize_or, DMFormula.subSize_or, List.map_map, Nat.mul_add, mul_one]
    have hrec := sum_map_le_mul (DMFormula.subSize ∘ dmSubst g) DMFormula.subSize M fs
      fun x hx => subSize_dmSubst_le g M hM hg x
    omega
  | .and fs => by
    rw [dmSubst, DMFormula.subSize_and, DMFormula.subSize_and, List.map_map, Nat.mul_add, mul_one]
    have hrec := sum_map_le_mul (DMFormula.subSize ∘ dmSubst g) DMFormula.subSize M fs
      fun x hx => subSize_dmSubst_le g M hM hg x
    omega

private theorem depth_dmSubst_le {α β : Type*} (g : α → DMFormula β) (k : ℕ)
    (hg : ∀ a, (g a).depth ≤ k) : ∀ f : DMFormula α, (dmSubst g f).depth ≤ f.depth + k
  | .lit v true => by simp [dmSubst, hg v]
  | .lit v false => by simp [dmSubst, hg v]
  | .or [] => by simp [dmSubst]
  | .or (a :: fs) => by
    rw [dmSubst]
    refine (DMFormula.depth_or_le (d := DMFormula.listDepth (a :: fs) + k) fun x hx => ?_).trans ?_
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hle := DMFormula.depth_le_listDepth hy
      have hih := depth_dmSubst_le g k hg y
      omega
    · rw [DMFormula.depth_or_cons]; omega
  | .and [] => by simp [dmSubst]
  | .and (a :: fs) => by
    rw [dmSubst]
    refine (DMFormula.depth_and_le (d := DMFormula.listDepth (a :: fs) + k) fun x hx => ?_).trans ?_
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hle := DMFormula.depth_le_listDepth hy
      have hih := depth_dmSubst_le g k hg y
      omega
    · rw [DMFormula.depth_and_cons]; omega

private theorem dmSubst_neg {α β : Type*} (g : α → DMFormula β) :
    ∀ f : DMFormula α, dmSubst g f.neg = (dmSubst g f).neg
  | .lit v true => by simp [dmSubst, DMFormula.neg_lit]
  | .lit v false => by simp [dmSubst, DMFormula.neg_lit]
  | .or fs => by
    rw [DMFormula.neg_or, dmSubst, dmSubst, DMFormula.neg_or, List.map_map, List.map_map]
    exact congrArg DMFormula.and (List.map_congr_left fun x _ => dmSubst_neg g x)
  | .and fs => by
    rw [DMFormula.neg_and, dmSubst, dmSubst, DMFormula.neg_and, List.map_map, List.map_map]
    exact congrArg DMFormula.or (List.map_congr_left fun x _ => dmSubst_neg g x)

private theorem dmProof_append {V : Type*} {Γ L₁ L₂ : List (DMFormula V)}
    (h₁ : PHP.DMFrege.IsProof Γ L₁) (h₂ : PHP.DMFrege.IsProof Γ L₂) :
    PHP.DMFrege.IsProof Γ (L₁ ++ L₂) := by
  induction h₁ with
  | nil => exact h₂
  | hyp _ hf ih => exact .hyp ih hf
  | excludedMiddle f _ ih => exact .excludedMiddle f ih
  | weaken _ hm hsub ih => exact .weaken ih (List.mem_append_left _ hm) hsub
  | orMerge _ hm ih => exact .orMerge ih (List.mem_append_left _ hm)
  | orUnmerge _ hm ih => exact .orUnmerge ih (List.mem_append_left _ hm)
  | andIntro _ hprem ih => exact .andIntro ih fun g hg => List.mem_append_left _ (hprem g hg)
  | cut _ h1 h2 ih => exact .cut ih (List.mem_append_left _ h1) (List.mem_append_left _ h2)

private theorem dm_depth_and_map_lit_le_one {V : Type*} (ls : List V) (b : Bool) :
    (DMFormula.and (ls.map fun e => DMFormula.lit e b)).depth ≤ 1 :=
  DMFormula.depth_and_le fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact le_rfl

private theorem dm_depth_or_le_succ {V : Type*} {d : ℕ} (l : List (DMFormula V))
    (hl : ∀ x ∈ l, x.depth ≤ d) : (DMFormula.or l).depth ≤ d + 1 :=
  DMFormula.depth_or_le hl

private theorem dmProof_subst {α β : Type*} (g : α → DMFormula β)
    {Γ L : List (DMFormula α)} (h : PHP.DMFrege.IsProof Γ L) :
    PHP.DMFrege.IsProof (Γ.map (dmSubst g)) (L.map (dmSubst g)) := by
  induction h with
  | nil => exact .nil
  | hyp _ hf ih => exact .hyp ih (List.mem_map_of_mem hf)
  | excludedMiddle f _ ih =>
    simpa only [List.map_cons, dmSubst, dmSubst_neg] using .excludedMiddle (dmSubst g f) ih
  | @weaken L₀ fs gs _ hm hsub ih =>
    have hm' : DMFormula.or (fs.map (dmSubst g)) ∈ L₀.map (dmSubst g) := by
      simpa only [dmSubst] using List.mem_map_of_mem (f := dmSubst g) hm
    simpa only [List.map_cons, dmSubst] using .weaken ih hm' fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (hsub y hy)
  | @orMerge L₀ pre sub post _ hm ih =>
    have hm' : DMFormula.or (pre.map (dmSubst g) ++ [DMFormula.or (sub.map (dmSubst g))] ++
        post.map (dmSubst g)) ∈ L₀.map (dmSubst g) := by
      simpa only [dmSubst, List.map_append, List.map_singleton] using
        List.mem_map_of_mem (f := dmSubst g) hm
    simpa only [List.map_cons, dmSubst, List.map_append] using .orMerge ih hm'
  | @orUnmerge L₀ pre sub post _ hm ih =>
    have hm' : DMFormula.or (pre.map (dmSubst g) ++ sub.map (dmSubst g) ++
        post.map (dmSubst g)) ∈ L₀.map (dmSubst g) := by
      simpa only [dmSubst, List.map_append] using List.mem_map_of_mem (f := dmSubst g) hm
    simpa only [List.map_cons, dmSubst, List.map_append, List.map_singleton] using .orUnmerge ih hm'
  | @andIntro L₀ gs fs _ hprem ih =>
    simpa only [List.map_cons, dmSubst] using .andIntro ih fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      simpa only [dmSubst, List.map_cons] using List.mem_map_of_mem (f := dmSubst g) (hprem x hx)
  | @cut L₀ fs gs f _ h1 h2 ih =>
    have h1' : DMFormula.or (dmSubst g f :: fs.map (dmSubst g)) ∈ L₀.map (dmSubst g) := by
      simpa only [dmSubst, List.map_cons] using List.mem_map_of_mem (f := dmSubst g) h1
    have h2' : DMFormula.or ((dmSubst g f).neg :: gs.map (dmSubst g)) ∈ L₀.map (dmSubst g) := by
      simpa only [dmSubst, List.map_cons, dmSubst_neg] using List.mem_map_of_mem (f := dmSubst g) h2
    simpa only [List.map_cons, dmSubst, List.map_append] using .cut ih h1' h2'

/-- Helper: in `DMFrege`, any formula `.or fs` already present in `L` can be repeated via
`weaken`, allowing cutting any list `Δ` of `.or`-formulas derived in `L`. -/
private theorem dmProof_cut_or_hyps {V : Type*} {Γ Δ M L : List (DMFormula V)}
    (hM : PHP.DMFrege.IsProof Δ M) (hL : PHP.DMFrege.IsProof Γ L)
    (hΔ_or : ∀ δ ∈ Δ, ∃ fs, δ = .or fs) (hΔ : ∀ δ ∈ Δ, δ ∈ L) :
    PHP.DMFrege.IsProof Γ (M ++ L) := by
  induction hM with
  | nil => exact hL
  | hyp _ hf ih =>
    obtain ⟨fs, rfl⟩ := hΔ_or _ hf
    exact .weaken ih (List.mem_append_right _ (hΔ _ hf)) (fun _ h => h)
  | excludedMiddle f _ ih => exact .excludedMiddle f ih
  | weaken _ hm hsub ih => exact .weaken ih (List.mem_append_left _ hm) hsub
  | orMerge _ hm ih => exact .orMerge ih (List.mem_append_left _ hm)
  | orUnmerge _ hm ih => exact .orUnmerge ih (List.mem_append_left _ hm)
  | andIntro _ hprem ih => exact .andIntro ih fun g hg => List.mem_append_left _ (hprem g hg)
  | cut _ h1 h2 ih => exact .cut ih (List.mem_append_left _ h1) (List.mem_append_left _ h2)

private theorem dmProofSize_append {V : Type*} (L₁ L₂ : List (DMFormula V)) :
    PHP.DMFrege.proofSize (L₁ ++ L₂) = PHP.DMFrege.proofSize L₁ + PHP.DMFrege.proofSize L₂ := by
  simp [PHP.DMFrege.proofSize]

private theorem dmProof_combine_list {V α : Type*} {Γ : List (DMFormula V)}
    (F : α → DMFormula V) {d B : ℕ} (xs : List α)
    (hxs : ∀ a ∈ xs, ∃ L, PHP.DMFrege.IsProof Γ L ∧ F a ∈ L ∧
      (∀ f ∈ L, f.depth ≤ d) ∧ PHP.DMFrege.proofSize L ≤ B) :
    ∃ L, PHP.DMFrege.IsProof Γ L ∧ (∀ a ∈ xs, F a ∈ L) ∧
      (∀ f ∈ L, f.depth ≤ d) ∧ PHP.DMFrege.proofSize L ≤ xs.length * B := by
  induction xs with
  | nil =>
    exact ⟨[], .nil, (fun _ h => by cases h), (fun _ h => by cases h),
      by simp [PHP.DMFrege.proofSize]⟩
  | cons a t ih =>
    obtain ⟨La, hLa, hma, hda, hsa⟩ := hxs a (List.mem_cons_self ..)
    obtain ⟨Lt, hLt, hmt, hdt, hst⟩ := ih fun x hx => hxs x (List.mem_cons_of_mem _ hx)
    refine ⟨La ++ Lt, dmProof_append hLa hLt, fun x hx => ?_, fun f hf => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxt
      · exact List.mem_append_left _ hma
      · exact List.mem_append_right _ (hmt x hxt)
    · exact (List.mem_append.mp hf).elim (hda f) (hdt f)
    · rw [dmProofSize_append, List.length_cons, Nat.add_mul, one_mul]; omega

private theorem dmProofSize_map_dmSubst_le {α β : Type*} (g : α → DMFormula β) {M : ℕ}
    (hM : 1 ≤ M) (hg : ∀ a, (g a).subSize ≤ M) (L : List (DMFormula α)) :
    PHP.DMFrege.proofSize (L.map (dmSubst g)) ≤ M * PHP.DMFrege.proofSize L := by
  induction L with
  | nil => simp [PHP.DMFrege.proofSize]
  | cons f fs ih =>
    simp only [PHP.DMFrege.proofSize, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    have hf := subSize_dmSubst_le g M hM hg f
    omega

/-- Depth-2 `DMFrege` derivation from `countTwoHypotheses n` of a base literal disjunction
`.or (P.map (.lit · true) ++ negs.map (.lit · false))` whenever one of the three `Count₂`
contradiction cases (complementary literal, shared-endpoint `atMostOne`, or full `atLeastOne`)
holds. -/
private theorem dm_derives_base_clause {n : ℕ} (P negs : List (CountEdge (2 * n + 1)))
    (hcase :
      (∃ a ∈ negs, a ∈ P) ∨
      (∃ a ∈ negs, ∃ b ∈ negs, a ≠ b ∧ ∃ u : Fin (2 * n + 1),
        (a.val.1 = u ∨ a.val.2 = u) ∧ (b.val.1 = u ∨ b.val.2 = u)) ∨
      (∃ u : Fin (2 * n + 1), ∀ (v : Fin (2 * n + 1)) (h : u ≠ v), countEdgeOfNe u v h ∈ P)) :
    let target : DMFormula (CountEdge (2 * n + 1)) :=
      .or (P.map (fun e => .lit e true) ++ negs.map (fun e => .lit e false))
    ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
      target ∈ L ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
      PHP.DMFrege.proofSize L ≤ 2 * (P.length + negs.length + (2 * n + 1)) + 8 := by
  intro target
  set Γ := CountTwo.DMFrege.countTwoHypotheses n
  have htarget_sub : target.subSize = 1 + P.length + negs.length := by
    simp only [target, DMFormula.subSize_or, List.map_append, List.sum_append, List.map_map]
    have h1 : ∀ l : List (CountEdge (2 * n + 1)),
        (l.map (DMFormula.subSize ∘ fun e => DMFormula.lit e true)).sum = l.length := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]; omega
    have h2 : ∀ l : List (CountEdge (2 * n + 1)),
        (l.map (DMFormula.subSize ∘ fun e => DMFormula.lit e false)).sum = l.length := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]; omega
    rw [h1, h2]; omega
  have htarget_dep : target.depth ≤ 1 :=
    DMFormula.depth_or_le fun x hx => by
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  rcases hcase with ⟨a, haN, haP⟩ | ⟨a, haN, b, hbN, hab, u, hau, hbu⟩ | ⟨u, huP⟩
  · -- Case A: complementary literal `a ∈ P ∩ negs`
    refine ⟨[target, .or [.lit a true, .lit a false]],
      .weaken (.excludedMiddle (.lit a true) .nil) (List.mem_cons_self ..) (fun x hx => ?_),
      List.mem_cons_self .., fun f hf => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact List.mem_append_left _ (List.mem_map_of_mem haP)
      · exact List.mem_append_right _ (List.mem_map_of_mem haN)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact htarget_dep
      · exact DMFormula.depth_or_le fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> simp
    · simp only [PHP.DMFrege.proofSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        htarget_sub]
      have : (DMFormula.or [.lit a true, .lit a false]).subSize = 3 := rfl
      omega
  · -- Case B: `atMostOne` at shared vertex `u`
    have hother : ∀ e : CountEdge (2 * n + 1), (e.val.1 = u ∨ e.val.2 = u) →
        ∃ (v : Fin (2 * n + 1)) (huv : u ≠ v), countEdgeOfNe u v huv = e := by
      intro e he
      rcases he with h1 | h2
      · refine ⟨e.val.2, h1 ▸ e.property.ne, (countEdgeOfNe_eq_edge_iff _ e).mpr (Or.inl ⟨h1.symm,
          rfl⟩)⟩
      · refine ⟨e.val.1, h2 ▸ e.property.ne.symm,
          (countEdgeOfNe_eq_edge_iff _ e).mpr (Or.inr ⟨h2.symm, rfl⟩)⟩
    obtain ⟨v, huv, rfl⟩ := hother a hau
    obtain ⟨w, huw, rfl⟩ := hother b hbu
    have hvw : v ≠ w := fun hEq => hab (by subst hEq; rfl)
    have hpair (v₁ v₂ : Fin (2 * n + 1)) (h₁ : u ≠ v₁) (h₂ : u ≠ v₂) (hlt : v₁ < v₂)
        (hm₁ : countEdgeOfNe u v₁ h₁ ∈ negs) (hm₂ : countEdgeOfNe u v₂ h₂ ∈ negs) :
        ∃ L, PHP.DMFrege.IsProof Γ L ∧ target ∈ L ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
          PHP.DMFrege.proofSize L ≤ 2 * (P.length + negs.length + (2 * n + 1) + 4) := by
      have hhyp : DMFormula.or [.lit (countEdgeOfNe u v₁ h₁) false,
          .lit (countEdgeOfNe u v₂ h₂) false] ∈ Γ :=
        CountTwo.DMFrege.mem_countTwoHypotheses.mpr (Or.inr ⟨u, v₁, v₂, hlt, h₁, h₂, rfl⟩)
      refine ⟨[target, .or [.lit (countEdgeOfNe u v₁ h₁) false,
          .lit (countEdgeOfNe u v₂ h₂) false]],
        .weaken (.hyp .nil hhyp) (List.mem_cons_self ..) (fun x hx => ?_),
        List.mem_cons_self .., fun f hf => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact List.mem_append_right _ (List.mem_map_of_mem hm₁)
        · exact List.mem_append_right _ (List.mem_map_of_mem hm₂)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact htarget_dep
        · exact DMFormula.depth_or_le fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> simp
      · simp only [PHP.DMFrege.proofSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          htarget_sub]
        have : (DMFormula.or [.lit (countEdgeOfNe u v₁ h₁) false,
            .lit (countEdgeOfNe u v₂ h₂) false]).subSize = 3 := rfl
        omega
    rcases lt_or_gt_of_ne hvw with hlt | hgt
    · exact hpair v w huv huw hlt haN hbN
    · exact hpair w v huw huv hgt hbN haN
  · -- Case C: `atLeastOne u`
    let al := (List.finRange (2 * n + 1)).filterMap fun v =>
      if h : u ≠ v then some (DMFormula.lit (countEdgeOfNe u v h) true) else none
    have hhyp : DMFormula.or al ∈ Γ :=
      CountTwo.DMFrege.mem_countTwoHypotheses.mpr (Or.inl ⟨u, rfl⟩)
    have hal_dep : (DMFormula.or al).depth ≤ 1 :=
      DMFormula.depth_or_le fun x hx => by
        simp only [al, List.mem_filterMap, List.mem_finRange, true_and] at hx
        obtain ⟨v, hv⟩ := hx
        split_ifs at hv with h
        injection hv with hEq; subst hEq; simp
    have hal_sub : (DMFormula.or al).subSize ≤ 1 + (2 * n + 1) := by
      rw [DMFormula.subSize_or]
      have h1 : ∀ l : List (DMFormula (CountEdge (2 * n + 1))),
          (∀ x ∈ l, x.subSize = 1) → (l.map DMFormula.subSize).sum = l.length := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp [hl x (List.mem_cons_self ..), ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
          omega
      have hall1 : ∀ x ∈ al, x.subSize = 1 := by
        intro x hx
        simp only [al, List.mem_filterMap, List.mem_finRange, true_and] at hx
        obtain ⟨v, hv⟩ := hx
        split_ifs at hv with h
        injection hv with hEq; subst hEq; rfl
      rw [h1 al hall1]
      have hlen : al.length ≤ 2 * n + 1 :=
        (List.length_filterMap_le _ _).trans (by simp)
      omega
    refine ⟨[target, .or al],
      .weaken (.hyp .nil hhyp) (List.mem_cons_self ..) (fun x hx => ?_),
      List.mem_cons_self .., fun f hf => ?_, ?_⟩
    · simp only [al, List.mem_filterMap, List.mem_finRange, true_and] at hx
      obtain ⟨v, hv⟩ := hx
      split_ifs at hv with h
      injection hv with hEq; subst hEq
      exact List.mem_append_left _ (List.mem_map_of_mem (huP v h))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact htarget_dep
      · exact hal_dep
    · simp only [PHP.DMFrege.proofSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        htarget_sub]
      omega

/-- Depth-2 `DMFrege` derivation of `.or (P.map (.lit · true) ++ negs.map (.lit · false) ++
Ns.map (fun ls => .and (ls.map (.lit · false))))` by peeling at most `|Ns|` conjunctions via
`andIntro`. -/
private theorem dm_derives_and_or {n : ℕ} (P : List (CountEdge (2 * n + 1))) :
    ∀ (Ns : List (List (CountEdge (2 * n + 1)))) (negs : List (CountEdge (2 * n + 1)))
      {M : ℕ}, (∀ ls ∈ Ns, ls.length ≤ M) →
      (∀ choice : List (CountEdge (2 * n + 1)),
        List.Forall₂ (· ∈ ·) choice Ns →
        (∃ a ∈ negs ++ choice, a ∈ P) ∨
        (∃ a ∈ negs ++ choice, ∃ b ∈ negs ++ choice, a ≠ b ∧ ∃ u : Fin (2 * n + 1),
          (a.val.1 = u ∨ a.val.2 = u) ∧ (b.val.1 = u ∨ b.val.2 = u)) ∨
        (∃ u : Fin (2 * n + 1), ∀ (v : Fin (2 * n + 1)) (h : u ≠ v), countEdgeOfNe u v h ∈ P)) →
      let target : DMFormula (CountEdge (2 * n + 1)) :=
        .or (P.map (fun e => .lit e true) ++ negs.map (fun e => .lit e false) ++
          Ns.map (fun ls => .and (ls.map (fun e => .lit e false))))
      ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
        target ∈ L ∧ (∀ f ∈ L, f.depth ≤ 2) ∧
        PHP.DMFrege.proofSize L ≤
          (2 * M + 2) ^ Ns.length *
            (4 * (P.length + negs.length + Ns.length * (M + 1) + (2 * n + 1) + 4) + 16) := by
  intro Ns
  induction Ns with
  | nil =>
    intro negs M _ hch
    have hbase := dm_derives_base_clause P negs (by
      simpa only [List.append_nil] using hch [] .nil)
    obtain ⟨L, hL, hmem, hdep, hsz⟩ := hbase
    refine ⟨L, hL, ?_, fun f hf => (hdep f hf).trans (by decide), ?_⟩
    · simpa only [List.map_nil, List.append_nil] using hmem
    · simp only [List.length_nil, pow_zero, one_mul, zero_mul, add_zero]
      omega
  | cons ns rest ih =>
    intro negs M hM hch
    have hns_len : ns.length ≤ M := hM ns (List.mem_cons_self ..)
    have hrest_M : ∀ ls ∈ rest, ls.length ≤ M := fun ls hls => hM ls (List.mem_cons_of_mem _ hls)
    let side : List (DMFormula (CountEdge (2 * n + 1))) :=
      P.map (fun e => .lit e true) ++ negs.map (fun e => .lit e false) ++
        rest.map (fun ls => .and (ls.map (fun e => .lit e false)))
    let target : DMFormula (CountEdge (2 * n + 1)) :=
      .or (P.map (fun e => .lit e true) ++ negs.map (fun e => .lit e false) ++
        (ns :: rest).map (fun ls => .and (ls.map (fun e => .lit e false))))
    have hdep_side : ∀ x ∈ side, x.depth ≤ 1 := by
      intro x hx
      simp only [side, List.mem_append, List.mem_map] at hx
      rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ls, _, rfl⟩
      · simp
      · simp
      · exact dm_depth_and_map_lit_le_one ls false
    -- For each `a ∈ ns`, recursively derive `.or (.lit a false :: side)`.
    have hbranch : ∀ a ∈ ns,
        ∃ La, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) La ∧
          .or (.lit a false :: side) ∈ La ∧ (∀ f ∈ La, f.depth ≤ 2) ∧
          PHP.DMFrege.proofSize La ≤
            (2 * M + 2) ^ rest.length *
              (4 * (P.length + (negs.length + 1) + rest.length * (M + 1) + (2 * n + 1) + 4) + 16) +
            (2 + P.length + negs.length + (rest.length * (M + 1) + 1)) := by
      intro a ha
      obtain ⟨L0, hL0, hmem0, hdep0, hsz0⟩ := ih (a :: negs) hrest_M fun ch hch' => by
        have hch_all := hch (a :: ch) (.cons ha hch')
        have hperm : ∀ x, x ∈ (a :: negs) ++ ch ↔ x ∈ negs ++ a :: ch := fun x => by
          simp only [List.mem_append, List.mem_cons]; tauto
        rcases hch_all with ⟨x, hx1, hx2⟩ | ⟨x, hx1, y, hy1, hxy, u, hxu, hyu⟩ | hC
        · exact Or.inl ⟨x, (hperm x).mpr hx1, hx2⟩
        · exact Or.inr (Or.inl ⟨x, (hperm x).mpr hx1, y, (hperm y).mpr hy1, hxy, u, hxu, hyu⟩)
        · exact Or.inr (Or.inr hC)
      let goalA : DMFormula (CountEdge (2 * n + 1)) := .or (.lit a false :: side)
      have hweak : PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) (goalA :: L0) :=
        .weaken hL0 hmem0 fun x hx => by
          simp only [List.mem_append, List.map_cons, List.mem_cons] at hx ⊢
          rcases hx with (h1 | (rfl | h2)) | h3
          · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ h1))
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ h2))
          · exact Or.inr (List.mem_append_right _ h3)
      have hdepA : goalA.depth ≤ 2 := dm_depth_or_le_succ _ fun x hx =>
        (List.mem_cons.mp hx).elim (fun h => by rw [h]; simp) (hdep_side x)
      have hsub_side : (side.map DMFormula.subSize).sum ≤
          P.length + negs.length + rest.length * (M + 1) := by
        simp only [side, List.map_append, List.sum_append, List.map_map]
        have h1 : ∀ l : List (CountEdge (2 * n + 1)), ∀ b,
            (l.map (DMFormula.subSize ∘ fun e => DMFormula.lit e b)).sum = l.length := by
          intro l b; induction l with
          | nil => rfl
          | cons _ _ ih' => simp [ih']; omega
        have h2 : ∀ (rs : List (List (CountEdge (2 * n + 1)))), (∀ ls ∈ rs, ls.length ≤ M) →
            (rs.map (DMFormula.subSize ∘ fun ls =>
              DMFormula.and (ls.map fun e => DMFormula.lit e false))).sum ≤
              rs.length * (M + 1) := by
          intro rs
          induction rs with
          | nil => intro _; simp
          | cons l ls ih' =>
            intro hrs
            simp only [List.map_cons, List.sum_cons, Function.comp_apply, DMFormula.subSize_and,
              List.map_map, List.length_cons, Nat.add_mul, one_mul]
            have hlM : l.length ≤ M := hrs l (List.mem_cons_self ..)
            have hls := ih' (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
            have h1l := h1 l false
            omega
        have h2' := h2 rest hrest_M
        rw [h1 P true, h1 negs false]; omega
      have hsubA : goalA.subSize ≤ 2 + P.length + negs.length + rest.length * (M + 1) := by
        rw [show goalA = .or (.lit a false :: side) from rfl, DMFormula.subSize_or]
        simp only [List.map_cons, List.sum_cons, DMFormula.subSize_lit]
        omega
      refine ⟨goalA :: L0, hweak, List.mem_cons_self .., fun f hf => ?_, ?_⟩
      · exact (List.mem_cons.mp hf).elim (fun h => h ▸ hdepA) (hdep0 f)
      · simp only [PHP.DMFrege.proofSize, List.map_cons, List.sum_cons] at hsz0 ⊢
        simp only [List.length_cons] at hsz0
        omega
    obtain ⟨Lall, hLall, hmemAll, hdepAll, hszAll⟩ :=
      dmProof_combine_list (fun a => .or (.lit a false :: side)) ns hbranch
    let conjLine : DMFormula (CountEdge (2 * n + 1)) :=
      .or (.and (ns.map fun e => .lit e false) :: side)
    have hconj : PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) (conjLine :: Lall) :=
      .andIntro hLall fun g hg => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
        exact hmemAll a ha
    have hfinal : PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n)
        (target :: conjLine :: Lall) :=
      .weaken hconj (List.mem_cons_self ..) fun x hx => by
        simp only [List.mem_cons, side, List.mem_append, List.map_cons] at hx ⊢
        rcases hx with rfl | (h1 | h2) | h3
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (Or.inr h3)
    have hdep_conj : conjLine.depth ≤ 2 := dm_depth_or_le_succ _ fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => h ▸ dm_depth_and_map_lit_le_one ns false) (hdep_side x)
    have hdep_target : target.depth ≤ 2 := dm_depth_or_le_succ _ fun x hx => by
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ls, _, rfl⟩
      · simp
      · simp
      · exact dm_depth_and_map_lit_le_one ls false
    have hsub_and : ∀ l : List (CountEdge (2 * n + 1)),
        (DMFormula.and (l.map fun e => .lit e false)).subSize = 1 + l.length := by
      intro l
      rw [DMFormula.subSize_and, List.map_map]
      congr 1
      induction l with
      | nil => rfl
      | cons _ _ ih' => simp [ih']; omega
    have hsub_lit : ∀ (l : List (CountEdge (2 * n + 1))) (b : Bool),
        (l.map (DMFormula.subSize ∘ fun e => DMFormula.lit e b)).sum = l.length := by
      intro l b; induction l with
      | nil => rfl
      | cons _ _ ih' => simp [ih']; omega
    have hsub_rest : (rest.map (DMFormula.subSize ∘ fun ls =>
        DMFormula.and (ls.map fun e => DMFormula.lit e false))).sum ≤ rest.length * (M + 1) := by
      have h2 : ∀ (rs : List (List (CountEdge (2 * n + 1)))), (∀ ls ∈ rs, ls.length ≤ M) →
          (rs.map (DMFormula.subSize ∘ fun ls =>
            DMFormula.and (ls.map fun e => DMFormula.lit e false))).sum ≤ rs.length * (M + 1) := by
        intro rs
        induction rs with
        | nil => intro _; simp
        | cons l ls ih' =>
          intro hrs
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, hsub_and,
            List.length_cons, Nat.add_mul, one_mul]
          have hlM : l.length ≤ M := hrs l (List.mem_cons_self ..)
          have hls := ih' (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
          omega
      exact h2 rest hrest_M
    have hsub_conj : conjLine.subSize ≤
        2 + P.length + negs.length + (rest.length + 1) * (M + 1) := by
      simp only [conjLine, DMFormula.subSize_or, List.map_cons, List.sum_cons, hsub_and,
        side, List.map_append, List.sum_append, List.map_map, hsub_lit]
      rw [Nat.add_mul, one_mul]; omega
    have hsub_target : target.subSize ≤
        2 + P.length + negs.length + (rest.length + 1) * (M + 1) := by
      simp only [target, DMFormula.subSize_or, List.map_append, List.sum_append, List.map_map,
        List.map_cons, List.sum_cons, hsub_and, hsub_lit]
      rw [Nat.add_mul, one_mul]; omega
    refine ⟨target :: conjLine :: Lall, hfinal, List.mem_cons_self .., fun f hf => ?_, ?_⟩
    · rcases List.mem_cons.mp hf with rfl | hf1
      · exact hdep_target
      · rcases List.mem_cons.mp hf1 with rfl | hf2
        · exact hdep_conj
        · exact hdepAll f hf2
    · simp only [PHP.DMFrege.proofSize, List.map_cons, List.sum_cons] at hszAll ⊢
      set K := 4 * (P.length + (negs.length + 1) + rest.length * (M + 1) + (2 * n + 1) + 4) + 16
      set K' := 4 * (P.length + negs.length + (rest.length + 1) * (M + 1) + (2 * n + 1) + 4) + 16
      have hK_le : K ≤ K' := by
        dsimp only [K, K']; rw [Nat.add_mul, one_mul]; omega
      set S0 := 2 + P.length + negs.length + (rest.length + 1) * (M + 1)
      have hS0_le : 2 + P.length + negs.length + (rest.length * (M + 1) + 1) ≤ S0 := by
        dsimp only [S0]; rw [Nat.add_mul, one_mul]; omega
      have hS0_K' : 4 * S0 ≤ K' := by dsimp only [S0, K']; omega
      have hpow_pos : 1 ≤ (2 * M + 2) ^ rest.length := Nat.one_le_pow _ _ (by omega)
      have hLall_le : PHP.DMFrege.proofSize Lall ≤ M * ((2 * M + 2) ^ rest.length * K' + S0) := by
        calc PHP.DMFrege.proofSize Lall
            ≤ ns.length * ((2 * M + 2) ^ rest.length * K +
                (2 + P.length + negs.length + (rest.length * (M + 1) + 1))) := hszAll
          _ ≤ M * ((2 * M + 2) ^ rest.length * K' + S0) :=
              Nat.mul_le_mul hns_len (Nat.add_le_add (Nat.mul_le_mul_left _ hK_le) hS0_le)
      have htot : S0 + S0 + M * ((2 * M + 2) ^ rest.length * K' + S0) ≤
          (2 * M + 2) ^ (ns :: rest).length * K' := by
        rw [List.length_cons, pow_succ', Nat.mul_assoc]
        have hS0_pow : S0 ≤ (2 * M + 2) ^ rest.length * K' :=
          (by omega : S0 ≤ K').trans (Nat.le_mul_of_pos_left K' hpow_pos)
        have hM_S0 : (M + 2) * S0 ≤ (M + 2) * ((2 * M + 2) ^ rest.length * K') :=
          Nat.mul_le_mul_left (M + 2) hS0_pow
        have h1 : S0 + S0 + M * ((2 * M + 2) ^ rest.length * K' + S0) =
            M * ((2 * M + 2) ^ rest.length * K') + (M + 2) * S0 := by ring
        have h2 : (2 * M + 2) * ((2 * M + 2) ^ rest.length * K') =
            M * ((2 * M + 2) ^ rest.length * K') +
              (M + 2) * ((2 * M + 2) ^ rest.length * K') := by ring
        rw [h1, h2]; omega
      have hLall_sum : (Lall.map DMFormula.subSize).sum ≤
          M * ((2 * M + 2) ^ rest.length * K' + S0) := hLall_le
      have hK'_eq : (ns :: rest).length = rest.length + 1 := rfl
      rw [hK'_eq, ← Nat.add_assoc]
      exact (Nat.add_le_add (Nat.add_le_add hsub_target hsub_conj) hLall_sum).trans
        (by simpa only [hK'_eq, K'] using htot)

private theorem dm_depth_or_le_one {V : Type*} (l : List (DMFormula V))
    (hl : ∀ x ∈ l, x.depth = 0) : (DMFormula.or l).depth ≤ 1 :=
  DMFormula.depth_or_le fun x hx => (hl x hx).le

private theorem dm_depth_or_le_two {V : Type*} (l : List (DMFormula V))
    (hl : ∀ x ∈ l, x.depth ≤ 1) : (DMFormula.or l).depth ≤ 2 :=
  DMFormula.depth_or_le hl

/-- Unmerge a list of positive `.or` blocks one by one inside a `DMFrege` disjunction, keeping
depth `≤ 2`. -/
private theorem dm_unmerge_orBlocks {V : Type*} {Γ : List (DMFormula V)}
    (side : List (DMFormula V)) (hside_dep : ∀ x ∈ side, x.depth ≤ 1) :
    ∀ (Bs : List (List (DMFormula V))) (pre : List (DMFormula V)),
      (∀ x ∈ pre, x.depth ≤ 1) →
      (∀ B ∈ Bs, ∀ x ∈ B, x.depth = 0) →
      ∀ L₀, PHP.DMFrege.IsProof Γ L₀ →
      .or (pre ++ Bs.flatten ++ side) ∈ L₀ →
      (∀ f ∈ L₀, f.depth ≤ 2) →
      ∃ L, PHP.DMFrege.IsProof Γ L ∧
        .or (pre ++ Bs.map DMFormula.or ++ side) ∈ L ∧
        (∀ f ∈ L, f.depth ≤ 2) ∧
        PHP.DMFrege.proofSize L ≤ PHP.DMFrege.proofSize L₀ +
          Bs.length * (1 + Bs.length + (pre.map DMFormula.subSize).sum +
            (Bs.flatten.map DMFormula.subSize).sum + (side.map DMFormula.subSize).sum) := by
  intro Bs
  induction Bs with
  | nil =>
    intro pre _ _ L₀ hL₀ hmem hdep
    exact ⟨L₀, hL₀, hmem, hdep, by simp⟩
  | cons B rest ih =>
    intro pre hpre_dep hB_dep L₀ hL₀ hmem hdep
    have hB0 : ∀ x ∈ B, x.depth = 0 := hB_dep B (List.mem_cons_self ..)
    have hrest0 : ∀ B' ∈ rest, ∀ x ∈ B', x.depth = 0 :=
      fun B' hB' => hB_dep B' (List.mem_cons_of_mem _ hB')
    have hdep_orB : (DMFormula.or B).depth ≤ 1 := dm_depth_or_le_one B hB0
    let pre' := pre ++ [.or B]
    have hpre'_dep : ∀ x ∈ pre', x.depth ≤ 1 := fun x hx => by
      rcases List.mem_append.mp hx with hp | hb
      · exact hpre_dep x hp
      · simp only [List.mem_singleton] at hb; subst hb; exact hdep_orB
    let line : DMFormula V := .or (pre' ++ rest.flatten ++ side)
    have hstep : PHP.DMFrege.IsProof Γ (line :: L₀) := by
      have hm' : DMFormula.or (pre ++ B ++ (rest.flatten ++ side)) ∈ L₀ := by
        simpa only [List.flatten_cons, List.append_assoc] using hmem
      have hstep' := PHP.DMFrege.IsProof.orUnmerge hL₀ hm'
      simpa only [line, pre', List.append_assoc] using hstep'
    have hdep_line : line.depth ≤ 2 := dm_depth_or_le_two _ fun x hx => by
      rcases List.mem_append.mp hx with h1 | hs
      · rcases List.mem_append.mp h1 with hp | hf
        · exact hpre'_dep x hp
        · obtain ⟨B', hB', hxB'⟩ := List.mem_flatten.mp hf
          exact (hrest0 B' hB' x hxB').le.trans (by decide)
      · exact hside_dep x hs
    have hsub_line : line.subSize = 1 + (pre.map DMFormula.subSize).sum +
        (1 + (B.map DMFormula.subSize).sum) + (rest.flatten.map DMFormula.subSize).sum +
        (side.map DMFormula.subSize).sum := by
      simp only [line, pre', DMFormula.subSize_or, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      omega
    obtain ⟨L1, hL1, hmem1, hdep1, hsz1⟩ := ih pre' hpre'_dep hrest0 (line :: L₀) hstep
      (List.mem_cons_self ..) fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf0
        · exact hdep_line
        · exact hdep f hf0
    refine ⟨L1, hL1, ?_, hdep1, ?_⟩
    · simpa only [pre', List.map_cons, List.append_assoc, List.singleton_append] using hmem1
    · have hpre'_sum : (pre'.map DMFormula.subSize).sum =
          (pre.map DMFormula.subSize).sum + (1 + (B.map DMFormula.subSize).sum) := by
        simp [pre', DMFormula.subSize_or]
      have hflat : ((B :: rest).flatten.map DMFormula.subSize).sum =
          (B.map DMFormula.subSize).sum + (rest.flatten.map DMFormula.subSize).sum := by
        simp [List.flatten_cons]
      have hL0_step : PHP.DMFrege.proofSize (line :: L₀) =
          line.subSize + PHP.DMFrege.proofSize L₀ := by
        simp [PHP.DMFrege.proofSize]
      rw [hL0_step, hsub_line, hpre'_sum] at hsz1
      rw [hflat, List.length_cons]
      set X := (pre.map DMFormula.subSize).sum + (B.map DMFormula.subSize).sum +
        (rest.flatten.map DMFormula.subSize).sum + (side.map DMFormula.subSize).sum
      have h1 : rest.length * (1 + rest.length + ((pre.map DMFormula.subSize).sum +
          (1 + (B.map DMFormula.subSize).sum)) + (rest.flatten.map DMFormula.subSize).sum +
          (side.map DMFormula.subSize).sum) =
          rest.length * (1 + (rest.length + 1) + X) := by dsimp only [X]; ring
      have h2 : (rest.length + 1) * (1 + (rest.length + 1) + X) =
          rest.length * (1 + (rest.length + 1) + X) + (1 + (rest.length + 1) + X) := by ring
      rw [h1] at hsz1
      have hgoal_eq : (rest.length + 1) * (1 + (rest.length + 1) + (pre.map DMFormula.subSize).sum +
          ((B.map DMFormula.subSize).sum + (rest.flatten.map DMFormula.subSize).sum) +
          (side.map DMFormula.subSize).sum) =
          (rest.length + 1) * (1 + (rest.length + 1) + X) := by dsimp only [X]; ring
      rw [hgoal_eq, h2]; omega

private theorem dm_tseitin_weaken_subset {E : Type*} {n : ℕ}
    (edgeList : E → List (CountEdge (2 * n + 1))) (c0 : Clause E) :
    let g : E → DMFormula (CountEdge (2 * n + 1)) :=
      fun e => .or ((edgeList e).map fun x => .lit x true)
    let posE : List E := (c0.filter fun l => l.2).map Prod.fst
    let negE : List E := (c0.filter fun l => !l.2).map Prod.fst
    let Bs : List (List (DMFormula (CountEdge (2 * n + 1)))) :=
      posE.map fun e => (edgeList e).map fun x => .lit x true
    let Ns : List (List (CountEdge (2 * n + 1))) := negE.map edgeList
    let side : List (DMFormula (CountEdge (2 * n + 1))) :=
      Ns.map fun ls => .and (ls.map fun x => .lit x false)
    ∀ x ∈ [] ++ Bs.map DMFormula.or ++ side,
      x ∈ (c0.map fun l => DMFormula.lit l.1 l.2).map (dmSubst g) := by
  intro g posE negE Bs Ns side x hx
  rw [List.nil_append] at hx
  rcases List.mem_append.mp hx with hB | hS
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    have hlc : l ∈ c0 := (List.mem_filter.mp hl).1
    have hlt : l.2 = true := (List.mem_filter.mp hl).2
    refine List.mem_map.mpr ⟨.lit l.1 l.2, List.mem_map_of_mem hlc, ?_⟩
    rw [hlt, dmSubst]
  · obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hS
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hls
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    have hlc : l ∈ c0 := (List.mem_filter.mp hl).1
    have hlf : l.2 = false := by
      have := (List.mem_filter.mp hl).2
      cases hb : l.2 <;> simp [hb] at this ⊢
    refine List.mem_map.mpr ⟨.lit l.1 l.2, List.mem_map_of_mem hlc, ?_⟩
    rw [hlf, dmSubst]
    simp [g, DMFormula.neg_or, List.map_map]

private theorem depth_dmSubst_ofClause_le_two {E : Type*} {n : ℕ}
    (edgeList : E → List (CountEdge (2 * n + 1))) (c0 : Clause E) :
    (dmSubst (fun e => .or ((edgeList e).map fun x => .lit x true))
      (DMFormula.ofClause c0)).depth ≤ 2 := by
  rw [DMFormula.ofClause, dmSubst]
  refine dm_depth_or_le_two _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨e, b⟩, _, rfl⟩ := List.mem_map.mp hy
  cases b
  · rw [dmSubst, DMFormula.depth_neg]
    exact dm_depth_or_le_one _ fun z hz => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; rfl
  · rw [dmSubst]
    exact dm_depth_or_le_one _ fun z hz => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; rfl

private theorem sum_map_subSize_lit {n : ℕ} (l : List (CountEdge (2 * n + 1))) (b : Bool) :
    (l.map (DMFormula.subSize ∘ fun e => DMFormula.lit e b)).sum = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, DMFormula.subSize_lit,
      List.length_cons, ih]
    omega

private theorem sum_map_subSize_and_neg {E : Type*} {n : ℕ}
    (edgeList : E → List (CountEdge (2 * n + 1)))
    (hlen : ∀ e, (edgeList e).length ≤ 2 * n + 1) (es : List E) :
    (((es.map edgeList).map (fun ls => DMFormula.and (ls.map fun x => DMFormula.lit x false))).map
      DMFormula.subSize).sum ≤ es.length * (2 * n + 2) := by
  induction es with
  | nil => simp
  | cons e t ih =>
    simp only [List.map_cons, List.sum_cons, DMFormula.subSize_and, List.length_cons,
      Nat.add_mul, one_mul]
    rw [List.map_map, sum_map_subSize_lit]
    have := hlen e; omega

private theorem subSize_dmSubst_ofClause_le {E : Type*} {n : ℕ}
    (edgeList : E → List (CountEdge (2 * n + 1)))
    (hlen : ∀ e, (edgeList e).length ≤ 2 * n + 1) (c0 : Clause E) :
    (dmSubst (fun e => .or ((edgeList e).map fun x => .lit x true))
        (DMFormula.ofClause c0)).subSize ≤
      1 + c0.length * (2 * n + 2) := by
  rw [DMFormula.ofClause, dmSubst, DMFormula.subSize_or, List.map_map, List.map_map]
  refine Nat.add_le_add_left ?_ 1
  induction c0 with
  | nil => simp
  | cons l t ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.length_cons,
      Nat.add_mul, one_mul]
    have hle : (dmSubst (fun e => .or ((edgeList e).map fun x => .lit x true))
        (DMFormula.lit l.1 l.2)).subSize ≤ 2 * n + 2 := by
      rcases l with ⟨e, b⟩
      cases b
      · simp only [dmSubst, DMFormula.subSize_neg, DMFormula.subSize_or, List.map_map,
          sum_map_subSize_lit]
        have := hlen e; omega
      · simp only [dmSubst, DMFormula.subSize_or, List.map_map, sum_map_subSize_lit]
        have := hlen e; omega
    omega

private theorem dm_tseitin_size_arith {n k nBs nNs nP sL0 sL1 sFlat sSide sGoal : ℕ}
    (hBs_len : nBs ≤ k) (hNs_len : nNs ≤ k) (hP_len : nP ≤ k * (2 * n + 1))
    (hsFlat : sFlat ≤ k * (2 * n + 1)) (hsSide : sSide ≤ k * (2 * n + 2))
    (hsGoal : sGoal ≤ 1 + k * (2 * n + 2))
    (hsz0 : sL0 ≤ (2 * (2 * n + 1) + 2) ^ nNs *
      (4 * (nP + 0 + nNs * (2 * n + 1 + 1) + (2 * n + 1) + 4) + 16))
    (hsz1 : sL1 ≤ sL0 + nBs * (1 + nBs + 0 + sFlat + sSide)) :
    sGoal + sL1 ≤ (4 * n + 4) ^ k * (16 * (k + 1) * (2 * n + 2) + 64) := by
  have hpow_le : (2 * (2 * n + 1) + 2) ^ nNs ≤ (4 * n + 4) ^ k := by
    rw [show 2 * (2 * n + 1) + 2 = 4 * n + 4 by ring]
    exact Nat.pow_le_pow_right (by omega) hNs_len
  have hL0_le : sL0 ≤ (4 * n + 4) ^ k * (4 * (2 * k * (2 * n + 2) + (2 * n + 1) + 4) + 16) := by
    refine hsz0.trans (Nat.mul_le_mul hpow_le ?_)
    have hNsM : nNs * (2 * n + 1 + 1) ≤ k * (2 * n + 2) := Nat.mul_le_mul_right _ hNs_len
    have hP2 : nP ≤ k * (2 * n + 2) := hP_len.trans (Nat.mul_le_mul_left k (by omega))
    have h2k : 2 * k * (2 * n + 2) = k * (2 * n + 2) + k * (2 * n + 2) := by ring
    omega
  have hstep_sub : nBs * (1 + nBs + 0 + sFlat + sSide) ≤ k * (1 + k + 2 * k * (2 * n + 2)) := by
    refine Nat.mul_le_mul hBs_len ?_
    have h1 : k * (2 * n + 1) ≤ k * (2 * n + 2) := Nat.mul_le_mul_left k (by omega)
    have h2k : 2 * k * (2 * n + 2) = k * (2 * n + 2) + k * (2 * n + 2) := by ring
    omega
  have hpow1 : 1 ≤ (4 * n + 4) ^ k := Nat.one_le_pow _ _ (by omega)
  have hk_pow : k ≤ (4 * n + 4) ^ k :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) k)
  have haux1 : k * (1 + k + 2 * k * (2 * n + 2)) ≤
      (4 * n + 4) ^ k * (4 * (k + 1) * (2 * n + 2)) := by
    refine Nat.mul_le_mul hk_pow ?_
    have : k ≤ k * (2 * n + 2) := Nat.le_mul_of_pos_right k (by omega)
    nlinarith
  have haux2 : 1 + k * (2 * n + 2) ≤ (4 * n + 4) ^ k * (2 * (k + 1) * (2 * n + 2) + 2) :=
    (by nlinarith : 1 + k * (2 * n + 2) ≤ 2 * (k + 1) * (2 * n + 2) + 2).trans
      (Nat.le_mul_of_pos_left _ hpow1)
  have haux3 : 4 * (2 * k * (2 * n + 2) + (2 * n + 1) + 4) + 16 ≤
      10 * (k + 1) * (2 * n + 2) + 60 := by nlinarith
  have hL0' : sL0 ≤ (4 * n + 4) ^ k * (10 * (k + 1) * (2 * n + 2) + 60) :=
    hL0_le.trans (Nat.mul_le_mul_left _ haux3)
  have hcomb : (4 * n + 4) ^ k * (10 * (k + 1) * (2 * n + 2) + 60) +
      (4 * n + 4) ^ k * (4 * (k + 1) * (2 * n + 2)) +
      (4 * n + 4) ^ k * (2 * (k + 1) * (2 * n + 2) + 2) ≤
      (4 * n + 4) ^ k * (16 * (k + 1) * (2 * n + 2) + 64) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    refine Nat.mul_le_mul_left _ ?_
    have heq : 10 * (k + 1) * (2 * n + 2) + 4 * (k + 1) * (2 * n + 2) +
        2 * (k + 1) * (2 * n + 2) = 16 * (k + 1) * (2 * n + 2) := by ring
    omega
  linarith only [hL0', hstep_sub, haux1, hsGoal, haux2, hsz1, hcomb]

private theorem dm_derives_clause_of_choice {E : Type*} {n k : ℕ}
    (edgeList : E → List (CountEdge (2 * n + 1)))
    (hlen : ∀ e, (edgeList e).length ≤ 2 * n + 1)
    (c0 : Clause E) (hc0_len : c0.length ≤ k)
    (hchoice :
      let posE : List E := (c0.filter fun l => l.2).map Prod.fst
      let negE : List E := (c0.filter fun l => !l.2).map Prod.fst
      let P : List (CountEdge (2 * n + 1)) := (posE.map edgeList).flatten
      let Ns : List (List (CountEdge (2 * n + 1))) := negE.map edgeList
      ∀ choice : List (CountEdge (2 * n + 1)),
        List.Forall₂ (· ∈ ·) choice Ns →
        (∃ a ∈ [] ++ choice, a ∈ P) ∨
        (∃ a ∈ [] ++ choice, ∃ b ∈ [] ++ choice, a ≠ b ∧ ∃ u : Fin (2 * n + 1),
          (a.val.1 = u ∨ a.val.2 = u) ∧ (b.val.1 = u ∨ b.val.2 = u)) ∨
        (∃ u : Fin (2 * n + 1), ∀ (w : Fin (2 * n + 1)) (h : u ≠ w), countEdgeOfNe u w h ∈ P)) :
    let g : E → DMFormula (CountEdge (2 * n + 1)) :=
      fun e => .or ((edgeList e).map fun x => .lit x true)
    ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
      dmSubst g (DMFormula.ofClause c0) ∈ L ∧ (∀ f ∈ L, f.depth ≤ 2) ∧
      PHP.DMFrege.proofSize L ≤ (4 * n + 4) ^ k * (16 * (k + 1) * (2 * n + 2) + 64) := by
  intro g
  let posE : List E := (c0.filter fun l => l.2).map Prod.fst
  let negE : List E := (c0.filter fun l => !l.2).map Prod.fst
  let Bs : List (List (DMFormula (CountEdge (2 * n + 1)))) :=
    posE.map fun e => (edgeList e).map fun x => .lit x true
  let P : List (CountEdge (2 * n + 1)) := (posE.map edgeList).flatten
  let Ns : List (List (CountEdge (2 * n + 1))) := negE.map edgeList
  have hNs_len : Ns.length ≤ k := by
    have : negE.length ≤ c0.length := by
      dsimp only [negE]; rw [List.length_map]; exact List.length_filter_le _ _
    dsimp only [Ns]; rw [List.length_map]; omega
  have hBs_len : Bs.length ≤ k := by
    have : posE.length ≤ c0.length := by
      dsimp only [posE]; rw [List.length_map]; exact List.length_filter_le _ _
    dsimp only [Bs]; rw [List.length_map]; omega
  have hP_len : P.length ≤ k * (2 * n + 1) := by
    dsimp only [P]
    have h1 : ∀ ls : List (List (CountEdge (2 * n + 1))),
        (∀ l ∈ ls, l.length ≤ 2 * n + 1) → ls.flatten.length ≤ ls.length * (2 * n + 1) := by
      intro ls hls; induction ls with
      | nil => simp
      | cons l t ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
        have := hls l (List.mem_cons_self ..)
        have := ih fun x hx => hls x (List.mem_cons_of_mem _ hx)
        omega
    have h2 := h1 (posE.map edgeList) fun l hl => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hl; exact hlen e
    rw [List.length_map] at h2
    have hpos : posE.length ≤ k := by
      dsimp only [posE]; rw [List.length_map]; exact (List.length_filter_le _ _).trans hc0_len
    exact h2.trans (Nat.mul_le_mul_right _ hpos)
  obtain ⟨L0, hL0, hmem0, hdep0, hsz0⟩ := dm_derives_and_or P Ns [] (M := 2 * n + 1)
    (fun ls hls => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hls; exact hlen e) hchoice
  have hP_flat : Bs.flatten = P.map (fun x => DMFormula.lit x true) := by
    dsimp only [Bs, P]
    clear hchoice hL0 hmem0 hdep0 hsz0
    induction posE with
    | nil => rfl
    | cons e t ih => simp [List.flatten_cons, ih]
  let side := Ns.map (fun ls => DMFormula.and (ls.map fun x => DMFormula.lit x false))
  have hside_dep : ∀ x ∈ side, x.depth ≤ 1 := fun x hx => by
    obtain ⟨ls, _, rfl⟩ := List.mem_map.mp hx
    exact dm_depth_and_map_lit_le_one ls false
  have hmem0' : DMFormula.or ([] ++ Bs.flatten ++ side) ∈ L0 := by
    simpa only [List.nil_append, List.map_nil, List.append_nil, hP_flat] using hmem0
  obtain ⟨L1, hL1, hmem1, hdep1, hsz1⟩ := dm_unmerge_orBlocks side hside_dep Bs []
    (fun _ h => by cases h)
    (fun B hB x hx => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hB
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      rfl)
    L0 hL0 hmem0' hdep0
  let goal := dmSubst g (DMFormula.ofClause c0)
  have hfinal : PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) (goal :: L1) := by
    rw [show goal = dmSubst g (DMFormula.ofClause c0) from rfl, DMFormula.ofClause, dmSubst]
    exact .weaken hL1 hmem1 (dm_tseitin_weaken_subset edgeList c0)
  have hdep_goal : goal.depth ≤ 2 := depth_dmSubst_ofClause_le_two edgeList c0
  refine ⟨goal :: L1, hfinal, List.mem_cons_self .., fun f hf => ?_, ?_⟩
  · rcases List.mem_cons.mp hf with rfl | hf1
    · exact hdep_goal
    · exact hdep1 f hf1
  · have hBs_flat_sub : (Bs.flatten.map DMFormula.subSize).sum ≤ k * (2 * n + 1) := by
      rw [hP_flat, List.map_map, sum_map_subSize_lit]; exact hP_len
    have hside_sub : (side.map DMFormula.subSize).sum ≤ k * (2 * n + 2) := by
      have hneg_k : negE.length ≤ k := by
        dsimp only [negE]; rw [List.length_map]; exact (List.length_filter_le _ _).trans hc0_len
      dsimp only [side, Ns]
      exact (sum_map_subSize_and_neg edgeList hlen negE).trans (Nat.mul_le_mul_right _ hneg_k)
    have hgoal_sub : goal.subSize ≤ 1 + k * (2 * n + 2) :=
      (subSize_dmSubst_ofClause_le edgeList hlen c0).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc0_len) 1)
    have hsz0' : PHP.DMFrege.proofSize L0 ≤ (2 * (2 * n + 1) + 2) ^ Ns.length *
        (4 * (P.length + 0 + Ns.length * (2 * n + 1 + 1) + (2 * n + 1) + 4) + 16) := by
      simpa only [List.length_nil] using hsz0
    have hsz1' : PHP.DMFrege.proofSize L1 ≤ PHP.DMFrege.proofSize L0 +
        Bs.length * (1 + Bs.length + 0 + (Bs.flatten.map DMFormula.subSize).sum +
          (side.map DMFormula.subSize).sum) := by
      simpa only [List.map_nil, List.sum_nil] using hsz1
    change goal.subSize + PHP.DMFrege.proofSize L1 ≤ _
    exact dm_tseitin_size_arith hBs_len hNs_len hP_len hBs_flat_sub hside_sub hgoal_sub hsz0' hsz1'

/-- Generic depth-2 `DMFrege` derivation of a single substituted Tseitin clause from
`countTwoHypotheses n`, valid for both the 2D grid and degree-3 subdivided grid. -/
private theorem dm_derives_tseitin_clause {E V : Type*} [DecidableEq E] [Fintype E]
    [DecidableEq V] [Fintype V]
    {n k : ℕ} (ends : E → Sym2 V) (χ : V → Bool) (edgeList : E → List (CountEdge (2 * n + 1)))
    (hdeg : ∀ v, #(Multigraph.incidence ends v) ≤ k)
    (hlen : ∀ e, (edgeList e).length ≤ 2 * n + 1)
    (hpar : ∀ (σ : CountEdge (2 * n + 1) → Bool),
      (∀ u : Fin (2 * n + 1), ∀ e₁ e₂ : CountEdge (2 * n + 1),
        (e₁.val.1 = u ∨ e₁.val.2 = u) → (e₂.val.1 = u ∨ e₂.val.2 = u) → e₁ ≠ e₂ →
        ¬ (σ e₁ = true ∧ σ e₂ = true)) →
      ∀ v : V, (χ v = true → ∃ u : Fin (2 * n + 1),
        ∀ (w : Fin (2 * n + 1)) (h : u ≠ w),
          ∃ e ∈ Multigraph.incidence ends v, countEdgeOfNe u w h ∈ edgeList e) ∧
        ((χ v = true → ∃ e ∈ Multigraph.incidence ends v, evalList σ (edgeList e) = true) →
          parityOn (Multigraph.incidence ends v) (fun e => evalList σ (edgeList e)) = χ v))
    {c : Clause E} (hc : c ∈ CNF.tseitinFormula ends χ) :
    let g : E → DMFormula (CountEdge (2 * n + 1)) :=
      fun e => .or ((edgeList e).map fun x => .lit x true)
    ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
      dmSubst g (DMFormula.ofClause c) ∈ L ∧ (∀ f ∈ L, f.depth ≤ 2) ∧
      PHP.DMFrege.proofSize L ≤ (4 * n + 4) ^ k * (16 * (k + 1) * (2 * n + 2) + 64) := by
  intro g
  obtain ⟨v, hcv⟩ := CNF.mem_tseitinFormula.mp hc
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hcv
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset] at hA
  obtain ⟨hA_sub, hA_ne⟩ := hA
  set y : E → Bool := fun e => decide (e ∈ A)
  set c0 := Clause.exclude (Multigraph.incidence ends v) y
  have hc0_len : c0.length ≤ k := by rw [Clause.length_exclude]; exact hdeg v
  refine dm_derives_clause_of_choice edgeList hlen c0 hc0_len ?_
  intro posE negE P Ns choice hch
  by_contra hnot
  push Not at hnot
  obtain ⟨hnoA, hnoB, hnoC⟩ := hnot
  simp only [List.nil_append] at hnoA hnoB
  let σ : CountEdge (2 * n + 1) → Bool := fun x => decide (x ∈ choice)
  have hatMost : ∀ u : Fin (2 * n + 1), ∀ e₁ e₂ : CountEdge (2 * n + 1),
      (e₁.val.1 = u ∨ e₁.val.2 = u) → (e₂.val.1 = u ∨ e₂.val.2 = u) → e₁ ≠ e₂ →
      ¬ (σ e₁ = true ∧ σ e₂ = true) := by
    intro u e₁ e₂ h1 h2 hne ⟨hs1, hs2⟩
    simp only [σ, decide_eq_true_eq] at hs1 hs2
    rcases h2 with h2 | h2
    · exact (hnoB e₁ hs1 e₂ hs2 hne u h1).1 h2
    · exact (hnoB e₁ hs1 e₂ hs2 hne u h1).2 h2
  have hagree : ∀ e ∈ Multigraph.incidence ends v, evalList σ (edgeList e) = y e := by
    intro e he
    cases hye : y e
    · have hmem_c0 : (e, true) ∈ c0 := Clause.mem_exclude.mpr ⟨he, by simp [hye]⟩
      have hmem_pos : e ∈ posE :=
        List.mem_map.mpr ⟨(e, true), List.mem_filter.mpr ⟨hmem_c0, rfl⟩, rfl⟩
      rw [evalList, Bool.eq_false_iff]
      intro hany
      obtain ⟨a, hae, hsa⟩ := List.any_eq_true.mp hany
      simp only [σ, decide_eq_true_eq] at hsa
      have haP : a ∈ P := List.mem_flatten.mpr ⟨edgeList e, List.mem_map_of_mem hmem_pos, hae⟩
      exact hnoA a hsa haP
    · have hmem_c0 : (e, false) ∈ c0 := Clause.mem_exclude.mpr ⟨he, by simp [hye]⟩
      have hmem_neg : e ∈ negE :=
        List.mem_map.mpr ⟨(e, false), List.mem_filter.mpr ⟨hmem_c0, rfl⟩, rfl⟩
      have hmem_Ns : edgeList e ∈ Ns := List.mem_map_of_mem hmem_neg
      have hmem_forall2 : ∀ {xs : List (CountEdge (2 * n + 1))}
          {ys : List (List (CountEdge (2 * n + 1)))},
          List.Forall₂ (· ∈ ·) xs ys → ∀ {s}, s ∈ ys → ∃ a ∈ xs, a ∈ s := by
        intro xs ys h; induction h with
        | nil => intro _ hs; cases hs
        | @cons a ls ch rest ha _ ih =>
          intro s hs
          rcases List.mem_cons.mp hs with rfl | hm
          · exact ⟨a, List.mem_cons_self .., ha⟩
          · obtain ⟨a', ha', ha's⟩ := ih hm
            exact ⟨a', List.mem_cons_of_mem _ ha', ha's⟩
      obtain ⟨a, ha_ch, ha_e⟩ := hmem_forall2 hch hmem_Ns
      exact List.any_eq_true.mpr ⟨a, ha_e, by simp [σ, ha_ch]⟩
  obtain ⟨hcov, hpar_v⟩ := hpar σ hatMost v
  by_cases hχv : χ v = true
  · by_cases hneg_empty : ∀ e ∈ Multigraph.incidence ends v, y e = false
    · obtain ⟨u, hu⟩ := hcov hχv
      obtain ⟨w, hne_uw, hnotP⟩ := hnoC u
      obtain ⟨e, he_inc, he_mem⟩ := hu w hne_uw
      have hmem_c0 : (e, true) ∈ c0 :=
        Clause.mem_exclude.mpr ⟨he_inc, by simp [hneg_empty e he_inc]⟩
      have hmem_pos : e ∈ posE :=
        List.mem_map.mpr ⟨(e, true), List.mem_filter.mpr ⟨hmem_c0, rfl⟩, rfl⟩
      exact hnotP (List.mem_flatten.mpr ⟨edgeList e, List.mem_map_of_mem hmem_pos, he_mem⟩)
    · push Not at hneg_empty
      obtain ⟨e₀, he₀, hye₀⟩ := hneg_empty
      have hye₀_t : y e₀ = true := by cases h : y e₀ <;> simp_all
      have hev : evalList σ (edgeList e₀) = true := (hagree e₀ he₀).trans hye₀_t
      have hpar_eq := hpar_v (fun _ => ⟨e₀, he₀, hev⟩)
      rw [parityOn_congr hagree] at hpar_eq
      exact hA_ne hpar_eq
  · have hpar_eq := hpar_v (fun h => absurd h hχv)
    rw [parityOn_congr hagree] at hpar_eq
    exact hA_ne hpar_eq

/-- Combine individual depth-2 `DMFrege` clause derivations over any list of clauses. -/
private theorem dm_derives_clauseList {n : ℕ} {E : Type*}
    (g : E → DMFormula (CountEdge (2 * n + 1))) {B : ℕ} (cs : List (Clause E))
    (hcs : ∀ c ∈ cs, ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
      dmSubst g (DMFormula.ofClause c) ∈ L ∧ (∀ f ∈ L, f.depth ≤ 2) ∧ PHP.DMFrege.proofSize L ≤ B) :
    ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
      (∀ c ∈ cs, dmSubst g (DMFormula.ofClause c) ∈ L) ∧ (∀ f ∈ L, f.depth ≤ 2) ∧
      PHP.DMFrege.proofSize L ≤ cs.length * B :=
  dmProof_combine_list (fun c => dmSubst g (DMFormula.ofClause c)) cs hcs

/-- Arithmetic helper: if `2 ^ (2 * s) ≤ P(n) + M(n) * S` and `P(n) + M(n) < 2 ^ s`, then
`2 ^ s ≤ S`. -/
private theorem two_pow_half_le_of_poly_mul_add {s P M S : ℕ}
    (h1 : 2 ^ (2 * s) ≤ P + M * S) (h2 : P + M < 2 ^ s) : 2 ^ s ≤ S := by
  by_contra hlt
  push Not at hlt
  have hsq : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hPT : P ≤ P * 2 ^ s := Nat.le_mul_of_pos_right P hpos
  have hMS : M * S ≤ M * 2 ^ s := Nat.mul_le_mul_left M hlt.le
  have hbound : P + M * S < 2 ^ s * 2 ^ s :=
    calc P + M * S
        ≤ P * 2 ^ s + M * 2 ^ s := Nat.add_le_add hPT hMS
      _ = (P + M) * 2 ^ s := (Nat.add_mul P M (2 ^ s)).symm
      _ < 2 ^ s * 2 ^ s := Nat.mul_lt_mul_of_pos_right h2 hpos
  omega

/-- Generic `DMFrege` stretched-exponential lower bound transfer from `Count₂(2n + 1)` to any
bounded-degree Tseitin CNF admitting a diagonal L-routing edge-list assignment. -/
private theorem dm_tseitin_lb_of_routing {E V : ℕ → Type}
    [∀ n, DecidableEq (E n)] [∀ n, Fintype (E n)] [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)]
    (k C_V : ℕ) (ends : ∀ n, E n → Sym2 (V n)) (χ : ∀ n, V n → Bool)
    (edgeList : ∀ n, E n → List (CountEdge (2 * n + 1)))
    (hcardV : ∀ n, Fintype.card (V n) ≤ C_V * (2 * n + 1) ^ 2)
    (hdeg : ∀ n v, #(Multigraph.incidence (ends n) v) ≤ k)
    (hlen : ∀ n e, (edgeList n e).length ≤ 2 * n + 1)
    (hpar : ∀ n (σ : CountEdge (2 * n + 1) → Bool),
      (∀ u : Fin (2 * n + 1), ∀ e₁ e₂ : CountEdge (2 * n + 1),
        (e₁.val.1 = u ∨ e₁.val.2 = u) → (e₂.val.1 = u ∨ e₂.val.2 = u) → e₁ ≠ e₂ →
        ¬ (σ e₁ = true ∧ σ e₂ = true)) →
      ∀ v : V n, (χ n v = true → ∃ u : Fin (2 * n + 1),
        ∀ (w : Fin (2 * n + 1)) (h : u ≠ w),
          ∃ e ∈ Multigraph.incidence (ends n) v, countEdgeOfNe u w h ∈ edgeList n e) ∧
        ((χ n v = true → ∃ e ∈ Multigraph.incidence (ends n) v, evalList σ (edgeList n e) = true) →
          parityOn (Multigraph.incidence (ends n) v) (fun e => evalList σ (edgeList n e)) = χ n v))
    (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (DMFormula (E n)),
      PHP.DMFrege.IsProof ((CNF.tseitinFormula (ends n) (χ n)).map DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512) ≤ PHP.DMFrege.proofSize L := by
  -- Choose `n₀` so `256 ^ (2 * 4 ^ (d + 2)) ≤ n` and polynomial overhead `< 2 ^ (s / 2)`
  let degP : ℕ := k + 5
  let coeffP : ℕ := C_V * 16 ^ k * 1000 * (k + 1) + 100
  obtain ⟨n₁, hn₁, hdom⟩ := CountTwo.exists_forall_pow_lt_two_pow_floor_div (C := 512) (by omega)
    (d + 2) (degP + 2)
  refine ⟨max n₁ (max (256 ^ (2 * 4 ^ (d + 2))) (max coeffP 8)), fun n hn L hL hbot hdep => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left ..) hn
  have hn_256 : 256 ^ (2 * 4 ^ (d + 2)) ≤ n :=
    le_trans ((le_max_left ..).trans (le_max_right ..)) hn
  have hn_c : coeffP ≤ n :=
    le_trans (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)) hn
  have hn8 : 8 ≤ n :=
    le_trans (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)) hn
  let g : E n → DMFormula (CountEdge (2 * n + 1)) :=
    fun e => .or ((edgeList n e).map fun x => .lit x true)
  have hg_dep : ∀ e, (g e).depth ≤ 1 := fun e =>
    dm_depth_or_le_one _ fun y hy => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; rfl
  have hg_sub : ∀ e, (g e).subSize ≤ 2 * n + 2 := fun e => by
    simp only [g, DMFormula.subSize_or, List.map_map]
    have h1 : ∀ l : List (CountEdge (2 * n + 1)),
        (l.map (DMFormula.subSize ∘ fun x => DMFormula.lit x true)).sum = l.length := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]; omega
    rw [h1]; have := hlen n e; omega
  obtain ⟨Lpre, hLpre, hpre_mem, hpre_dep, hpre_sz⟩ := dm_derives_clauseList g
    (CNF.tseitinFormula (ends n) (χ n)) fun c hc =>
      dm_derives_tseitin_clause (ends n) (χ n) (edgeList n) (hdeg n) (hlen n) (hpar n) hc
  have hsubst := dmProof_subst g hL
  have hcomb : PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n)
      (L.map (dmSubst g) ++ Lpre) := by
    refine dmProof_cut_or_hyps hsubst hLpre ?_ ?_
    · intro δ hδ
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hδ
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hf
      exact ⟨_, by rw [DMFormula.ofClause, dmSubst]⟩
    · intro δ hδ
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hδ
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
      exact hpre_mem c hc
  have hbot' : DMFormula.or [] ∈ L.map (dmSubst g) ++ Lpre := by
    have hm := List.mem_map_of_mem (f := dmSubst g) hbot
    rw [dmSubst, List.map_nil] at hm
    exact List.mem_append_left _ hm
  have hdep' : ∀ f ∈ L.map (dmSubst g) ++ Lpre, f.depth ≤ d + 2 := by
    intro f hf
    rcases List.mem_append.mp hf with hm | hp
    · obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hm
      exact (depth_dmSubst_le g 1 hg_dep f₀).trans (by have := hdep f₀ hf₀; omega)
    · exact (hpre_dep f hp).trans (by omega)
  have hlb := CountTwo.DMFrege.two_pow_le_proofSize_of_countTwo_refutation hcomb hbot' hdep' hn_256
  have hsz_comb : PHP.DMFrege.proofSize (L.map (dmSubst g) ++ Lpre) ≤
      PHP.DMFrege.proofSize Lpre + (2 * n + 2) * PHP.DMFrege.proofSize L := by
    rw [dmProofSize_append]
    have hs := dmProofSize_map_dmSubst_le g (M := 2 * n + 2) (by omega) hg_sub L
    omega
  set s := Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512
  have h2s : 2 * s ≤ Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 256 := by
    dsimp only [s]; omega
  have h1 : 2 ^ (2 * s) ≤ PHP.DMFrege.proofSize Lpre + (2 * n + 2) * PHP.DMFrege.proofSize L :=
    (Nat.pow_le_pow_right (by decide) h2s).trans (hlb.trans hsz_comb)
  have hlen_cnf : (CNF.tseitinFormula (ends n) (χ n)).length ≤
      C_V * (2 * n + 1) ^ 2 * 2 ^ k := by
    exact (CNF.length_tseitinFormula_le (hdeg n)).trans (Nat.mul_le_mul_right _ (hcardV n))
  have hpoly : PHP.DMFrege.proofSize Lpre + (2 * n + 2) < 2 ^ s := by
    have hlt_pow : n ^ (degP + 2) < 2 ^ s := hdom n hn1
    have hpre_le : PHP.DMFrege.proofSize Lpre ≤
        C_V * 2 ^ k * (2 * n + 1) ^ 2 * (4 * n + 4) ^ k * (16 * (k + 1) * (2 * n + 2) + 64) := by
      calc PHP.DMFrege.proofSize Lpre
          ≤ (CNF.tseitinFormula (ends n) (χ n)).length *
              ((4 * n + 4) ^ k * (16 * (k + 1) * (2 * n + 2) + 64)) := hpre_sz
        _ ≤ (C_V * (2 * n + 1) ^ 2 * 2 ^ k) *
              ((4 * n + 4) ^ k * (16 * (k + 1) * (2 * n + 2) + 64)) :=
            Nat.mul_le_mul_right _ hlen_cnf
        _ = C_V * 2 ^ k * (2 * n + 1) ^ 2 * (4 * n + 4) ^ k *
              (16 * (k + 1) * (2 * n + 2) + 64) := by ring
    have h48 : (4 * n + 4) ^ k ≤ 8 ^ k * n ^ k := by
      calc (4 * n + 4) ^ k ≤ (8 * n) ^ k := Nat.pow_le_pow_left (by omega) k
        _ = 8 ^ k * n ^ k := Nat.mul_pow _ _ _
    have h16_le : 16 * (k + 1) * (2 * n + 2) + 64 ≤ 32 * (k + 1) * (3 * n) := by nlinarith
    have hsq3 : (2 * n + 1) ^ 2 ≤ 9 * n ^ 2 := by nlinarith
    have h28 : 2 ^ k * 8 ^ k = 16 ^ k := by rw [← Nat.mul_pow]
    have hpre_bound : PHP.DMFrege.proofSize Lpre ≤
        C_V * 16 ^ k * 900 * (k + 1) * n ^ (k + 3) := by
      calc PHP.DMFrege.proofSize Lpre
          ≤ C_V * 2 ^ k * (9 * n ^ 2) * (8 ^ k * n ^ k) * (32 * (k + 1) * (3 * n)) :=
            hpre_le.trans (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left (C_V * 2 ^ k) hsq3) h48) h16_le)
        _ = C_V * (2 ^ k * 8 ^ k) * 864 * (k + 1) * (n ^ 2 * n ^ k * n) := by ring
        _ = C_V * 16 ^ k * 864 * (k + 1) * n ^ (k + 3) := by
            rw [h28]; congr 1; rw [pow_add]; ring
        _ ≤ C_V * 16 ^ k * 900 * (k + 1) * n ^ (k + 3) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (by omega)))
    have h2n_le : 2 * n + 2 ≤ 3 * n ^ (k + 3) := by
      have hn3 : n ≤ n ^ (k + 3) := Nat.le_self_pow (by omega) n
      omega
    have hsum_le : PHP.DMFrege.proofSize Lpre + (2 * n + 2) ≤ n ^ (degP + 2) := by
      have h1' : C_V * 16 ^ k * 900 * (k + 1) + 3 ≤ coeffP := by
        dsimp only [coeffP]
        set X := C_V * 16 ^ k * (k + 1)
        have hX1 : C_V * 16 ^ k * 900 * (k + 1) = 900 * X := by dsimp only [X]; ring
        have hX2 : C_V * 16 ^ k * 1000 * (k + 1) = 1000 * X := by dsimp only [X]; ring
        rw [hX1, hX2]; omega
      have h2' : PHP.DMFrege.proofSize Lpre + (2 * n + 2) ≤ coeffP * n ^ (k + 3) := by
        calc PHP.DMFrege.proofSize Lpre + (2 * n + 2)
            ≤ C_V * 16 ^ k * 900 * (k + 1) * n ^ (k + 3) + 3 * n ^ (k + 3) :=
              Nat.add_le_add hpre_bound h2n_le
          _ = (C_V * 16 ^ k * 900 * (k + 1) + 3) * n ^ (k + 3) := by ring
          _ ≤ coeffP * n ^ (k + 3) := Nat.mul_le_mul_right _ h1'
      calc PHP.DMFrege.proofSize Lpre + (2 * n + 2)
          ≤ coeffP * n ^ (k + 3) := h2'
        _ ≤ n * n ^ (k + 3) := Nat.mul_le_mul_right _ hn_c
        _ = n ^ (k + 4) := by rw [← pow_succ']
        _ ≤ n ^ (degP + 2) := Nat.pow_le_pow_right (by omega) (by dsimp only [degP]; omega)
    exact lt_of_le_of_lt hsum_le hlt_pow
  exact two_pow_half_le_of_poly_mul_add h1 hpoly

/-- **Stretched-exponential `AC⁰`-Frege (`DMFrege`) lower bound on the `4-CNF` `(2n + 1) × (2n + 1)`
2D grid Tseitin formula** [BenSasson2002], [BeameEtAl1996]: every depth-`≤ d` unbounded-fan-in De
Morgan Frege refutation of `gridTseitinCNF n` requires size at least
`2 ^ (⌊n ^ (1 / (2 * 4 ^ (d + 2)))⌋ / 512)` for all sufficiently large `n`. -/
theorem two_pow_le_proofSize_of_gridTseitin_dmFrege_refutation (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (DMFormula (GridEdge (2 * n + 1))),
      PHP.DMFrege.IsProof ((gridTseitinCNF n).map DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512) ≤
        PHP.DMFrege.proofSize L := by
  refine dm_tseitin_lb_of_routing (E := fun n => GridEdge (2 * n + 1))
    (V := fun n => GridVertex (2 * n + 1)) 4 1
    (fun n => gridEnds (2 * n + 1)) gridCharge gridEdgeList
    (fun n => by simp [Fintype.card_prod, Fintype.card_fin, pow_two])
    (fun n v => card_incidence_gridEnds_le (2 * n + 1) v)
    (fun n e => length_gridEdgeList_le n e)
    (fun n σ hatMost v => ?_) d
  refine ⟨fun hχ => ?_, fun hex => ?_⟩
  · rcases v with ⟨r, c⟩
    simp only [gridCharge, decide_eq_true_eq] at hχ
    subst hχ
    refine ⟨r, fun w hrw => ?_⟩
    have hmem := mem_hEdges_or_vEdges_diag r w hrw
    rcases List.mem_append.mp hmem with hH | hV
    · have hrlt : r.val + 1 < 2 * n + 1 := by
        obtain ⟨v', ⟨_, hv'⟩, _⟩ := mem_hEdges_iff.mp hH; omega
      refine ⟨.inl (r, ⟨r.val, by omega⟩), ?_, hH⟩
      rw [mem_incidence_gridEnds_iff_mem_gridIncList]
      unfold gridIncList; simp [hrlt]
    · split_ifs at hV with hr0
      · refine ⟨.inr (⟨r.val - 1, by omega⟩, r), ?_, hV⟩
        rw [mem_incidence_gridEnds_iff_mem_gridIncList]
        unfold gridIncList; simp [hr0]
      · cases hV
  · refine parityOn_gridEnds_evalList hatMost v fun hrc => ?_
    have hχ : gridCharge n v = true := by simp [gridCharge, hrc]
    obtain ⟨e, he_inc, he_ev⟩ := hex hχ
    obtain ⟨x, hx_mem, hx_true⟩ := List.any_eq_true.mp he_ev
    rw [mem_incidence_gridEnds_iff_mem_gridIncList] at he_inc
    rcases v with ⟨r, c⟩; dsimp only at hrc; subst hrc
    unfold gridIncList at he_inc
    simp only [List.mem_append, mem_dite_singleton_nil] at he_inc
    rcases he_inc with ((⟨hL, rfl⟩ | ⟨hR, rfl⟩) | ⟨hU, rfl⟩) | ⟨hD, rfl⟩
    · simp only [gridEdgeList, hEdges_of_gt (by omega : r.val - 1 < r.val)] at hx_mem; cases hx_mem
    · exact ⟨x, hEdges_incident hx_mem, hx_true⟩
    · exact ⟨x, vEdges_incident hx_mem, hx_true⟩
    · simp only [gridEdgeList, vEdges_of_ge (le_rfl : r.val ≤ r.val)] at hx_mem; cases hx_mem

/-- **Stretched-exponential `AC⁰`-Frege (`DMFrege`) lower bound on the `3-CNF` degree-3 subdivided
grid Tseitin formula** [BenSasson2002], [BeameEtAl1996]: every depth-`≤ d` unbounded-fan-in De
Morgan Frege refutation of `grid3TseitinCNF n` requires size at least
`2 ^ (⌊n ^ (1 / (2 * 4 ^ (d + 2)))⌋ / 512)` for all sufficiently large `n`. -/
theorem two_pow_le_proofSize_of_grid3Tseitin_dmFrege_refutation (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (DMFormula (Grid3Edge (2 * n + 1))),
      PHP.DMFrege.IsProof ((grid3TseitinCNF n).map DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512) ≤
        PHP.DMFrege.proofSize L := by
  refine dm_tseitin_lb_of_routing (E := fun n => Grid3Edge (2 * n + 1))
    (V := fun n => Grid3Vertex (2 * n + 1)) 3 2
    (fun n => grid3Ends (2 * n + 1)) grid3Charge grid3EdgeList
    (fun n => by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      exact le_of_eq (by ring))
    (fun n v => card_incidence_grid3Ends_le (2 * n + 1) v)
    (fun n e => length_grid3EdgeList_le n e)
    (fun n σ hatMost v => ?_) d
  refine ⟨fun hχ => ?_, fun hex => ?_⟩
  · rcases v with ⟨r, c, b⟩
    simp only [grid3Charge, decide_eq_true_eq] at hχ
    obtain ⟨rfl, rfl⟩ := hχ
    refine ⟨r, fun w hrw => ?_⟩
    have hmem := mem_hEdges_or_vEdges_diag r w hrw
    rcases List.mem_append.mp hmem with hH | hV
    · have hrlt : r.val + 1 < 2 * n + 1 := by
        obtain ⟨v', ⟨_, hv'⟩, _⟩ := mem_hEdges_iff.mp hH; omega
      refine ⟨.inl (.inl (r, ⟨r.val, by omega⟩)), ?_, hH⟩
      rw [mem_incidence_grid3Ends_iff_mem_grid3IncList]
      unfold grid3IncList; simp [hrlt]
    · split_ifs at hV with hr0
      · refine ⟨.inr (r, r), ?_, ?_⟩
        · rw [mem_incidence_grid3Ends_iff_mem_grid3IncList]; unfold grid3IncList; simp
        · simp [grid3EdgeList, hr0, hV]
      · cases hV
  · refine parityOn_grid3Ends_evalList hatMost v fun hrc => ?_
    rcases v with ⟨r, c, b⟩; dsimp only at hrc; obtain ⟨rfl, rfl⟩ := hrc
    have hχ : grid3Charge n (r, r, false) = true := by simp [grid3Charge]
    obtain ⟨e, he_inc, he_ev⟩ := hex hχ
    obtain ⟨x, hx_mem, hx_true⟩ := List.any_eq_true.mp he_ev
    rw [mem_incidence_grid3Ends_iff_mem_grid3IncList] at he_inc
    unfold grid3IncList at he_inc
    simp only [List.mem_append, mem_dite_singleton_nil, List.mem_singleton] at he_inc
    rcases he_inc with (⟨hL, rfl⟩ | ⟨hR, rfl⟩) | rfl
    · simp only [grid3EdgeList, gridEdgeList, hEdges_of_gt (by omega : r.val - 1 < r.val)] at hx_mem
      cases hx_mem
    · exact ⟨x, hEdges_incident hx_mem, hx_true⟩
    · simp only [grid3EdgeList, lt_irrefl, ↓reduceDIte, true_and] at hx_mem
      split_ifs at hx_mem with hr0
      · exact ⟨x, vEdges_incident hx_mem, hx_true⟩
      · cases hx_mem

end Cslib.Logic.PL.Tseitin

/-! ### Part 5: `altDepth` under depth-1 substitution and canonical Hilbert `Frege` lower bounds -/

namespace Cslib.Logic.PL.Frege

open Finset Cslib.Logic.PL Cslib.Logic.PL.PHP Cslib.Logic.PL.Frege.Formula Cslib.Logic.PL.Tseitin

private def substNorm {α β : Type*} (g : α → DMFormula β) : DMFormula α → DMFormula β
  | .lit v true => g v
  | .lit v false => (g v).neg
  | .or fs => DMFormula.mkOr (fs.map (substNorm g))
  | .and fs => DMFormula.mkAnd (fs.map (substNorm g))

private theorem flattenOr_eq_flatMap' {V : Type*} (l : List (DMFormula V)) :
    DMFormula.flattenOr l = l.flatMap DMFormula.disjuncts := by
  induction l with | nil => rfl | cons a t ih => simp [DMFormula.flattenOr, ih]

private theorem isNormal_mkOr' {V : Type*} {fs : List (DMFormula V)}
    (h : ∀ f ∈ fs, f.IsNormal) : (DMFormula.mkOr fs).IsNormal := by
  have hfl_eq := flattenOr_eq_flatMap' fs
  have hdisj : ∀ {f : DMFormula V}, f.IsNormal →
      ∀ g ∈ f.disjuncts, (∀ hs, g ≠ .or hs) ∧ g.IsNormal := by
    intro f hf
    cases hf with
    | lit v pos =>
      intro g hg; simp only [DMFormula.disjuncts, List.mem_singleton] at hg; subst hg
      exact ⟨(fun _ h => by cases h), .lit v pos⟩
    | and hlen hno hch =>
      intro g hg; simp only [DMFormula.disjuncts, List.mem_singleton] at hg; subst hg
      exact ⟨(fun _ h => by cases h), .and hlen hno hch⟩
    | or _ hno hch => exact fun g hg => ⟨hno g hg, hch g hg⟩
  unfold DMFormula.mkOr
  cases hfl : DMFormula.flattenOr fs with
  | nil => exact .or (by simp) (fun _ hm => by cases hm) (fun _ hm => by cases hm)
  | cons a l =>
    have hall : ∀ g ∈ a :: l, (∀ hs, g ≠ .or hs) ∧ g.IsNormal := by
      intro g hg
      have hg' : g ∈ fs.flatMap DMFormula.disjuncts := by rw [← hfl_eq, hfl]; exact hg
      obtain ⟨f, hf, hgf⟩ := List.mem_flatMap.mp hg'
      exact hdisj (h f hf) g hgf
    cases l with
    | nil => exact (hall a (List.mem_cons_self ..)).2
    | cons b l' =>
      exact .or (by simp) (fun g hg => (hall g hg).1) (fun g hg => (hall g hg).2)

private theorem isNormal_mkAnd' {V : Type*} {fs : List (DMFormula V)}
    (h : ∀ f ∈ fs, f.IsNormal) : (DMFormula.mkAnd fs).IsNormal := by
  refine (isNormal_mkOr' fun g hg => ?_).neg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  exact (h f hf).neg

private theorem isNormal_substNorm {α β : Type*} (g : α → DMFormula β)
    (hg : ∀ a, (g a).IsNormal) : ∀ f : DMFormula α, (substNorm g f).IsNormal
  | .lit v true => by rw [substNorm]; exact hg v
  | .lit v false => by rw [substNorm]; exact (hg v).neg
  | .or fs => by
    rw [substNorm]
    refine isNormal_mkOr' fun x hx => ?_
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact isNormal_substNorm g hg y
  | .and fs => by
    rw [substNorm]
    refine isNormal_mkAnd' fun x hx => ?_
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact isNormal_substNorm g hg y

private theorem substNorm_neg {α β : Type*} (g : α → DMFormula β) :
    ∀ f : DMFormula α, substNorm g f.neg = (substNorm g f).neg
  | .lit v true => by simp [substNorm, DMFormula.neg_lit]
  | .lit v false => by simp [substNorm, DMFormula.neg_lit]
  | .or fs => by
    rw [DMFormula.neg_or, substNorm, substNorm, DMFormula.mkAnd, List.map_map, List.map_map]
    congr 1; congr 1
    exact List.map_congr_left fun x hx => by
      simp only [Function.comp_apply]
      rw [substNorm_neg g x, DMFormula.neg_neg]
  | .and fs => by
    rw [DMFormula.neg_and, substNorm, substNorm, DMFormula.mkAnd, DMFormula.neg_neg,
      List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun x hx => substNorm_neg g x

private theorem flattenOr_map_substNorm {α β : Type*} (g : α → DMFormula β)
    (hg : ∀ a, (g a).IsNormal) (fs : List (DMFormula α)) :
    DMFormula.flattenOr (fs.map (substNorm g)) =
      DMFormula.flattenOr ((DMFormula.flattenOr fs).map (substNorm g)) := by
  rw [flattenOr_eq_flatMap', flattenOr_eq_flatMap', flattenOr_eq_flatMap',
    List.flatMap_map, List.flatMap_map, List.flatMap_assoc]
  refine List.flatMap_congr fun f _ => ?_
  cases f with
  | lit v b => simp [DMFormula.disjuncts]
  | and gs => simp [DMFormula.disjuncts]
  | or gs =>
    change (substNorm g (.or gs)).disjuncts = gs.flatMap (fun a => (substNorm g a).disjuncts)
    rw [substNorm, DMFormula.disjuncts_mkOr_of_isNormal fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact isNormal_substNorm g hg y]
    rw [flattenOr_eq_flatMap', List.flatMap_map]

private theorem substNorm_mkOr {α β : Type*} (g : α → DMFormula β)
    (hg : ∀ a, (g a).IsNormal) (fs : List (DMFormula α)) :
    substNorm g (DMFormula.mkOr fs) = DMFormula.mkOr (fs.map (substNorm g)) := by
  unfold DMFormula.mkOr
  have hfl := flattenOr_map_substNorm g hg fs
  cases h : DMFormula.flattenOr fs with
  | nil =>
    rw [h, List.map_nil] at hfl
    simp [substNorm, DMFormula.mkOr, hfl, DMFormula.flattenOr]
  | cons a l =>
    cases l with
    | nil =>
      rw [h] at hfl
      simp only [List.map_cons, List.map_nil, DMFormula.flattenOr, List.append_nil] at hfl
      rw [hfl]
      have hnorm := isNormal_substNorm g hg a
      cases ha : substNorm g a with
      | lit v b => rfl
      | and gs => rfl
      | or gs =>
        rw [ha] at hnorm
        cases hnorm with
        | or hlen _ _ =>
          cases gs with
          | nil => rfl
          | cons g1 gs' =>
            cases gs' with
            | nil => exact absurd rfl hlen
            | cons g2 gs'' => rfl
    | cons b l' =>
      rw [h] at hfl
      simp only [substNorm, DMFormula.mkOr, ← hfl]

private theorem toDM_subst {α β : Type*} (f : α → Formula β) (φ : Formula α) :
    Formula.toDM (Proposition.subst f φ) = substNorm (Formula.toDM ∘ f) (Formula.toDM φ) := by
  have hnorm : ∀ a, (Formula.toDM (f a)).IsNormal := fun a => Formula.isNormal_toDM (f a)
  induction φ with
  | atom a => simp [Proposition.subst, Formula.toDM, substNorm]
  | falsum => simp [Proposition.subst, Formula.toDM, substNorm, DMFormula.mkOr, DMFormula.flattenOr]
  | or a b iha ihb =>
    change DMFormula.mkOr [Formula.toDM (Proposition.subst f a),
        Formula.toDM (Proposition.subst f b)] =
      substNorm (Formula.toDM ∘ f) (DMFormula.mkOr [Formula.toDM a, Formula.toDM b])
    rw [iha, ihb, substNorm_mkOr (Formula.toDM ∘ f) hnorm]; rfl
  | and a b iha ihb =>
    change (DMFormula.mkOr [(Formula.toDM (Proposition.subst f a)).neg,
        (Formula.toDM (Proposition.subst f b)).neg]).neg =
      substNorm (Formula.toDM ∘ f)
        (DMFormula.mkOr [(Formula.toDM a).neg, (Formula.toDM b).neg]).neg
    rw [iha, ihb, substNorm_neg, substNorm_mkOr (Formula.toDM ∘ f) hnorm]
    simp [substNorm_neg]
  | imp a b iha ihb =>
    change DMFormula.mkOr [(Formula.toDM (Proposition.subst f a)).neg,
        Formula.toDM (Proposition.subst f b)] =
      substNorm (Formula.toDM ∘ f) (DMFormula.mkOr [(Formula.toDM a).neg, Formula.toDM b])
    rw [iha, ihb, substNorm_mkOr (Formula.toDM ∘ f) hnorm]
    simp [substNorm_neg]

private theorem depth_mkOr_le {V : Type*} {fs : List (DMFormula V)} {k : ℕ}
    (h : ∀ f ∈ fs, f.depth ≤ k) : (DMFormula.mkOr fs).depth ≤ k + 1 := by
  have hdisj : ∀ f ∈ fs, ∀ x ∈ f.disjuncts, x.depth ≤ k := by
    intro f hf x hx
    cases f with
    | lit v b =>
      simp only [DMFormula.disjuncts, List.mem_singleton] at hx; subst hx; simp
    | and gs =>
      simp only [DMFormula.disjuncts, List.mem_singleton] at hx; subst hx; exact h _ hf
    | or gs =>
      exact (DMFormula.depth_lt_of_mem_or hx).le.trans (h _ hf)
  have hfl_eq := flattenOr_eq_flatMap' fs
  have hfl_le : ∀ x ∈ DMFormula.flattenOr fs, x.depth ≤ k := by
    intro x hx
    rw [hfl_eq, List.mem_flatMap] at hx
    obtain ⟨f, hf, hxf⟩ := hx
    exact hdisj f hf x hxf
  have hld : ∀ l : List (DMFormula V), (∀ x ∈ l, x.depth ≤ k) → DMFormula.listDepth l ≤ k := by
    intro l hl; induction l with
    | nil => simp [DMFormula.listDepth]
    | cons a t ih =>
      simp only [DMFormula.listDepth]
      exact max_le (hl a (List.mem_cons_self ..)) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
  unfold DMFormula.mkOr
  cases hfl : DMFormula.flattenOr fs with
  | nil => simp
  | cons a l =>
    cases l with
    | nil =>
      dsimp only
      exact (hfl_le a (by rw [hfl]; exact List.mem_cons_self ..)).trans (Nat.le_succ k)
    | cons b l' =>
      rw [DMFormula.depth_or_cons]
      have := hld (a :: b :: l') (fun x hx => hfl_le x (hfl ▸ hx))
      omega

private theorem depth_substNorm_le {α β : Type*} (g : α → DMFormula β)
    (hg : ∀ a, (g a).depth ≤ 1) : ∀ f : DMFormula α, (substNorm g f).depth ≤ f.depth + 1
  | .lit v true => by rw [substNorm]; exact (hg v).trans (Nat.le_add_left ..)
  | .lit v false => by rw [substNorm, DMFormula.depth_neg]; exact hg v
  | .or [] => by simp [substNorm, DMFormula.mkOr, DMFormula.flattenOr]
  | .or (a :: fs) => by
    rw [substNorm]
    refine depth_mkOr_le (k := (DMFormula.or (a :: fs)).depth) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hlt := DMFormula.depth_lt_of_mem_or hy
    have hih := depth_substNorm_le g hg y
    omega
  | .and [] => by
    simp [substNorm, DMFormula.mkAnd, DMFormula.mkOr, DMFormula.flattenOr]
  | .and (a :: fs) => by
    rw [substNorm, DMFormula.mkAnd, DMFormula.depth_neg]
    refine depth_mkOr_le (k := (DMFormula.and (a :: fs)).depth) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rw [DMFormula.depth_neg]
    have hlt : z.depth < (DMFormula.and (a :: fs)).depth := by
      have := DMFormula.depth_lt_of_mem_or (f := z.neg) (fs := (a :: fs).map DMFormula.neg)
        (List.mem_map_of_mem hz)
      rw [DMFormula.depth_neg, ← DMFormula.neg_and, DMFormula.depth_neg] at this
      exact this
    have hih := depth_substNorm_le g hg z
    omega

/-- **Depth stability under depth-1 substitution**: substituting depth-`≤ 1` formulas into any
`Frege.Formula` increases its alternation depth `Formula.altDepth` by at most `1` globally. -/
theorem altDepth_subst_le {α β : Type*} (f : α → Formula β)
    (hf : ∀ a, Formula.altDepth (f a) ≤ 1) (φ : Formula α) :
    Formula.altDepth (Proposition.subst f φ) ≤ Formula.altDepth φ + 1 := by
  unfold Formula.altDepth at hf ⊢
  rw [toDM_subst]
  exact depth_substNorm_le (Formula.toDM ∘ f) hf (Formula.toDM φ)

private theorem isAxiom_subst {α β : Type*} (f : α → Formula β) {φ : Formula α}
    (h : IsAxiom φ) : IsAxiom (Proposition.subst f φ) := by
  cases h with
  | k a b => exact .k (Proposition.subst f a) (Proposition.subst f b)
  | s a b c => exact .s (Proposition.subst f a) (Proposition.subst f b) (Proposition.subst f c)
  | dne a => exact .dne (Proposition.subst f a)
  | andElimL a b => exact .andElimL (Proposition.subst f a) (Proposition.subst f b)
  | andElimR a b => exact .andElimR (Proposition.subst f a) (Proposition.subst f b)
  | andIntro a b => exact .andIntro (Proposition.subst f a) (Proposition.subst f b)
  | orIntroL a b => exact .orIntroL (Proposition.subst f a) (Proposition.subst f b)
  | orIntroR a b => exact .orIntroR (Proposition.subst f a) (Proposition.subst f b)
  | orElim a b c =>
    exact .orElim (Proposition.subst f a) (Proposition.subst f b) (Proposition.subst f c)

private theorem isProof_subst {α β : Type*} (f : α → Formula β) {Γ L : List (Formula α)}
    (h : IsProof Γ L) : IsProof (Γ.map (Proposition.subst f)) (L.map (Proposition.subst f)) := by
  induction h with
  | nil => exact .nil
  | hyp _ hφ ih => exact .hyp ih (List.mem_map_of_mem hφ)
  | ax _ hax ih => exact .ax ih (isAxiom_subst f hax)
  | mp _ h1 h2 ih => exact .mp ih (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)

private theorem size_subst_le_max {α β : Type*} {f : α → Formula β} {M : ℕ}
    (hf : ∀ a, (f a).size ≤ M) :
    ∀ φ : Formula α, (Proposition.subst f φ).size ≤ φ.size * max 1 M
  | .atom a => by
    simpa only [Proposition.subst, Proposition.size, one_mul] using (hf a).trans (le_max_right ..)
  | .falsum => by
    simpa only [Proposition.subst, Proposition.size, one_mul] using le_max_left 1 M
  | .and a b => by
    have ha := size_subst_le_max hf a
    have hb := size_subst_le_max hf b
    have h1 : 1 ≤ max 1 M := le_max_left ..
    simp only [subst_and, Proposition.size, Nat.add_mul, one_mul]
    omega
  | .or a b => by
    have ha := size_subst_le_max hf a
    have hb := size_subst_le_max hf b
    have h1 : 1 ≤ max 1 M := le_max_left ..
    simp only [subst_or, Proposition.size, Nat.add_mul, one_mul]
    omega
  | .imp a b => by
    have ha := size_subst_le_max hf a
    have hb := size_subst_le_max hf b
    have h1 : 1 ≤ max 1 M := le_max_left ..
    simp only [subst_imp, Proposition.size, Nat.add_mul, one_mul]
    omega

private theorem proofSize_map_subst_le {α β : Type*} {f : α → Formula β} {M : ℕ}
    (hf : ∀ a, (f a).size ≤ M) (L : List (Formula α)) :
    proofSize (L.map (Proposition.subst f)) ≤ proofSize L * max 1 M := by
  induction L with
  | nil => simp
  | cons φ t ih =>
    simp only [List.map_cons, proofSize_cons, Nat.add_mul]
    have hφ := size_subst_le_max hf φ
    omega

/-- Depth- and symbol-size-bounded Hilbert–Frege derivability. -/
private def DerivesInDepth {V : Type*} (Γ : List (Formula V)) (φ : Formula V)
    (d sz : ℕ) : Prop :=
  ∃ L, IsProof Γ L ∧ φ ∈ L ∧ (∀ ψ ∈ L, Formula.altDepth ψ ≤ d) ∧ proofSize L ≤ sz

private theorem DerivesInDepth.mono {V : Type*} {Γ : List (Formula V)} {φ : Formula V}
    {d d' s s' : ℕ} (h : DerivesInDepth Γ φ d s) (hd : d ≤ d') (hs : s ≤ s') :
    DerivesInDepth Γ φ d' s' := by
  obtain ⟨L, hL, hm, hdep, hsz⟩ := h
  exact ⟨L, hL, hm, fun ψ hψ => (hdep ψ hψ).trans hd, hsz.trans hs⟩

private theorem DerivesInDepth.dHyp {V : Type*} {Γ : List (Formula V)} {φ : Formula V}
    (h : φ ∈ Γ) : DerivesInDepth Γ φ (Formula.altDepth φ) φ.size :=
  ⟨[φ], .hyp .nil h, List.mem_cons_self .., fun _ hψ => by
    simp only [List.mem_singleton] at hψ; subst hψ; exact le_rfl, by simp⟩

private theorem DerivesInDepth.dMp {V : Type*} {Γ : List (Formula V)} {A B : Formula V}
    {d₁ d₂ s₁ s₂ : ℕ} (h1 : DerivesInDepth Γ (imp A B) d₁ s₁)
    (h2 : DerivesInDepth Γ A d₂ s₂) :
    DerivesInDepth Γ B (max (max d₁ d₂) (Formula.altDepth B)) (s₁ + s₂ + B.size) := by
  obtain ⟨L₁, hL₁, hm₁, hd₁, hs₁⟩ := h1
  obtain ⟨L₂, hL₂, hm₂, hd₂, hs₂⟩ := h2
  refine ⟨B :: (L₂ ++ L₁),
    .mp (hL₁.append hL₂) (List.mem_append_left _ hm₂) (List.mem_append_right _ hm₁),
    List.mem_cons_self .., fun ψ hψ => ?_, ?_⟩
  · rcases List.mem_cons.mp hψ with rfl | h12
    · exact le_max_right ..
    · rcases List.mem_append.mp h12 with h | h
      · exact (hd₂ ψ h).trans ((le_max_right ..).trans (le_max_left ..))
      · exact (hd₁ ψ h).trans ((le_max_left ..).trans (le_max_left ..))
  · simp only [proofSize_cons, proofSize_append]
    omega

private theorem DerivesInDepth.subst {α β : Type*} {Γ : List (Formula α)} {φ : Formula α}
    {d s M : ℕ} (h : DerivesInDepth Γ φ d s) (f : α → Formula β)
    (hfd : ∀ a, Formula.altDepth (f a) ≤ 1) (hfM : ∀ a, (f a).size ≤ M) :
    DerivesInDepth (Γ.map (Proposition.subst f)) (Proposition.subst f φ) (d + 1)
      (s * max 1 M) := by
  obtain ⟨L, hL, hm, hd, hs⟩ := h
  refine ⟨L.map (Proposition.subst f), isProof_subst f hL, List.mem_map_of_mem hm,
    fun ψ hψ => ?_, ?_⟩
  · obtain ⟨ψ₀, hψ₀, rfl⟩ := List.mem_map.mp hψ
    exact (altDepth_subst_le f hfd ψ₀).trans (Nat.add_le_add_right (hd ψ₀ hψ₀) 1)
  · exact (proofSize_map_subst_le hfM L).trans (Nat.mul_le_mul_right _ hs)

private theorem DerivesInDepth.monoHyp {V : Type*} {Γ Γ' : List (Formula V)} {φ : Formula V}
    {d s : ℕ} (h : DerivesInDepth Γ φ d s) (hsub : Γ ⊆ Γ') : DerivesInDepth Γ' φ d s := by
  obtain ⟨L, hL, hm, hd, hs⟩ := h
  exact ⟨L, hL.mono hsub, hm, hd, hs⟩

/-- Finite enumeration of all `Formula (Fin 3)` of size at most `k`. -/
private def formulasOfSizeLe : ℕ → Finset (Formula (Fin 3))
  | 0 => ∅
  | k + 1 =>
    let prev := formulasOfSizeLe k
    let pairs := prev ×ˢ prev
    prev ∪ {⊥} ∪ Finset.univ.image var ∪
      pairs.image (fun p => .and p.1 p.2) ∪
      pairs.image (fun p => .or p.1 p.2) ∪
      pairs.image (fun p => .imp p.1 p.2)

private theorem mem_formulasOfSizeLe {k : ℕ} {φ : Formula (Fin 3)} (h : φ.size ≤ k) :
    φ ∈ formulasOfSizeLe k := by
  induction k generalizing φ with
  | zero =>
    cases φ <;> simp [Proposition.size] at h
  | succ k ih =>
    cases φ with
    | falsum => simp [formulasOfSizeLe, Bot.bot]
    | atom v => simp [formulasOfSizeLe]
    | and a b =>
      have ha : a.size ≤ k := by simp [Proposition.size] at h; omega
      have hb : b.size ≤ k := by simp [Proposition.size] at h; omega
      simp only [formulasOfSizeLe, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inl (Or.inl (Or.inr ⟨(a, b), ⟨ih ha, ih hb⟩, rfl⟩))
    | or a b =>
      have ha : a.size ≤ k := by simp [Proposition.size] at h; omega
      have hb : b.size ≤ k := by simp [Proposition.size] at h; omega
      simp only [formulasOfSizeLe, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inl (Or.inr ⟨(a, b), ⟨ih ha, ih hb⟩, rfl⟩)
    | imp a b =>
      have ha : a.size ≤ k := by simp [Proposition.size] at h; omega
      have hb : b.size ≤ k := by simp [Proposition.size] at h; omega
      simp only [formulasOfSizeLe, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inr ⟨(a, b), ⟨ih ha, ih hb⟩, rfl⟩

/-- Uniform depth and symbol-size bound for all propositional tautologies over `Fin 3` of size
at most `k`. -/
private theorem exists_derivesInDepth_taut3 (k : ℕ) :
    ∃ D S : ℕ, 4 ≤ D ∧ 100 ≤ S ∧
      ∀ θ : Formula (Fin 3), θ.size ≤ k →
        (∀ σ : Fin 3 → Bool, θ.eval σ = true) →
        DerivesInDepth [] θ D S := by
  classical
  let T : Finset (Formula (Fin 3)) :=
    (formulasOfSizeLe k).filter fun θ => ∀ σ : Fin 3 → Bool, θ.eval σ = true
  have hex : ∀ θ ∈ T, ∃ L, IsProof ([] : List (Formula (Fin 3))) L ∧ θ ∈ L := fun θ hθ =>
    exists_isProof_iff_forall_eval.mpr fun σ _ => (Finset.mem_filter.mp hθ).2 σ
  choose proofOf hproof hmem using hex
  let maxDepth : List (Formula (Fin 3)) → ℕ :=
    fun L => L.foldr (fun ψ acc => max (Formula.altDepth ψ) acc) 0
  have hmaxD : ∀ L (ψ : Formula (Fin 3)), ψ ∈ L → Formula.altDepth ψ ≤ maxDepth L := by
    intro L
    induction L with
    | nil => intro _ h; cases h
    | cons a t ih =>
      intro ψ hψ; simp only [maxDepth, List.foldr_cons]
      rcases List.mem_cons.mp hψ with rfl | ht
      · exact le_max_left ..
      · exact (ih ψ ht).trans (le_max_right ..)
  let D : ℕ := max 4 (T.attach.sup fun x => maxDepth (proofOf x.val x.property))
  let S : ℕ := max 100 (T.attach.sup fun x => proofSize (proofOf x.val x.property))
  refine ⟨D, S, le_max_left .., le_max_left .., fun θ hsz htaut => ?_⟩
  have hmemT : θ ∈ T := Finset.mem_filter.mpr ⟨mem_formulasOfSizeLe hsz, htaut⟩
  refine ⟨proofOf θ hmemT, hproof θ hmemT, hmem θ hmemT, fun ψ hψ => ?_, ?_⟩
  · exact (hmaxD _ ψ hψ).trans ((Finset.le_sup (f := fun x : {x // x ∈ T} =>
      maxDepth (proofOf x.val x.property)) (Finset.mem_attach T ⟨θ,
          hmemT⟩)).trans (le_max_right ..))
  · exact (Finset.le_sup (f := fun x : {x // x ∈ T} =>
      proofSize (proofOf x.val x.property)) (Finset.mem_attach T ⟨θ,
          hmemT⟩)).trans (le_max_right ..)

private theorem eval_var {V : Type*} (σ : V → Bool) (v : V) : (var v).eval σ = σ v := rfl

private theorem subst_var {α β : Type*} (f : α → Formula β) (a : α) :
    Proposition.subst f (var a) = f a := rfl

private theorem subst_bot {α β : Type*} (f : α → Formula β) :
    Proposition.subst f (⊥ : Formula α) = ⊥ := rfl

private theorem one_le_size {V : Type*} : ∀ φ : Formula V, 1 ≤ φ.size
  | .atom _ | .falsum => le_rfl
  | .and _ _ | .or _ _ | .imp _ _ => by simp [Proposition.size]

private theorem altDepth_eq_zero_of_size_eq_one {V : Type*} {φ : Formula V} (h : φ.size = 1) :
    Formula.altDepth φ = 0 := by
  cases φ with
  | atom _ | falsum => rfl
  | and a b | or a b | imp a b =>
    have := one_le_size a; have := one_le_size b
    simp [Proposition.size] at h; omega

private theorem altDepth_var_le_one {V : Type*} (v : V) : Formula.altDepth (var v) ≤ 1 := by
  simp [Formula.altDepth, Formula.toDM]

private theorem altDepth_bot_le_one {V : Type*} : Formula.altDepth (⊥ : Formula V) ≤ 1 := by
  simp [Formula.altDepth, Formula.toDM]

private theorem isProof_cut_sublist {V : Type*} {Γ Δ M L : List (Formula V)}
    (hM : IsProof (Γ ++ Δ) M) (hL : IsProof Γ L) (hΔ : ∀ δ ∈ Δ, δ ∈ L) :
    ∃ M', IsProof Γ (M' ++ L) ∧ (∀ φ ∈ M', φ ∈ M) ∧ (∀ φ ∈ M, φ ∈ M' ++ L) ∧
      proofSize M' ≤ proofSize M := by
  induction hM with
  | nil => exact ⟨[], hL, (fun _ h => by cases h), (fun _ h => by cases h), by simp⟩
  | @hyp M₀ φ _ hφ ih =>
    obtain ⟨M', hM', hsub, hcov, hsz⟩ := ih
    rcases List.mem_append.mp hφ with hΓ | hΔ'
    · refine ⟨φ :: M', .hyp hM' hΓ, fun ψ hψ => ?_, fun ψ hψ => ?_, ?_⟩
      · rcases List.mem_cons.mp hψ with rfl | hm'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hsub ψ hm')
      · rcases List.mem_cons.mp hψ with rfl | hm0
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hcov ψ hm0)
      · simp only [proofSize_cons]; omega
    · refine ⟨M', hM', fun ψ hψ => List.mem_cons_of_mem _ (hsub ψ hψ), fun ψ hψ => ?_, ?_⟩
      · rcases List.mem_cons.mp hψ with rfl | hm0
        · exact List.mem_append_right _ (hΔ _ hΔ')
        · exact hcov ψ hm0
      · simp only [proofSize_cons]; omega
  | @ax M₀ φ _ hax ih =>
    obtain ⟨M', hM', hsub, hcov, hsz⟩ := ih
    refine ⟨φ :: M', .ax hM' hax, fun ψ hψ => ?_, fun ψ hψ => ?_, ?_⟩
    · rcases List.mem_cons.mp hψ with rfl | hm'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub ψ hm')
    · rcases List.mem_cons.mp hψ with rfl | hm0
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hcov ψ hm0)
    · simp only [proofSize_cons]; omega
  | @mp M₀ φ ψ _ h1 h2 ih =>
    obtain ⟨M', hM', hsub, hcov, hsz⟩ := ih
    refine ⟨ψ :: M', .mp hM' (hcov φ h1) (hcov (imp φ ψ) h2), fun χ hχ => ?_, fun χ hχ => ?_, ?_⟩
    · rcases List.mem_cons.mp hχ with rfl | hm'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub χ hm')
    · rcases List.mem_cons.mp hχ with rfl | hm0
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hcov χ hm0)
    · simp only [proofSize_cons]; omega

/-- Right-nested disjunction formula `bigOr ls` for a list of edge variables. -/
private def bigOr {V : Type*} : List V → Formula V
  | [] => ⊥
  | x :: xs => .or (var x) (bigOr xs)

private theorem size_bigOr {V : Type*} (ls : List V) : (bigOr ls).size = 2 * ls.length + 1 := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => simp [bigOr, Proposition.size, ih]; omega

private theorem disjuncts_toDM_bigOr_depth_zero {V : Type*} (l : List V) :
    ∀ x ∈ (Formula.toDM (bigOr l)).disjuncts, x.depth = 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    simp only [bigOr, Formula.toDM] at hx
    rw [DMFormula.disjuncts_mkOr_of_isNormal (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact .lit a true
      · exact Formula.isNormal_toDM _)] at hx
    simp only [DMFormula.flattenOr, DMFormula.disjuncts, List.append_nil, List.singleton_append,
      List.mem_cons] at hx
    rcases hx with rfl | ht
    · rfl
    · exact ih x ht

private theorem altDepth_bigOr_le_one {V : Type*} (ls : List V) :
    Formula.altDepth (bigOr ls) ≤ 1 := by
  unfold Formula.altDepth
  cases h : Formula.toDM (bigOr ls) with
  | lit _ _ => simp
  | or gs =>
    have hg0 : ∀ x ∈ gs, x.depth = 0 := fun x hx => by
      have := disjuncts_toDM_bigOr_depth_zero ls x; rw [h] at this; exact this hx
    exact dm_depth_or_le_one gs hg0
  | and gs =>
    have := disjuncts_toDM_bigOr_depth_zero ls (.and gs)
    rw [h] at this
    have h0 := this (by simp [DMFormula.disjuncts])
    omega

private theorem altDepth_imp_le {V : Type*} (A B : Formula V) :
    Formula.altDepth (imp A B) ≤ max (Formula.altDepth A) (Formula.altDepth B) + 1 := by
  unfold Formula.altDepth
  simp only [Formula.toDM, DMFormula.mkImp]
  refine depth_mkOr_le fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · rw [DMFormula.depth_neg]; exact le_max_left ..
  · exact le_max_right ..

private theorem altDepth_or_le {V : Type*} (A B : Formula V) :
    Formula.altDepth (.or A B) ≤ max (Formula.altDepth A) (Formula.altDepth B) + 1 := by
  unfold Formula.altDepth
  simp only [Formula.toDM]
  refine depth_mkOr_le fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact le_max_left ..
  · exact le_max_right ..

private theorem altDepth_neg_le {V : Type*} (A : Formula V) :
    Formula.altDepth (Proposition.neg A) ≤ Formula.altDepth A + 1 := by
  have := altDepth_imp_le A ⊥
  have hbot : Formula.altDepth (⊥ : Formula V) = 0 := rfl
  rw [hbot, Nat.max_zero] at this
  exact this

private theorem derives_taut3_subst {V : Type*} {Γ : List (Formula V)} {D S M : ℕ}
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    (θ : Formula (Fin 3)) (hsz : θ.size ≤ 80) (htaut : ∀ σ, θ.eval σ = true)
    (env : Fin 3 → Formula V) (hdep : ∀ i, Formula.altDepth (env i) ≤ 1)
    (hM : ∀ i, (env i).size ≤ M) :
    DerivesInDepth Γ (Proposition.subst env θ) (D + 1) (S * max 1 M) :=
  ((hT θ hsz htaut).subst env hdep hM).monoHyp (List.nil_subset Γ)

private theorem derives_taut3_inst {V : Type*} {Γ : List (Formula V)} {D S M : ℕ}
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    (θ : Formula (Fin 3)) (hsz : θ.size ≤ 80) (htaut : ∀ σ, θ.eval σ = true)
    (env : Fin 3 → Formula V) (hdep : ∀ i, Formula.altDepth (env i) ≤ 1)
    (hM : ∀ i, (env i).size ≤ M) (φ : Formula V) (hφ : Proposition.subst env θ = φ := by rfl) :
    DerivesInDepth Γ φ (D + 1) (S * max 1 M) :=
  hφ ▸ derives_taut3_subst hT θ hsz htaut env hdep hM

/-- Depth-bounded `Frege` derivation of `e₁ → ¬e₂` from `CNF.countTwo (2 * n + 1)` when `e₁ ≠ e₂`
share endpoint `u`. -/
private theorem derivesInDepth_edge_imp_not_edge {n D S : ℕ} (hD : 4 ≤ D)
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    {u : Fin (2 * n + 1)} {e₁ e₂ : CountEdge (2 * n + 1)}
    (h1 : e₁.val.1 = u ∨ e₁.val.2 = u) (h2 : e₂.val.1 = u ∨ e₂.val.2 = u) (hne : e₁ ≠ e₂) :
    DerivesInDepth ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (imp (var e₁) (Proposition.neg (var e₂))) (D + 1) (S + 20) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  have hother : ∀ e : CountEdge (2 * n + 1), (e.val.1 = u ∨ e.val.2 = u) →
      ∃ (v : Fin (2 * n + 1)) (huv : u ≠ v), countEdgeOfNe u v huv = e := by
    intro e he
    rcases he with h1' | h2'
    · exact ⟨e.val.2, h1' ▸ e.property.ne, (countEdgeOfNe_eq_edge_iff _ e).mpr (Or.inl ⟨h1'.symm,
        rfl⟩)⟩
    · exact ⟨e.val.1, h2' ▸ e.property.ne.symm,
        (countEdgeOfNe_eq_edge_iff _ e).mpr (Or.inr ⟨h2'.symm, rfl⟩)⟩
  obtain ⟨v₁, hv1, rfl⟩ := hother e₁ h1
  obtain ⟨v₂, hv2, rfl⟩ := hother e₂ h2
  have hvne : v₁ ≠ v₂ := fun hEq => hne (by subst hEq; rfl)
  have hclForm : ∀ {a b : CountEdge (2 * n + 1)}, a ≠ b →
      Clause.toFormula [(a, false), (b, false)] = imp (var a) (imp (var b) ⊥) := fun {a b} hab => by
    have hnd : ([(a, false), (b, false)] : Clause (CountEdge (2 * n + 1))).dedup =
        [(a, false), (b, false)] := List.Nodup.dedup (by simp [hab])
    simp [Clause.toFormula, hnd, Literal.negFormula, imps]
  have hdep_form : ∀ a b : CountEdge (2 * n + 1),
      Formula.altDepth (imp (var a) (Proposition.neg (var b))) ≤ 2 := fun a b => by
    have h1' := altDepth_imp_le (var a) (Proposition.neg (var b))
    have h2' := altDepth_neg_le (var b)
    have ha : Formula.altDepth (var a) = 0 := rfl
    have hb : Formula.altDepth (var b) = 0 := rfl
    omega
  rcases lt_or_gt_of_ne hvne with hlt | hgt
  · have hmem : imp (var (countEdgeOfNe u v₁ hv1))
        (Proposition.neg (var (countEdgeOfNe u v₂ hv2))) ∈ Γ := by
      refine List.mem_map.mpr ⟨CNF.atMostOneClause u v₁ v₂ hv1 hv2,
        CNF.mem_countTwo.mpr (Or.inr ⟨u, v₁, v₂, hlt, hv1, hv2, rfl⟩), ?_⟩
      exact hclForm hne
    exact (DerivesInDepth.dHyp hmem).mono ((hdep_form _ _).trans (by omega))
      (by simp [Proposition.size])
  · have hmem : imp (var (countEdgeOfNe u v₂ hv2))
        (Proposition.neg (var (countEdgeOfNe u v₁ hv1))) ∈ Γ := by
      refine List.mem_map.mpr ⟨CNF.atMostOneClause u v₂ v₁ hv2 hv1,
        CNF.mem_countTwo.mpr (Or.inr ⟨u, v₂, v₁, hgt, hv2, hv1, rfl⟩), ?_⟩
      exact hclForm hne.symm
    let θ : Formula (Fin 3) := imp (imp (var 0) (imp (var 1) ⊥)) (imp (var 1) (imp (var 0) ⊥))
    have hflip := derives_taut3_inst (Γ := Γ) hT θ (by decide) (fun σ => by
        simp only [θ, Proposition.eval_imp_bool, Proposition.eval_bot_bool, eval_var]
        cases σ 0 <;> cases σ 1 <;> rfl)
      ![var (countEdgeOfNe u v₂ hv2), var (countEdgeOfNe u v₁ hv1), ⊥]
      (fun i => by
        fin_cases i
        · exact altDepth_var_le_one _
        · exact altDepth_var_le_one _
        · exact altDepth_bot_le_one)
      (M := 1) (fun i => by fin_cases i <;> simp)
      (imp (imp (var (countEdgeOfNe u v₂ hv2)) (Proposition.neg (var (countEdgeOfNe u v₁ hv1))))
        (imp (var (countEdgeOfNe u v₁ hv1)) (Proposition.neg (var (countEdgeOfNe u v₂ hv2)))))
    have hmp := hflip.dMp (DerivesInDepth.dHyp hmem)
    exact hmp.mono (by
      have := hdep_form (countEdgeOfNe u v₂ hv2) (countEdgeOfNe u v₁ hv1)
      have := hdep_form (countEdgeOfNe u v₁ hv1) (countEdgeOfNe u v₂ hv2)
      omega)
      (by simp [Proposition.size])

/-- Depth-bounded `Frege` derivation of `e₁ → ¬(bigOr ls)` from `CNF.countTwo (2 * n + 1)`. -/
private theorem derivesInDepth_edge_imp_not_bigOr {n D S : ℕ} (hD : 4 ≤ D) (hS : 100 ≤ S)
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    {u : Fin (2 * n + 1)} {e₁ : CountEdge (2 * n + 1)} (he₁ : e₁.val.1 = u ∨ e₁.val.2 = u) :
    ∀ ls : List (CountEdge (2 * n + 1)),
      (∀ e ∈ ls, (e.val.1 = u ∨ e.val.2 = u) ∧ e ≠ e₁) →
      DerivesInDepth ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (imp (var e₁) (Proposition.neg (bigOr ls))) (D + 2)
        ((ls.length + 1) * (S * (4 * ls.length + 10) + 40)) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  intro ls
  induction ls with
  | nil =>
    intro _
    let θ : Formula (Fin 3) := imp (var 0) (imp ⊥ ⊥)
    have h := derives_taut3_inst (Γ := Γ) hT θ (by decide)
      (fun σ => by simp [θ, Proposition.eval_imp_bool, Proposition.eval_bot_bool]) ![var e₁, ⊥, ⊥]
      (fun i => by
        fin_cases i
        · exact altDepth_var_le_one _
        · exact altDepth_bot_le_one
        · exact altDepth_bot_le_one)
      (M := 1) (fun i => by fin_cases i <;> simp)
      (imp (var e₁) (Proposition.neg (bigOr [])))
    exact h.mono (by omega) (by simp; nlinarith)
  | cons a t ih =>
    intro hall
    obtain ⟨ha_inc, ha_ne⟩ := hall a (List.mem_cons_self ..)
    have h1 := derivesInDepth_edge_imp_not_edge hD hT he₁ ha_inc ha_ne.symm
    have h2 := ih fun e he => hall e (List.mem_cons_of_mem _ he)
    let θ : Formula (Fin 3) :=
      imp (imp (var 0) (Proposition.neg (var 1)))
        (imp (imp (var 0) (Proposition.neg (var 2)))
          (imp (var 0) (Proposition.neg (.or (var 1) (var 2)))))
    have hstep := derives_taut3_inst (Γ := Γ) hT θ (by decide)
      (fun σ => by
        simp only [θ, Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_or_bool,
          Proposition.eval_bot_bool, eval_var]
        cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
      ![var e₁, var a, bigOr t]
      (fun i => by
        fin_cases i
        · exact altDepth_var_le_one _
        · exact altDepth_var_le_one _
        · exact altDepth_bigOr_le_one t)
      (M := 2 * t.length + 1)
      (fun i => by
        fin_cases i
        · simp
        · simp
        · change (bigOr t).size ≤ _; rw [size_bigOr])
      (imp (imp (var e₁) (Proposition.neg (var a)))
        (imp (imp (var e₁) (Proposition.neg (bigOr t)))
          (imp (var e₁) (Proposition.neg (bigOr (a :: t))))))
    have hmp := (hstep.dMp h1).dMp h2
    have hdep_mid : Formula.altDepth (imp (imp (var e₁) (Proposition.neg (bigOr t)))
        (imp (var e₁) (Proposition.neg (bigOr (a :: t))))) ≤ 4 := by
      have ha1 := altDepth_imp_le (var e₁) (Proposition.neg (bigOr t))
      have ha2 := altDepth_neg_le (bigOr t)
      have ha3 := altDepth_bigOr_le_one t
      have ha4 := altDepth_imp_le (var e₁) (Proposition.neg (bigOr (a :: t)))
      have ha5 := altDepth_neg_le (bigOr (a :: t))
      have ha6 : Formula.altDepth (bigOr (a :: t)) ≤ 1 := altDepth_bigOr_le_one (a :: t)
      have ha0 : Formula.altDepth (var e₁) = 0 := rfl
      have htot := altDepth_imp_le (imp (var e₁) (Proposition.neg (bigOr t)))
        (imp (var e₁) (Proposition.neg (bigOr (a :: t))))
      omega
    have hdep_end : Formula.altDepth (imp (var e₁) (Proposition.neg (bigOr (a :: t)))) ≤ 3 := by
      have ha4 := altDepth_imp_le (var e₁) (Proposition.neg (bigOr (a :: t)))
      have ha5 := altDepth_neg_le (bigOr (a :: t))
      have ha6 := altDepth_bigOr_le_one (a :: t)
      have ha0 : Formula.altDepth (var e₁) = 0 := rfl
      omega
    refine hmp.mono (by omega) ?_
    have hmax : max 1 (2 * t.length + 1) = 2 * t.length + 1 := by omega
    rw [hmax]
    have hsz1 : (imp (imp (var e₁) (Proposition.neg (bigOr t)))
        (imp (var e₁) (Proposition.neg (bigOr (a :: t))))).size ≤ 4 * t.length + 16 := by
      simp only [Proposition.size, size_bigOr, List.length_cons]; omega
    have hsz2 : (imp (var e₁) (Proposition.neg (bigOr (a :: t)))).size ≤
        2 * t.length + 8 := by
      simp only [Proposition.size, size_bigOr, List.length_cons]; omega
    simp only [List.length_cons]
    have hmono : (t.length + 1) * (S * (4 * t.length + 10) + 40) ≤
        (t.length + 1) * (S * (4 * (t.length + 1) + 10) + 40) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left S (by omega)) _)
    have hrem : S * (2 * t.length + 1) + (S + 20) + (4 * t.length + 16) + (2 * t.length + 8) ≤
        S * (4 * (t.length + 1) + 10) + 40 := by nlinarith
    nlinarith

/-- Depth-bounded `Frege` derivation of `(bigOr ls₁) → ¬(bigOr ls₂)` from `CNF.countTwo` for
disjoint lists of edges incident to vertex `u`. -/
private theorem derivesInDepth_bigOr_imp_not_bigOr {n D S : ℕ} (hD : 4 ≤ D) (hS : 100 ≤ S)
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    {u : Fin (2 * n + 1)} (ls₂ : List (CountEdge (2 * n + 1)))
    (hls₂ : ∀ e ∈ ls₂, e.val.1 = u ∨ e.val.2 = u) :
    ∀ ls₁ : List (CountEdge (2 * n + 1)),
      (∀ e ∈ ls₁, (e.val.1 = u ∨ e.val.2 = u) ∧ e ∉ ls₂) →
      DerivesInDepth ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (imp (bigOr ls₁) (Proposition.neg (bigOr ls₂))) (D + 2)
        ((ls₁.length + 1) * (ls₂.length + 2) *
          (S * (4 * ls₁.length + 4 * ls₂.length + 20) + 80)) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  intro ls₁
  induction ls₁ with
  | nil =>
    intro _
    let θ : Formula (Fin 3) := imp ⊥ (Proposition.neg (var 0))
    have h := derives_taut3_inst (Γ := Γ) hT θ (by decide)
      (fun σ => by simp [θ, Proposition.eval_imp_bool, Proposition.eval_bot_bool])
      ![bigOr ls₂, ⊥, ⊥]
      (fun i => by
        fin_cases i
        · exact altDepth_bigOr_le_one ls₂
        · exact altDepth_bot_le_one
        · exact altDepth_bot_le_one)
      (M := 2 * ls₂.length + 1)
      (fun i => by
        fin_cases i
        · change (bigOr ls₂).size ≤ _; rw [size_bigOr]
        · simp
        · simp)
      (imp (bigOr []) (Proposition.neg (bigOr ls₂)))
    refine h.mono (by omega) ?_
    have hmax : max 1 (2 * ls₂.length + 1) = 2 * ls₂.length + 1 := by omega
    rw [hmax]; simp only [List.length_nil]
    have h1 : S * (2 * ls₂.length + 1) ≤ S * (4 * 0 + 4 * ls₂.length + 20) + 80 := by nlinarith
    have h2 : S * (4 * 0 + 4 * ls₂.length + 20) + 80 ≤
        (0 + 1) * (ls₂.length + 2) * (S * (4 * 0 + 4 * ls₂.length + 20) + 80) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  | cons a t ih =>
    intro hall
    obtain ⟨ha_inc, ha_not⟩ := hall a (List.mem_cons_self ..)
    have h1 := derivesInDepth_edge_imp_not_bigOr hD hS hT ha_inc ls₂ fun e he =>
      ⟨hls₂ e he, fun hEq => ha_not (hEq ▸ he)⟩
    have h2 := ih fun e he => hall e (List.mem_cons_of_mem _ he)
    let θ : Formula (Fin 3) :=
      imp (imp (var 0) (Proposition.neg (var 2)))
        (imp (imp (var 1) (Proposition.neg (var 2)))
          (imp (.or (var 0) (var 1)) (Proposition.neg (var 2))))
    let M := max (2 * t.length + 1) (2 * ls₂.length + 1)
    have hstep := derives_taut3_inst (Γ := Γ) hT θ (by decide)
      (fun σ => by
        simp only [θ, Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_or_bool,
          Proposition.eval_bot_bool, eval_var]
        cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
      ![var a, bigOr t, bigOr ls₂]
      (fun i => by
        fin_cases i
        · exact altDepth_var_le_one _
        · exact altDepth_bigOr_le_one t
        · exact altDepth_bigOr_le_one ls₂)
      (M := M) (fun i => by
        fin_cases i
        · dsimp only [M]; simp
        · change (bigOr t).size ≤ M; dsimp only [M]; rw [size_bigOr]; exact le_max_left ..
        · change (bigOr ls₂).size ≤ M; dsimp only [M]; rw [size_bigOr]; exact le_max_right ..)
      (imp (imp (var a) (Proposition.neg (bigOr ls₂)))
        (imp (imp (bigOr t) (Proposition.neg (bigOr ls₂)))
          (imp (bigOr (a :: t)) (Proposition.neg (bigOr ls₂)))))
    have hmp := (hstep.dMp h1).dMp h2
    have hdep_mid : Formula.altDepth (imp (imp (bigOr t) (Proposition.neg (bigOr ls₂)))
        (imp (bigOr (a :: t)) (Proposition.neg (bigOr ls₂)))) ≤ 4 := by
      have ha1 := altDepth_imp_le (bigOr t) (Proposition.neg (bigOr ls₂))
      have ha2 := altDepth_neg_le (bigOr ls₂)
      have ha3 := altDepth_bigOr_le_one t
      have ha4 := altDepth_bigOr_le_one ls₂
      have ha5 := altDepth_imp_le (bigOr (a :: t)) (Proposition.neg (bigOr ls₂))
      have ha6 : Formula.altDepth (bigOr (a :: t)) ≤ 1 := altDepth_bigOr_le_one (a :: t)
      have htot := altDepth_imp_le (imp (bigOr t) (Proposition.neg (bigOr ls₂)))
        (imp (bigOr (a :: t)) (Proposition.neg (bigOr ls₂)))
      omega
    have hdep_end : Formula.altDepth (imp (bigOr (a :: t)) (Proposition.neg (bigOr ls₂))) ≤ 3 := by
      have ha5 := altDepth_imp_le (bigOr (a :: t)) (Proposition.neg (bigOr ls₂))
      have ha2 := altDepth_neg_le (bigOr ls₂)
      have ha4 := altDepth_bigOr_le_one ls₂
      have ha6 := altDepth_bigOr_le_one (a :: t)
      omega
    refine hmp.mono (by omega) ?_
    have hM_le : max 1 M ≤ 2 * t.length + 2 * ls₂.length + 2 := by dsimp only [M]; omega
    have hsz1 : (imp (imp (bigOr t) (Proposition.neg (bigOr ls₂)))
        (imp (bigOr (a :: t)) (Proposition.neg (bigOr ls₂)))).size ≤
        4 * t.length + 4 * ls₂.length + 20 := by
      simp only [Proposition.size, size_bigOr, List.length_cons]; omega
    have hsz2 : (imp (bigOr (a :: t)) (Proposition.neg (bigOr ls₂))).size ≤
        2 * t.length + 2 * ls₂.length + 10 := by
      simp only [Proposition.size, size_bigOr, List.length_cons]; omega
    simp only [List.length_cons]
    have hSstep : S * max 1 M ≤ S * (2 * t.length + 2 * ls₂.length + 2) :=
      Nat.mul_le_mul_left S hM_le
    set B_next := S * (4 * (t.length + 1) + 4 * ls₂.length + 20) + 80
    have hih_mono : (t.length + 1) * (ls₂.length + 2) *
        (S * (4 * t.length + 4 * ls₂.length + 20) + 80) ≤
        (t.length + 1) * (ls₂.length + 2) * B_next :=
      Nat.mul_le_mul_left _ (by dsimp only [B_next]; nlinarith)
    have h1_le : (ls₂.length + 1) * (S * (4 * ls₂.length + 10) + 40) ≤
        (ls₂.length + 1) * B_next :=
      Nat.mul_le_mul_left _ (by dsimp only [B_next]; nlinarith)
    have hrem : S * (2 * t.length + 2 * ls₂.length + 2) +
        (4 * t.length + 4 * ls₂.length + 20) + (2 * t.length + 2 * ls₂.length + 10) ≤ B_next := by
      dsimp only [B_next]; nlinarith
    have hsum_eq : (t.length + 1 + 1) * (ls₂.length + 2) * B_next =
        (t.length + 1) * (ls₂.length + 2) * B_next + (ls₂.length + 1) * B_next + B_next := by ring
    rw [hsum_eq]; omega

/-- Depth-bounded `Frege` derivation of `var e → bigOr ls` whenever `e ∈ ls`. -/
private theorem derivesInDepth_var_imp_bigOr {V : Type*} {Γ : List (Formula V)} {D S : ℕ}
    (hD : 4 ≤ D) (hS : 100 ≤ S)
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    {e : V} :
    ∀ ls : List V, e ∈ ls →
      DerivesInDepth Γ (imp (var e) (bigOr ls)) (D + 2)
        ((ls.length + 1) * (S * (4 * ls.length + 6) + 20)) := by
  intro ls
  induction ls with
  | nil => intro h; cases h
  | cons a t ih =>
    intro hm
    rcases List.mem_cons.mp hm with rfl | ht
    · let θ : Formula (Fin 3) := imp (var 0) (.or (var 0) (var 1))
      have h := derives_taut3_inst (Γ := Γ) hT θ (by decide)
        (fun σ => by
          simp only [θ, Proposition.eval_imp_bool, Proposition.eval_or_bool, eval_var]
          cases σ 0 <;> cases σ 1 <;> rfl)
        ![var e, bigOr t, ⊥]
        (fun i => by
          fin_cases i
          · exact altDepth_var_le_one _
          · exact altDepth_bigOr_le_one t
          · exact altDepth_bot_le_one)
        (M := 2 * t.length + 1)
        (fun i => by
          fin_cases i
          · simp
          · change (bigOr t).size ≤ _; rw [size_bigOr]
          · simp)
        (imp (var e) (bigOr (e :: t)))
      refine h.mono (by omega) ?_
      have hmax : max 1 (2 * t.length + 1) = 2 * t.length + 1 := by omega
      rw [hmax]; simp only [List.length_cons]
      have h1 : S * (2 * t.length + 1) ≤ S * (4 * (t.length + 1) + 6) + 20 := by nlinarith
      exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
    · have hih := ih ht
      let θ : Formula (Fin 3) := imp (imp (var 0) (var 2)) (imp (var 0) (.or (var 1) (var 2)))
      have hstep := derives_taut3_inst (Γ := Γ) hT θ (by decide)
        (fun σ => by
          simp only [θ, Proposition.eval_imp_bool, Proposition.eval_or_bool, eval_var]
          cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
        ![var e, var a, bigOr t]
        (fun i => by
          fin_cases i
          · exact altDepth_var_le_one _
          · exact altDepth_var_le_one _
          · exact altDepth_bigOr_le_one t)
        (M := 2 * t.length + 1)
        (fun i => by
          fin_cases i
          · simp
          · simp
          · change (bigOr t).size ≤ _; rw [size_bigOr])
        (imp (imp (var e) (bigOr t)) (imp (var e) (bigOr (a :: t))))
      have hmp := hstep.dMp hih
      have hdep_end : Formula.altDepth (imp (var e) (bigOr (a :: t))) ≤ 2 := by
        have h1 := altDepth_imp_le (var e) (bigOr (a :: t))
        have h2 := altDepth_bigOr_le_one (a :: t)
        have h0 : Formula.altDepth (var e) = 0 := rfl
        omega
      refine hmp.mono (by omega) ?_
      have hmax : max 1 (2 * t.length + 1) = 2 * t.length + 1 := by omega
      rw [hmax]
      have hsz : (imp (var e) (bigOr (a :: t))).size ≤ 2 * t.length + 6 := by
        simp [Proposition.size, size_bigOr]; omega
      simp only [List.length_cons]
      have hmono : (t.length + 1) * (S * (4 * t.length + 6) + 20) ≤
          (t.length + 1) * (S * (4 * (t.length + 1) + 6) + 20) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      have hrem : S * (2 * t.length + 1) + (2 * t.length + 6) ≤
          S * (4 * (t.length + 1) + 6) + 20 := by nlinarith
      nlinarith

private theorem size_imps_neg_vars_le {V : Type*} (l : List V) :
    (imps (l.map fun b => Proposition.neg (var b)) ⊥).size ≤ 4 * l.length + 1 := by
  induction l with
  | nil => simp
  | cons b tl iht =>
    have hb : (Proposition.neg (var b)).size = 3 := rfl
    simp only [List.map_cons, Formula.imps_cons, Proposition.size, List.length_cons]
    omega

private theorem altDepth_le_one_of_disjuncts_depth_zero {V : Type*} (φ : Formula V)
    (hdisj : ∀ x ∈ (Formula.toDM φ).disjuncts, x.depth = 0) : Formula.altDepth φ ≤ 1 := by
  unfold Formula.altDepth
  cases h : Formula.toDM φ with
  | lit _ _ => simp
  | or gs => exact dm_depth_or_le_one gs fun x hx => hdisj x (by rw [h]; exact hx)
  | and gs => have := hdisj (.and gs) (by rw [h]; simp [DMFormula.disjuncts]); omega

/-- Depth-bounded `Frege` derivation of `imps (ls.map negFormula) ⊥ → target` when every
`a ∈ ls` derives `var a → target`. -/
private theorem derivesInDepth_imps_neg_imp_target {V : Type*} {Γ : List (Formula V)} {D S M B : ℕ}
    (hD : 4 ≤ D) (hS : 100 ≤ S)
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    (target : Formula V) (ht_dep : Formula.altDepth target ≤ 1) (ht_sz : target.size ≤ M) :
    ∀ ls : List V, (∀ a ∈ ls, DerivesInDepth Γ (imp (var a) target) (D + 2) B) →
      DerivesInDepth Γ
        (imp (imps (ls.map fun a => Proposition.neg (var a)) ⊥) target) (D + 2)
        ((ls.length + 1) * (B + S * (6 * ls.length + 2 * M + 6) + 8 * ls.length + 4 * M + 20)) := by
  intro ls
  induction ls with
  | nil =>
    intro _
    let θ : Formula (Fin 3) := imp ⊥ (var 0)
    have h := derives_taut3_inst (Γ := Γ) hT θ (by decide)
      (fun σ => by simp [θ, Proposition.eval_imp_bool, Proposition.eval_bot_bool])
      ![target, ⊥, ⊥]
      (fun i => by
        fin_cases i
        · exact ht_dep
        · exact altDepth_bot_le_one
        · exact altDepth_bot_le_one)
      (M := max 1 M) (fun i => by
        fin_cases i
        · change target.size ≤ _; exact ht_sz.trans (le_max_right ..)
        · simp
        · simp)
      (imp (imps (([] : List V).map fun a => Proposition.neg (var a)) ⊥) target)
    refine h.mono (by omega) ?_
    have hm : max 1 (max 1 M) ≤ M + 1 := by omega
    have h1 : S * max 1 (max 1 M) ≤ S * (M + 1) := Nat.mul_le_mul_left S hm
    simp only [List.length_nil]; nlinarith
  | cons a t ih =>
    intro hall
    have h1 := hall a (List.mem_cons_self ..)
    have h2 := ih fun b hb => hall b (List.mem_cons_of_mem _ hb)
    set rest := imps (t.map fun b => Proposition.neg (var b)) ⊥
    have hrest_dep : Formula.altDepth rest ≤ 1 := by
      have hrec : ∀ l : List V,
          Formula.altDepth (imps (l.map fun b => Proposition.neg (var b)) ⊥) ≤ 1 := by
        intro l
        have hdisj : ∀ x ∈ (Formula.toDM (imps (l.map fun b =>
            Proposition.neg (var b)) ⊥)).disjuncts, x.depth = 0 := by
          induction l with
          | nil => intro x hx; cases hx
          | cons b l' ihl =>
            intro x hx
            simp only [List.map_cons, Formula.imps_cons] at hx
            change x ∈ (DMFormula.mkImp (Formula.toDM (Proposition.neg (var b)))
              (Formula.toDM (imps (l'.map fun b => Proposition.neg (var b)) ⊥))).disjuncts at hx
            rw [DMFormula.mkImp, DMFormula.disjuncts_mkOr_of_isNormal (fun y hy => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl
              · exact (Formula.isNormal_toDM _).neg
              · exact Formula.isNormal_toDM _)] at hx
            simp only [DMFormula.flattenOr, List.append_nil] at hx
            rcases List.mem_append.mp hx with hneg | htl
            · have hnn : (Formula.toDM (Proposition.neg (var b))).neg = DMFormula.lit b true := by
                simp [Formula.toDM, DMFormula.mkImp, DMFormula.mkOr,
                  DMFormula.flattenOr, DMFormula.disjuncts]
              rw [hnn] at hneg
              simp only [DMFormula.disjuncts, List.mem_singleton] at hneg; subst hneg; rfl
            · exact ihl x htl
        exact altDepth_le_one_of_disjuncts_depth_zero _ hdisj
      exact hrec t
    have hrest_sz : rest.size ≤ 4 * t.length + 1 := size_imps_neg_vars_le t
    let θ : Formula (Fin 3) :=
      imp (imp (var 0) (var 2))
        (imp (imp (var 1) (var 2))
          (imp (imp (Proposition.neg (var 0)) (var 1)) (var 2)))
    let M' := max (4 * t.length + 1) M
    have hstep := derives_taut3_inst (Γ := Γ) hT θ (by decide)
      (fun σ => by
        simp only [θ, Proposition.neg, Proposition.eval_imp_bool,
          Proposition.eval_bot_bool, eval_var]
        cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
      ![var a, rest, target]
      (fun i => by
        fin_cases i
        · exact altDepth_var_le_one _
        · exact hrest_dep
        · exact ht_dep)
      (M := M')
      (fun i => by
        fin_cases i
        · dsimp only [M']; simp
        · change rest.size ≤ M'; dsimp only [M']; exact hrest_sz.trans (le_max_left ..)
        · change target.size ≤ M'; dsimp only [M']; exact ht_sz.trans (le_max_right ..))
      (imp (imp (var a) target)
        (imp (imp rest target)
          (imp (imps ((a :: t).map fun b => Proposition.neg (var b)) ⊥) target)))
    have hmp := (hstep.dMp h1).dMp h2
    have hdep_neg_rest : Formula.altDepth (imp (Proposition.neg (var a)) rest) ≤ 2 := by
      have := altDepth_imp_le (Proposition.neg (var a)) rest
      have := altDepth_neg_le (var a)
      have h0 : Formula.altDepth (var a) = 0 := rfl
      omega
    have hdep_end : Formula.altDepth
        (imp (imps ((a :: t).map fun b => Proposition.neg (var b)) ⊥) target) ≤ 3 := by
      change Formula.altDepth (imp (imp (Proposition.neg (var a)) rest) target) ≤ 3
      have := altDepth_imp_le (imp (Proposition.neg (var a)) rest) target; omega
    have hdep_mid : Formula.altDepth (imp (imp rest target)
        (imp (imps ((a :: t).map fun b => Proposition.neg (var b)) ⊥) target)) ≤ 4 := by
      have := altDepth_imp_le rest target
      have := altDepth_imp_le (imp rest target)
        (imp (imps ((a :: t).map fun b => Proposition.neg (var b)) ⊥) target)
      omega
    refine hmp.mono (by omega) ?_
    have hM'_le : max 1 M' ≤ 4 * t.length + M + 2 := by dsimp only [M']; omega
    have hSstep : S * max 1 M' ≤ S * (4 * t.length + M + 2) := Nat.mul_le_mul_left S hM'_le
    have hsz_mid : (imp (imp rest target)
        (imp (imps ((a :: t).map fun b => Proposition.neg (var b)) ⊥) target)).size ≤
        8 * t.length + 2 * M + 12 := by
      change (imp (imp rest target)
        (imp (imp (Proposition.neg (var a)) rest) target)).size ≤ 8 * t.length + 2 * M + 12
      have ha : (Proposition.neg (var a)).size = 3 := rfl
      simp only [Proposition.size]; omega
    have hsz_end : (imp (imps ((a :: t).map fun b => Proposition.neg (var b)) ⊥) target).size ≤
        4 * t.length + M + 6 := by
      change (imp (imp (Proposition.neg (var a)) rest) target).size ≤ 4 * t.length + M + 6
      have ha : (Proposition.neg (var a)).size = 3 := rfl
      simp only [Proposition.size]; omega
    simp only [List.length_cons]
    set B_next := B + S * (6 * (t.length + 1) + 2 * M + 6) + 8 * (t.length + 1) + 4 * M + 20
    have hih_mono : (t.length + 1) *
        (B + S * (6 * t.length + 2 * M + 6) + 8 * t.length + 4 * M + 20) ≤
        (t.length + 1) * B_next :=
      Nat.mul_le_mul_left _ (by dsimp only [B_next]; nlinarith)
    have hrem : S * (4 * t.length + M + 2) + B + (8 * t.length + 2 * M + 12) +
        (4 * t.length + M + 6) ≤ B_next := by
      dsimp only [B_next]; nlinarith
    have hsum_eq : (t.length + 1 + 1) * B_next = (t.length + 1) * B_next + B_next := by ring
    omega

private def vEdgesUp (n : ℕ) (r c : Fin (2 * n + 1)) : List (CountEdge (2 * n + 1)) :=
  if 0 < r.val then vEdges n (r.val - 1) c else []

private theorem length_vEdgesUp_le (n : ℕ) (r c : Fin (2 * n + 1)) :
    (vEdgesUp n r c).length ≤ 2 * n + 1 := by
  unfold vEdgesUp; split_ifs
  · exact length_vEdges_le n (r.val - 1) c
  · simp

private theorem vEdgesUp_incident {n : ℕ} {r c : Fin (2 * n + 1)} {e : CountEdge (2 * n + 1)}
    (he : e ∈ vEdgesUp n r c) : e.val.1 = c ∨ e.val.2 = c := by
  unfold vEdgesUp at he; split_ifs at he
  · exact vEdges_incident he
  · cases he

private theorem not_mem_vEdgesUp_self {n : ℕ} {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    countEdgeOfNe r c (by intro h; subst h; omega) ∉ vEdgesUp n r c :=
  not_mem_vEdges_self hrc

/-- Depth-bounded `Frege` derivation of `bigOr (hEdges n u u.1) ∨ bigOr (if 0 < u.1 then ...)`
from `CNF.countTwo (2 * n + 1)`. -/
private theorem derivesInDepth_diag_or {n D S : ℕ} (hD : 4 ≤ D) (hS : 100 ≤ S)
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    (u : Fin (2 * n + 1)) :
    let H := bigOr (hEdges n u u.val)
    let V := bigOr (if 0 < u.val then vEdges n (u.val - 1) u else [])
    DerivesInDepth ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) (.or H V) (D + 2)
      ((2 * n + 2) ^ 2 * (S * (32 * n + 100) + 200)) := by
  intro H V
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  let target : Formula (CountEdge (2 * n + 1)) := .or H V
  have ht_dep : Formula.altDepth target ≤ 1 := altDepth_le_one_of_disjuncts_depth_zero target
    fun x hx => by
      simp only [target, Formula.toDM] at hx
      rw [DMFormula.disjuncts_mkOr_of_isNormal (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> exact Formula.isNormal_toDM _)] at hx
      simp only [DMFormula.flattenOr, List.append_nil] at hx
      exact (List.mem_append.mp hx).elim (disjuncts_toDM_bigOr_depth_zero _ x)
        (disjuncts_toDM_bigOr_depth_zero _ x)
  have hH_len : (hEdges n u u.val).length ≤ 2 * n + 1 := length_hEdges_le n u u.val
  have hV_len : (vEdgesUp n u u).length ≤ 2 * n + 1 := length_vEdgesUp_le n u u
  have ht_sz : target.size ≤ 8 * n + 7 := by
    simp only [target, H, V, Proposition.size, size_bigOr]
    have : (if 0 < u.val then vEdges n (u.val - 1) u else []).length ≤ 2 * n + 1 := hV_len
    omega
  let alEdges : List (CountEdge (2 * n + 1)) :=
    ((CNF.atLeastOneClause u).dedup).map Prod.fst
  have hal_len : alEdges.length ≤ 2 * n + 1 := by
    dsimp only [alEdges]; rw [List.length_map]
    refine (List.Sublist.length_le (List.dedup_sublist _)).trans ?_
    unfold CNF.atLeastOneClause
    exact (List.length_filterMap_le _ _).trans (by simp)
  have hal_eq : Clause.toFormula (CNF.atLeastOneClause u) =
      imps (alEdges.map fun a => Proposition.neg (var a)) ⊥ := by
    unfold Clause.toFormula
    congr 1
    dsimp only [alEdges]
    rw [List.map_map]
    refine List.map_congr_left fun l hl => ?_
    have hmem := (List.mem_dedup.mp hl)
    unfold CNF.atLeastOneClause at hmem
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hmem
    obtain ⟨v, hv⟩ := hmem
    split_ifs at hv with huv
    · injection hv with hEq; subst hEq; rfl
  have hhyp : imps (alEdges.map fun a => Proposition.neg (var a)) ⊥ ∈ Γ := by
    rw [← hal_eq]
    exact List.mem_map.mpr ⟨CNF.atLeastOneClause u, CNF.mem_countTwo.mpr (Or.inl ⟨u, rfl⟩), rfl⟩
  have hlift_or : ∀ (a : CountEdge (2 * n + 1)) (ls : List (CountEdge (2 * n + 1)))
      (hls : ls.length ≤ 2 * n + 1) (ha : a ∈ ls) (i : Fin 3)
      (hi : ![var a, H, V] i = bigOr ls)
      (htaut : ∀ σ : Fin 3 → Bool,
        (imp (imp (var 0) (var i)) (imp (var 0) (.or (var 1) (var 2)))).eval σ = true),
      DerivesInDepth Γ (imp (var a) target) (D + 2)
        ((2 * n + 2) * (S * (8 * n + 20) + 40)) := by
    intro a ls hls ha i hi htaut
    have hd := derivesInDepth_var_imp_bigOr (Γ := Γ) hD hS hT ls ha
    let θ : Formula (Fin 3) := imp (imp (var 0) (var i)) (imp (var 0) (.or (var 1) (var 2)))
    have hstep := derives_taut3_inst (Γ := Γ) hT θ (by fin_cases i <;> decide) htaut
      ![var a, H, V]
      (fun j => by
        fin_cases j
        · exact altDepth_var_le_one _
        · exact altDepth_bigOr_le_one _
        · exact altDepth_bigOr_le_one _)
      (M := 4 * n + 3)
      (fun j => by
        fin_cases j
        · simp
        · change (bigOr _).size ≤ _; rw [size_bigOr]; omega
        · change (bigOr _).size ≤ _; rw [size_bigOr]
          have : (if 0 < u.val then vEdges n (u.val - 1) u else []).length ≤ 2 * n + 1 := hV_len
          omega)
      (imp (imp (var a) (bigOr ls)) (imp (var a) target))
      (by simp only [θ, subst_imp, subst_or, subst_var, hi, target]; rfl)
    have hmp := hstep.dMp hd
    have hdep_e : Formula.altDepth (imp (var a) target) ≤ 2 := by
      have := altDepth_imp_le (var a) target
      have h0 : Formula.altDepth (var a) = 0 := rfl; omega
    refine hmp.mono (by omega) ?_
    have hmax : max 1 (4 * n + 3) = 4 * n + 3 := by omega
    rw [hmax]
    have hsz_e : (imp (var a) target).size ≤ 8 * n + 9 := by simp only [Proposition.size]; omega
    have hmono : (ls.length + 1) * (S * (4 * ls.length + 6) + 20) ≤
        (2 * n + 2) * (S * (8 * n + 10) + 20) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left S (by omega)) _)
    nlinarith
  have hvar : ∀ a ∈ alEdges, DerivesInDepth Γ (imp (var a) target) (D + 2)
      ((2 * n + 2) * (S * (8 * n + 20) + 40)) := by
    intro a ha
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
    have hmem := List.mem_dedup.mp hl
    unfold CNF.atLeastOneClause at hmem
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hmem
    obtain ⟨v, hv⟩ := hmem
    split_ifs at hv with huv
    · injection hv with hEq; subst hEq
      rcases List.mem_append.mp (mem_hEdges_or_vEdges_diag u v huv) with h1 | h2
      · exact hlift_or _ (hEdges n u u.val) hH_len h1 1 rfl fun σ => by
          simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, eval_var]
          cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl
      · exact hlift_or _ (vEdgesUp n u u) hV_len h2 2 rfl fun σ => by
          simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, eval_var]
          cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl
  have himp := derivesInDepth_imps_neg_imp_target (Γ := Γ) hD hS hT target ht_dep ht_sz alEdges hvar
  have hmp := himp.dMp (DerivesInDepth.dHyp hhyp)
  have hhyp_dep : Formula.altDepth (imps (alEdges.map fun a => Proposition.neg (var a)) ⊥) ≤ 1 := by
    rw [← hal_eq]
    exact altDepth_le_one_of_disjuncts_depth_zero _ fun x hx => by
      rw [Formula.disjuncts_toDM_clause] at hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
  have hhyp_sz : (imps (alEdges.map fun a => Proposition.neg (var a)) ⊥).size ≤ 8 * n + 5 :=
    (size_imps_neg_vars_le alEdges).trans (by omega)
  refine hmp.mono (by omega) ?_
  have h1 : (alEdges.length + 1) * ((2 * n + 2) * (S * (8 * n + 20) + 40) +
      S * (6 * alEdges.length + 2 * (8 * n + 7) + 6) + 8 * alEdges.length + 4 * (8 * n + 7) + 20) ≤
      (2 * n + 2) * ((2 * n + 2) * (S * (8 * n + 20) + 40) +
        S * (28 * n + 26) + 48 * n + 56) :=
    Nat.mul_le_mul (by omega) (by nlinarith)
  have h2 : (2 * n + 2) * (S * (8 * n + 20) + 40) + S * (28 * n + 26) + 48 * n + 56 +
      (8 * n + 5) + (8 * n + 7) ≤ (2 * n + 2) * (S * (32 * n + 100) + 200) := by
    have hA1 : S * (28 * n + 26) + 48 * n + 56 + (8 * n + 5) + (8 * n + 7) ≤
        2 * (S * (24 * n + 80) + 160) := by nlinarith
    have hA : S * (28 * n + 26) + 48 * n + 56 + (8 * n + 5) + (8 * n + 7) ≤
        (2 * n + 2) * (S * (24 * n + 80) + 160) :=
      hA1.trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 * n + 2))
    have hB : (2 * n + 2) * (S * (8 * n + 20) + 40) +
        (2 * n + 2) * (S * (24 * n + 80) + 160) =
        (2 * n + 2) * (S * (32 * n + 100) + 200) := by ring
    omega
  have h3 : (2 * n + 2) * ((2 * n + 2) * (S * (8 * n + 20) + 40) + S * (28 * n + 26) +
      48 * n + 56) + (8 * n + 5) + (8 * n + 7) ≤
      (2 * n + 2) ^ 2 * (S * (32 * n + 100) + 200) := by
    have hmul := Nat.mul_le_mul_left (2 * n + 2) h2
    have hpos : (8 * n + 5) + (8 * n + 7) ≤ (2 * n + 2) * ((8 * n + 5) + (8 * n + 7)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    rw [pow_two, Nat.mul_assoc]
    have hdist : (2 * n + 2) * ((2 * n + 2) * (S * (8 * n + 20) + 40) + S * (28 * n + 26) +
        48 * n + 56 + (8 * n + 5) + (8 * n + 7)) =
      (2 * n + 2) * ((2 * n + 2) * (S * (8 * n + 20) + 40) + S * (28 * n + 26) + 48 * n + 56) +
        (2 * n + 2) * ((8 * n + 5) + (8 * n + 7)) := by ring
    omega
  omega

/-- Substitution agreement on `Clause.toFormula`: if two substitutions agree on all variables of
`c`, their substitutions on `c.toFormula` are identical. -/
private theorem subst_clauseToFormula_congr {α β : Type*} [DecidableEq α]
    {f g : α → Formula β} {c : Clause α}
    (h : ∀ l ∈ c, f l.1 = g l.1) :
    Proposition.subst f c.toFormula = Proposition.subst g c.toFormula := by
  unfold Clause.toFormula
  have hmap : ∀ l : List (Literal α), (∀ x ∈ l, f x.1 = g x.1) →
      Proposition.subst f (imps (l.map Literal.negFormula) ⊥) =
        Proposition.subst g (imps (l.map Literal.negFormula) ⊥) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x t ih =>
      simp only [List.map_cons, Formula.imps_cons, subst_imp]
      have hx := hl x (List.mem_cons_self ..)
      have hneg : Proposition.subst f x.negFormula = Proposition.subst g x.negFormula := by
        rcases x with ⟨v, b⟩
        cases b <;> simp [Literal.negFormula, Proposition.neg, subst_imp, hx]
      rw [hneg, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  exact hmap c.dedup fun x hx => h x (List.mem_dedup.mp hx)

private theorem subst_comp_eq {α β γ : Type*} (g : β → Formula γ) (f : α → Formula β)
    (φ : Formula α) :
    Proposition.subst g (Proposition.subst f φ) =
      Proposition.subst (fun a => Proposition.subst g (f a)) φ := by
  induction φ with
  | atom _ | falsum => rfl
  | and _ _ iha ihb => simp only [subst_and, iha, ihb]
  | or _ _ iha ihb => simp only [subst_or, iha, ihb]
  | imp _ _ iha ihb => simp only [subst_imp, iha, ihb]

private theorem eval_subst_eq {α β : Type*} (σ : β → Bool) (f : α → Formula β) (φ : Formula α) :
    (Proposition.subst f φ).eval σ = φ.eval (fun a => (f a).eval σ) := by
  induction φ with
  | atom _ | falsum => rfl
  | and _ _ iha ihb =>
    change (Proposition.and _ _).eval σ = _
    rw [Proposition.eval_and_bool, Proposition.eval_and_bool, iha, ihb]
  | or _ _ iha ihb =>
    change (Proposition.or _ _).eval σ = _
    rw [Proposition.eval_or_bool, Proposition.eval_or_bool, iha, ihb]
  | imp _ _ iha ihb =>
    change (Proposition.imp _ _).eval σ = _
    rw [Proposition.eval_imp_bool, Proposition.eval_imp_bool, iha, ihb]

private theorem size_clauseToFormula_le {V : Type*} [DecidableEq V] (c : Clause V) :
    c.toFormula.size ≤ 4 * c.length + 1 := by
  unfold Clause.toFormula
  have h1 : ∀ l : List (Literal V),
      (imps (l.map Literal.negFormula) ⊥).size ≤ 4 * l.length + 1 := by
    intro l; induction l with
    | nil => simp
    | cons x t ih =>
      have hx : x.negFormula.size ≤ 3 := by
        rcases x with ⟨v, b⟩
        cases b <;> simp [Literal.negFormula, Proposition.neg, Proposition.size]
      simp only [List.map_cons, Formula.imps_cons, Proposition.size, List.length_cons]
      omega
  exact (h1 c.dedup).trans (by have := List.Sublist.length_le (List.dedup_sublist c); omega)

/-- Generic Hilbert–Frege derivation of a substituted Tseitin clause at vertex `v` from two
`Count₂`-derived premises `H₁, H₂` via a single `Fin 3` tautology of size `≤ 80`. -/
private theorem derivesInDepth_tseitin_clause_of_template {E V : Type*} [DecidableEq E] [Fintype E]
    [DecidableEq V]
    {n D S M B₁ B₂ : ℕ} (hD : 4 ≤ D) (_hS : 100 ≤ S) (hM1 : 1 ≤ M)
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    (ends : E → Sym2 V) (χ : V → Bool) (f : E → Formula (CountEdge (2 * n + 1)))
    (v : V) (hdeg : #(Multigraph.incidence ends v) ≤ 4)
    (rawSubst : E → Formula (Fin 3)) (hraw_sz : ∀ e, (rawSubst e).size ≤ 3)
    (env : Fin 3 → Formula (CountEdge (2 * n + 1)))
    (henv_dep : ∀ i, Formula.altDepth (env i) ≤ 1) (henv_sz : ∀ i, (env i).size ≤ M)
    (hagree : ∀ e ∈ Multigraph.incidence ends v, f e = Proposition.subst env (rawSubst e))
    (H₁ H₂ : Formula (Fin 3)) (hH₁_sz : H₁.size ≤ 6) (hH₂_sz : H₂.size ≤ 6)
    (hprem₁ : DerivesInDepth ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Proposition.subst env H₁) (D + 2) B₁)
    (hprem₂ : DerivesInDepth ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Proposition.subst env H₂) (D + 2) B₂)
    (hsem : ∀ τ : Fin 3 → Bool, H₁.eval τ = true → H₂.eval τ = true →
      parityOn (Multigraph.incidence ends v) (fun e => (rawSubst e).eval τ) = χ v)
    {c : Clause E} (hc : c ∈ CNF.parityOnEq (Multigraph.incidence ends v) (χ v)) :
    DerivesInDepth ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Proposition.subst f c.toFormula) (D + 3) (S * M + B₁ + B₂ + 120 * M) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hc
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset] at hA
  obtain ⟨_, hA_ne⟩ := hA
  set c0 := Clause.exclude (Multigraph.incidence ends v) fun e => decide (e ∈ A)
  have hc0_len : c0.length ≤ 4 := by rw [Clause.length_exclude]; exact hdeg
  have hsub_eq : Proposition.subst f c0.toFormula =
      Proposition.subst env (Proposition.subst rawSubst c0.toFormula) := by
    rw [subst_comp_eq]
    exact subst_clauseToFormula_congr fun l hl => hagree l.1 (Clause.mem_exclude.mp hl).1
  set ψ : Formula (Fin 3) := Proposition.subst rawSubst c0.toFormula
  have hψ_sz : ψ.size ≤ 51 := by
    have h1 := size_subst_le_max hraw_sz c0.toFormula
    have h2 := size_clauseToFormula_le c0
    simp only [show max 1 3 = 3 by decide] at h1
    change (Proposition.subst rawSubst c0.toFormula).size ≤ 51
    omega
  let θ : Formula (Fin 3) := imp H₁ (imp H₂ ψ)
  have hθ_sz : θ.size ≤ 80 := by simp only [θ, Proposition.size]; omega
  have hθ_taut : ∀ τ : Fin 3 → Bool, θ.eval τ = true := fun τ => by
    simp only [θ, Proposition.eval_imp_bool]
    by_cases h1 : H₁.eval τ = true
    · by_cases h2 : H₂.eval τ = true
      · simp only [h1, h2, Bool.not_true, Bool.false_or]
        rw [eval_subst_eq, Clause.eval_toFormula, Clause.eval_exclude_eq_true_iff]
        by_contra hno
        push Not at hno
        have hpar := hsem τ h1 h2
        exact hA_ne ((parityOn_congr fun e he => (hno e he).symm).trans hpar)
      · simp [h1, h2]
    · simp [h1]
  have htaut := derives_taut3_subst (Γ := Γ) hT θ hθ_sz hθ_taut env henv_dep henv_sz
  have hmp := (htaut.dMp hprem₁).dMp hprem₂
  rw [hsub_eq]
  have hψ3 : Formula.altDepth (Proposition.subst env ψ) ≤ 3 := by
    have hc0_dep : Formula.altDepth c0.toFormula ≤ 1 := by
      have hdisj := Formula.disjuncts_toDM_clause c0
      unfold Formula.altDepth
      cases h : Formula.toDM c0.toFormula with
      | lit _ _ => simp
      | or gs =>
        refine dm_depth_or_le_one gs fun x hx => ?_
        have hx' : x ∈ (Formula.toDM c0.toFormula).disjuncts := by rw [h]; exact hx
        rw [hdisj] at hx'; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx'; rfl
      | and gs =>
        have hx' : DMFormula.and gs ∈ (Formula.toDM c0.toFormula).disjuncts := by
          rw [h]; simp [DMFormula.disjuncts]
        rw [hdisj] at hx'; obtain ⟨_, _, hEq⟩ := List.mem_map.mp hx'; cases hEq
    have hraw_dep : ∀ e, Formula.altDepth (rawSubst e) ≤ 1 := fun e => by
      have h3 := hraw_sz e
      cases hr : rawSubst e with
      | atom _ => exact altDepth_var_le_one _
      | falsum => exact altDepth_bot_le_one
      | and a b =>
        simp only [hr, Proposition.size] at h3
        have ha1 := one_le_size a; have hb1 := one_le_size b
        have ha0 := altDepth_eq_zero_of_size_eq_one (by omega : a.size = 1)
        have hb0 := altDepth_eq_zero_of_size_eq_one (by omega : b.size = 1)
        change (DMFormula.mkAnd [Formula.toDM a, Formula.toDM b]).depth ≤ 1
        rw [DMFormula.mkAnd, DMFormula.depth_neg]
        refine depth_mkOr_le (k := 0) fun x hx => ?_
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · rw [DMFormula.depth_neg]; exact ha0.le
        · rw [DMFormula.depth_neg]; exact hb0.le
      | or a b =>
        simp only [hr, Proposition.size] at h3
        have ha1 := one_le_size a; have hb1 := one_le_size b
        have ha0 := altDepth_eq_zero_of_size_eq_one (by omega : a.size = 1)
        have hb0 := altDepth_eq_zero_of_size_eq_one (by omega : b.size = 1)
        exact (altDepth_or_le a b).trans (by omega)
      | imp a b =>
        simp only [hr, Proposition.size] at h3
        have ha1 := one_le_size a; have hb1 := one_le_size b
        have ha0 := altDepth_eq_zero_of_size_eq_one (by omega : a.size = 1)
        have hb0 := altDepth_eq_zero_of_size_eq_one (by omega : b.size = 1)
        exact (altDepth_imp_le a b).trans (by omega)
    exact (altDepth_subst_le env henv_dep ψ).trans
      (Nat.add_le_add_right ((altDepth_subst_le rawSubst hraw_dep c0.toFormula).trans (by omega)) 1)
  have hψ_dep : Formula.altDepth (Proposition.subst env ψ) ≤ D + 3 := hψ3.trans (by omega)
  have hmid_dep : Formula.altDepth (Proposition.subst env (imp H₂ ψ)) ≤ D + 3 := by
    have hH2_dep : Formula.altDepth (Proposition.subst env H₂) ≤ D + 2 := by
      obtain ⟨L2, _, hm2, hd2, _⟩ := hprem₂
      exact hd2 _ hm2
    have h1 := altDepth_imp_le (Proposition.subst env H₂) (Proposition.subst env ψ)
    rw [subst_imp]; exact h1.trans (by omega)
  refine hmp.mono (by omega) ?_
  have hmax : max 1 M = M := by omega
  rw [hmax]
  have hsz_ψ : (Proposition.subst env ψ).size ≤ 51 * M := by
    have := size_subst_le_max henv_sz ψ; rw [hmax] at this
    exact this.trans (Nat.mul_le_mul_right M hψ_sz)
  have hsz_mid : (Proposition.subst env (imp H₂ ψ)).size ≤ 58 * M := by
    have := size_subst_le_max henv_sz (imp H₂ ψ); rw [hmax] at this
    have hle : (imp H₂ ψ).size ≤ 58 := by simp [Proposition.size]; omega
    exact this.trans (Nat.mul_le_mul_right M hle)
  omega

/-- Combine Hilbert–Frege `DerivesInDepth` proofs across a list of formulas. -/
private theorem derivesInDepth_list {V : Type*} {Γ : List (Formula V)} {d B : ℕ}
    (fs : List (Formula V)) (hfs : ∀ φ ∈ fs, DerivesInDepth Γ φ d B) :
    ∃ L, IsProof Γ L ∧ (∀ φ ∈ fs, φ ∈ L) ∧ (∀ ψ ∈ L, Formula.altDepth ψ ≤ d) ∧
      proofSize L ≤ fs.length * B := by
  induction fs with
  | nil =>
    exact ⟨[], .nil, (fun _ h => by cases h), (fun _ h => by cases h), by simp⟩
  | cons φ t ih =>
    obtain ⟨L1, hL1, hm1, hd1, hs1⟩ := hfs φ (List.mem_cons_self ..)
    obtain ⟨L2, hL2, hm2, hd2, hs2⟩ := ih fun ψ hψ => hfs ψ (List.mem_cons_of_mem _ hψ)
    refine ⟨L2 ++ L1, hL1.append hL2, fun ψ hψ => ?_, fun ψ hψ => ?_, ?_⟩
    · rcases List.mem_cons.mp hψ with rfl | ht
      · exact List.mem_append_right _ hm1
      · exact List.mem_append_left _ (hm2 ψ ht)
    · rcases List.mem_append.mp hψ with h2 | h1
      · exact hd2 ψ h2
      · exact hd1 ψ h1
    · rw [proofSize_append, List.length_cons, Nat.add_mul, one_mul]; omega

private theorem derivesInDepth_subst_top {n D S : ℕ}
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    (env : Fin 3 → Formula (CountEdge (2 * n + 1)))
    (hdep : ∀ i, Formula.altDepth (env i) ≤ 1) (hsz : ∀ i, (env i).size ≤ 4 * n + 3) :
    DerivesInDepth ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Proposition.subst env (⊤ : Formula (Fin 3))) (D + 2) (S * (4 * n + 3)) :=
  (derives_taut3_subst (Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula) hT
    (⊤ : Formula (Fin 3)) (by decide) (fun _ => rfl) env hdep hsz).mono (by omega)
    (by rw [show max 1 (4 * n + 3) = 4 * n + 3 by omega])

private theorem foldr_xor_dite_singleton {α : Type*} (g : α → Bool) (p : Prop) [Decidable p]
    (e : p → α) :
    (if hp : p then [e hp] else []).foldr (fun x acc => g x ^^ acc) false =
      if hp : p then g (e hp) else false := by
  split_ifs <;> simp

private theorem subst_rawH_eq {n : ℕ} (env : Fin 3 → Formula (CountEdge (2 * n + 1)))
    (r c : Fin (2 * n + 1)) (i : Fin 3) (hi : env i = bigOr (hEdges n r c.val)) :
    Proposition.subst env (if c.val + 1 < 2 * n + 1 then var i else ⊥) =
      bigOr (hEdges n r c.val) := by
  split_ifs with hR
  · simp [hi]
  · rw [subst_bot, hEdges_of_ge (by omega)]; rfl

private theorem subst_rawV_eq {n : ℕ} (env : Fin 3 → Formula (CountEdge (2 * n + 1)))
    (r c : Fin (2 * n + 1)) (i : Fin 3) (hi : env i = bigOr (vEdgesUp n r c)) :
    Proposition.subst env (if 0 < r.val then var i else ⊥) = bigOr (vEdgesUp n r c) := by
  split_ifs with hU
  · simp [hi]
  · simp [vEdgesUp, hU, bigOr]

private theorem gridTseitin_size_bound_trivial (n S : ℕ) :
    S * (4 * n + 3) + S * (4 * n + 3) + S * (4 * n + 3) + 120 * (4 * n + 3) ≤
      (2 * n + 2) ^ 3 * (90 * S + 600) := by
  have h43 : 4 * n + 3 ≤ (2 * n + 2) ^ 2 := by rw [sq]; nlinarith
  have h2 : S * (4 * n + 3) + S * (4 * n + 3) + S * (4 * n + 3) + 120 * (4 * n + 3) ≤
      (2 * n + 2) ^ 2 * (90 * S + 600) := by nlinarith
  exact h2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)))

private theorem gridTseitin_size_bound_double_or {n S l₁ l₂ : ℕ}
    (hl₁ : l₁ ≤ 2 * n + 1) (hl₂ : l₂ ≤ 2 * n + 1) :
    S * (4 * n + 3) + (l₁ + 1) * (S * (4 * l₁ + 10) + 40) +
      (l₂ + 1) * (S * (4 * l₂ + 10) + 40) + 120 * (4 * n + 3) ≤
      (2 * n + 2) ^ 3 * (90 * S + 600) := by
  have hle (l : ℕ) (hl : l ≤ 2 * n + 1) :
      (l + 1) * (S * (4 * l + 10) + 40) ≤ (2 * n + 2) ^ 2 * (10 * S + 50) := by
    have h1 : (l + 1) * (S * (4 * l + 10) + 40) ≤ (2 * n + 2) * (S * (8 * n + 14) + 40) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left S (by omega)) _)
    have h2 : S * (8 * n + 14) + 40 ≤ (2 * n + 2) * (10 * S + 50) := by nlinarith
    exact h1.trans (by rw [sq, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2)
  have hC : S * (4 * n + 3) + 120 * (4 * n + 3) ≤ (2 * n + 2) ^ 2 * (10 * S + 300) := by
    have h43 : 4 * n + 3 ≤ (2 * n + 2) ^ 2 := by rw [sq]; nlinarith
    nlinarith
  have hmid : S * (4 * n + 3) + (l₁ + 1) * (S * (4 * l₁ + 10) + 40) +
      (l₂ + 1) * (S * (4 * l₂ + 10) + 40) + 120 * (4 * n + 3) ≤
      (2 * n + 2) ^ 2 * (90 * S + 600) := by
    have hb1 := hle l₁ hl₁; have hb2 := hle l₂ hl₂
    have hD : (2 * n + 2) ^ 2 * (10 * S + 50) + (2 * n + 2) ^ 2 * (10 * S + 50) +
        (2 * n + 2) ^ 2 * (10 * S + 300) ≤ (2 * n + 2) ^ 2 * (90 * S + 600) := by
      rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by linarith only)
    linarith only [hb1, hb2, hC, hD]
  exact hmid.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)))

private theorem gridTseitin_size_bound_single_or {n S l : ℕ} (hl : l ≤ 2 * n + 1) :
    S * (4 * n + 3) + (l + 1) * (S * (4 * l + 10) + 40) +
      S * (4 * n + 3) + 120 * (4 * n + 3) ≤ (2 * n + 2) ^ 3 * (90 * S + 600) := by
  have h0 : S * (4 * n + 3) ≤ (2 * n + 1 + 1) * (S * (4 * (2 * n + 1) + 10) + 40) := by
    have h1 : S * (4 * n + 3) ≤ S * (4 * (2 * n + 1) + 10) + 40 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
  exact (by omega : _ ≤ S * (4 * n + 3) + (l + 1) * (S * (4 * l + 10) + 40) +
      (2 * n + 1 + 1) * (S * (4 * (2 * n + 1) + 10) + 40) + 120 * (4 * n + 3)).trans
    (gridTseitin_size_bound_double_or hl le_rfl)

private theorem gridTseitin_size_bound_diag {n S l₁ l₂ : ℕ}
    (hl₁ : l₁ ≤ 2 * n + 1) (hl₂ : l₂ ≤ 2 * n + 1) :
    S * (4 * n + 3) + (2 * n + 2) ^ 2 * (S * (32 * n + 100) + 200) +
      (l₁ + 1) * (l₂ + 2) * (S * (4 * l₁ + 4 * l₂ + 20) + 80) + 120 * (4 * n + 3) ≤
      (2 * n + 2) ^ 3 * (90 * S + 600) := by
  have hb2 : (l₁ + 1) * (l₂ + 2) * (S * (4 * l₁ + 4 * l₂ + 20) + 80) ≤
      (2 * n + 2) * (2 * n + 3) * (S * (16 * n + 28) + 80) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
      (Nat.add_le_add_right (Nat.mul_le_mul_left S (by omega)) _)
  have hcube : (2 * n + 2) ^ 3 = (2 * n + 2) ^ 2 * (2 * n + 2) := by ring
  have hP1 : (2 * n + 2) ^ 2 * (S * (32 * n + 100) + 200) ≤ (2 * n + 2) ^ 3 * (50 * S + 100) := by
    rw [hcube, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by nlinarith)
  have hP2 : (2 * n + 2) * (2 * n + 3) * (S * (16 * n + 28) + 80) ≤
      (2 * n + 2) ^ 3 * (30 * S + 100) := by
    have h23 : 2 * n + 3 ≤ 2 * (2 * n + 2) := by omega
    have hS16 : S * (16 * n + 28) + 80 ≤ (2 * n + 2) * (15 * S + 50) := by nlinarith
    calc (2 * n + 2) * (2 * n + 3) * (S * (16 * n + 28) + 80)
        ≤ (2 * n + 2) * (2 * (2 * n + 2)) * ((2 * n + 2) * (15 * S + 50)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h23) hS16
      _ = (2 * n + 2) ^ 3 * (30 * S + 100) := by ring
  have hP3 : S * (4 * n + 3) + 120 * (4 * n + 3) ≤ (2 * n + 2) ^ 3 * (10 * S + 400) :=
    (by have h43 : 4 * n + 3 ≤ (2 * n + 2) ^ 2 := by rw [sq]; nlinarith
        nlinarith : _ ≤ (2 * n + 2) ^ 2 * (10 * S + 400)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)))
  have hsum : (2 * n + 2) ^ 3 * (50 * S + 100) + (2 * n + 2) ^ 3 * (30 * S + 100) +
      (2 * n + 2) ^ 3 * (10 * S + 400) = (2 * n + 2) ^ 3 * (90 * S + 600) := by ring
  linarith only [hb2, hP1, hP2, hP3, hsum]

private theorem derivesInDepth_tseitin_trivial_bot {E V : Type*} [DecidableEq E] [Fintype E]
    [DecidableEq V] {n D S : ℕ} (hD : 4 ≤ D) (hS : 100 ≤ S)
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    (ends : E → Sym2 V) (χ : V → Bool) (f : E → Formula (CountEdge (2 * n + 1))) (v : V)
    (hdeg : #(Multigraph.incidence ends v) ≤ 4) (hχ : χ v = false)
    (hzero : ∀ e ∈ Multigraph.incidence ends v, f e = ⊥)
    {c : Clause E} (hcv : c ∈ CNF.parityOnEq (Multigraph.incidence ends v) (χ v)) :
    DerivesInDepth ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Proposition.subst f c.toFormula) (D + 3) ((2 * n + 2) ^ 3 * (90 * S + 600)) := by
  let env : Fin 3 → Formula (CountEdge (2 * n + 1)) := fun _ => ⊥
  have hdep : ∀ i, Formula.altDepth (env i) ≤ 1 := fun _ => altDepth_bot_le_one
  have hsz : ∀ i, (env i).size ≤ 4 * n + 3 := fun _ => by simp [env, Proposition.size]
  have htop := derivesInDepth_subst_top hT env hdep hsz
  refine (derivesInDepth_tseitin_clause_of_template hD hS (by omega : 1 ≤ 4 * n + 3) hT ends χ f v
    hdeg (fun _ => ⊥) (fun _ => by decide) env hdep hsz
    (fun e he => by rw [hzero e he, subst_bot]) ⊤ ⊤ (by decide) (by decide) htop htop
    (fun τ _ _ => by rw [hχ]; simp [parityOn]) hcv).mono le_rfl (gridTseitin_size_bound_trivial n S)

private theorem derivesInDepth_tseitin_diag_case {E V : Type*} [DecidableEq E] [Fintype E]
    [DecidableEq V] {n D S : ℕ} (hD : 4 ≤ D) (hS : 100 ≤ S)
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    (ends : E → Sym2 V) (χ : V → Bool) (f : E → Formula (CountEdge (2 * n + 1))) (v : V)
    (r : Fin (2 * n + 1)) (hdeg : #(Multigraph.incidence ends v) ≤ 4)
    (rawSubst : E → Formula (Fin 3)) (hraw_sz : ∀ e, (rawSubst e).size ≤ 3)
    (hagree : ∀ e ∈ Multigraph.incidence ends v,
      f e = Proposition.subst ![bigOr (hEdges n r r.val), bigOr (vEdgesUp n r r), ⊥] (rawSubst e))
    (hpar : ∀ τ : Fin 3 → Bool,
      let rawH : Formula (Fin 3) := if r.val + 1 < 2 * n + 1 then var 0 else ⊥
      let rawV : Formula (Fin 3) := if 0 < r.val then var 1 else ⊥
      parityOn (Multigraph.incidence ends v) (fun e => (rawSubst e).eval τ) =
        (rawH.eval τ ^^ rawV.eval τ) ∧ χ v = true)
    {c : Clause E} (hcv : c ∈ CNF.parityOnEq (Multigraph.incidence ends v) (χ v)) :
    DerivesInDepth ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Proposition.subst f c.toFormula) (D + 3) ((2 * n + 2) ^ 3 * (90 * S + 600)) := by
  set env : Fin 3 → Formula (CountEdge (2 * n + 1)) :=
    ![bigOr (hEdges n r r.val), bigOr (vEdgesUp n r r), ⊥]
  let rawH : Formula (Fin 3) := if r.val + 1 < 2 * n + 1 then var 0 else ⊥
  let rawV : Formula (Fin 3) := if 0 < r.val then var 1 else ⊥
  have hsubH : Proposition.subst env rawH = bigOr (hEdges n r r.val) :=
    subst_rawH_eq env r r 0 rfl
  have hsubV : Proposition.subst env rawV = bigOr (vEdgesUp n r r) :=
    subst_rawV_eq env r r 1 rfl
  have henv_dep : ∀ i, Formula.altDepth (env i) ≤ 1 := fun i => by
    fin_cases i
    · exact altDepth_bigOr_le_one _
    · exact altDepth_bigOr_le_one _
    · exact altDepth_bot_le_one
  have henv_sz : ∀ i, (env i).size ≤ 4 * n + 3 := fun i => by
    fin_cases i
    · change (bigOr _).size ≤ _; rw [size_bigOr]; have := length_hEdges_le n r r.val; omega
    · change (bigOr _).size ≤ _; rw [size_bigOr]; have := length_vEdgesUp_le n r r; omega
    · simp [env]
  have hprem₁ := derivesInDepth_diag_or hD hS hT r
  have hprem₂ := derivesInDepth_bigOr_imp_not_bigOr hD hS hT (vEdgesUp n r r)
    (fun _ he => vEdgesUp_incident he) (hEdges n r r.val)
    (fun _ he => ⟨hEdges_incident he, fun hm => hEdges_disjoint_vEdges_diag r he hm rfl⟩)
  refine (derivesInDepth_tseitin_clause_of_template hD hS (by omega : 1 ≤ 4 * n + 3) hT ends χ f v
    hdeg rawSubst hraw_sz env henv_dep henv_sz hagree
    (.or rawH rawV) (imp rawH (Proposition.neg rawV))
    (by dsimp only [rawH, rawV]; split_ifs <;> decide)
    (by dsimp only [rawH, rawV]; split_ifs <;> decide)
    (by rw [subst_or, hsubH, hsubV]; exact hprem₁)
    (by rw [subst_imp, subst_neg, hsubH, hsubV]; exact hprem₂)
    (fun τ h1 h2 => by
      obtain ⟨hp, hχ⟩ := hpar τ
      rw [hp, hχ]
      simp only [Proposition.neg, Proposition.eval_or_bool, Proposition.eval_imp_bool,
        Proposition.eval_bot_bool] at h1 h2
      cases hh : rawH.eval τ <;> cases hv : rawV.eval τ <;>
        (rw [hh, hv] at h1 h2; simp at h1 h2 ⊢)) hcv).mono le_rfl
    (gridTseitin_size_bound_diag (length_hEdges_le n r r.val) (length_vEdgesUp_le n r r))

private theorem derivesInDepth_tseitin_single_imp_case {E V : Type*} [DecidableEq E] [Fintype E]
    [DecidableEq V] {n D S : ℕ} (hD : 4 ≤ D) (hS : 100 ≤ S)
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    (ends : E → Sym2 V) (χ : V → Bool) (f : E → Formula (CountEdge (2 * n + 1))) (v : V)
    (hdeg : #(Multigraph.incidence ends v) ≤ 4)
    (u : Fin (2 * n + 1)) (x : CountEdge (2 * n + 1)) (hx : x.val.1 = u ∨ x.val.2 = u)
    (ls : List (CountEdge (2 * n + 1))) (hls_len : ls.length ≤ 2 * n + 1)
    (hls_inc : ∀ e ∈ ls, (e.val.1 = u ∨ e.val.2 = u) ∧ e ≠ x)
    (rawE : Formula (Fin 3)) (hrawE_sz : rawE.size ≤ 1)
    (hsubE : Proposition.subst ![var x, bigOr ls, ⊥] rawE = bigOr ls)
    (rawSubst : E → Formula (Fin 3)) (hraw_sz : ∀ e, (rawSubst e).size ≤ 3)
    (hagree : ∀ e ∈ Multigraph.incidence ends v,
      f e = Proposition.subst ![var x, bigOr ls, ⊥] (rawSubst e))
    (hpar : ∀ τ : Fin 3 → Bool,
      parityOn (Multigraph.incidence ends v) (fun e => (rawSubst e).eval τ) =
        ((τ 0 || rawE.eval τ) ^^ rawE.eval τ ^^ τ 0) ∧ χ v = false)
    {c : Clause E} (hcv : c ∈ CNF.parityOnEq (Multigraph.incidence ends v) (χ v)) :
    DerivesInDepth ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Proposition.subst f c.toFormula) (D + 3) ((2 * n + 2) ^ 3 * (90 * S + 600)) := by
  set env : Fin 3 → Formula (CountEdge (2 * n + 1)) := ![var x, bigOr ls, ⊥]
  have henv_dep : ∀ i, Formula.altDepth (env i) ≤ 1 := fun i => by
    fin_cases i
    · exact altDepth_var_le_one _
    · exact altDepth_bigOr_le_one _
    · exact altDepth_bot_le_one
  have henv_sz : ∀ i, (env i).size ≤ 4 * n + 3 := fun i => by
    fin_cases i
    · simp [env]
    · change (bigOr _).size ≤ _; rw [size_bigOr]; omega
    · simp [env]
  have hprem₁ := derivesInDepth_edge_imp_not_bigOr hD hS hT hx ls hls_inc
  refine (derivesInDepth_tseitin_clause_of_template hD hS (by omega : 1 ≤ 4 * n + 3) hT ends χ f v
    hdeg rawSubst hraw_sz env henv_dep henv_sz hagree
    (imp (var 0) (Proposition.neg rawE)) ⊤
    (by simp only [Proposition.size]; omega) (by decide)
    (by rw [subst_imp, subst_var, subst_neg, hsubE]; exact hprem₁)
    (derivesInDepth_subst_top hT env henv_dep henv_sz)
    (fun τ h1 _ => by
      obtain ⟨hp, hχ⟩ := hpar τ
      rw [hp, hχ]
      simp only [Proposition.neg, Proposition.eval_imp_bool, eval_var,
        Proposition.eval_bot_bool] at h1
      cases h0 : τ 0 <;> cases he : rawE.eval τ <;> (rw [h0, he] at h1; simp at h1 ⊢))
    hcv).mono le_rfl (gridTseitin_size_bound_single_or hls_len)

/-- Derive any substituted clause of `gridTseitinCNF n` from `CNF.countTwo (2 * n + 1)` in
constant alternation depth `D + 3` and polynomial symbol size `O(n^3)`. -/
private theorem derivesInDepth_gridTseitin_clause {n D S : ℕ} (hD : 4 ≤ D) (hS : 100 ≤ S)
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    {c : Clause (GridEdge (2 * n + 1))} (hc : c ∈ gridTseitinCNF n) :
    DerivesInDepth ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Proposition.subst (fun e => bigOr (gridEdgeList n e)) c.toFormula) (D + 3)
      ((2 * n + 2) ^ 3 * (90 * S + 600)) := by
  set f : GridEdge (2 * n + 1) → Formula (CountEdge (2 * n + 1)) :=
    fun e => bigOr (gridEdgeList n e)
  obtain ⟨⟨r, c_col⟩, hcv⟩ := CNF.mem_tseitinFormula.mp hc
  have hpar_grid : ∀ (rawSubst : GridEdge (2 * n + 1) → Formula (Fin 3)) (τ : Fin 3 → Bool),
      parityOn (Multigraph.incidence (gridEnds (2 * n + 1)) (r, c_col))
        (fun e => (rawSubst e).eval τ) =
      ((if hL : 0 < c_col.val then
          (rawSubst (.inl (r, ⟨c_col.val - 1, by omega⟩))).eval τ else false) ^^
        (if hR : c_col.val + 1 < 2 * n + 1 then
          (rawSubst (.inl (r, ⟨c_col.val, by omega⟩))).eval τ else false) ^^
        (if hU : 0 < r.val then
          (rawSubst (.inr (⟨r.val - 1, by omega⟩, c_col))).eval τ else false) ^^
        (if hD' : r.val + 1 < 2 * n + 1 then
          (rawSubst (.inr (⟨r.val, by omega⟩, c_col))).eval τ else false)) := by
    intro rawSubst τ
    have hset : Multigraph.incidence (gridEnds (2 * n + 1)) (r, c_col) =
        (gridIncList (2 * n + 1) (r, c_col)).toFinset := by
      ext e; rw [mem_incidence_gridEnds_iff_mem_gridIncList, List.mem_toFinset]
    have hnodup : (gridIncList (2 * n + 1) (r, c_col)).Nodup := by
      dsimp only [gridIncList]
      rw [List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨by split_ifs <;> simp, by split_ifs <;> simp, ?_⟩, by split_ifs <;> simp, ?_⟩,
        by split_ifs <;> simp, ?_⟩
      · intro x hx y hy hEq
        simp only [mem_dite_singleton_nil] at hx hy
        obtain ⟨hL, rfl⟩ := hx; obtain ⟨_, rfl⟩ := hy
        simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at hEq
        have := congrArg Fin.val hEq; dsimp only at *; omega
      · intro x hx y hy hEq
        simp only [mem_dite_singleton_nil] at hy; obtain ⟨_, rfl⟩ := hy
        simp only [List.mem_append, mem_dite_singleton_nil] at hx
        rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hEq
      · intro x hx y hy hEq
        simp only [mem_dite_singleton_nil] at hy; obtain ⟨_, rfl⟩ := hy
        simp only [List.mem_append, mem_dite_singleton_nil] at hx
        rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨hU, rfl⟩
        · cases hEq
        · cases hEq
        · simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at hEq
          have := congrArg Fin.val hEq; dsimp only at *; omega
    rw [hset, parityOn_toFinset_eq_foldr (fun e => (rawSubst e).eval τ) _ hnodup]
    dsimp only [gridIncList]
    rw [foldr_xor_append, foldr_xor_append, foldr_xor_append,
      foldr_xor_dite_singleton, foldr_xor_dite_singleton,
      foldr_xor_dite_singleton, foldr_xor_dite_singleton]
  rcases lt_trichotomy r.val c_col.val with hrc | hrc | hrc
  · -- Strictly upper triangle `r < c_col`
    set x := countEdgeOfNe r c_col (by intro h; subst h; omega)
    set env : Fin 3 → Formula (CountEdge (2 * n + 1)) :=
      ![var x, bigOr (hEdges n r c_col.val), bigOr (vEdgesUp n r c_col)]
    let rawA : Formula (Fin 3) := if c_col.val + 1 < 2 * n + 1 then var 1 else ⊥
    let rawB : Formula (Fin 3) := if 0 < r.val then var 2 else ⊥
    let rawSubst : GridEdge (2 * n + 1) → Formula (Fin 3) := fun
      | .inl (_, c') => if c'.val = c_col.val - 1 then .or (var 0) rawA else rawA
      | .inr (r', _) => if r'.val = r.val then .or (var 0) rawB else rawB
    have hsubA : Proposition.subst env rawA = bigOr (hEdges n r c_col.val) :=
      subst_rawH_eq env r c_col 1 rfl
    have hsubB : Proposition.subst env rawB = bigOr (vEdgesUp n r c_col) :=
      subst_rawV_eq env r c_col 2 rfl
    have hagree : ∀ e ∈ Multigraph.incidence (gridEnds (2 * n + 1)) (r, c_col),
        f e = Proposition.subst env (rawSubst e) := by
      intro e he
      rw [mem_incidence_gridEnds_iff_mem_gridIncList] at he
      simp only [gridIncList, List.mem_append, mem_dite_singleton_nil] at he
      rcases he with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨hU, rfl⟩) | ⟨_, rfl⟩
      · simp only [f, gridEdgeList, rawSubst, ↓reduceIte, hEdges_step hrc, bigOr,
          subst_or, subst_var, hsubA]; rfl
      · simp [f, gridEdgeList, rawSubst, show c_col.val ≠ c_col.val - 1 by omega, hsubA]
      · simp [f, gridEdgeList, rawSubst, show r.val - 1 ≠ r.val by omega, hsubB, vEdgesUp, hU]
      · simp only [f, gridEdgeList, rawSubst, ↓reduceIte, vEdges_step hrc, bigOr,
          subst_or, subst_var, hsubB, vEdgesUp]; rfl
    have hx_r : x.val.1 = r ∨ x.val.2 = r := by unfold x countEdgeOfNe; split_ifs <;> simp
    have hx_c : x.val.1 = c_col ∨ x.val.2 = c_col := by unfold x countEdgeOfNe; split_ifs <;> simp
    have hprem₁ := derivesInDepth_edge_imp_not_bigOr hD hS hT hx_r (hEdges n r c_col.val)
      fun e he => ⟨hEdges_incident he,
        fun hEq => not_mem_hEdges_self hrc (by rw [hEq] at he; exact he)⟩
    have hprem₂ := derivesInDepth_edge_imp_not_bigOr hD hS hT hx_c (vEdgesUp n r c_col)
      fun e he => ⟨vEdgesUp_incident he,
        fun hEq => not_mem_vEdgesUp_self hrc (by rw [hEq] at he; exact he)⟩
    refine (derivesInDepth_tseitin_clause_of_template hD hS (by omega : 1 ≤ 4 * n + 3) hT
      (gridEnds (2 * n + 1)) (gridCharge n) f (r, c_col) (card_incidence_gridEnds_le _ _)
      rawSubst
      (fun e => by
        rcases e with ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp only [rawSubst, rawA, rawB]; split_ifs <;> decide))
      env
      (fun i => by
        fin_cases i
        · exact altDepth_var_le_one _
        · exact altDepth_bigOr_le_one _
        · exact altDepth_bigOr_le_one _)
      (fun i => by
        fin_cases i
        · simp [env]
        · change (bigOr _).size ≤ _; rw [size_bigOr]; have := length_hEdges_le n r c_col.val; omega
        · change (bigOr _).size ≤ _; rw [size_bigOr]; have := length_vEdgesUp_le n r c_col; omega)
      hagree
      (imp (var 0) (Proposition.neg rawA)) (imp (var 0) (Proposition.neg rawB))
      (by dsimp only [rawA]; split_ifs <;> decide)
      (by dsimp only [rawB]; split_ifs <;> decide)
      (by rw [subst_imp, subst_var, subst_neg, hsubA]; exact hprem₁)
      (by rw [subst_imp, subst_var, subst_neg, hsubB]; exact hprem₂)
      (fun τ h1 h2 => by
        rw [hpar_grid rawSubst τ]
        have hR_eq : (if hR : c_col.val + 1 < 2 * n + 1 then
            (rawSubst (.inl (r, ⟨c_col.val, by omega⟩))).eval τ else false) = rawA.eval τ := by
          dsimp only [rawSubst, rawA]
          split_ifs with hR hne <;> [omega; rfl; simp]
        have hU_eq : (if hU : 0 < r.val then
            (rawSubst (.inr (⟨r.val - 1, by omega⟩, c_col))).eval τ else false) = rawB.eval τ := by
          dsimp only [rawSubst, rawB]
          split_ifs with hU hne <;> [omega; rfl; simp]
        rw [hR_eq, hU_eq]
        simp only [show 0 < c_col.val by omega, show r.val + 1 < 2 * n + 1 by omega, ↓reduceDIte,
          rawSubst, ↓reduceIte, Proposition.eval_or_bool, eval_var, gridCharge,
          show r ≠ c_col by intro h; subst h; omega, decide_false]
        simp only [Proposition.neg, Proposition.eval_imp_bool, eval_var,
          Proposition.eval_bot_bool] at h1 h2
        cases h0 : τ 0 <;> cases ha : rawA.eval τ <;> cases hb : rawB.eval τ <;>
          (rw [h0, ha] at h1; rw [h0, hb] at h2; simp at h1 h2 ⊢)) hcv).mono le_rfl
      (gridTseitin_size_bound_double_or (length_hEdges_le n r c_col.val)
        (length_vEdgesUp_le n r c_col))
  · -- Diagonal `r = c_col`
    have hrceq : r = c_col := Fin.ext hrc
    subst hrceq
    let rawH : Formula (Fin 3) := if r.val + 1 < 2 * n + 1 then var 0 else ⊥
    let rawV : Formula (Fin 3) := if 0 < r.val then var 1 else ⊥
    let rawSubst : GridEdge (2 * n + 1) → Formula (Fin 3) :=
      Sum.elim (fun p => if p.2.val = r.val then rawH else ⊥)
        (fun p => if p.1.val = r.val then ⊥ else rawV)
    refine derivesInDepth_tseitin_diag_case hD hS hT (gridEnds (2 * n + 1)) (gridCharge n) f
      (r, r) r (card_incidence_gridEnds_le _ _) rawSubst
      (fun e => by
        rcases e with ⟨_, _⟩ | ⟨_, _⟩ <;>
          (dsimp only [rawSubst, rawH, rawV, Sum.elim]; split_ifs <;> decide))
      (fun e he => by
        rw [mem_incidence_gridEnds_iff_mem_gridIncList] at he
        simp only [gridIncList, List.mem_append, mem_dite_singleton_nil] at he
        have hsubH : Proposition.subst ![bigOr (hEdges n r r.val), bigOr (vEdgesUp n r r), ⊥]
            rawH = bigOr (hEdges n r r.val) := subst_rawH_eq _ r r 0 rfl
        have hsubV : Proposition.subst ![bigOr (hEdges n r r.val), bigOr (vEdgesUp n r r), ⊥]
            rawV = bigOr (vEdgesUp n r r) := subst_rawV_eq _ r r 1 rfl
        rcases he with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨hU, rfl⟩) | ⟨_, rfl⟩
        · simp [f, gridEdgeList, hEdges_of_gt (by omega : r.val - 1 < r.val), bigOr, rawSubst,
            show r.val - 1 ≠ r.val by omega]
        · simp [f, gridEdgeList, rawSubst, hsubH]
        · simp only [f, gridEdgeList, rawSubst, Sum.elim_inr, show r.val - 1 ≠ r.val by omega,
            ↓reduceIte, hsubV]
          simp only [vEdgesUp, hU, ↓reduceIte]
        · simp [f, gridEdgeList, vEdges_of_ge (le_rfl : r.val ≤ r.val), bigOr, rawSubst])
      (fun τ => ⟨by
        rw [hpar_grid rawSubst τ]
        have hL_eq : (if hL : 0 < r.val then
            (rawSubst (.inl (r, ⟨r.val - 1, by omega⟩))).eval τ else false) = false := by
          split_ifs with hL
          · simp [rawSubst, show r.val - 1 ≠ r.val by omega]
          · rfl
        have hR_eq : (if hR : r.val + 1 < 2 * n + 1 then
            (rawSubst (.inl (r, ⟨r.val, by omega⟩))).eval τ else false) = rawH.eval τ := by
          dsimp only [rawSubst, rawH, Sum.elim]; split_ifs <;> simp
        have hU_eq : (if hU : 0 < r.val then
            (rawSubst (.inr (⟨r.val - 1, by omega⟩, r))).eval τ else false) = rawV.eval τ := by
          dsimp only [rawSubst, rawV, Sum.elim]; split_ifs with hU hne <;> [omega; rfl; simp]
        have hD_eq : (if hD' : r.val + 1 < 2 * n + 1 then
            (rawSubst (.inr (⟨r.val, by omega⟩, r))).eval τ else false) = false := by
          split_ifs <;> simp [rawSubst]
        rw [hL_eq, hR_eq, hU_eq, hD_eq]; simp only [Bool.false_xor, Bool.xor_false]; rfl,
        by simp [gridCharge]⟩) hcv
  · -- Lower triangle `c_col < r`
    exact derivesInDepth_tseitin_trivial_bot hD hS hT (gridEnds (2 * n + 1)) (gridCharge n) f
      (r, c_col) (card_incidence_gridEnds_le _ _)
      (by simp [gridCharge, show r ≠ c_col by intro h; subst h; omega])
      (fun e he => by
        rw [mem_incidence_gridEnds_iff_mem_gridIncList] at he
        simp only [gridIncList, List.mem_append, mem_dite_singleton_nil] at he
        rcases he with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
        · simp [f, gridEdgeList, hEdges_of_gt (by omega : c_col.val - 1 < r.val), bigOr]
        · simp [f, gridEdgeList, hEdges_of_gt hrc, bigOr]
        · simp [f, gridEdgeList, vEdges_of_ge (by omega : c_col.val ≤ r.val - 1), bigOr]
        · simp [f, gridEdgeList, vEdges_of_ge hrc.le, bigOr]) hcv

/-- Derive any substituted clause of the `3-CNF` `grid3TseitinCNF n` from `CNF.countTwo (2 * n + 1)`
in constant alternation depth `D + 3` and polynomial symbol size `O(n^3)`. -/
private theorem derivesInDepth_grid3Tseitin_clause {n D S : ℕ} (hD : 4 ≤ D) (hS : 100 ≤ S)
    (hT : ∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S)
    {c : Clause (Grid3Edge (2 * n + 1))} (hc : c ∈ grid3TseitinCNF n) :
    DerivesInDepth ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Proposition.subst (fun e => bigOr (grid3EdgeList n e)) c.toFormula) (D + 3)
      ((2 * n + 2) ^ 3 * (90 * S + 600)) := by
  set f : Grid3Edge (2 * n + 1) → Formula (CountEdge (2 * n + 1)) :=
    fun e => bigOr (grid3EdgeList n e)
  obtain ⟨⟨r, c_col, b⟩, hcv⟩ := CNF.mem_tseitinFormula.mp hc
  have hpar_grid3 : ∀ (rawSubst : Grid3Edge (2 * n + 1) → Formula (Fin 3)) (τ : Fin 3 → Bool),
      parityOn (Multigraph.incidence (grid3Ends (2 * n + 1)) (r, c_col, b))
        (fun e => (rawSubst e).eval τ) =
      (match b with
      | false =>
        (if hL : 0 < c_col.val then
          (rawSubst (.inl (.inl (r, ⟨c_col.val - 1, by omega⟩)))).eval τ else false) ^^
        (if hR : c_col.val + 1 < 2 * n + 1 then
          (rawSubst (.inl (.inl (r, ⟨c_col.val, by omega⟩)))).eval τ else false) ^^
        (rawSubst (.inr (r, c_col))).eval τ
      | true =>
        (if hU : 0 < r.val then
          (rawSubst (.inl (.inr (⟨r.val - 1, by omega⟩, c_col)))).eval τ else false) ^^
        (if hD' : r.val + 1 < 2 * n + 1 then
          (rawSubst (.inl (.inr (⟨r.val, by omega⟩, c_col)))).eval τ else false) ^^
        (rawSubst (.inr (r, c_col))).eval τ) := by
    intro rawSubst τ
    rw [incidence_grid3Ends_eq_toFinset,
      parityOn_toFinset_eq_foldr (fun e => (rawSubst e).eval τ) _ (nodup_grid3IncList _ _)]
    cases b
    · dsimp only [grid3IncList]
      rw [foldr_xor_append, foldr_xor_append, foldr_xor_dite_singleton, foldr_xor_dite_singleton]
      simp
    · dsimp only [grid3IncList]
      rw [foldr_xor_append, foldr_xor_append, foldr_xor_dite_singleton, foldr_xor_dite_singleton]
      simp
  have hdeg3 : #(Multigraph.incidence (grid3Ends (2 * n + 1)) (r, c_col, b)) ≤ 4 :=
    (card_incidence_grid3Ends_le _ _).trans (by decide)
  cases b
  · -- Horizontal node `(r, c_col, false)`
    rcases lt_trichotomy r.val c_col.val with hrc | hrc | hrc
    · set x := countEdgeOfNe r c_col (by intro h; subst h; omega)
      let rawA : Formula (Fin 3) := if c_col.val + 1 < 2 * n + 1 then var 1 else ⊥
      let rawSubst : Grid3Edge (2 * n + 1) → Formula (Fin 3) := fun
        | .inl (.inl (_, c')) => if c'.val = c_col.val - 1 then .or (var 0) rawA else rawA
        | .inl (.inr _) => ⊥
        | .inr _ => .or (var 0) ⊥
      have hsubA : Proposition.subst ![var x, bigOr (hEdges n r c_col.val), ⊥] rawA =
          bigOr (hEdges n r c_col.val) := subst_rawH_eq _ r c_col 1 rfl
      refine derivesInDepth_tseitin_single_imp_case hD hS hT (grid3Ends (2 * n + 1))
        (grid3Charge n) f (r, c_col, false) hdeg3 r x
        (by unfold x countEdgeOfNe; split_ifs <;> simp)
        (hEdges n r c_col.val) (length_hEdges_le n r c_col.val)
        (fun e he => ⟨hEdges_incident he,
          fun hEq => not_mem_hEdges_self hrc (by rw [hEq] at he; exact he)⟩)
        rawA (by dsimp only [rawA]; split_ifs <;> decide) hsubA rawSubst
        (fun e => by rcases e with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;>
          (dsimp only [rawSubst, rawA]; try split_ifs) <;> decide)
        (fun e he => by
          rw [mem_incidence_grid3Ends_iff_mem_grid3IncList] at he
          simp only [grid3IncList, List.mem_append, mem_dite_singleton_nil,
            List.mem_singleton] at he
          rcases he with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl
          · simp only [f, grid3EdgeList, gridEdgeList, rawSubst, ↓reduceIte, hEdges_step hrc,
              bigOr, subst_or, subst_var, hsubA]; rfl
          · simp [f, grid3EdgeList, gridEdgeList, rawSubst,
              show c_col.val ≠ c_col.val - 1 by omega, hsubA]
          · simp only [f, grid3EdgeList, hrc, ↓reduceDIte, bigOr, rawSubst, subst_or, subst_var,
              subst_bot]; rfl)
        (fun τ => ⟨by
          rw [hpar_grid3 rawSubst τ]; dsimp only
          have hR_eq : (if hR : c_col.val + 1 < 2 * n + 1 then
              (rawSubst (.inl (.inl (r, ⟨c_col.val, by omega⟩)))).eval τ else false) =
              rawA.eval τ := by
            dsimp only [rawSubst, rawA]; split_ifs with hR hne <;> [omega; rfl; simp]
          rw [hR_eq]
          simp [show 0 < c_col.val by omega, rawSubst],
          by simp [grid3Charge, show r ≠ c_col by intro h; subst h; omega]⟩) hcv
    · have hrceq : r = c_col := Fin.ext hrc
      subst hrceq
      let rawH : Formula (Fin 3) := if r.val + 1 < 2 * n + 1 then var 0 else ⊥
      let rawV : Formula (Fin 3) := if 0 < r.val then var 1 else ⊥
      let rawSubst : Grid3Edge (2 * n + 1) → Formula (Fin 3) := fun
        | .inl (.inl (_, c')) => if c'.val = r.val then rawH else ⊥
        | .inl (.inr _) => ⊥
        | .inr _ => rawV
      refine derivesInDepth_tseitin_diag_case hD hS hT (grid3Ends (2 * n + 1)) (grid3Charge n) f
        (r, r, false) r hdeg3 rawSubst
        (fun e => by rcases e with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;>
          (dsimp only [rawSubst, rawH, rawV]; try split_ifs) <;> decide)
        (fun e he => by
          rw [mem_incidence_grid3Ends_iff_mem_grid3IncList] at he
          simp only [grid3IncList, List.mem_append, mem_dite_singleton_nil,
            List.mem_singleton] at he
          have hsubH : Proposition.subst ![bigOr (hEdges n r r.val), bigOr (vEdgesUp n r r), ⊥]
              rawH = bigOr (hEdges n r r.val) := subst_rawH_eq _ r r 0 rfl
          have hsubV : Proposition.subst ![bigOr (hEdges n r r.val), bigOr (vEdgesUp n r r), ⊥]
              rawV = bigOr (vEdgesUp n r r) := subst_rawV_eq _ r r 1 rfl
          rcases he with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl
          · simp [f, grid3EdgeList, gridEdgeList, hEdges_of_gt (by omega : r.val - 1 < r.val),
              bigOr, rawSubst, show r.val - 1 ≠ r.val by omega]
          · simp [f, grid3EdgeList, gridEdgeList, rawSubst, hsubH]
          · simp only [f, grid3EdgeList, lt_irrefl, ↓reduceDIte, true_and, rawSubst, hsubV]
            simp [vEdgesUp])
        (fun τ => ⟨by
          rw [hpar_grid3 rawSubst τ]; dsimp only
          have hL_eq : (if hL : 0 < r.val then
              (rawSubst (.inl (.inl (r, ⟨r.val - 1, by omega⟩)))).eval τ else false) = false := by
            split_ifs with hL
            · simp [rawSubst, show r.val - 1 ≠ r.val by omega]
            · rfl
          have hR_eq : (if hR : r.val + 1 < 2 * n + 1 then
              (rawSubst (.inl (.inl (r, ⟨r.val, by omega⟩)))).eval τ else false) = rawH.eval τ := by
            dsimp only [rawSubst, rawH]; split_ifs <;> simp
          rw [hL_eq, hR_eq]; simp only [Bool.false_xor, rawSubst]; rfl, by simp [grid3Charge]⟩) hcv
    · exact derivesInDepth_tseitin_trivial_bot hD hS hT (grid3Ends (2 * n + 1)) (grid3Charge n) f
        (r, c_col, false) hdeg3
        (by simp [grid3Charge, show r ≠ c_col by intro h; subst h; omega])
        (fun e he => by
          rw [mem_incidence_grid3Ends_iff_mem_grid3IncList] at he
          simp only [grid3IncList, List.mem_append, mem_dite_singleton_nil,
            List.mem_singleton] at he
          rcases he with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl
          · simp [f, grid3EdgeList, gridEdgeList, hEdges_of_gt (by omega : c_col.val - 1 < r.val),
              bigOr]
          · simp [f, grid3EdgeList, gridEdgeList, hEdges_of_gt hrc, bigOr]
          · simp [f, grid3EdgeList, show ¬ r < c_col from not_lt.mpr hrc.le,
              show r.val ≠ c_col.val by omega, bigOr]) hcv
  · -- Vertical node `(r, c_col, true)` (charge is always `false`!)
    have hch_false : grid3Charge n (r, c_col, true) = false := by simp [grid3Charge]
    rcases lt_trichotomy r.val c_col.val with hrc | hrc | hrc
    · set x := countEdgeOfNe r c_col (by intro h; subst h; omega)
      let rawB : Formula (Fin 3) := if 0 < r.val then var 1 else ⊥
      let rawSubst : Grid3Edge (2 * n + 1) → Formula (Fin 3) := fun
        | .inl (.inl _) => ⊥
        | .inl (.inr (r', _)) => if r'.val = r.val then .or (var 0) rawB else rawB
        | .inr _ => .or (var 0) ⊥
      have hsubB : Proposition.subst ![var x, bigOr (vEdgesUp n r c_col), ⊥] rawB =
          bigOr (vEdgesUp n r c_col) := subst_rawV_eq _ r c_col 1 rfl
      refine derivesInDepth_tseitin_single_imp_case hD hS hT (grid3Ends (2 * n + 1))
        (grid3Charge n) f (r, c_col, true) hdeg3 c_col x
        (by unfold x countEdgeOfNe; split_ifs <;> simp)
        (vEdgesUp n r c_col) (length_vEdgesUp_le n r c_col)
        (fun e he => ⟨vEdgesUp_incident he,
          fun hEq => not_mem_vEdgesUp_self hrc (by rw [hEq] at he; exact he)⟩)
        rawB (by dsimp only [rawB]; split_ifs <;> decide) hsubB rawSubst
        (fun e => by rcases e with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;>
          (dsimp only [rawSubst, rawB]; try split_ifs) <;> decide)
        (fun e he => by
          rw [mem_incidence_grid3Ends_iff_mem_grid3IncList] at he
          simp only [grid3IncList, List.mem_append, mem_dite_singleton_nil,
            List.mem_singleton] at he
          rcases he with (⟨hU, rfl⟩ | ⟨_, rfl⟩) | rfl
          · simp only [f, grid3EdgeList, gridEdgeList, rawSubst, show r.val - 1 ≠ r.val by omega,
              ↓reduceIte, hsubB]
            simp only [vEdgesUp, hU, ↓reduceIte]
          · simp only [f, grid3EdgeList, gridEdgeList, rawSubst, ↓reduceIte, vEdges_step hrc,
              bigOr, subst_or, subst_var, hsubB]
            rfl
          · simp only [f, grid3EdgeList, hrc, ↓reduceDIte, bigOr, rawSubst, subst_or, subst_var,
              subst_bot]; rfl)
        (fun τ => ⟨by
          rw [hpar_grid3 rawSubst τ]; dsimp only
          have hU_eq : (if hU : 0 < r.val then
              (rawSubst (.inl (.inr (⟨r.val - 1, by omega⟩, c_col)))).eval τ else false) =
              rawB.eval τ := by
            dsimp only [rawSubst, rawB]; split_ifs with hU hne <;> [omega; rfl; simp]
          rw [hU_eq]
          simp only [show r.val + 1 < 2 * n + 1 by omega, ↓reduceDIte, rawSubst, ↓reduceIte,
            Proposition.eval_or_bool, eval_var, Proposition.eval_bot_bool, Bool.or_false]
          rw [Bool.xor_comm (rawB.eval τ)], hch_false⟩) hcv
    · have hrceq : r = c_col := Fin.ext hrc
      subst hrceq
      set env : Fin 3 → Formula (CountEdge (2 * n + 1)) := ![⊥, ⊥, bigOr (vEdgesUp n r r)]
      let rawV : Formula (Fin 3) := if 0 < r.val then var 2 else ⊥
      let rawSubst : Grid3Edge (2 * n + 1) → Formula (Fin 3) := fun
        | .inl (.inl _) => ⊥
        | .inl (.inr (r', _)) => if r'.val = r.val then ⊥ else rawV
        | .inr _ => rawV
      have henv_dep : ∀ i, Formula.altDepth (env i) ≤ 1 := fun i => by
        fin_cases i
        · exact altDepth_bot_le_one
        · exact altDepth_bot_le_one
        · exact altDepth_bigOr_le_one _
      have henv_sz : ∀ i, (env i).size ≤ 4 * n + 3 := fun i => by
        fin_cases i
        · simp [env]
        · simp [env]
        · change (bigOr _).size ≤ _; rw [size_bigOr]; have := length_vEdgesUp_le n r r; omega
      have hsubV : Proposition.subst env rawV = bigOr (vEdgesUp n r r) :=
        subst_rawV_eq env r r 2 rfl
      have htop := derivesInDepth_subst_top hT env henv_dep henv_sz
      refine (derivesInDepth_tseitin_clause_of_template hD hS (by omega : 1 ≤ 4 * n + 3) hT
        (grid3Ends (2 * n + 1)) (grid3Charge n) f (r, r, true) hdeg3 rawSubst
        (fun e => by rcases e with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;>
          (dsimp only [rawSubst, rawV]; try split_ifs) <;> decide)
        env henv_dep henv_sz
        (fun e he => by
          rw [mem_incidence_grid3Ends_iff_mem_grid3IncList] at he
          simp only [grid3IncList, List.mem_append, mem_dite_singleton_nil,
            List.mem_singleton] at he
          rcases he with (⟨hU, rfl⟩ | ⟨_, rfl⟩) | rfl
          · simp [f, grid3EdgeList, gridEdgeList, rawSubst,
              show r.val - 1 ≠ r.val by omega, hsubV, vEdgesUp, hU]
          · simp [f, grid3EdgeList, gridEdgeList, vEdges_of_ge (le_rfl : r.val ≤ r.val), bigOr,
              rawSubst]
          · simp only [f, grid3EdgeList, lt_irrefl, ↓reduceDIte, true_and, rawSubst, hsubV]
            simp [vEdgesUp])
        ⊤ ⊤ (by decide) (by decide) htop htop
        (fun τ _ _ => by
          rw [hpar_grid3 rawSubst τ]; dsimp only; rw [hch_false]
          have hU_eq : (if hU : 0 < r.val then
              (rawSubst (.inl (.inr (⟨r.val - 1, by omega⟩, r)))).eval τ else false) =
              rawV.eval τ := by
            dsimp only [rawSubst, rawV]; split_ifs with hU hne <;> [omega; rfl; simp]
          have hD_eq : (if hD' : r.val + 1 < 2 * n + 1 then
              (rawSubst (.inl (.inr (⟨r.val, by omega⟩, r)))).eval τ else false) = false := by
            split_ifs <;> simp [rawSubst]
          rw [hU_eq, hD_eq]; simp [rawSubst]) hcv).mono le_rfl (gridTseitin_size_bound_trivial n S)
    · exact derivesInDepth_tseitin_trivial_bot hD hS hT (grid3Ends (2 * n + 1)) (grid3Charge n) f
        (r, c_col, true) hdeg3 hch_false
        (fun e he => by
          rw [mem_incidence_grid3Ends_iff_mem_grid3IncList] at he
          simp only [grid3IncList, List.mem_append, mem_dite_singleton_nil,
            List.mem_singleton] at he
          rcases he with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl
          · simp [f, grid3EdgeList, gridEdgeList, vEdges_of_ge (by omega : c_col.val ≤ r.val - 1),
              bigOr]
          · simp [f, grid3EdgeList, gridEdgeList, vEdges_of_ge hrc.le, bigOr]
          · simp [f, grid3EdgeList, show ¬ r < c_col from not_lt.mpr hrc.le,
              show r.val ≠ c_col.val by omega, bigOr]) hcv

/-- Generic Hilbert–Frege stretched-exponential lower bound transfer from `Count₂(2n + 1)`. -/
private theorem frege_tseitin_lb_of_derives {E : ℕ → Type} [∀ n, DecidableEq (E n)]
    (cnf : ∀ n, CNF (E n)) (C_cnf : ℕ)
    (hlen_cnf : ∀ n, (cnf n).length ≤ C_cnf * (2 * n + 1) ^ 2)
    (f : ∀ n, E n → Formula (CountEdge (2 * n + 1)))
    (hf_dep : ∀ n e, Formula.altDepth (f n e) ≤ 1)
    (hf_sz : ∀ n e, (f n e).size ≤ 4 * n + 3)
    (hder : ∀ {D S : ℕ}, 4 ≤ D → 100 ≤ S →
      (∀ θ : Formula (Fin 3), θ.size ≤ 80 → (∀ σ, θ.eval σ = true) → DerivesInDepth [] θ D S) →
      ∀ n, ∀ c ∈ cnf n, DerivesInDepth ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (Proposition.subst (f n) c.toFormula) (D + 3) ((2 * n + 2) ^ 3 * (90 * S + 600))) :
    ∃ K₀ : ℕ, ∀ d : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (Formula (E n)),
      IsProof ((cnf n).map Clause.toFormula) L → ⊥ ∈ L →
      (∀ φ ∈ L, Formula.altDepth φ ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + K₀) : ℝ))) / 512) ≤ proofSize L := by
  obtain ⟨D, S, hD, hS, hT⟩ := exists_derivesInDepth_taut3 80
  refine ⟨D + 3, fun d => ?_⟩
  let coeffP : ℕ := C_cnf * 9 * 27 * (90 * S + 600) + 100
  obtain ⟨n₁, hn₁, hdom⟩ := CountTwo.exists_forall_pow_lt_two_pow_floor_div (C := 512) (by omega)
    (d + (D + 3)) 7
  refine ⟨max n₁ (max (256 ^ (2 * 4 ^ (d + (D + 3)))) (max coeffP 8)),
    fun n hn L hL hbot hdep => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left ..) hn
  have hn_256 : 256 ^ (2 * 4 ^ (d + (D + 3))) ≤ n :=
    le_trans ((le_max_left ..).trans (le_max_right ..)) hn
  have hn_c : coeffP ≤ n :=
    le_trans (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)) hn
  have hn8 : 8 ≤ n :=
    le_trans (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)) hn
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  set Δ := ((cnf n).map Clause.toFormula).map (Proposition.subst (f n))
  obtain ⟨Lpre, hLpre, hpre_mem, hpre_dep, hpre_sz⟩ := derivesInDepth_list Δ fun φ hφ => by
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hψ
    exact hder hD hS hT n c hc
  have hsubst : IsProof (Γ ++ Δ) (L.map (Proposition.subst (f n))) :=
    (isProof_subst (f n) hL).mono (List.subset_append_right Γ Δ)
  obtain ⟨M', hcomb, hM'_sub, hM'_cov, hM'_sz⟩ := isProof_cut_sublist hsubst hLpre hpre_mem
  have hbot' : (⊥ : Formula (CountEdge (2 * n + 1))) ∈ M' ++ Lpre := by
    have hm := List.mem_map_of_mem (f := Proposition.subst (f n)) hbot
    rw [subst_bot] at hm
    exact hM'_cov ⊥ hm
  have hdep' : ∀ φ ∈ M' ++ Lpre, Formula.altDepth φ ≤ d + (D + 3) := by
    intro φ hφ
    rcases List.mem_append.mp hφ with hm | hp
    · obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp (hM'_sub φ hm)
      exact (altDepth_subst_le (f n) (hf_dep n) φ₀).trans (by have := hdep φ₀ hφ₀; omega)
    · exact (hpre_dep φ hp).trans (by omega)
  have hlb := two_pow_le_symbolSize_of_countTwo_refutation hcomb hbot' hdep' hn_256
  have hsz_comb : proofSize (M' ++ Lpre) ≤
      proofSize Lpre + (4 * n + 3) * proofSize L := by
    rw [proofSize_append]
    have hs := hM'_sz.trans (proofSize_map_subst_le (hf_sz n) L)
    have hmax : max 1 (4 * n + 3) = 4 * n + 3 := by omega
    rw [hmax, Nat.mul_comm (proofSize L) (4 * n + 3)] at hs
    omega
  set s := Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + (D + 3)) : ℝ))) / 512
  have h2s : 2 * s ≤ Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + (D + 3)) : ℝ))) / 256 := by
    dsimp only [s]; omega
  have h1 : 2 ^ (2 * s) ≤ proofSize Lpre + (4 * n + 3) * proofSize L :=
    (Nat.pow_le_pow_right (by decide) h2s).trans (hlb.trans hsz_comb)
  have hpoly : proofSize Lpre + (4 * n + 3) < 2 ^ s := by
    have hlt_pow : n ^ 7 < 2 ^ s := hdom n hn1
    have hΔ_len : Δ.length ≤ C_cnf * (2 * n + 1) ^ 2 := by
      dsimp only [Δ]; rw [List.length_map, List.length_map]; exact hlen_cnf n
    have h21 : (2 * n + 1) ^ 2 ≤ 9 * n ^ 2 := by nlinarith
    have h22 : (2 * n + 2) ^ 3 ≤ 27 * n ^ 3 := by
      have : 2 * n + 2 ≤ 3 * n := by omega
      calc (2 * n + 2) ^ 3 ≤ (3 * n) ^ 3 := Nat.pow_le_pow_left this 3
        _ = 27 * n ^ 3 := by ring
    have hpre_bound : proofSize Lpre ≤ C_cnf * 9 * 27 * (90 * S + 600) * n ^ 5 := by
      calc proofSize Lpre
          ≤ Δ.length * ((2 * n + 2) ^ 3 * (90 * S + 600)) := hpre_sz
        _ ≤ (C_cnf * (2 * n + 1) ^ 2) * ((2 * n + 2) ^ 3 * (90 * S + 600)) :=
            Nat.mul_le_mul_right _ hΔ_len
        _ ≤ (C_cnf * (9 * n ^ 2)) * ((27 * n ^ 3) * (90 * S + 600)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left C_cnf h21) (Nat.mul_le_mul_right _ h22)
        _ = C_cnf * 9 * 27 * (90 * S + 600) * n ^ 5 := by ring
    have h4n : 4 * n + 3 ≤ 5 * n ^ 5 := by
      have : n ≤ n ^ 5 := Nat.le_self_pow (by decide) n; omega
    have hsum : proofSize Lpre + (4 * n + 3) ≤ n ^ 7 := by
      set X := C_cnf * 9 * 27 * (90 * S + 600)
      have h1' : X + 5 ≤ coeffP := Nat.add_le_add_left (by decide : 5 ≤ 100) X
      calc proofSize Lpre + (4 * n + 3)
          ≤ (X + 5) * n ^ 5 := by
            have := Nat.add_le_add hpre_bound h4n
            simpa only [Nat.add_mul] using this
        _ ≤ coeffP * n ^ 5 := Nat.mul_le_mul_right _ h1'
        _ ≤ n * n ^ 5 := Nat.mul_le_mul_right _ hn_c
        _ = n ^ 6 := by rw [← pow_succ']
        _ ≤ n ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
    exact lt_of_le_of_lt hsum hlt_pow
  exact two_pow_half_le_of_poly_mul_add h1 hpoly

/-- **Stretched-exponential canonical bounded-depth `Frege` lower bound on the `4-CNF`
`(2n + 1) × (2n + 1)` 2D grid Tseitin formula** [BenSasson2002], [BeameEtAl1996]. -/
theorem exists_two_pow_le_symbolSize_of_gridTseitin_refutation :
    ∃ K₀ : ℕ, ∀ d : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (Formula (GridEdge (2 * n + 1))),
      IsProof ((gridTseitinCNF n).map Clause.toFormula) L → ⊥ ∈ L →
      (∀ φ ∈ L, Formula.altDepth φ ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + K₀) : ℝ))) / 512) ≤ proofSize L :=
  frege_tseitin_lb_of_derives gridTseitinCNF 16
    (fun n => by
      have h := CNF.length_tseitinFormula_le (card_incidence_gridEnds_le (2 * n + 1))
        (χ := gridCharge n)
      simpa [gridTseitinCNF, Fintype.card_prod, Fintype.card_fin, pow_two, mul_comm] using h)
    (fun n e => bigOr (gridEdgeList n e))
    (fun n e => altDepth_bigOr_le_one _)
    (fun n e => by rw [size_bigOr]; have := length_gridEdgeList_le n e; omega)
    (fun hD hS hT _ _ hc => derivesInDepth_gridTseitin_clause hD hS hT hc)

/-- **Stretched-exponential canonical bounded-depth `Frege` lower bound on the `3-CNF` degree-3
subdivided grid Tseitin formula** [BenSasson2002], [BeameEtAl1996]. -/
theorem exists_two_pow_le_symbolSize_of_grid3Tseitin_refutation :
    ∃ K₀ : ℕ, ∀ d : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (Formula (Grid3Edge (2 * n + 1))),
      IsProof ((grid3TseitinCNF n).map Clause.toFormula) L → ⊥ ∈ L →
      (∀ φ ∈ L, Formula.altDepth φ ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + K₀) : ℝ))) / 512) ≤ proofSize L :=
  frege_tseitin_lb_of_derives grid3TseitinCNF 16
    (fun n => by
      have h := CNF.length_tseitinFormula_le (card_incidence_grid3Ends_le (2 * n + 1))
        (χ := grid3Charge n)
      have hc : Fintype.card (Grid3Vertex (2 * n + 1)) = 2 * (2 * n + 1) ^ 2 := by
        simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_two]; ring
      rw [hc] at h
      exact h.trans (le_of_eq (by ring)))
    (fun n e => bigOr (grid3EdgeList n e))
    (fun n e => altDepth_bigOr_le_one _)
    (fun n e => by rw [size_bigOr]; have := length_grid3EdgeList_le n e; omega)
    (fun hD hS hT _ _ hc => derivesInDepth_grid3Tseitin_clause hD hS hT hc)

/-! ### Part 6: Polynomial `Frege` upper bounds and `3-CNF`/`4-CNF` `AC⁰-Frege <_{exp} Frege` -/

private theorem exists_polynomiallyBounded_frege_of_grid_ub
    {V E : ℕ → Type} [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (E n)] [∀ n, Fintype (E n)]
    (ends : ∀ n, E n → Sym2 (V n)) (χ : ∀ n, V n → Bool) (d aV aE : ℕ)
    (hdeg : ∀ n v, #(Multigraph.incidence (ends n) v) ≤ d)
    (hpar : ∀ n, parityOn Finset.univ (χ n) = true)
    (hV : ∀ n, Fintype.card (V n) = aV * (2 * n + 1) ^ 2)
    (hE : ∀ n, Fintype.card (E n) ≤ aE * (2 * n + 1) ^ 2) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
      ∃ L, IsProof ((CNF.tseitinFormula (ends n) (χ n)).map Clause.toFormula) L ∧
        ⊥ ∈ L ∧ proofSize L ≤ p n := by
  obtain ⟨C, hC⟩ := exists_isProof_bot_tseitinFormula
  refine ⟨fun n => C * (aV * (2 * n + 1) ^ 2 + 1) * (2 ^ d * (d + 1) + 1) *
      (aE * (2 * n + 1) ^ 2 + 1) ^ 4, ?_, fun n => ?_⟩
  · refine PolynomiallyBounded.of_forall_le
      (C * (2 ^ d * (d + 1) + 1) * (4 * aV + 1) * (4 * aE + 1) ^ 4) 10 fun n => ?_
    have hsq : (2 * n + 1) ^ 2 ≤ 4 * (n + 1) ^ 2 := by
      have : (2 * n + 1) ^ 2 = 4 * n ^ 2 + 4 * n + 1 := by ring
      have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      omega
    have h1 : aV * (2 * n + 1) ^ 2 + 1 ≤ (4 * aV + 1) * (n + 1) ^ 2 := by
      have : 1 ≤ (n + 1) ^ 2 := by nlinarith
      nlinarith
    have h2 : aE * (2 * n + 1) ^ 2 + 1 ≤ (4 * aE + 1) * (n + 1) ^ 2 := by
      have : 1 ≤ (n + 1) ^ 2 := by nlinarith
      nlinarith
    have h2p : (aE * (2 * n + 1) ^ 2 + 1) ^ 4 ≤ (4 * aE + 1) ^ 4 * (n + 1) ^ 8 := by
      calc _ ≤ ((4 * aE + 1) * (n + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left h2 4
        _ = (4 * aE + 1) ^ 4 * (n + 1) ^ 8 := by ring
    calc C * (aV * (2 * n + 1) ^ 2 + 1) * (2 ^ d * (d + 1) + 1) *
          (aE * (2 * n + 1) ^ 2 + 1) ^ 4
        = C * (2 ^ d * (d + 1) + 1) *
            ((aV * (2 * n + 1) ^ 2 + 1) * (aE * (2 * n + 1) ^ 2 + 1) ^ 4) := by ring
      _ ≤ C * (2 ^ d * (d + 1) + 1) *
            (((4 * aV + 1) * (n + 1) ^ 2) * ((4 * aE + 1) ^ 4 * (n + 1) ^ 8)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2p)
      _ = C * (2 ^ d * (d + 1) + 1) * (4 * aV + 1) * (4 * aE + 1) ^ 4 * (n + 1) ^ 10 := by
          ring
  · obtain ⟨L, hL, hbot, -, hsym⟩ := hC (ends n) (χ n) (hdeg n) (hpar n)
    refine ⟨L, hL, hbot, hsym.trans ?_⟩
    rw [hV n]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hE n) 1) 4)

/-- **Polynomial-size non-extended `Frege` upper bound on the `4-CNF` 2D grid Tseitin family**
(via `TseitinUpperBound.lean`). -/
theorem exists_polynomiallyBounded_frege_gridTseitin :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
      ∃ L, IsProof ((gridTseitinCNF n).map Clause.toFormula) L ∧
        ⊥ ∈ L ∧ proofSize L ≤ p n :=
  exists_polynomiallyBounded_frege_of_grid_ub (fun n => gridEnds (2 * n + 1)) gridCharge 4 1 2
    (fun n => card_incidence_gridEnds_le (2 * n + 1)) parityOn_gridCharge
    (fun n => by simp [Fintype.card_prod, Fintype.card_fin, pow_two])
    (fun n => by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.add_sub_cancel]
      have : (2 * n + 1) ^ 2 = (2 * n + 1) * (2 * n + 1) := sq _
      nlinarith)

/-- **Polynomial-size non-extended `Frege` upper bound on the `3-CNF` degree-3 subdivided grid
Tseitin family** (via `TseitinUpperBound.lean`). -/
theorem exists_polynomiallyBounded_frege_grid3Tseitin :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
      ∃ L, IsProof ((grid3TseitinCNF n).map Clause.toFormula) L ∧
        ⊥ ∈ L ∧ proofSize L ≤ p n :=
  exists_polynomiallyBounded_frege_of_grid_ub (fun n => grid3Ends (2 * n + 1)) grid3Charge 3 2 3
    (fun n => card_incidence_grid3Ends_le (2 * n + 1)) parityOn_grid3Charge
    (fun n => by simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_two]; ring)
    (fun n => by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.add_sub_cancel]
      have : (2 * n + 1) ^ 2 = (2 * n + 1) * (2 * n + 1) := sq _
      nlinarith)

/-- Helper converting a stretched-exponential lower bound plus polynomial upper bound into
non-existence of any polynomially bounded bounded-depth simulation. -/
private theorem not_simulates_of_stretched_lb_and_poly_ub {E : ℕ → Type} [∀ n, DecidableEq (E n)]
    {cnf : ∀ n, CNF (E n)} {d : ℕ}
    (hlb : ∃ K₀ : ℕ, ∀ d' : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (Formula (E n)),
      IsProof ((cnf n).map Clause.toFormula) L → ⊥ ∈ L →
      (∀ φ ∈ L, Formula.altDepth φ ≤ d') →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d' + K₀) : ℝ))) / 512) ≤ proofSize L)
    (hub : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
      ∃ L, IsProof ((cnf n).map Clause.toFormula) L ∧ ⊥ ∈ L ∧ proofSize L ≤ p n) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, IsProof ((cnf n).map Clause.toFormula) L ∧ ⊥ ∈ L ∧ proofSize L ≤ s) →
      ∃ L', IsProof ((cnf n).map Clause.toFormula) L' ∧ ⊥ ∈ L' ∧
        (∀ φ ∈ L', Formula.altDepth φ ≤ d) ∧ proofSize L' ≤ f s := by
  rintro ⟨f, hf, hsim⟩
  obtain ⟨p, hp, hpf⟩ := hub
  obtain ⟨K₀, hK₀⟩ := hlb
  obtain ⟨n_lb, hn_lb⟩ := hK₀ d
  obtain ⟨c, k, hck⟩ := polynomiallyBounded_iff_le.mp (hf.comp hp)
  obtain ⟨n_dom, _, hdom⟩ := CountTwo.exists_forall_pow_lt_two_pow_floor_div (C := 512) (by omega)
    (d + K₀) (2 * k + 1)
  let N := max n_lb (max n_dom (max c 2))
  have hN_lb : n_lb ≤ N := le_max_left ..
  have hN_dom : n_dom ≤ N := (le_max_left ..).trans (le_max_right ..)
  have hNc : c ≤ N := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hN2 : 2 ≤ N := ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  obtain ⟨L', hL', hbot', hdep', hsz'⟩ := hsim N (p N) (hpf N)
  have h1 := hn_lb N hN_lb L' hL' hbot' hdep'
  have h2 := hdom N hN_dom
  have h3 := hsz'.trans (hck N)
  have hdom_ck : c * (N + 1) ^ k ≤ N ^ (2 * k + 1) := by
    have hN1 : N + 1 ≤ N ^ 2 := by nlinarith
    have hpow : (N + 1) ^ k ≤ N ^ (2 * k) := by
      calc (N + 1) ^ k ≤ (N ^ 2) ^ k := Nat.pow_le_pow_left hN1 k
        _ = N ^ (2 * k) := by rw [← pow_mul]
    calc c * (N + 1) ^ k ≤ N * N ^ (2 * k) := Nat.mul_le_mul hNc hpow
      _ = N ^ (2 * k + 1) := by rw [pow_succ']
  omega

/-- **Unconditional exponential separation `AC⁰-Frege <_{exp} Frege` on the `4-CNF` 2D grid
Tseitin family** [BenSasson2002], [BeameEtAl1996]: for every fixed alternation depth `d`, no
polynomially bounded function simulates ordinary `Frege` in depth-`d` `Frege` on
`gridTseitinCNF n`. -/
theorem not_exists_polynomiallyBounded_bdFrege_simulates_gridTseitin (d : ℕ) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, IsProof ((gridTseitinCNF n).map Clause.toFormula) L ∧ ⊥ ∈ L ∧ proofSize L ≤ s) →
      ∃ L', IsProof ((gridTseitinCNF n).map Clause.toFormula) L' ∧ ⊥ ∈ L' ∧
        (∀ φ ∈ L', Formula.altDepth φ ≤ d) ∧ proofSize L' ≤ f s :=
  not_simulates_of_stretched_lb_and_poly_ub exists_two_pow_le_symbolSize_of_gridTseitin_refutation
    exists_polynomiallyBounded_frege_gridTseitin

/-- **Unconditional exponential separation `AC⁰-Frege <_{exp} Frege` on a bounded-width `3-CNF`
Tseitin family** [BenSasson2002], [BeameEtAl1996]: for every fixed alternation depth `d`, no
polynomially bounded function simulates ordinary `Frege` in depth-`d` `Frege` on the `3-CNF`
family `grid3TseitinCNF n` (`∀ c ∈ grid3TseitinCNF n, c.length ≤ 3`). -/
theorem not_exists_polynomiallyBounded_bdFrege_simulates_grid3Tseitin (d : ℕ) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, IsProof ((grid3TseitinCNF n).map Clause.toFormula) L ∧ ⊥ ∈ L ∧ proofSize L ≤ s) →
      ∃ L', IsProof ((grid3TseitinCNF n).map Clause.toFormula) L' ∧ ⊥ ∈ L' ∧
        (∀ φ ∈ L', Formula.altDepth φ ≤ d) ∧ proofSize L' ≤ f s :=
  not_simulates_of_stretched_lb_and_poly_ub exists_two_pow_le_symbolSize_of_grid3Tseitin_refutation
    exists_polynomiallyBounded_frege_grid3Tseitin

end Cslib.Logic.PL.Frege
