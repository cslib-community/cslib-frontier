/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.TuttePolynomialAndStanleyReciprocity.TuttePoly
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# Chromatic polynomial and Whitney's no-broken-circuit theorem

Defines the chromatic polynomial `chromPoly G : Polynomial ℤ` of a finite edge-indexed multigraph
and proves its combinatorial evaluation, Tutte specialization, and Whitney no-broken-circuit
expansion:

* `eval_chromPoly_nat_and_tutte`: for every `k : ℕ`, `(chromPoly G).eval k` counts proper
  `k`-colorings of `G`, and for every `z : ℤ`,
  `(chromPoly G).eval z = (-1) ^ r(G) * z ^ c(G) * T_G(1 - z, 0)`.
* **Whitney's (1932) no-broken-circuit theorem** (`chromPoly_eq_sum_nbcCount`): for any linear
  order on `E`,
  `chromPoly G = ∑ j ∈ range (edgeRank G univ + 1), (-1) ^ j * nbcCount G j * X ^ (|V| - j)`,
  proved via the Blass–Sagan (1997) largest-`min'` sign-reversing involution on broken circuits.

## Main definitions

* `Cslib.Combinatorics.TuttePolynomial.chromPoly`: chromatic polynomial
  `∑ A : Finset E, (-1) ^ |A| * X ^ compCount G A`.
* `Cslib.Combinatorics.TuttePolynomial.IsProperEdgeColoring`: proper vertex `k`-coloring.
* `Cslib.Combinatorics.TuttePolynomial.IsCircuit`: minimal dependent edge subset (`Prop`-valued
  structure).
* `Cslib.Combinatorics.TuttePolynomial.IsNBC`, `nbcCount`: no-broken-circuit subsets and their
  cardinality counts.

## Main results

* `Cslib.Combinatorics.TuttePolynomial.eval_chromPoly_nat_and_tutte`: proper coloring count and
  Tutte specialization of `chromPoly`.
* `Cslib.Combinatorics.TuttePolynomial.chromPoly_eq_sum_nbcCount`: Whitney's no-broken-circuit
  theorem.

## Implementation notes

* `IsCircuit` is represented as a `Prop`-valued structure with named fields `not_forest` and
  `erase_forest`.
* The Blass–Sagan involution toggles the maximum minimum element among all circuits whose broken
  circuit is contained in a non-NBC subset `A`, preserving `compCount G A` while flipping
  `(-1) ^ A.card`.
* No `Real` or `Complex` imports are used (`assert_not_exists Real`).

## References

* [B. Bollobás, *Modern Graph Theory*, Chapter X][Bollobas1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
* H. Whitney (1932); A. Blass and B. E. Sagan (1997)
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.TuttePolynomial

open Finset

universe u

variable {V E : Type u}

/-- Chromatic polynomial `χ_G(X) = ∑ A, (-1) ^ |A| * X ^ compCount G A`. -/
@[expose] noncomputable def chromPoly [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) : Polynomial ℤ :=
  ∑ A : Finset E, (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ compCount G A

/-- A vertex `k`-coloring is proper when no edge connects identically colored endpoints. -/
@[expose] def IsProperEdgeColoring (G : EdgeGraph V E) {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ e : E, c (G.ends e).fst ≠ c (G.ends e).snd

instance instDecidableIsProperEdgeColoring [Fintype E]
    (G : EdgeGraph V E) {k : ℕ} (c : V → Fin k) : Decidable (IsProperEdgeColoring G c) :=
  Fintype.decidableForallFintype

section ChromaticEval

private theorem card_constant_colorings_eq_pow_compCount [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) (k : ℕ) :
    ((univ.filter fun c : V → Fin k => ∀ e ∈ A, c (G.ends e).fst = c (G.ends e).snd).card : ℤ) =
      (k : ℤ) ^ compCount G A := by
  have hconst_conn (c : V → Fin k)
      (hc : ∀ e ∈ A, c (G.ends e).fst = c (G.ends e).snd) :
      ∀ u v : V, EdgeConn G A u v → c u = c v := by
    have : IsEquiv V (fun a b => c a = c b) :=
      { refl := fun _ => rfl
        symm := fun _ _ h => h.symm
        trans := fun _ _ _ h1 h2 => h1.trans h2 }
    refine Relation.eqvGen_le (r := EdgeAdj G A) (r' := fun a b => c a = c b) ?_
    rintro a b ⟨e, he, h1 | h2⟩
    · have ha : (G.ends e).fst = a := (Prod.ext_iff.mp h1).left
      have hb : (G.ends e).snd = b := (Prod.ext_iff.mp h1).right
      rw [← ha, ← hb]
      exact hc e he
    · have ha : (G.ends e).fst = b := (Prod.ext_iff.mp h2).left
      have hb : (G.ends e).snd = a := (Prod.ext_iff.mp h2).right
      rw [← ha, ← hb]
      exact (hc e he).symm
  let eqv : {c : V → Fin k // ∀ e ∈ A, c (G.ends e).fst = c (G.ends e).snd} ≃
      (Quotient (connSetoid G A) → Fin k) :=
    { toFun := fun s => Quotient.lift s.val (hconst_conn s.val s.property)
      invFun := fun f => ⟨fun v => f (Quotient.mk _ v), fun e he =>
        congrArg f (Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, he, Or.inl Prod.mk.eta.symm⟩))⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
      right_inv := fun _ => funext fun q => Quotient.inductionOn q fun _ => rfl }
  have hc : (univ.filter fun c : V → Fin k =>
        ∀ e ∈ A, c (G.ends e).fst = c (G.ends e).snd).card = k ^ compCount G A := by
    rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_fin]
    rfl
  exact_mod_cast hc

/-- Evaluation of `chromPoly G` at natural `k` counts proper `k`-colorings, and at every `z : ℤ`
equals `(-1) ^ r(G) * z ^ c(G) * T_G(1 - z, 0)`. -/
theorem eval_chromPoly_nat_and_tutte [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (k : ℕ) (z : ℤ) :
    (chromPoly G).eval (k : ℤ) = ((univ.filter (IsProperEdgeColoring G (k := k))).card : ℤ) ∧
      (chromPoly G).eval z = (-1 : ℤ) ^ edgeRank G univ * z ^ compCount G univ *
        MvPolynomial.eval ![1 - z, 0] (tuttePoly G) := by
  constructor
  · -- Part 1: inclusion–exclusion over edge subsets counts proper `k`-colorings.
    have hprod_ind (c : V → Fin k) :
        (if IsProperEdgeColoring G c then (1 : ℤ) else 0) =
          ∏ e : E, ((1 : ℤ) + if c (G.ends e).fst = c (G.ends e).snd then -1 else 0) := by
      by_cases h : IsProperEdgeColoring G c
      · simp only [h, ↓reduceIte]
        symm
        refine Finset.prod_eq_one fun e _ => ?_
        have hne : c (G.ends e).fst ≠ c (G.ends e).snd := h e
        simp [hne]
      · simp only [h, ↓reduceIte]
        unfold IsProperEdgeColoring at h
        push Not at h
        obtain ⟨e, he⟩ := h
        symm
        refine Finset.prod_eq_zero (mem_univ e) ?_
        simp [he]
    calc (chromPoly G).eval (k : ℤ)
        = ∑ A : Finset E, (-1 : ℤ) ^ A.card * (k : ℤ) ^ compCount G A := by
            unfold chromPoly
            rw [← Polynomial.coe_evalRingHom, map_sum]
            refine Finset.sum_congr rfl fun A _ => by simp
      _ = ∑ A : Finset E, (-1 : ℤ) ^ A.card *
            ((univ.filter fun c : V → Fin k =>
              ∀ e ∈ A, c (G.ends e).fst = c (G.ends e).snd).card : ℤ) :=
            Finset.sum_congr rfl fun A _ => by rw [card_constant_colorings_eq_pow_compCount G A k]
      _ = ∑ A : Finset E, ∑ c : V → Fin k,
            ∏ e ∈ A, (if c (G.ends e).fst = c (G.ends e).snd then (-1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            split_ifs with hc
            · simp only [Nat.cast_one, mul_one]
              symm
              calc ∏ e ∈ A, (if c (G.ends e).fst = c (G.ends e).snd then (-1 : ℤ) else 0)
                  = ∏ _e ∈ A, (-1 : ℤ) := Finset.prod_congr rfl fun e he => by simp [hc e he]
                _ = (-1 : ℤ) ^ A.card := Finset.prod_const _
            · simp only [Nat.cast_zero, mul_zero]
              push Not at hc
              obtain ⟨e, heA, hne⟩ := hc
              symm
              refine Finset.prod_eq_zero heA ?_
              simp only [hne, ↓reduceIte]
      _ = ∑ c : V → Fin k, ∑ A : Finset E,
            ∏ e ∈ A, (if c (G.ends e).fst = c (G.ends e).snd then (-1 : ℤ) else 0) :=
            Finset.sum_comm
      _ = ∑ c : V → Fin k,
            ∏ e : E, ((1 : ℤ) + if c (G.ends e).fst = c (G.ends e).snd then -1 else 0) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            classical
            simp_rw [add_comm (1 : ℤ)]
            rw [Finset.prod_add, Finset.powerset_univ]
            refine Finset.sum_congr rfl fun A _ => by simp
      _ = ∑ c : V → Fin k, (if IsProperEdgeColoring G c then (1 : ℤ) else 0) :=
            Finset.sum_congr rfl fun c _ => (hprod_ind c).symm
      _ = ((univ.filter (IsProperEdgeColoring G (k := k))).card : ℤ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  · -- Part 2: termwise comparison of `chromPoly G` at `z` with `tuttePoly G` at `(1 - z, 0)`.
    unfold chromPoly tuttePoly
    rw [← Polynomial.coe_evalRingHom, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow, map_pow,
      map_sub, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, map_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub]
    have h1z : (1 : ℤ) - z - 1 = (-1 : ℤ) * z := by ring
    rw [h1z, mul_pow]
    have hrA_le : edgeRank G A ≤ edgeRank G univ := edgeRank_mono G (subset_univ A)
    have hrA_card : edgeRank G A ≤ A.card := edgeRank_le_card G A
    have hcomp_eq : compCount G univ + (edgeRank G univ - edgeRank G A) = compCount G A := by
      have h1 := compCount_le_card G univ
      have h2 := compCount_le_card G A
      unfold edgeRank at hrA_le ⊢
      omega
    have hsign_eq :
        (-1 : ℤ) ^ edgeRank G univ * (-1 : ℤ) ^ (edgeRank G univ - edgeRank G A) *
          (-1 : ℤ) ^ edgeNullity G A = (-1 : ℤ) ^ A.card := by
      rw [← pow_add, ← pow_add]
      have hexp : edgeRank G univ + (edgeRank G univ - edgeRank G A) + edgeNullity G A =
          2 * (edgeRank G univ - edgeRank G A) + A.card := by
        unfold edgeNullity
        omega
      rw [hexp, pow_add, pow_mul]
      have hsq : (-1 : ℤ) ^ 2 = 1 := by decide
      rw [hsq, one_pow, one_mul]
    calc (-1 : ℤ) ^ A.card * z ^ compCount G A
        = ((-1 : ℤ) ^ edgeRank G univ * (-1 : ℤ) ^ (edgeRank G univ - edgeRank G A) *
            (-1 : ℤ) ^ edgeNullity G A) *
            (z ^ compCount G univ * z ^ (edgeRank G univ - edgeRank G A)) := by
          rw [hsign_eq, ← pow_add, hcomp_eq]
      _ = (-1 : ℤ) ^ edgeRank G univ * z ^ compCount G univ *
            ((-1 : ℤ) ^ (edgeRank G univ - edgeRank G A) * z ^ (edgeRank G univ - edgeRank G A) *
              (-1 : ℤ) ^ edgeNullity G A) := by ring

end ChromaticEval

/-! ### Graphic Circuits and Whitney's No-Broken-Circuit Theorem -/

/-- A graphic circuit is a minimal dependent edge subset. -/
structure IsCircuit [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (C : Finset E) : Prop where
  /-- The edge subset is dependent (not an acyclic forest). -/
  not_forest : ¬ IsEdgeForest G C
  /-- Removing any edge from `C` leaves an acyclic forest. -/
  erase_forest : ∀ e ∈ C, IsEdgeForest G (C.erase e)

/-- An edge subset `A` contains no broken circuit with respect to a linear order on `E`. -/
@[expose] def IsNBC [Fintype V] [DecidableEq V] [LinearOrder E]
    (G : EdgeGraph V E) (A : Finset E) : Prop :=
  ∀ C : Finset E, IsCircuit G C → ∀ hC : C.Nonempty, ¬ (C.erase (C.min' hC) ⊆ A)

instance instDecidableIsNBC [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
    (G : EdgeGraph V E) (A : Finset E) : Decidable (IsNBC G A) := by
  letI : ∀ C : Finset E, Decidable (IsCircuit G C) := fun C =>
    decidable_of_iff (¬ IsEdgeForest G C ∧ ∀ e ∈ C, IsEdgeForest G (C.erase e))
      ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  exact Fintype.decidableForallFintype

/-- Number of no-broken-circuit subsets of `G` of exact cardinality `j`. -/
@[expose] def nbcCount [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
    (G : EdgeGraph V E) (j : ℕ) : ℕ :=
  (univ.filter fun A : Finset E => IsNBC G A ∧ A.card = j).card

section WhitneyNBC

variable [Fintype V] [DecidableEq V]

private theorem edgeConn_of_isCircuit_erase [DecidableEq E]
    {G : EdgeGraph V E} {C : Finset E} (hC : IsCircuit G C) {e : E} (he : e ∈ C) :
    EdgeConn G (C.erase e) (G.ends e).fst (G.ends e).snd := by
  by_contra hnot
  have h1 := edgeRank_insert G (C.erase e) e
  rw [insert_erase he] at h1
  simp only [hnot, ↓reduceIte] at h1
  have hfor := hC.erase_forest e he
  unfold IsEdgeForest at hfor
  have hcard : (C.erase e).card + 1 = C.card := by
    have := card_erase_add_one he
    omega
  exact hC.not_forest (by unfold IsEdgeForest; omega)

private theorem isEdgeForest_of_isNBC [LinearOrder E]
    {G : EdgeGraph V E} {A : Finset E} (hA : IsNBC G A) : IsEdgeForest G A := by
  by_contra hnot
  obtain ⟨C, hC_mem, hC_min⟩ :=
    Finset.exists_min_image (A.powerset.filter fun C => ¬ IsEdgeForest G C) Finset.card
      ⟨A, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hnot⟩⟩
  obtain ⟨hCA_pow, hC_not⟩ := mem_filter.mp hC_mem
  have hCA : C ⊆ A := mem_powerset.mp hCA_pow
  have hC_ne : C.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hC_not (by unfold IsEdgeForest; rw [edgeRank_empty, card_empty])
  have hcirc : IsCircuit G C := by
    refine ⟨hC_not, fun e he => ?_⟩
    by_contra hnot_er
    have hle := hC_min (C.erase e) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset e C).trans hCA), hnot_er⟩)
    have hlt : (C.erase e).card < C.card := card_erase_lt_of_mem he
    omega
  exact hA C hcirc hC_ne ((erase_subset _ C).trans hCA)

/-- Toggle membership of an element `e` in a finite set `A`. -/
private def toggleEdge [DecidableEq E] (e : E) (A : Finset E) : Finset E :=
  if e ∈ A then A.erase e else insert e A

private theorem toggleEdge_involutive [DecidableEq E] (e : E) (A : Finset E) :
    toggleEdge e (toggleEdge e A) = A := by
  unfold toggleEdge
  split_ifs with h1 h2 h3
  · exact absurd h2 (notMem_erase e A)
  · exact insert_erase h1
  · exact erase_insert h1
  · exact absurd (mem_insert_self e A) h3

private theorem subset_toggleEdge_iff [DecidableEq E] (e : E) (A S : Finset E) (heS : e ∉ S) :
    S ⊆ toggleEdge e A ↔ S ⊆ A := by
  unfold toggleEdge
  split_ifs with h1
  · exact ⟨fun h => h.trans (erase_subset e A),
      fun h x hx => mem_erase.mpr ⟨fun hxe => heS (hxe ▸ hx), h hx⟩⟩
  · exact ⟨fun h x hx => (mem_insert.mp (h hx)).resolve_left (fun hxe => heS (hxe ▸ hx)),
      fun h => h.trans (subset_insert e A)⟩

/-- **Whitney's (1932) no-broken-circuit theorem**: the coefficients of `chromPoly G` count
no-broken-circuit subsets of each cardinality `j ≤ edgeRank G univ`. -/
theorem chromPoly_eq_sum_nbcCount [Fintype E] [LinearOrder E] (G : EdgeGraph V E) :
    chromPoly G = ∑ j ∈ range (edgeRank G univ + 1),
      (-1 : Polynomial ℤ) ^ j * Polynomial.C (nbcCount G j : ℤ) *
        Polynomial.X ^ (Fintype.card V - j) := by
  classical
  -- Phase 1: Split `chromPoly G` into NBC and non-NBC edge subsets.
  unfold chromPoly
  have hpart : (univ : Finset (Finset E)) =
      univ.filter (IsNBC G) ∪ univ.filter (fun A => ¬ IsNBC G A) := by
    ext A
    simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
    exact em _
  have hdisj : Disjoint (univ.filter (IsNBC G)) (univ.filter fun A => ¬ IsNBC G A) := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact (mem_filter.mp h2).right (mem_filter.mp h1).right
  rw [hpart, Finset.sum_union hdisj]
  -- Phase 2: Define the Blass–Sagan largest-`min'` sign-reversing involution `τ`.
  let isBCMin (A : Finset E) (e : E) : Prop :=
    ∃ C : Finset E, IsCircuit G C ∧ ∃ hC : C.Nonempty, C.min' hC = e ∧ C.erase e ⊆ A
  let bcMins (A : Finset E) : Finset E := univ.filter (isBCMin A)
  have hbc_nonempty : ∀ A : Finset E, ¬ IsNBC G A ↔ (bcMins A).Nonempty := fun A => by
    unfold IsNBC
    push Not
    constructor
    · rintro ⟨C, hcirc, hC, hsub⟩
      exact ⟨C.min' hC, mem_filter.mpr ⟨mem_univ _, C, hcirc, hC, rfl, hsub⟩⟩
    · rintro ⟨e, he⟩
      rcases (mem_filter.mp he).right with ⟨C, hcirc, hC, rfl, hsub⟩
      exact ⟨C, hcirc, hC, hsub⟩
  let τ (A : Finset E) : Finset E :=
    if h : (bcMins A).Nonempty then toggleEdge ((bcMins A).max' h) A else A
  have hτ_props (A : Finset E) (hA : ¬ IsNBC G A) :
      ¬ IsNBC G (τ A) ∧ τ (τ A) = A ∧
        (-1 : Polynomial ℤ) ^ (τ A).card * Polynomial.X ^ compCount G (τ A) =
          -((-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ compCount G A) := by
    have hne : (bcMins A).Nonempty := (hbc_nonempty A).mp hA
    let e₀ := (bcMins A).max' hne
    have hτA : τ A = toggleEdge e₀ A := by simp only [τ, hne, ↓reduceDIte, e₀]
    have he₀_mem : e₀ ∈ bcMins A := max'_mem _ hne
    obtain ⟨C₀, hC₀_circ, hC₀_ne, hC₀_min, hC₀_sub⟩ := (mem_filter.mp he₀_mem).right
    have he₀_in_τ : e₀ ∈ bcMins (τ A) := by
      rw [hτA]
      refine mem_filter.mpr ⟨mem_univ _, C₀, hC₀_circ, hC₀_ne, hC₀_min, ?_⟩
      exact (subset_toggleEdge_iff e₀ A (C₀.erase e₀) (notMem_erase e₀ C₀)).mpr hC₀_sub
    have hne' : (bcMins (τ A)).Nonempty := ⟨e₀, he₀_in_τ⟩
    have hmax' : (bcMins (τ A)).max' hne' = e₀ := by
      apply le_antisymm
      · refine max'_le _ _ _ fun e₁ he₁ => ?_
        by_contra hgt
        have hlt : e₀ < e₁ := lt_of_not_ge hgt
        obtain ⟨C₁, hC₁_circ, hC₁_ne, hC₁_min, hC₁_sub⟩ := (mem_filter.mp he₁).right
        have he₀_not_C₁ : e₀ ∉ C₁.erase e₁ := fun hm => by
          have hmem : e₀ ∈ C₁ := mem_of_mem_erase hm
          have hle : e₁ ≤ e₀ := hC₁_min ▸ min'_le C₁ e₀ hmem
          exact not_lt_of_ge hle hlt
        rw [hτA, subset_toggleEdge_iff e₀ A (C₁.erase e₁) he₀_not_C₁] at hC₁_sub
        have he₁_A : e₁ ∈ bcMins A :=
          mem_filter.mpr ⟨mem_univ _, C₁, hC₁_circ, hC₁_ne, hC₁_min, hC₁_sub⟩
        exact not_lt_of_ge (le_max' (bcMins A) e₁ he₁_A) hlt
      · exact le_max' (bcMins (τ A)) e₀ he₀_in_τ
    have hinv : τ (τ A) = A := by
      calc τ (τ A) = toggleEdge ((bcMins (τ A)).max' hne') (τ A) := by
              simp only [τ, hne', ↓reduceDIte]
        _ = toggleEdge e₀ (toggleEdge e₀ A) := by rw [hmax', hτA]
        _ = A := toggleEdge_involutive e₀ A
    have hconn_e₀ : EdgeConn G (C₀.erase e₀) (G.ends e₀).fst (G.ends e₀).snd :=
      edgeConn_of_isCircuit_erase hC₀_circ (hC₀_min ▸ min'_mem C₀ hC₀_ne)
    have hcomp : compCount G (τ A) = compCount G A := by
      rw [hτA]
      unfold toggleEdge
      split_ifs with hin
      · have hsub_er : C₀.erase e₀ ⊆ A.erase e₀ := fun x hx =>
          mem_erase.mpr ⟨(mem_erase.mp hx).left, hC₀_sub hx⟩
        have hc : EdgeConn G (A.erase e₀) (G.ends e₀).fst (G.ends e₀).snd :=
          edgeConn_mono hsub_er hconn_e₀
        have hins := compCount_insert_of_conn G (A.erase e₀) e₀ hc
        rw [insert_erase hin] at hins
        exact hins.symm
      · have hc : EdgeConn G A (G.ends e₀).fst (G.ends e₀).snd :=
          edgeConn_mono hC₀_sub hconn_e₀
        exact compCount_insert_of_conn G A e₀ hc
    have hsign : (-1 : Polynomial ℤ) ^ (τ A).card = -((-1 : Polynomial ℤ) ^ A.card) := by
      rw [hτA]
      unfold toggleEdge
      split_ifs with hin
      · have hcard := card_erase_add_one hin
        rw [← hcard, pow_succ]
        ring
      · rw [card_insert_of_notMem hin, pow_succ]
        ring
    refine ⟨(hbc_nonempty (τ A)).mpr hne', hinv, ?_⟩
    rw [hcomp, hsign]
    ring
  -- Phase 3: The involution shows the non-NBC sum cancels to `0`.
  have hnon_nbc_zero :
      ∑ A ∈ univ.filter (fun A : Finset E => ¬ IsNBC G A),
        (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ compCount G A = 0 := by
    set S : Polynomial ℤ :=
      ∑ A ∈ univ.filter (fun A : Finset E => ¬ IsNBC G A),
        (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ compCount G A
    have hneg : S = -S := by
      calc S = ∑ A ∈ univ.filter (fun A : Finset E => ¬ IsNBC G A),
            (-1 : Polynomial ℤ) ^ (τ A).card * Polynomial.X ^ compCount G (τ A) :=
            (Finset.sum_bij (fun A _ => τ A)
              (fun A hA => by
                obtain ⟨hτ_non, _, _⟩ := hτ_props A (mem_filter.mp hA).right
                exact mem_filter.mpr ⟨mem_univ _, hτ_non⟩)
              (fun A₁ hA₁ A₂ hA₂ h => by
                obtain ⟨_, hinv1, _⟩ := hτ_props A₁ (mem_filter.mp hA₁).right
                obtain ⟨_, hinv2, _⟩ := hτ_props A₂ (mem_filter.mp hA₂).right
                rw [← hinv1, ← hinv2, h])
              (fun A hA => by
                obtain ⟨hτ_non, hinv, _⟩ := hτ_props A (mem_filter.mp hA).right
                exact ⟨τ A, mem_filter.mpr ⟨mem_univ _, hτ_non⟩, hinv⟩)
              (fun _ _ => rfl)).symm
        _ = ∑ A ∈ univ.filter (fun A : Finset E => ¬ IsNBC G A),
            -((-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ compCount G A) :=
            Finset.sum_congr rfl fun A hA => by
              obtain ⟨_, _, hneg_term⟩ := hτ_props A (mem_filter.mp hA).right
              exact hneg_term
        _ = -S := by
            dsimp only [S]
            exact Finset.sum_neg_distrib
              (f := fun A : Finset E => (-1 : Polynomial ℤ) ^ A.card *
                Polynomial.X ^ compCount G A)
    have h2 : (2 : Polynomial ℤ) * S = 0 := by
      rw [two_mul]
      calc S + S = S + -S := congrArg (S + ·) hneg
        _ = 0 := add_neg_cancel S
    have h2ne : (2 : Polynomial ℤ) ≠ 0 := by
      intro h
      have hc := congrArg (fun p : Polynomial ℤ => p.eval 0) h
      simp at hc
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  rw [hnon_nbc_zero, add_zero]
  -- Phase 4: Group NBC subsets (which are all forests) by cardinality `j ≤ edgeRank G univ`.
  have hmaps : ∀ A ∈ univ.filter (IsNBC G), A.card ∈ range (edgeRank G univ + 1) := by
    intro A hA
    rw [mem_range]
    have hfor : IsEdgeForest G A := isEdgeForest_of_isNBC (mem_filter.mp hA).right
    have hle : edgeRank G A ≤ edgeRank G univ := edgeRank_mono G (subset_univ A)
    unfold IsEdgeForest at hfor
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfilt : (univ.filter (IsNBC G)).filter (fun A => A.card = j) =
      univ.filter (fun A : Finset E => IsNBC G A ∧ A.card = j) := by
    ext A
    simp
  rw [hfilt]
  have hterm : ∀ A ∈ univ.filter (fun A : Finset E => IsNBC G A ∧ A.card = j),
      (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ compCount G A =
        (-1 : Polynomial ℤ) ^ j * Polynomial.X ^ (Fintype.card V - j) := by
    intro A hA
    obtain ⟨hnbc, hcard⟩ := (mem_filter.mp hA).right
    have hfor : IsEdgeForest G A := isEdgeForest_of_isNBC hnbc
    have hle := compCount_le_card G A
    have hcomp : compCount G A = Fintype.card V - j := by
      unfold IsEdgeForest edgeRank at hfor
      omega
    rw [hcard, hcomp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, nbcCount, map_natCast]
  ring

end WhitneyNBC

end Cslib.Combinatorics.TuttePolynomial
