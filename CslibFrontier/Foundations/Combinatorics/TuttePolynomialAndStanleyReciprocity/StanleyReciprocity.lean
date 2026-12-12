/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.TuttePolynomialAndStanleyReciprocity.ChromaticAndNBC
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Acyclic orientations and Stanley's chromatic reciprocity theorem

Establishes Stanley's (1973) chromatic reciprocity theorem on finite edge-indexed multigraphs
`EdgeGraph V E` and its specialization to acyclic orientations:

* Acyclic orientations `IsAcyclicOrient` and weakly compatible `(orientation, k-coloring)` pairs
  `IsStanleyCompatible`, represented as documented `Prop`-valued structures with computable
  `Decidable` instances.
* **Stanley's (1973) chromatic reciprocity theorem** (`stanley_chromatic_reciprocity`):
  for every `k : ℕ`, `(-1) ^ |V| * χ_G(-k)` equals the number of weakly compatible pairs `(D, c)`
  of an acyclic orientation `D` and a `k`-coloring `c`.
* **Acyclic orientation count** (`card_acyclicOrientations_eq_chromPoly_neg_one_and_tutte`):
  specializing at `k = 1`, `#AcyclicOrientations(G) = (-1) ^ |V| * χ_G(-1) = T_G(2, 0)`.

## Main definitions

* `Cslib.Combinatorics.TuttePolynomial.IsAcyclicOrient`: acyclic orientation `D : V → V → Bool` of
  a multigraph (`Prop`-valued structure with `orient_edge`, `edge_adj`, and `acyclic`).
* `Cslib.Combinatorics.TuttePolynomial.IsStanleyCompatible`: weakly compatible pair `(D, c)` of an
  acyclic orientation `D` and a `k`-coloring `c` (`Prop`-valued structure with `acyclicOrient` and
  `monotone`).

## Main results

* `Cslib.Combinatorics.TuttePolynomial.stanley_chromatic_reciprocity`: Stanley's chromatic
  reciprocity theorem.
* `Cslib.Combinatorics.TuttePolynomial.card_acyclicOrientations_eq_chromPoly_neg_one_and_tutte`:
  evaluation `#AcyclicOrientations(G) = (-1) ^ |V| * χ_G(-1) = T_G(2, 0)`.

## Implementation notes

* Computable decidability of `IsAcyclicOrient` bounds directed path lengths in `[1, |V|]` via
  private `DirWalkSteps` and the pigeonhole principle.
* Chromatic polynomial deletion–contraction and the matching Stanley-compatible recurrences are
  kept private; for a non-loop edge `e = (u, v)` without parallel edges, compatible pairs on `G`
  decompose into fibers over `G \ e` (contributing `1` extension ordinarily, and `2` precisely on
  the doubly-extendable subset `stanleyExtra`), and `stanleyExtra` bijects with compatible pairs
  on `G / e`.
* No `Real` or `Complex` imports are used (`assert_not_exists Real`).

## References

* [B. Bollobás, *Modern Graph Theory*, Chapter X][Bollobas1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
* R. P. Stanley (1973)
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.TuttePolynomial

open Finset

universe u

variable {V E : Type u}

/-- Acyclic orientation `D : V → V → Bool` of the multigraph adjacency relation. -/
structure IsAcyclicOrient [Fintype E] (G : EdgeGraph V E) (D : V → V → Bool) : Prop where
  /-- Every edge of `G` is oriented in at least one direction. -/
  orient_edge :
    ∀ e : E, D (G.ends e).fst (G.ends e).snd = true ∨ D (G.ends e).snd (G.ends e).fst = true
  /-- Every directed arc comes from an edge of `G`. -/
  edge_adj : ∀ u v : V, D u v = true → EdgeAdj G univ u v
  /-- The directed relation contains no directed cycle. -/
  acyclic : ∀ v : V, ¬ Relation.TransGen (fun a b => D a b = true) v v

/-- Existence of a directed walk of exact length `k` in a Boolean adjacency relation `D`. -/
private def DirWalkSteps (D : V → V → Bool) : ℕ → V → V → Prop :=
  Nat.rec (fun u v => u = v) (fun _ ih u v => ∃ w : V, ih u w ∧ D w v = true)

section DirectedWalkDecidability

private theorem dirWalkSteps_trans {D : V → V → Bool} {k₁ k₂ : ℕ} {a b c : V}
    (h₁ : DirWalkSteps D k₁ a b) (h₂ : DirWalkSteps D k₂ b c) :
    DirWalkSteps D (k₁ + k₂) a c := by
  induction k₂ generalizing c with
  | zero =>
    change b = c at h₂
    subst h₂
    exact h₁
  | succ k₂ ih =>
    rcases h₂ with ⟨z, hz, hzc⟩
    exact ⟨z, ih hz, hzc⟩

private theorem dirWalkSteps_to_fin_path {D : V → V → Bool} {k : ℕ} {a b : V}
    (hw : DirWalkSteps D k a b) :
    ∃ f : Fin (k + 1) → V, f 0 = a ∧ f (Fin.last k) = b ∧
      ∀ i : Fin k, D (f i.castSucc) (f i.succ) = true := by
  induction k generalizing b with
  | zero =>
    change a = b at hw
    subst hw
    exact ⟨fun _ => a, rfl, rfl, fun i => i.elim0⟩
  | succ k ih =>
    rcases hw with ⟨w, hw, hwb⟩
    obtain ⟨f, h0, hlast, hstep⟩ := ih hw
    refine ⟨Fin.snoc f b, by simp [Fin.snoc, h0], by simp [Fin.snoc], fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => simpa [Fin.snoc, hlast] using hwb
    | cast j =>
      rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      exact hstep j

private theorem dirWalkSteps_of_fin_path {D : V → V → Bool} {k : ℕ}
    (f : Fin (k + 1) → V) (hstep : ∀ i : Fin k, D (f i.castSucc) (f i.succ) = true) :
    DirWalkSteps D k (f 0) (f (Fin.last k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact ⟨f (Fin.last k).castSucc,
      ih (fun i => f i.castSucc) (fun i => hstep i.castSucc),
      hstep (Fin.last k)⟩

/-- On a finite vertex set, `TransGen` for `D` holds iff a directed walk of length in
`[1, |V|]` exists. -/
private theorem transGen_bool_iff_exists_dirWalkSteps [Fintype V] (D : V → V → Bool) (u v : V) :
    Relation.TransGen (fun a b => D a b = true) u v ↔
      ∃ k ∈ Icc 1 (Fintype.card V), DirWalkSteps D k u v := by
  constructor
  · intro h
    have hex : ∃ k, 1 ≤ k ∧ DirWalkSteps D k u v := by
      induction h with
      | single hab => exact ⟨1, le_rfl, u, rfl, hab⟩
      | tail _ hbc ih =>
        obtain ⟨k, hk1, hk⟩ := ih
        exact ⟨k + 1, by omega, _, hk, hbc⟩
    obtain ⟨k, hk1, hk⟩ := hex
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hle : k ≤ Fintype.card V
      · exact ⟨k, mem_Icc.mpr ⟨hk1, hle⟩, hk⟩
      · obtain ⟨f, h0, hlast, hstep⟩ := dirWalkSteps_to_fin_path hk
        -- Among the first `k` vertices `f 0, ..., f (k - 1)`, two must repeat since `|V| < k`.
        have hcard : Fintype.card V < Fintype.card (Fin k) := by
          rw [Fintype.card_fin]
          omega
        obtain ⟨i, j, hij_ne, hfij⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin k => f t.castSucc) hcard
        wlog hij : i < j generalizing i j
        · exact this j i hij_ne.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
        have hij_lt : i.val < j.val := hij
        have hj_lt : j.val < k := j.isLt
        have hw1 : DirWalkSteps D i.val u (f i.castSucc) := by
          let f1 : Fin (i.val + 1) → V := fun t => f ⟨t.val, by omega⟩
          have hs1 := dirWalkSteps_of_fin_path f1 fun t => hstep ⟨t.val, by omega⟩
          rwa [show f1 0 = u from h0,
            show f1 (Fin.last i.val) = f i.castSucc from congrArg f (Fin.ext rfl)] at hs1
        have hw2 : DirWalkSteps D (k - j.val) (f j.castSucc) v := by
          let f2 : Fin (k - j.val + 1) → V := fun t => f ⟨j.val + t.val, by omega⟩
          have hs2 := dirWalkSteps_of_fin_path f2 fun t => by
            have hst := hstep ⟨j.val + t.val, by omega⟩
            simpa [f2, Nat.add_assoc] using hst
          have hf2_last : f2 (Fin.last (k - j.val)) = v := by
            have heq : (⟨j.val + (k - j.val), by omega⟩ : Fin (k + 1)) = Fin.last k :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            exact (congrArg f heq).trans hlast
          rwa [show f2 0 = f j.castSucc from congrArg f (Fin.ext (by simp)), hf2_last] at hs2
        rw [← (hfij : f i.castSucc = f j.castSucc)] at hw2
        exact ih (i.val + (k - j.val)) (by omega) (by omega) (dirWalkSteps_trans hw1 hw2)
  · rintro ⟨k, hk, hwalk⟩
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).left
    clear hk
    induction k generalizing v with
    | zero => omega
    | succ k ih =>
      rcases hwalk with ⟨w, hw, hwv⟩
      by_cases hk0 : k = 0
      · subst hk0
        change u = w at hw
        subst hw
        exact Relation.TransGen.single hwv
      · exact Relation.TransGen.tail (ih w hw (by omega)) hwv

end DirectedWalkDecidability

instance instDecidableIsAcyclicOrient [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (D : V → V → Bool) : Decidable (IsAcyclicOrient G D) := by
  let dirStep : ℕ → V → V → Prop :=
    Nat.rec (fun u v => u = v) (fun _ ih u v => ∃ w : V, ih u w ∧ D w v = true)
  let hdec : ∀ k u v, Decidable (dirStep k u v) :=
    Nat.rec (motive := fun k => ∀ u v, Decidable (dirStep k u v))
      (fun u v => inferInstanceAs (Decidable (u = v)))
      (fun _ ih u v => letI := ih; Fintype.decidableExistsFintype)
  letI : ∀ u v : V, Decidable (Relation.TransGen (fun a b => D a b = true) u v) := fun u v =>
    letI : Decidable (∃ k ∈ Icc 1 (Fintype.card V), dirStep k u v) :=
      @Finset.decidableExistsAndFinset _ (Icc 1 (Fintype.card V)) (fun k => dirStep k u v)
        (fun k => hdec k u v)
    decidable_of_iff (∃ k ∈ Icc 1 (Fintype.card V), dirStep k u v)
      (by exact (transGen_bool_iff_exists_dirWalkSteps D u v).symm)
  exact decidable_of_iff
    ((∀ e : E, D (G.ends e).fst (G.ends e).snd = true ∨ D (G.ends e).snd (G.ends e).fst = true) ∧
      (∀ u v : V, D u v = true → EdgeAdj G univ u v) ∧
      ∀ v : V, ¬ Relation.TransGen (fun a b => D a b = true) v v)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Weakly compatible `(D, c)` pair of an acyclic orientation `D` and a `k`-coloring `c`. -/
structure IsStanleyCompatible [Fintype E]
    (G : EdgeGraph V E) {k : ℕ} (p : (V → V → Bool) × (V → Fin k)) : Prop where
  /-- The first component is an acyclic orientation of `G`. -/
  acyclicOrient : IsAcyclicOrient G p.fst
  /-- The coloring is weakly increasing along every directed arc of `D`. -/
  monotone : ∀ u v : V, p.fst u v = true → p.snd u ≤ p.snd v

instance instDecidableIsStanleyCompatible [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) {k : ℕ} (p : (V → V → Bool) × (V → Fin k)) :
    Decidable (IsStanleyCompatible G p) :=
  decidable_of_iff
    (IsAcyclicOrient G p.fst ∧ ∀ u v : V, p.fst u v = true → p.snd u ≤ p.snd v)
    ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-! ### Chromatic Polynomial Deletion–Contraction -/

section ChromaticDeletionContraction

private theorem poly_eq_of_nat_eval_eq {p q : Polynomial ℤ}
    (h : ∀ k : ℕ, p.eval (k : ℤ) = q.eval (k : ℤ)) : p = q :=
  p.eq_of_infinite_eval_eq q <|
    (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono <| by
      rintro _ ⟨k, rfl⟩
      exact h k

private theorem exists_parallel_edge_ends [Fintype E] [DecidableEq E]
    {G : EdgeGraph V E} {e : E}
    (hpar : EdgeAdj (deleteEdge G e) univ (G.ends e).fst (G.ends e).snd) :
    ∃ f : {e' : E // e' ≠ e},
      ((G.ends f.val).fst = (G.ends e).fst ∧ (G.ends f.val).snd = (G.ends e).snd) ∨
      ((G.ends f.val).fst = (G.ends e).snd ∧ (G.ends f.val).snd = (G.ends e).fst) := by
  rcases hpar with ⟨f, _, h1 | h2⟩
  · exact ⟨f, Or.inl (Prod.ext_iff.mp h1)⟩
  · exact ⟨f, Or.inr (Prod.ext_iff.mp h2)⟩

/-- A multigraph with a self-loop has chromatic polynomial `0`. -/
private theorem chromPoly_of_isLoop [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) {e : E} (he : IsLoop G e) : chromPoly G = 0 := by
  classical
  refine poly_eq_of_nat_eval_eq fun k => ?_
  rw [(eval_chromPoly_nat_and_tutte G k 0).left, Polynomial.eval_zero]
  have hemp : univ.filter (IsProperEdgeColoring G (k := k)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro c hc
    exact (mem_filter.mp hc).right e (congrArg c he)
  rw [hemp, card_empty, Nat.cast_zero]

/-- Deleting an edge that has a parallel edge leaves `chromPoly G` unchanged. -/
private theorem chromPoly_of_parallel [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E}
    (hpar : EdgeAdj (deleteEdge G e) univ (G.ends e).fst (G.ends e).snd) :
    chromPoly G = chromPoly (deleteEdge G e) := by
  refine poly_eq_of_nat_eval_eq fun k => ?_
  rw [(eval_chromPoly_nat_and_tutte G k 0).left,
    (eval_chromPoly_nat_and_tutte (deleteEdge G e) k 0).left]
  congr 1
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h x
    exact h x.val
  · intro h x
    by_cases hx : x = e
    · rw [hx]
      obtain ⟨f, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := exists_parallel_edge_ends hpar
      · simpa [deleteEdge, ha, hb] using h f
      · exact (by simpa [deleteEdge, ha, hb] using h f : c (G.ends e).snd ≠ c (G.ends e).fst).symm
    · exact h ⟨x, hx⟩

/-- Deletion–contraction for the chromatic polynomial at any non-loop edge `e`. -/
private theorem chromPoly_deletion_contraction [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E} (_hnl : ¬ IsLoop G e) :
    chromPoly G = chromPoly (deleteEdge G e) - chromPoly (contractEdge G e) := by
  refine poly_eq_of_nat_eval_eq fun k => ?_
  rw [Polynomial.eval_sub, (eval_chromPoly_nat_and_tutte G k 0).left,
    (eval_chromPoly_nat_and_tutte (deleteEdge G e) k 0).left,
    (eval_chromPoly_nat_and_tutte (contractEdge G e) k 0).left]
  let u := (G.ends e).fst
  let v := (G.ends e).snd
  have heconn_sing := edgeConn_singleton_iff G e
  have hpart : univ.filter (IsProperEdgeColoring (deleteEdge G e) (k := k)) =
      (univ.filter fun c : V → Fin k => IsProperEdgeColoring (deleteEdge G e) c ∧ c u ≠ c v) ∪
      (univ.filter fun c : V → Fin k => IsProperEdgeColoring (deleteEdge G e) c ∧ c u = c v) := by
    ext c
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hdisj : Disjoint
      (univ.filter fun c : V → Fin k => IsProperEdgeColoring (deleteEdge G e) c ∧ c u ≠ c v)
      (univ.filter fun c : V → Fin k => IsProperEdgeColoring (deleteEdge G e) c ∧ c u = c v) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    obtain ⟨_, hne⟩ := (mem_filter.mp h1).right
    obtain ⟨_, heq⟩ := (mem_filter.mp h2).right
    exact hne heq
  have hG_eq :
      (univ.filter fun c : V → Fin k => IsProperEdgeColoring (deleteEdge G e) c ∧ c u ≠ c v) =
        univ.filter (IsProperEdgeColoring G (k := k)) := by
    ext c
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ x => if hx : x = e then hx ▸ h2 else h1 ⟨x, hx⟩,
      fun h => ⟨fun x => h x.val, h e⟩⟩
  have hcon_card :
      (univ.filter fun c : V → Fin k => IsProperEdgeColoring (deleteEdge G e) c ∧ c u = c v).card =
        (univ.filter (IsProperEdgeColoring (contractEdge G e) (k := k))).card := by
    refine Finset.card_bij
      (fun c hc => Quotient.lift c fun a b hab => by
        obtain ⟨_, heq⟩ := (mem_filter.mp hc).right
        rcases (heconn_sing a b).mp hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact heq
        · exact heq.symm)
      (fun c hc => by
        obtain ⟨hprop, _⟩ := (mem_filter.mp hc).right
        exact mem_filter.mpr ⟨mem_univ _, fun x => hprop x⟩)
      (fun _ _ _ _ h => funext fun w => congrFun h (Quotient.mk _ w))
      (fun cq hcq => ⟨fun w => cq (Quotient.mk _ w), mem_filter.mpr ⟨mem_univ _,
        fun x => (mem_filter.mp hcq).right x,
        congrArg cq (Quotient.sound ((heconn_sing u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩,
        funext fun q => Quotient.inductionOn q fun _ => rfl⟩)
  have hnat : (univ.filter (IsProperEdgeColoring (deleteEdge G e) (k := k))).card =
      (univ.filter (IsProperEdgeColoring G (k := k))).card +
      (univ.filter (IsProperEdgeColoring (contractEdge G e) (k := k))).card := by
    rw [hpart, card_union_of_disjoint hdisj, hG_eq, hcon_card]
  have hcast : ((univ.filter (IsProperEdgeColoring (deleteEdge G e) (k := k))).card : ℤ) =
      ((univ.filter (IsProperEdgeColoring G (k := k))).card : ℤ) +
      ((univ.filter (IsProperEdgeColoring (contractEdge G e) (k := k))).card : ℤ) := by
    exact_mod_cast hnat
  linarith

end ChromaticDeletionContraction

/-! ### Stanley's Chromatic Reciprocity Theorem -/

section StanleyReciprocity

/-- Add a single directed arc `a → b` to a Boolean orientation `D`. -/
private def addDir [DecidableEq V] (a b : V) (D : V → V → Bool) : V → V → Bool :=
  fun x y => if x = a ∧ y = b then true else D x y

/-- Remove both directed arcs between `u` and `v` from a Boolean orientation `D`. -/
private def dropEdgeDir [DecidableEq V] (u v : V) (D : V → V → Bool) : V → V → Bool :=
  fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then false else D x y

private theorem transGen_le_of_compatible {k : ℕ} {D : V → V → Bool} {c : V → Fin k}
    (hcomp : ∀ u v : V, D u v = true → c u ≤ c v) {a b : V}
    (h : Relation.TransGen (fun x y => D x y = true) a b) : c a ≤ c b := by
  induction h with
  | single hxy => exact hcomp _ _ hxy
  | tail _ hyz ih => exact ih.trans (hcomp _ _ hyz)

private theorem transGen_addDir_iff [DecidableEq V] (D : V → V → Bool) (a b u v : V) :
    Relation.TransGen (fun x y => addDir a b D x y = true) u v ↔
      Relation.TransGen (fun x y => D x y = true) u v ∨
      (Relation.ReflTransGen (fun x y => D x y = true) u a ∧
       Relation.ReflTransGen (fun x y => D x y = true) b v) := by
  constructor
  · intro h
    induction h with
    | single hxy =>
      unfold addDir at hxy
      split_ifs at hxy with hab
      · exact Or.inr ⟨hab.left ▸ Relation.ReflTransGen.refl, hab.right ▸ Relation.ReflTransGen.refl⟩
      · exact Or.inl (Relation.TransGen.single hxy)
    | tail _ hbc ih =>
      unfold addDir at hbc
      split_ifs at hbc with hab
      · rcases ih with h1 | ⟨h1, _⟩
        · exact Or.inr ⟨hab.left ▸ Relation.TransGen.to_reflTransGen h1,
            hab.right ▸ Relation.ReflTransGen.refl⟩
        · exact Or.inr ⟨h1, hab.right ▸ Relation.ReflTransGen.refl⟩
      · rcases ih with h1 | ⟨h1, h2⟩
        · exact Or.inl (Relation.TransGen.tail h1 hbc)
        · exact Or.inr ⟨h1, Relation.ReflTransGen.tail h2 hbc⟩
  · have hmono : ∀ x y, Relation.TransGen (fun p q => D p q = true) x y →
        Relation.TransGen (fun p q => addDir a b D p q = true) x y := fun x y h => by
      induction h with
      | single hpq =>
        exact Relation.TransGen.single (by unfold addDir; split_ifs <;> simp [hpq])
      | tail _ hqr ih =>
        exact Relation.TransGen.tail ih (by unfold addDir; split_ifs <;> simp [hqr])
    have hmonoRT : ∀ x y, Relation.ReflTransGen (fun p q => D p q = true) x y →
        Relation.ReflTransGen (fun p q => addDir a b D p q = true) x y := fun x y h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hqr ih =>
        exact Relation.ReflTransGen.tail ih (by unfold addDir; split_ifs <;> simp [hqr])
    rintro (h | ⟨h1, h2⟩)
    · exact hmono u v h
    · have hab : addDir a b D a b = true := by simp [addDir]
      have hstep : Relation.TransGen (fun p q => addDir a b D p q = true) a v :=
        Relation.TransGen.head' hab (hmonoRT b v h2)
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp (hmonoRT u a h1) with rfl | h1'
      · exact hstep
      · exact h1'.trans hstep

private theorem acyclic_addDir [DecidableEq V] {D : V → V → Bool}
    (hacyc : ∀ w : V, ¬ Relation.TransGen (fun x y => D x y = true) w w)
    {a b : V} (hab : a ≠ b) (hnot : ¬ Relation.TransGen (fun x y => D x y = true) b a) :
    ∀ w : V, ¬ Relation.TransGen (fun x y => addDir a b D x y = true) w w := by
  intro w hw
  rcases (transGen_addDir_iff D a b w w).mp hw with h0 | ⟨h1, h2⟩
  · exact hacyc w h0
  · have hba : Relation.ReflTransGen (fun x y => D x y = true) b a := h2.trans h1
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hba with heq | htr
    · exact hab heq
    · exact hnot htr

/-- On an edgeless graph, there are `k ^ |V|` Stanley-compatible pairs. -/
private theorem card_stanleyCompatible_of_isEmpty [Fintype V] [DecidableEq V] [Fintype E]
    [IsEmpty E] (G : EdgeGraph V E) (k : ℕ) :
    (univ.filter (IsStanleyCompatible G (k := k))).card = k ^ Fintype.card V := by
  classical
  have hcard_eq : (univ.filter (IsStanleyCompatible G (k := k))).card =
      (univ : Finset (V → Fin k)).card := by
    refine Finset.card_bij (fun p _ => p.snd) (fun _ _ => mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ hc => by
        refine Prod.ext (funext fun u => funext fun v => ?_) hc
        have h1 := (mem_filter.mp hp₁).right.acyclicOrient.edge_adj u v
        have h2 := (mem_filter.mp hp₂).right.acyclicOrient.edge_adj u v
        cases hp1 : p₁.fst u v <;> cases hp2 : p₂.fst u v
        · rfl
        · rcases h2 hp2 with ⟨e, _, _⟩
          exact isEmptyElim e
        · rcases h1 hp1 with ⟨e, _, _⟩
          exact isEmptyElim e
        · rfl)
      (fun c _ => ⟨(fun _ _ => false, c), mem_filter.mpr ⟨mem_univ _,
        ⟨⟨fun e => isEmptyElim e, (fun _ _ h => by cases h), (fun _ hv => by
          cases hv with
          | single h => cases h
          | tail _ h => cases h)⟩,
        fun _ _ h => by cases h⟩⟩, rfl⟩)
  rw [hcard_eq, card_univ, Fintype.card_fun, Fintype.card_fin]

/-- A multigraph with a self-loop has no Stanley-compatible pairs. -/
private theorem card_stanleyCompatible_of_isLoop [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) {e : E} (he : IsLoop G e) (k : ℕ) :
    (univ.filter (IsStanleyCompatible G (k := k))).card = 0 := by
  classical
  have hemp : univ.filter (IsStanleyCompatible G (k := k)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨D, c⟩ hp
    have hao := (mem_filter.mp hp).right.acyclicOrient
    have hself : D (G.ends e).fst (G.ends e).fst = true := by
      rcases hao.orient_edge e with h | h <;> (rw [he] at h ⊢; exact h)
    exact hao.acyclic _ (Relation.TransGen.single hself)
  rw [hemp, card_empty]

/-- Deleting an edge with a parallel edge leaves the number of Stanley-compatible pairs
unchanged. -/
private theorem card_stanleyCompatible_of_parallel [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E}
    (hpar : EdgeAdj (deleteEdge G e) univ (G.ends e).fst (G.ends e).snd) (k : ℕ) :
    (univ.filter (IsStanleyCompatible G (k := k))).card =
      (univ.filter (IsStanleyCompatible (deleteEdge G e) (k := k))).card := by
  classical
  congr 1
  ext ⟨D, c⟩
  simp only [mem_filter, mem_univ, true_and]
  have hadj_iff : ∀ a b : V, EdgeAdj G univ a b ↔ EdgeAdj (deleteEdge G e) univ a b := by
    intro a b
    constructor
    · rintro ⟨x, _, hx⟩
      by_cases hxe : x = e
      · rw [hxe] at hx
        rcases hx with h1 | h2
        · have ha : (G.ends e).fst = a := (Prod.ext_iff.mp h1).left
          have hb : (G.ends e).snd = b := (Prod.ext_iff.mp h1).right
          rwa [← ha, ← hb]
        · have ha : (G.ends e).fst = b := (Prod.ext_iff.mp h2).left
          have hb : (G.ends e).snd = a := (Prod.ext_iff.mp h2).right
          rcases hpar with ⟨f, hf, hf1 | hf2⟩
          · exact ⟨f, hf, Or.inr (by rwa [← ha, ← hb])⟩
          · exact ⟨f, hf, Or.inl (by rwa [← ha, ← hb])⟩
      · exact ⟨⟨x, hxe⟩, mem_univ _, hx⟩
    · rintro ⟨x, _, hx⟩
      exact ⟨x.val, mem_univ _, hx⟩
  constructor
  · intro hp
    exact ⟨⟨fun x => hp.acyclicOrient.orient_edge x.val,
      fun a b h => (hadj_iff a b).mp (hp.acyclicOrient.edge_adj a b h),
      hp.acyclicOrient.acyclic⟩, hp.monotone⟩
  · intro hp
    refine ⟨⟨fun x => ?_,
      fun a b h => (hadj_iff a b).mpr (hp.acyclicOrient.edge_adj a b h),
      hp.acyclicOrient.acyclic⟩, hp.monotone⟩
    by_cases hxe : x = e
    · rw [hxe]
      obtain ⟨f, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := exists_parallel_edge_ends hpar
      · simpa [deleteEdge, ha, hb] using hp.acyclicOrient.orient_edge f
      · exact (by simpa [deleteEdge, ha, hb] using hp.acyclicOrient.orient_edge f : _ ∨ _).symm
    · exact hp.acyclicOrient.orient_edge ⟨x, hxe⟩

/-- Doubly-extendable Stanley-compatible pairs on `G \ e`: pairs whose coloring agrees on the
endpoints of `e` and whose orientation has no directed path between them in either direction. -/
private noncomputable def stanleyExtra [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) (e : E) (k : ℕ) :
    Finset ((V → V → Bool) × (V → Fin k)) :=
  open Classical in
  (univ.filter (IsStanleyCompatible (deleteEdge G e) (k := k))).filter fun p =>
    p.snd (G.ends e).fst = p.snd (G.ends e).snd ∧
    ¬ Relation.TransGen (fun a b => p.fst a b = true) (G.ends e).fst (G.ends e).snd ∧
    ¬ Relation.TransGen (fun a b => p.fst a b = true) (G.ends e).snd (G.ends e).fst

private theorem isStanleyCompatible_addDir_iff [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E} {k : ℕ} {a₀ b₀ : V} (hab₀ : a₀ ≠ b₀)
    (he_ends : G.ends e = (a₀, b₀) ∨ G.ends e = (b₀, a₀))
    {p : (V → V → Bool) × (V → Fin k)} (hp : IsStanleyCompatible (deleteEdge G e) p) :
    IsStanleyCompatible G (addDir a₀ b₀ p.fst, p.snd) ↔
      ¬ Relation.TransGen (fun a b => p.fst a b = true) b₀ a₀ ∧ p.snd a₀ ≤ p.snd b₀ := by
  have hao := hp.acyclicOrient
  have hcomp := hp.monotone
  constructor
  · intro hp'
    refine ⟨fun hba => hp'.acyclicOrient.acyclic a₀ ?_, hp'.monotone a₀ b₀ (by simp [addDir])⟩
    exact (transGen_addDir_iff p.fst a₀ b₀ a₀ a₀).mpr
      (Or.inr ⟨Relation.ReflTransGen.refl, Relation.TransGen.to_reflTransGen hba⟩)
  · rintro ⟨hnot, hle⟩
    refine ⟨⟨fun x => ?_, fun a b h => ?_, acyclic_addDir hao.acyclic hab₀ hnot⟩, fun a b h => ?_⟩
    · by_cases hxe : x = e
      · rw [hxe]
        rcases he_ends with h1 | h2
        · exact Or.inl (by simp [addDir, h1])
        · exact Or.inr (by simp [addDir, h2])
      · rcases hao.orient_edge ⟨x, hxe⟩ with h1 | h2
        · exact Or.inl (by dsimp only [addDir]; split_ifs <;> first | rfl | exact h1)
        · exact Or.inr (by dsimp only [addDir]; split_ifs <;> first | rfl | exact h2)
    · dsimp only [addDir] at h
      split_ifs at h with hab
      · refine ⟨e, mem_univ e, ?_⟩
        rcases he_ends with h1 | h2
        · exact Or.inl (by rw [h1, hab.left, hab.right])
        · exact Or.inr (by rw [h2, hab.left, hab.right])
      · rcases hao.edge_adj a b h with ⟨x, _, hx⟩
        exact ⟨x.val, mem_univ _, hx⟩
    · dsimp only [addDir] at h
      split_ifs at h with hab
      · rwa [hab.left, hab.right]
      · exact hcomp a b h

/-- Quotient orientation induced on `G / e` by an orientation `D` of `G \ e`. -/
private noncomputable def contractOrient
    (G : EdgeGraph V E) (e : E) (D : V → V → Bool) :
    Quotient (connSetoid G {e}) → Quotient (connSetoid G {e}) → Bool :=
  open Classical in
  fun q₁ q₂ => decide (∃ a b : V, Quotient.mk _ a = q₁ ∧ Quotient.mk _ b = q₂ ∧ D a b = true)

private theorem transGen_contractOrient_cases
    (G : EdgeGraph V E) (e : E) (D : V → V → Bool)
    (q₁ q₂ : Quotient (connSetoid G {e}))
    (htr : Relation.TransGen (fun x y => contractOrient G e D x y = true) q₁ q₂) :
    (∃ a b : V, Quotient.mk _ a = q₁ ∧ Quotient.mk _ b = q₂ ∧
      Relation.TransGen (fun x y => D x y = true) a b) ∨
    ((∃ a w : V, Quotient.mk _ a = q₁ ∧ (w = (G.ends e).fst ∨ w = (G.ends e).snd) ∧
      Relation.TransGen (fun x y => D x y = true) a w) ∧
     (∃ b w : V, Quotient.mk _ b = q₂ ∧ (w = (G.ends e).fst ∨ w = (G.ends e).snd) ∧
      Relation.TransGen (fun x y => D x y = true) w b)) := by
  classical
  have heconn_sing := edgeConn_singleton_iff G e
  induction htr with
  | single h12 =>
    simp only [contractOrient, decide_eq_true_eq] at h12
    obtain ⟨a, b, ha, hb, hab⟩ := h12
    exact Or.inl ⟨a, b, ha, hb, Relation.TransGen.single hab⟩
  | @tail qm q₂ _ hm2 ih =>
    simp only [contractOrient, decide_eq_true_eq] at hm2
    obtain ⟨c, d, hc, hd, hcd⟩ := hm2
    rcases ih with ⟨a, b, ha, hb, hab⟩ | ⟨hstart, ⟨b, w, hb, hw, hwb⟩⟩
    · rcases (heconn_sing b c).mp (Quotient.exact (hb.trans hc.symm)) with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨a, d, ha, hd, Relation.TransGen.tail hab hcd⟩
      · exact Or.inr ⟨⟨a, _, ha, .inl rfl, hab⟩, ⟨d, _, hd, .inr rfl, .single hcd⟩⟩
      · exact Or.inr ⟨⟨a, _, ha, .inr rfl, hab⟩, ⟨d, _, hd, .inl rfl, .single hcd⟩⟩
    · rcases (heconn_sing b c).mp (Quotient.exact (hb.trans hc.symm)) with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨hstart, ⟨d, w, hd, hw, Relation.TransGen.tail hwb hcd⟩⟩
      · exact Or.inr ⟨hstart, ⟨d, _, hd, .inr rfl, .single hcd⟩⟩
      · exact Or.inr ⟨hstart, ⟨d, _, hd, .inl rfl, .single hcd⟩⟩

/-- Fiber decomposition for a simple non-loop edge `e`: every Stanley-compatible pair on `G \ e`
extends to `1` pair on `G` ordinarily, and to `2` pairs precisely on `stanleyExtra G e k`. -/
private theorem card_stanleyCompatible_eq_del_add_extra [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e)
    (hpar : ¬ EdgeAdj (deleteEdge G e) univ (G.ends e).fst (G.ends e).snd) (k : ℕ) :
    (univ.filter (IsStanleyCompatible G (k := k))).card =
      (univ.filter (IsStanleyCompatible (deleteEdge G e) (k := k))).card +
        (stanleyExtra G e k).card := by
  classical
  let u := (G.ends e).fst
  let v := (G.ends e).snd
  have huv : u ≠ v := hnl
  let Del := univ.filter (IsStanleyCompatible (deleteEdge G e) (k := k))
  let Extra := stanleyExtra G e k
  have hdel_no_uv : ∀ p ∈ Del, p.fst u v = false ∧ p.fst v u = false := by
    intro p hp
    have hadj := (mem_filter.mp hp).right.acyclicOrient.edge_adj
    constructor
    · cases h : p.fst u v
      · rfl
      · exact absurd (hadj u v h) hpar
    · cases h : p.fst v u
      · rfl
      · exact absurd (by
          rcases hadj v u h with ⟨f, hf, h1 | h2⟩
          · exact ⟨f, hf, Or.inr h1⟩
          · exact ⟨f, hf, Or.inl h2⟩) hpar
  -- Phase 1: Project `IsStanleyCompatible G` onto `Del` by dropping arcs between `u` and `v`.
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (s := univ.filter (IsStanleyCompatible G (k := k))) (t := Del)
    (f := fun p => (dropEdgeDir u v p.fst, p.snd)) fun p hp => by
      have hp_sc := (mem_filter.mp hp).right
      have hao := hp_sc.acyclicOrient
      simp only [Finset.mem_coe, Del, mem_filter, mem_univ, true_and]
      have hdrop_imp : ∀ a b : V, dropEdgeDir u v p.fst a b = true → p.fst a b = true := by
        intro a b h
        by_cases h1 : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
        · simp only [dropEdgeDir, h1, ↓reduceIte] at h
          cases h
        · simpa only [dropEdgeDir, h1, ↓reduceIte] using h
      refine ⟨⟨fun x => ?_, fun a b h => ?_, fun w hw =>
        hao.acyclic w (Relation.TransGen.mono hdrop_imp w w hw)⟩,
        fun a b h => hp_sc.monotone a b (hdrop_imp a b h)⟩
      · have hnot_uv : ¬ (((G.ends x.val).fst = u ∧ (G.ends x.val).snd = v) ∨
            ((G.ends x.val).fst = v ∧ (G.ends x.val).snd = u)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hpar ⟨x, mem_univ x, Or.inl (Prod.ext h1 h2)⟩
          · exact hpar ⟨x, mem_univ x, Or.inr (Prod.ext h1 h2)⟩
        have hnot_vu : ¬ (((G.ends x.val).snd = u ∧ (G.ends x.val).fst = v) ∨
            ((G.ends x.val).snd = v ∧ (G.ends x.val).fst = u)) := by tauto
        rcases hao.orient_edge x.val with h1 | h2
        · exact Or.inl (by dsimp only [dropEdgeDir, deleteEdge]; simp [hnot_uv, h1])
        · exact Or.inr (by dsimp only [dropEdgeDir, deleteEdge]; simp [hnot_vu, h2])
      · by_cases h1 : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
        · simp only [dropEdgeDir, h1, ↓reduceIte] at h
          cases h
        · simp only [dropEdgeDir, h1, ↓reduceIte] at h
          rcases hao.edge_adj a b h with ⟨x, _, hx⟩
          have hxe : x ≠ e := by
            rintro rfl
            rcases hx with h2 | h2
            · exact h1 (Or.inl ⟨(Prod.ext_iff.mp h2).left.symm, (Prod.ext_iff.mp h2).right.symm⟩)
            · exact h1 (Or.inr ⟨(Prod.ext_iff.mp h2).right.symm, (Prod.ext_iff.mp h2).left.symm⟩)
          exact ⟨⟨x, hxe⟩, mem_univ _, hx⟩
  rw [hfiber]
  -- Phase 2: Count each fiber: always `1` extension, plus `1` more iff `p ∈ Extra`.
  have hfiber_card : ∀ p ∈ Del,
      ((univ.filter (IsStanleyCompatible G (k := k))).filter
        (fun q => (dropEdgeDir u v q.fst, q.snd) = p)).card =
        1 + if p ∈ Extra then 1 else 0 := by
    intro p hp
    have hp_sc : IsStanleyCompatible (deleteEdge G e) p := (mem_filter.mp hp).right
    have hnouv := hdel_no_uv p hp
    have hdrop_add : ∀ a₀ b₀ : V, ((a₀ = u ∧ b₀ = v) ∨ (a₀ = v ∧ b₀ = u)) →
        dropEdgeDir u v (addDir a₀ b₀ p.fst) = p.fst := by
      intro a₀ b₀ hpair
      funext a b
      unfold dropEdgeDir addDir
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · by_cases h1 : a = u ∧ b = v
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hnouv.left]
        · by_cases h2 : a = v ∧ b = u
          · rcases h2 with ⟨rfl, rfl⟩
            simp [hnouv.right]
          · simp only [h1, h2, or_self, ↓reduceIte]
    have hsub_fiber :
        (univ.filter (IsStanleyCompatible G (k := k))).filter
          (fun q => (dropEdgeDir u v q.fst, q.snd) = p) =
        (if IsStanleyCompatible G (addDir u v p.fst, p.snd) then
            {(addDir u v p.fst, p.snd)} else ∅) ∪
        (if IsStanleyCompatible G (addDir v u p.fst, p.snd) then
            {(addDir v u p.fst, p.snd)} else ∅) := by
      ext q
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨hq, hdrop⟩
        have hc_eq : q.snd = p.snd := (Prod.ext_iff.mp hdrop).right
        have hD_eq : dropEdgeDir u v q.fst = p.fst := (Prod.ext_iff.mp hdrop).left
        have hnot_both : ¬ (q.fst u v = true ∧ q.fst v u = true) := fun ⟨h1, h2⟩ =>
          hq.acyclicOrient.acyclic u (Relation.TransGen.tail (Relation.TransGen.single h1) h2)
        have hrec : ∀ a₀ b₀ : V, ((a₀ = u ∧ b₀ = v) ∨ (a₀ = v ∧ b₀ = u)) →
            q.fst a₀ b₀ = true → q = (addDir a₀ b₀ p.fst, p.snd) := by
          intro a₀ b₀ hpair ht
          have hba_f : q.fst b₀ a₀ = false := by
            cases h : q.fst b₀ a₀
            · rfl
            · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd ⟨ht, h⟩ hnot_both
              · exact absurd ⟨h, ht⟩ hnot_both
          refine Prod.ext (funext fun a => funext fun b => ?_) hc_eq
          have hd := congrFun (congrFun hD_eq a) b
          dsimp only [dropEdgeDir, addDir] at hd ⊢
          by_cases h1 : a = a₀ ∧ b = b₀
          · rcases h1 with ⟨rfl, rfl⟩
            simpa using ht
          · by_cases h2 : a = b₀ ∧ b = a₀
            · rcases h2 with ⟨rfl, rfl⟩
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                simp [huv, huv.symm, hba_f, hnouv.left, hnouv.right]
            · have hnotuv : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
              simp only [hnotuv, h1, ↓reduceIte] at hd ⊢
              exact hd
        rcases hq.acyclicOrient.orient_edge e with huv_t | hvu_t
        · have hq_eq := hrec u v (Or.inl ⟨rfl, rfl⟩) huv_t
          rw [hq_eq] at hq ⊢
          exact Or.inl (by simp [hq])
        · have hq_eq := hrec v u (Or.inr ⟨rfl, rfl⟩) hvu_t
          rw [hq_eq] at hq ⊢
          exact Or.inr (by simp [hq])
      · rintro (h | h) <;> split_ifs at h with hcompat
        · rw [mem_singleton] at h
          subst h
          exact ⟨hcompat, Prod.ext (hdrop_add u v (Or.inl ⟨rfl, rfl⟩)) rfl⟩
        · exact absurd h (notMem_empty _)
        · rw [mem_singleton] at h
          subst h
          exact ⟨hcompat, Prod.ext (hdrop_add v u (Or.inr ⟨rfl, rfl⟩)) rfl⟩
        · exact absurd h (notMem_empty _)
    have hne_pair : (addDir u v p.fst, p.snd) ≠ (addDir v u p.fst, p.snd) := fun h => by
      have h1 := congrFun (congrFun (Prod.ext_iff.mp h).left u) v
      simp [addDir, huv, hnouv.left] at h1
    have hdisj_f : Disjoint
        (if IsStanleyCompatible G (addDir u v p.fst, p.snd) then
            ({(addDir u v p.fst, p.snd)} : Finset _) else ∅)
        (if IsStanleyCompatible G (addDir v u p.fst, p.snd) then
            {(addDir v u p.fst, p.snd)} else ∅) := by
      split_ifs <;> simp [hne_pair]
    rw [hsub_fiber, card_union_of_disjoint hdisj_f]
    have hcard_ite : ∀ {P Q : Prop} [Decidable P] [Decidable Q]
        (x : (V → V → Bool) × (V → Fin k)),
        (P ↔ Q) → (if P then ({x} : Finset _) else ∅).card = if Q then 1 else 0 :=
      fun {P Q} _ _ x hPQ => by
        by_cases hP : P
        · simp [hP, hPQ.mp hP]
        · simp [hP, mt hPQ.mpr hP]
    rw [hcard_ite _ (isStanleyCompatible_addDir_iff G huv (Or.inl Prod.mk.eta.symm) hp_sc),
      hcard_ite _ (isStanleyCompatible_addDir_iff G huv.symm (Or.inr Prod.mk.eta.symm) hp_sc)]
    have hnot_both_tr : ¬ (Relation.TransGen (fun a b => p.fst a b = true) u v ∧
        Relation.TransGen (fun a b => p.fst a b = true) v u) := fun ⟨h1, h2⟩ =>
      hp_sc.acyclicOrient.acyclic u (h1.trans h2)
    have hEx_iff : p ∈ Extra ↔
        (¬ Relation.TransGen (fun a b => p.fst a b = true) v u ∧ p.snd u ≤ p.snd v) ∧
        (¬ Relation.TransGen (fun a b => p.fst a b = true) u v ∧ p.snd v ≤ p.snd u) := by
      simp only [Extra, stanleyExtra, mem_filter, true_and, mem_univ, hp_sc]
      exact ⟨fun ⟨heq, h1, h2⟩ => ⟨⟨h2, le_of_eq heq⟩, ⟨h1, le_of_eq heq.symm⟩⟩,
        fun ⟨⟨h2, hle1⟩, ⟨h1, hle2⟩⟩ => ⟨le_antisymm hle1 hle2, h1, h2⟩⟩
    have hor : (¬ Relation.TransGen (fun a b => p.fst a b = true) v u ∧ p.snd u ≤ p.snd v) ∨
        (¬ Relation.TransGen (fun a b => p.fst a b = true) u v ∧ p.snd v ≤ p.snd u) := by
      rcases lt_trichotomy (p.snd u) (p.snd v) with hlt | heq | hgt
      · refine Or.inl ⟨fun hvu =>
          not_le_of_gt hlt (transGen_le_of_compatible hp_sc.monotone hvu), hlt.le⟩
      · by_cases hvu : Relation.TransGen (fun a b => p.fst a b = true) v u
        · exact Or.inr ⟨fun huv_t => hnot_both_tr ⟨huv_t, hvu⟩, le_of_eq heq.symm⟩
        · exact Or.inl ⟨hvu, le_of_eq heq⟩
      · refine Or.inr ⟨fun huv_t =>
          not_le_of_gt hgt (transGen_le_of_compatible hp_sc.monotone huv_t), hgt.le⟩
    by_cases h1 : ¬ Relation.TransGen (fun a b => p.fst a b = true) v u ∧ p.snd u ≤ p.snd v
    · by_cases h2 :
        ¬ Relation.TransGen (fun a b => p.fst a b = true) u v ∧ p.snd v ≤ p.snd u
      · simp [h1, h2, hEx_iff.mpr ⟨h1, h2⟩]
      · have hnotE : p ∉ Extra := fun h => h2 (hEx_iff.mp h).right
        simp [h1, h2, hnotE]
    · have h2 := hor.resolve_left h1
      have hnotE : p ∉ Extra := fun h => h1 (hEx_iff.mp h).left
      simp [h1, h2, hnotE]
  rw [Finset.sum_congr rfl hfiber_card, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, mul_one, ← Finset.card_filter]
  congr 1
  congr 1
  ext p
  simp only [mem_filter, Extra, stanleyExtra, Del]
  tauto

/-- Bijection between doubly-extendable pairs `stanleyExtra G e k` on `G \ e` and
Stanley-compatible pairs on `G / e`. -/
private theorem card_stanleyExtra_eq_contract [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) (e : E) (k : ℕ) :
    (stanleyExtra G e k).card =
      (univ.filter (IsStanleyCompatible (contractEdge G e) (k := k))).card := by
  classical
  let u := (G.ends e).fst
  let v := (G.ends e).snd
  have heconn_sing := edgeConn_singleton_iff G e
  have hquv : Quotient.mk (connSetoid G {e}) u = Quotient.mk (connSetoid G {e}) v :=
    Quotient.sound ((heconn_sing u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  let toQ (p : (V → V → Bool) × (V → Fin k)) (hp : p ∈ stanleyExtra G e k) :
      (Quotient (connSetoid G {e}) → Quotient (connSetoid G {e}) → Bool) ×
      (Quotient (connSetoid G {e}) → Fin k) :=
    (contractOrient G e p.fst,
     Quotient.lift p.snd fun a b hab => by
       obtain ⟨_, heq, _, _⟩ := mem_filter.mp hp
       rcases (heconn_sing a b).mp hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · rfl
       · exact heq
       · exact heq.symm)
  -- Phase 1: `toQ` preserves acyclicity and Stanley compatibility.
  have hDq_acyc (p : (V → V → Bool) × (V → Fin k)) (hp : p ∈ stanleyExtra G e k) :
      ∀ q : Quotient (connSetoid G {e}),
        ¬ Relation.TransGen (fun x y => contractOrient G e p.fst x y = true) q q := by
    intro q hq
    obtain ⟨hDel, _, hno_uv, hno_vu⟩ := mem_filter.mp hp
    have hacyc := (mem_filter.mp hDel).right.acyclicOrient.acyclic
    have hno_pair : ∀ x y : V, (x = u ∨ x = v) → (y = u ∨ y = v) →
        ¬ Relation.TransGen (fun a b => p.fst a b = true) x y := by
      rintro x y (rfl | rfl) (rfl | rfl)
      · exact hacyc u
      · exact hno_uv
      · exact hno_vu
      · exact hacyc v
    rcases transGen_contractOrient_cases G e p.fst q q hq with
      ⟨a, b, ha, hb, hab⟩ | ⟨⟨a, w₂, ha, hw₂, haw₂⟩, ⟨b, w₁, hb, hw₁, hw₁b⟩⟩
    · rcases (heconn_sing a b).mp (Quotient.exact (ha.trans hb.symm)) with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hacyc a hab
      · exact hno_uv hab
      · exact hno_vu hab
    · rcases (heconn_sing a b).mp (Quotient.exact (ha.trans hb.symm)) with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno_pair w₁ w₂ hw₁ hw₂ (hw₁b.trans haw₂)
      · exact hno_pair w₁ v hw₁ (.inr rfl) hw₁b
      · exact hno_pair w₁ u hw₁ (.inl rfl) hw₁b
  have htoQ_mem : ∀ p (hp : p ∈ stanleyExtra G e k),
      toQ p hp ∈ univ.filter (IsStanleyCompatible (contractEdge G e) (k := k)) := by
    intro p hp
    obtain ⟨hDel, _, _, _⟩ := mem_filter.mp hp
    have hp_sc := (mem_filter.mp hDel).right
    have hao := hp_sc.acyclicOrient
    rw [mem_filter]
    refine ⟨mem_univ _, ⟨⟨fun x => ?_, fun q₁ q₂ h => ?_, hDq_acyc p hp⟩, fun q₁ q₂ h => ?_⟩⟩
    · rcases hao.orient_edge x with h1 | h2
      · exact Or.inl (by
          simp only [toQ, contractOrient, decide_eq_true_eq]
          exact ⟨_, _, rfl, rfl, h1⟩)
      · exact Or.inr (by
          simp only [toQ, contractOrient, decide_eq_true_eq]
          exact ⟨_, _, rfl, rfl, h2⟩)
    · simp only [toQ, contractOrient, decide_eq_true_eq] at h
      obtain ⟨a, b, rfl, rfl, hab⟩ := h
      rcases hao.edge_adj a b hab with ⟨x, _, hx⟩
      refine ⟨x, mem_univ x, hx.imp
        (fun h1 => Prod.ext (congrArg (Quotient.mk _) (Prod.ext_iff.mp h1).1)
          (congrArg (Quotient.mk _) (Prod.ext_iff.mp h1).2))
        (fun h2 => Prod.ext (congrArg (Quotient.mk _) (Prod.ext_iff.mp h2).1)
          (congrArg (Quotient.mk _) (Prod.ext_iff.mp h2).2))⟩
    · simp only [toQ, contractOrient, decide_eq_true_eq] at h
      obtain ⟨a, b, rfl, rfl, hab⟩ := h
      exact hp_sc.monotone a b hab
  -- Phase 2: Prove `toQ` is bijective via injectivity and explicit lifting inverse.
  refine Finset.card_bij toQ htoQ_mem ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have hD_eq : contractOrient G e p₁.fst = contractOrient G e p₂.fst := (Prod.ext_iff.mp heq).left
    have hc_eq : (toQ p₁ hp₁).snd = (toQ p₂ hp₂).snd := (Prod.ext_iff.mp heq).right
    refine Prod.ext (funext fun a => funext fun b => ?_)
      (funext fun w => congrFun hc_eq (Quotient.mk _ w))
    apply Bool.eq_iff_iff.mpr
    have himp : ∀ q₁ q₂ (hq₁ : q₁ ∈ stanleyExtra G e k) (hq₂ : q₂ ∈ stanleyExtra G e k),
        contractOrient G e q₁.fst = contractOrient G e q₂.fst →
        q₁.fst a b = true → q₂.fst a b = true := by
      intro q₁ q₂ hq₁ hq₂ hD h1ab
      have h1 := (mem_filter.mp (mem_filter.mp hq₁).left).right.acyclicOrient
      have h2 := (mem_filter.mp (mem_filter.mp hq₂).left).right.acyclicOrient
      have hDq_ab : contractOrient G e q₂.fst (Quotient.mk _ a) (Quotient.mk _ b) = true := by
        rw [← hD]
        simp only [contractOrient, decide_eq_true_eq]
        exact ⟨a, b, rfl, rfl, h1ab⟩
      have hor : q₂.fst a b = true ∨ q₂.fst b a = true := by
        rcases h1.edge_adj a b h1ab with ⟨x, _, hx | hx⟩
        · have hx' := h2.orient_edge x
          rwa [(Prod.ext_iff.mp hx).left, (Prod.ext_iff.mp hx).right] at hx'
        · have hx' := h2.orient_edge x
          rw [(Prod.ext_iff.mp hx).left, (Prod.ext_iff.mp hx).right] at hx'
          exact hx'.symm
      rcases hor with h2ab | h2ba
      · exact h2ab
      · have hDq_ba : contractOrient G e q₂.fst (Quotient.mk _ b) (Quotient.mk _ a) = true := by
          simp only [contractOrient, decide_eq_true_eq]
          exact ⟨b, a, rfl, rfl, h2ba⟩
        exact absurd
          (Relation.TransGen.tail (r := fun x y => contractOrient G e q₂.fst x y = true)
            (Relation.TransGen.single hDq_ab) hDq_ba)
          (hDq_acyc q₂ hq₂ (Quotient.mk _ a))
    exact ⟨himp p₁ p₂ hp₁ hp₂ hD_eq, himp p₂ p₁ hp₂ hp₁ hD_eq.symm⟩
  · rintro ⟨Dq, cq⟩ hq_mem
    have hq_sc := (mem_filter.mp hq_mem).right
    have hao_q := hq_sc.acyclicOrient
    let D0 : V → V → Bool := fun a b =>
      decide (EdgeAdj (deleteEdge G e) univ a b ∧
        Dq (Quotient.mk (connSetoid G {e}) a) (Quotient.mk (connSetoid G {e}) b) = true)
    let c0 : V → Fin k := fun w => cq (Quotient.mk (connSetoid G {e}) w)
    have hD0_to_Dq : ∀ a b : V,
        Relation.TransGen (fun x y => D0 x y = true) a b →
        Relation.TransGen (fun x y => Dq x y = true)
          (Quotient.mk (connSetoid G {e}) a) (Quotient.mk (connSetoid G {e}) b) := by
      intro a b htr
      induction htr with
      | single hab =>
        simp only [D0, decide_eq_true_eq] at hab
        exact Relation.TransGen.single hab.right
      | tail _ hbc ih =>
        simp only [D0, decide_eq_true_eq] at hbc
        exact Relation.TransGen.tail ih hbc.right
    have hp_mem : (D0, c0) ∈ stanleyExtra G e k := by
      simp only [stanleyExtra, mem_filter, mem_univ, true_and]
      refine ⟨⟨⟨fun x => ?_, fun a b h => ?_, fun w hw => hao_q.acyclic _ (hD0_to_Dq w w hw)⟩,
        fun a b h => ?_⟩, congrArg cq hquv,
        fun huv_tr => hao_q.acyclic _ (hquv ▸ hD0_to_Dq u v huv_tr),
        fun hvu_tr => hao_q.acyclic _ (hquv.symm ▸ hD0_to_Dq v u hvu_tr)⟩
      · rcases hao_q.orient_edge x with h1 | h2
        · exact Or.inl (by
            simp only [D0, decide_eq_true_eq]
            exact ⟨⟨x, mem_univ x, Or.inl rfl⟩, h1⟩)
        · exact Or.inr (by
            simp only [D0, decide_eq_true_eq]
            exact ⟨⟨x, mem_univ x, Or.inr rfl⟩, h2⟩)
      · simp only [D0, decide_eq_true_eq] at h
        exact h.left
      · simp only [D0, decide_eq_true_eq] at h
        exact hq_sc.monotone _ _ h.right
    refine ⟨(D0, c0), hp_mem, Prod.ext (funext fun q₁ => funext fun q₂ => ?_)
      (funext fun q => Quotient.inductionOn q fun _ => rfl)⟩
    apply Bool.eq_iff_iff.mpr
    simp only [toQ, contractOrient, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b, rfl, rfl, hab⟩
      simp only [D0, decide_eq_true_eq] at hab
      exact hab.right
    · intro hq12
      rcases hao_q.edge_adj q₁ q₂ hq12 with ⟨x, _, h1 | h2⟩
      · refine ⟨(G.ends x.val).fst, (G.ends x.val).snd,
          (Prod.ext_iff.mp h1).left, (Prod.ext_iff.mp h1).right, ?_⟩
        simp only [D0, decide_eq_true_eq]
        refine ⟨⟨x, mem_univ x, Or.inl rfl⟩, ?_⟩
        change Dq ((contractEdge G e).ends x).fst ((contractEdge G e).ends x).snd = true
        rw [(Prod.ext_iff.mp h1).left, (Prod.ext_iff.mp h1).right]
        exact hq12
      · refine ⟨(G.ends x.val).snd, (G.ends x.val).fst,
          (Prod.ext_iff.mp h2).right, (Prod.ext_iff.mp h2).left, ?_⟩
        simp only [D0, decide_eq_true_eq]
        refine ⟨⟨x, mem_univ x, Or.inr rfl⟩, ?_⟩
        change Dq ((contractEdge G e).ends x).snd ((contractEdge G e).ends x).fst = true
        rw [(Prod.ext_iff.mp h2).right, (Prod.ext_iff.mp h2).left]
        exact hq12

end StanleyReciprocity

/-- **Stanley's (1973) chromatic reciprocity theorem**: for every `k : ℕ`,
`(-1) ^ |V| * χ_G(-k)` counts weakly compatible pairs `(D, c)` of an acyclic orientation and a
`k`-coloring. -/
theorem stanley_chromatic_reciprocity [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) {k : ℕ} :
    (-1 : ℤ) ^ Fintype.card V * (chromPoly G).eval (-(k : ℤ)) =
      ((univ.filter (IsStanleyCompatible G (k := k))).card : ℤ) := by
  classical
  suffices ∀ n : ℕ, ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      Fintype.card F = n → ∀ (G : EdgeGraph W F),
      (-1 : ℤ) ^ Fintype.card W * (chromPoly G).eval (-(k : ℤ)) =
        ((univ.filter (IsStanleyCompatible G (k := k))).card : ℤ) from
    this (Fintype.card E) rfl G
  intro n
  induction n with
  | zero =>
    intro W F _ _ _ _ hcard G
    have : IsEmpty F := Fintype.card_eq_zero_iff.mp hcard
    have hchi : chromPoly G = Polynomial.X ^ Fintype.card W := by
      unfold chromPoly
      have huniv : (univ : Finset (Finset F)) = {∅} := by
        ext A
        simp [eq_empty_of_isEmpty]
      rw [huniv, Finset.sum_singleton, card_empty, compCount_empty, pow_zero, one_mul]
    rw [hchi, Polynomial.eval_pow, Polynomial.eval_X]
    have hlhs : (-1 : ℤ) ^ Fintype.card W * (-(k : ℤ)) ^ Fintype.card W =
        (k : ℤ) ^ Fintype.card W := by
      rw [← mul_pow]
      simp
    rw [hlhs, card_stanleyCompatible_of_isEmpty G k]
    norm_cast
  | succ n ih =>
    intro W F _ _ _ _ hcard G
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card F)
    have hcard' : Fintype.card {e' : F // e' ≠ e} = n := by
      have := card_subtype_ne e
      omega
    by_cases hloop : IsLoop G e
    · rw [chromPoly_of_isLoop G hloop, Polynomial.eval_zero, mul_zero,
        card_stanleyCompatible_of_isLoop G hloop k, Nat.cast_zero]
    · by_cases hpar : EdgeAdj (deleteEdge G e) univ (G.ends e).fst (G.ends e).snd
      · rw [chromPoly_of_parallel G hpar, ih hcard' (deleteEdge G e),
          card_stanleyCompatible_of_parallel G hpar k]
      · have hV_con : Fintype.card (Quotient (connSetoid G {e})) + 1 = Fintype.card W :=
          card_contractEdge_vertices G hloop
        have hlhs : (-1 : ℤ) ^ Fintype.card W * (chromPoly G).eval (-(k : ℤ)) =
            ((-1 : ℤ) ^ Fintype.card W * (chromPoly (deleteEdge G e)).eval (-(k : ℤ))) +
            ((-1 : ℤ) ^ Fintype.card (Quotient (connSetoid G {e})) *
              (chromPoly (contractEdge G e)).eval (-(k : ℤ))) := by
          rw [chromPoly_deletion_contraction G hloop, Polynomial.eval_sub, mul_sub]
          have hsign : (-1 : ℤ) ^ Fintype.card W =
              -((-1 : ℤ) ^ Fintype.card (Quotient (connSetoid G {e}))) := by
            rw [← hV_con, pow_succ]
            ring
          rw [hsign]
          ring
        rw [hlhs, ih hcard' (deleteEdge G e), ih hcard' (contractEdge G e)]
        have hdc : (univ.filter (IsStanleyCompatible G (k := k))).card =
            (univ.filter (IsStanleyCompatible (deleteEdge G e) (k := k))).card +
              (univ.filter (IsStanleyCompatible (contractEdge G e) (k := k))).card := by
          rw [card_stanleyCompatible_eq_del_add_extra G hloop hpar k,
            card_stanleyExtra_eq_contract G e k]
        exact_mod_cast hdc.symm

/-- Specialization of Stanley's reciprocity theorem at `k = 1`: the number of acyclic orientations
of `G` equals `(-1) ^ |V| * χ_G(-1) = T_G(2, 0)`. -/
theorem card_acyclicOrientations_eq_chromPoly_neg_one_and_tutte
    [Fintype V] [DecidableEq V] [Fintype E] (G : EdgeGraph V E) :
    ((univ.filter (IsAcyclicOrient G)).card : ℤ) =
      (-1 : ℤ) ^ Fintype.card V * (chromPoly G).eval (-1) ∧
    ((univ.filter (IsAcyclicOrient G)).card : ℤ) = MvPolynomial.eval ![2, 0] (tuttePoly G) := by
  classical
  have h1 := stanley_chromatic_reciprocity G (k := 1)
  have hcard : (univ.filter (IsAcyclicOrient G)).card =
      (univ.filter (IsStanleyCompatible G (k := 1))).card := by
    refine Finset.card_bij (fun D _ => (D, fun _ => (0 : Fin 1)))
      (fun D hD => mem_filter.mpr ⟨mem_univ _, ⟨(mem_filter.mp hD).right, fun _ _ _ => le_rfl⟩⟩)
      (fun _ _ _ _ h => (Prod.ext_iff.mp h).left)
      (fun ⟨D, c⟩ hp => ⟨D, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).right.acyclicOrient⟩,
        Prod.ext rfl (funext fun _ => Subsingleton.elim _ _)⟩)
  have hAO_chi : ((univ.filter (IsAcyclicOrient G)).card : ℤ) =
      (-1 : ℤ) ^ Fintype.card V * (chromPoly G).eval (-1) := by
    rw [hcard]
    simpa using h1.symm
  refine ⟨hAO_chi, ?_⟩
  rw [hAO_chi, (eval_chromPoly_nat_and_tutte G 0 (-1)).right]
  have h12 : (1 : ℤ) - (-1) = 2 := by decide
  rw [h12, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  have hexp : Fintype.card V + edgeRank G univ + compCount G univ = 2 * Fintype.card V := by
    have hle := compCount_le_card G univ
    unfold edgeRank
    omega
  rw [hexp, pow_mul]
  have hsq : (-1 : ℤ) ^ 2 = 1 := by decide
  rw [hsq, one_pow, one_mul]

end Cslib.Combinatorics.TuttePolynomial
