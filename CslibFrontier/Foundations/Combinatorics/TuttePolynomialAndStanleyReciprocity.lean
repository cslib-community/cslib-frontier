/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multigraph Tutte polynomial, Crapo activity, Whitney NBC, Tutte flows, and Stanley reciprocity

Develops the complete algebraic and enumerative theory of the Tutte polynomial on finite
edge-indexed multigraphs (allowing self-loops and parallel edges) over pure combinatorics and
commutative algebra without `Real`:

1. **Multigraph rank–nullity, Tutte polynomial, and universal recipe:**
   Defines `EdgeGraph`, edge deletion `deleteEdge`, edge contraction `contractEdge`, disjoint union
   `edgeDisjointUnion`, orientation reversal `flipOrient`, and the corank–nullity polynomial
   `tuttePoly G : MvPolynomial (Fin 2) ℤ`. Establishes deletion–contraction (`tuttePoly_of_isEmpty`,
   `tuttePoly_of_isLoop`, `tuttePoly_of_isBridge`, `tuttePoly_of_isOrdinary`), multiplicativity
   (`tuttePoly_edgeDisjointUnion`), orientation invariance (`tuttePoly_flipOrient`), coefficient
   nonnegativity and degree bounds, the division-free universal Tutte–Grothendieck recipe
   `eq_tutteRecipeEval` over arbitrary commutative rings, and the evaluation atlas at `(1, 1)`,
   `(2, 1)`, `(1, 2)`, `(2, 2)`, and `(0, 0)`.
2. **Crapo spanning-forest activity and beta-invariant duality:**
   Proves Crapo's (1969) activity expansion `tuttePoly_eq_sum_activities` and Crapo's (1967)
   beta-invariant nonnegativity, vanishing on loops/bridges, and duality `[X] T_G = [Y] T_G` for
   `|E| ≥ 2` (`betaInvariant_nonneg_and_duality`).
3. **Chromatic polynomial, Whitney NBC, Tutte flows, and Stanley reciprocity:**
   Establishes the chromatic polynomial `chromPoly`, its specialization from `tuttePoly`
   (`eval_chromPoly_nat_and_tutte`), Whitney's (1932) no-broken-circuit theorem via the Blass–Sagan
   (1997) largest-`min'` involution (`chromPoly_eq_sum_nbcCount`), Tutte's (1954) group-independent
   nowhere-zero `H`-flow theorem (`card_nowhereZeroFlows_eq_tuttePoly`), Tutte's (1950) integer
   nowhere-zero `k`-flow equivalence (`exists_intNowhereZeroKFlow_iff`), and Stanley's (1973)
   chromatic reciprocity theorem (`stanley_chromatic_reciprocity`) yielding
   `#AcyclicOrientations(G) = (-1)^{|V|} χ_G(-1) = T_G(2, 0)`
   (`card_acyclicOrientations_eq_chromPoly_neg_one_and_tutte`).

## References

* [B. Bollobás, *Modern Graph Theory*, Chapter X][Bollobas1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
* W. T. Tutte (1950, 1954); H. Whitney (1932); H. H. Crapo (1967, 1969); R. P. Stanley (1973);
  A. Blass and B. E. Sagan (1997)
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.TuttePolynomial

open Finset

universe u v

/-- Finite edge-indexed multigraph on vertex type `V` and edge type `E`, with ordered endpoints
`ends e` (allowing self-loops `(ends e).fst = (ends e).snd` and parallel edges). -/
structure EdgeGraph (V : Type u) (E : Type u) where
  /-- Ordered endpoint pair `(tail, head)` of each edge. -/
  ends : E → V × V

variable {V V₁ V₂ E E₁ E₂ : Type u} {H : Type v}

/-- Undirected adjacency induced by an edge subset `A : Finset E`. -/
@[expose] def EdgeAdj (G : EdgeGraph V E) (A : Finset E) (u v : V) : Prop :=
  ∃ e ∈ A, G.ends e = (u, v) ∨ G.ends e = (v, u)

instance instDecidableEdgeAdj [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) (u v : V) : Decidable (EdgeAdj G A u v) :=
  inferInstanceAs (Decidable (∃ e ∈ A, G.ends e = (u, v) ∨ G.ends e = (v, u)))

/-- Existence of an undirected walk of exact length `k` using edges in `A`. -/
@[expose] def WalkSteps (G : EdgeGraph V E) (A : Finset E) :
    ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : V, WalkSteps G A k u w ∧ EdgeAdj G A w v

instance instDecidableWalkSteps [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : ∀ k u v, Decidable (WalkSteps G A k u v)
  | 0, u, v => inferInstanceAs (Decidable (u = v))
  | k + 1, _, _ =>
    letI := instDecidableWalkSteps G A k
    Fintype.decidableExistsFintype

/-- Undirected connectivity relation induced by edge subset `A`. -/
@[expose] def EdgeConn (G : EdgeGraph V E) (A : Finset E) (u v : V) : Prop :=
  Relation.EqvGen (EdgeAdj G A) u v

instance instDecidableEdgeConn [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) (u v : V) : Decidable (EdgeConn G A u v) :=
  decidable_of_iff (∃ k ∈ range (Fintype.card V), WalkSteps G A k u v) (by
    constructor
    · rintro ⟨k, _, hk⟩
      clear ‹k ∈ range (Fintype.card V)›
      induction k generalizing v with
      | zero =>
        change u = v at hk
        subst hk
        exact Relation.EqvGen.refl u
      | succ k ih =>
        rcases hk with ⟨w, hw, hwv⟩
        exact Relation.EqvGen.trans _ _ _ (ih w hw) (Relation.EqvGen.rel _ _ hwv)
    · intro h
      have hsym : ∀ a b, EdgeAdj G A a b → EdgeAdj G A b a := fun _ _ ⟨e, he, h1⟩ =>
        ⟨e, he, h1.symm⟩
      have hadd : ∀ {k₁ k₂ : ℕ} {a b c : V},
          WalkSteps G A k₁ a b → WalkSteps G A k₂ b c → WalkSteps G A (k₁ + k₂) a c := by
        intro k₁ k₂ a b c h₁ h₂
        induction k₂ generalizing c with
        | zero => change b = c at h₂; subst h₂; exact h₁
        | succ k₂ ih => rcases h₂ with ⟨z, hz, hzc⟩; exact ⟨z, ih hz, hzc⟩
      have hrev : ∀ {k : ℕ} {a b : V}, WalkSteps G A k a b → WalkSteps G A k b a := by
        intro k a b hw
        induction k generalizing b with
        | zero => exact hw.symm
        | succ k ih =>
          rcases hw with ⟨w, hw, hwb⟩
          have h1 : WalkSteps G A 1 b w := ⟨b, rfl, hsym w b hwb⟩
          simpa only [Nat.add_comm] using hadd h1 (ih hw)
      have hex : ∃ k, WalkSteps G A k u v := by
        induction h with
        | rel a b hab => exact ⟨1, a, rfl, hab⟩
        | refl a => exact ⟨0, rfl⟩
        | symm _ _ _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k, hrev hk⟩
        | trans _ _ _ _ _ ih1 ih2 =>
          obtain ⟨k₁, h₁⟩ := ih1; obtain ⟨k₂, h₂⟩ := ih2
          exact ⟨k₁ + k₂, hadd h₁ h₂⟩
      have hto : ∀ {k : ℕ} {a b : V}, WalkSteps G A k a b →
          ∃ f : Fin (k + 1) → V, f 0 = a ∧ f (Fin.last k) = b ∧
            ∀ i : Fin k, EdgeAdj G A (f i.castSucc) (f i.succ) := by
        intro k
        induction k with
        | zero =>
          intro a b h0; change a = b at h0; subst h0
          exact ⟨fun _ => a, rfl, rfl, fun i => i.elim0⟩
        | succ k ih =>
          intro a b ⟨w, hw, hwb⟩
          obtain ⟨f, h0, hlast, hstep⟩ := ih hw
          refine ⟨Fin.snoc f b, by simp [Fin.snoc, h0], by simp [Fin.snoc], fun i => ?_⟩
          induction i using Fin.lastCases with
          | last => simpa [Fin.snoc, hlast] using hwb
          | cast j =>
            simpa [Fin.snoc] using (by
              convert hstep j using 2
              exact Fin.ext rfl : EdgeAdj G A (f j.castSucc) (f (j.castSucc.succ.castPred (by
                have := j.isLt; simp [Fin.ext_iff]; omega))))
      have hof : ∀ {k : ℕ} (f : Fin (k + 1) → V),
          (∀ i : Fin k, EdgeAdj G A (f i.castSucc) (f i.succ)) →
          WalkSteps G A k (f 0) (f (Fin.last k)) := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro f hstep
          exact ⟨f (Fin.last k).castSucc, ih (fun i => f i.castSucc) (fun i => hstep i.castSucc),
            hstep (Fin.last k)⟩
      obtain ⟨k, hk⟩ := hex
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        by_cases hlt : k < Fintype.card V
        · exact ⟨k, mem_range.mpr hlt, hk⟩
        · obtain ⟨f, h0, hlast, hstep⟩ := hto hk
          have hcard : Fintype.card V < Fintype.card (Fin (k + 1)) := by
            rw [Fintype.card_fin]; omega
          obtain ⟨i, j, hij_ne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
          wlog hij : i < j generalizing i j
          · exact this j i hij_ne.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
          let k' := k - (j.val - i.val)
          have hlen_lt : k' < k := by
            have := j.isLt; have : i.val < j.val := hij; dsimp only [k']; omega
          have hk'_eq : i.val + (k - j.val) = k' := by
            have := j.isLt; have : i.val < j.val := hij; dsimp only [k']; omega
          have hw1 : WalkSteps G A i.val u (f i) := by
            let f1 : Fin (i.val + 1) → V :=
              fun t => f ⟨t.val, by have := t.isLt; have := i.isLt; omega⟩
            have hs1 := hof f1 fun t =>
              hstep ⟨t.val, by have := t.isLt; have := i.isLt; have := j.isLt; omega⟩
            simpa [f1, h0] using hs1
          have hw2 : WalkSteps G A (k - j.val) (f j) v := by
            let f2 : Fin (k - j.val + 1) → V :=
              fun t => f ⟨j.val + t.val, by have := t.isLt; have := j.isLt; omega⟩
            have hs2 := hof f2 fun t => by
              have := hstep ⟨j.val + t.val, by have := t.isLt; have := j.isLt; omega⟩
              simpa [f2, Nat.add_assoc] using this
            have hf2_last : f2 (Fin.last (k - j.val)) = v := by
              have heq : (⟨j.val + (k - j.val), by have := j.isLt; omega⟩ : Fin (k + 1)) =
                  Fin.last k := Fin.ext (by have := j.isLt; simp; omega)
              simpa [f2, heq] using hlast
            have hf2_0 : f2 0 = f j := by simp [f2]
            rwa [hf2_0, hf2_last] at hs2
          rw [← hfij] at hw2
          exact ih k' hlen_lt (hk'_eq ▸ hadd hw1 hw2))

/-- Connected-component equivalence relation on `V` induced by `A`. -/
@[expose] def connSetoid (G : EdgeGraph V E) (A : Finset E) : Setoid V where
  r := EdgeConn G A
  iseqv := Relation.EqvGen.equivalence _

instance instDecidableRelConnSetoid [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : DecidableRel (connSetoid G A).r :=
  instDecidableEdgeConn G A

/-- Number of connected components of `(V, A)`. -/
@[expose] def compCount [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : ℕ :=
  Fintype.card (Quotient (connSetoid G A))

/-- Graphic matroid rank `|V| - compCount G A` of an edge subset `A`. -/
@[expose] def edgeRank [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : ℕ :=
  Fintype.card V - compCount G A

/-- Nullity `|A| - edgeRank G A` of an edge subset `A`. -/
@[expose] def edgeNullity [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : ℕ :=
  A.card - edgeRank G A

/-- An edge `e` is a self-loop when its two endpoints coincide. -/
@[expose] def IsLoop (G : EdgeGraph V E) (e : E) : Prop :=
  (G.ends e).fst = (G.ends e).snd

/-- An edge `e` is a bridge (isthmus / coloop) when deleting `e` disconnects its endpoints. -/
@[expose] def IsBridge [Fintype E] [DecidableEq E] (G : EdgeGraph V E) (e : E) : Prop :=
  ¬ EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd

/-- An edge `e` is ordinary when it is neither a loop nor a bridge. -/
@[expose] def IsOrdinary [Fintype E] [DecidableEq E] (G : EdgeGraph V E) (e : E) : Prop :=
  ¬ IsLoop G e ∧ ¬ IsBridge G e

/-- Edge deletion `G \ e`, keeping vertices `V` and restricting to edges `{e' : E // e' ≠ e}`. -/
@[expose] def deleteEdge (G : EdgeGraph V E) (e : E) : EdgeGraph V {e' : E // e' ≠ e} where
  ends e' := G.ends e'.val

/-- Edge contraction `G / e`, identifying the endpoints of `e` in `Quotient (connSetoid G {e})`. -/
@[expose] def contractEdge (G : EdgeGraph V E) (e : E) :
    EdgeGraph (Quotient (connSetoid G {e})) {e' : E // e' ≠ e} where
  ends e' := (Quotient.mk _ (G.ends e'.val).fst, Quotient.mk _ (G.ends e'.val).snd)

/-- Disjoint union `G₁ ⊔ G₂` of two edge-indexed multigraphs. -/
@[expose] def edgeDisjointUnion (G₁ : EdgeGraph V₁ E₁) (G₂ : EdgeGraph V₂ E₂) :
    EdgeGraph (V₁ ⊕ V₂) (E₁ ⊕ E₂) where
  ends
    | Sum.inl e₁ => (Sum.inl (G₁.ends e₁).fst, Sum.inl (G₁.ends e₁).snd)
    | Sum.inr e₂ => (Sum.inr (G₂.ends e₂).fst, Sum.inr (G₂.ends e₂).snd)

/-- Reverse the orientation of edges selected by `s : E → Bool`. -/
@[expose] def flipOrient (G : EdgeGraph V E) (s : E → Bool) : EdgeGraph V E where
  ends e := if s e then ((G.ends e).snd, (G.ends e).fst) else G.ends e

/-! ### Core Rank–Nullity, Deletion, and Contraction Infrastructure -/

section RankNullity

private theorem edgeConn_mono {G : EdgeGraph V E} {A B : Finset E} (hAB : A ⊆ B)
    {u v : V} (h : EdgeConn G A u v) : EdgeConn G B u v := by
  induction h with
  | rel a b hab =>
    rcases hab with ⟨e, he, hends⟩
    exact Relation.EqvGen.rel a b ⟨e, hAB he, hends⟩
  | refl a => exact Relation.EqvGen.refl a
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private theorem edgeConn_empty_iff (G : EdgeGraph V E) (u v : V) :
    EdgeConn G ∅ u v ↔ u = v := by
  constructor
  · intro h
    induction h with
    | rel _ _ hab => rcases hab with ⟨e, he, _⟩; exact absurd he (notMem_empty e)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro rfl; exact Relation.EqvGen.refl u

private theorem compCount_empty [Fintype V] [DecidableEq V] (G : EdgeGraph V E) :
    compCount G ∅ = Fintype.card V := by
  classical
  unfold compCount
  refine Fintype.card_congr
    { toFun := Quotient.lift id fun a b h => (edgeConn_empty_iff G a b).mp h
      invFun := Quotient.mk _
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun _ => rfl }

private theorem edgeRank_empty [Fintype V] [DecidableEq V] (G : EdgeGraph V E) :
    edgeRank G ∅ = 0 := by
  classical
  rw [edgeRank, compCount_empty, Nat.sub_self]

private theorem edgeNullity_empty [Fintype V] [DecidableEq V] (G : EdgeGraph V E) :
    edgeNullity G ∅ = 0 := by
  classical
  rw [edgeNullity, card_empty, edgeRank_empty]

private theorem edgeConn_insert_iff [DecidableEq E] (G : EdgeGraph V E) (A : Finset E) (e : E)
    (a b : V) :
    EdgeConn G (insert e A) a b ↔
      EdgeConn G A a b ∨
      (EdgeConn G A a (G.ends e).fst ∧ EdgeConn G A (G.ends e).snd b) ∨
      (EdgeConn G A a (G.ends e).snd ∧ EdgeConn G A (G.ends e).fst b) := by
  let u := (G.ends e).fst
  let v := (G.ends e).snd
  let R : V → V → Prop := fun x y =>
    EdgeConn G A x y ∨
    (EdgeConn G A x u ∧ EdgeConn G A v y) ∨
    (EdgeConn G A x v ∧ EdgeConn G A u y)
  have hR_refl : ∀ x, R x x := fun x => Or.inl (Relation.EqvGen.refl x)
  have hR_symm : ∀ x y, R x y → R y x := by
    intro x y h
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Relation.EqvGen.symm _ _ h)
    · exact Or.inr (Or.inr ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
    · exact Or.inr (Or.inl ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
  have hR_trans : ∀ x y z, R x y → R y z → R x z := by
    intro x y z h1 h2
    rcases h1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
    · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
    · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
    · exact Or.inr (Or.inl ⟨h1a, Relation.EqvGen.trans _ _ _ h1b h2⟩)
    · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
    · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a h2b)
    · exact Or.inr (Or.inr ⟨h1a, Relation.EqvGen.trans _ _ _ h1b h2⟩)
    · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a h2b)
    · exact Or.inr (Or.inr ⟨h1a, h2b⟩)
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      rcases hxy with ⟨f, hf, hends⟩
      rcases mem_insert.mp hf with rfl | hfA
      · rcases hends with h1 | h2
        · have hx : x = u := (Prod.ext_iff.mp h1).left.symm
          have hy : y = v := (Prod.ext_iff.mp h1).right.symm
          exact Or.inr (Or.inl ⟨hx ▸ Relation.EqvGen.refl u, hy ▸ Relation.EqvGen.refl v⟩)
        · have hx : x = v := (Prod.ext_iff.mp h2).right.symm
          have hy : y = u := (Prod.ext_iff.mp h2).left.symm
          exact Or.inr (Or.inr ⟨hx ▸ Relation.EqvGen.refl v, hy ▸ Relation.EqvGen.refl u⟩)
      · exact Or.inl (Relation.EqvGen.rel x y ⟨f, hfA, hends⟩)
    | refl x => exact hR_refl x
    | symm _ _ _ ih => exact hR_symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact hR_trans _ _ _ ih1 ih2
  · intro h
    have huv : EdgeConn G (insert e A) u v :=
      Relation.EqvGen.rel u v ⟨e, mem_insert_self e A, Or.inl (Prod.mk.eta.symm)⟩
    have hvu : EdgeConn G (insert e A) v u := Relation.EqvGen.symm _ _ huv
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact edgeConn_mono (subset_insert e A) h
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _ (edgeConn_mono (subset_insert e A) h1) huv)
        (edgeConn_mono (subset_insert e A) h2)
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _ (edgeConn_mono (subset_insert e A) h1) hvu)
        (edgeConn_mono (subset_insert e A) h2)

private theorem compCount_insert_of_conn [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (A : Finset E) (e : E)
    (hconn : EdgeConn G A (G.ends e).fst (G.ends e).snd) :
    compCount G (insert e A) = compCount G A := by
  have heq : ∀ a b, EdgeConn G (insert e A) a b ↔ EdgeConn G A a b := fun a b => by
    rw [edgeConn_insert_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 hconn) h2
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hconn)) h2
    · exact Or.inl
  unfold compCount
  refine Fintype.card_congr
    { toFun := Quotient.lift (Quotient.mk (connSetoid G A)) fun a b h =>
        Quotient.sound ((heq a b).mp h)
      invFun := Quotient.lift (Quotient.mk (connSetoid G (insert e A))) fun a b h =>
        Quotient.sound ((heq a b).mpr h)
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }

private theorem compCount_insert_of_not_conn [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (A : Finset E) (e : E)
    (hnot : ¬ EdgeConn G A (G.ends e).fst (G.ends e).snd) :
    compCount G (insert e A) + 1 = compCount G A := by
  let Q := Quotient (connSetoid G A)
  let qu : Q := Quotient.mk (connSetoid G A) (G.ends e).fst
  let qv : Q := Quotient.mk (connSetoid G A) (G.ends e).snd
  have hne : qu ≠ qv := fun h => hnot (Quotient.exact h)
  let toSub : Quotient (connSetoid G (insert e A)) → {q : Q // q ≠ qv} :=
    Quotient.lift
      (fun a =>
        if h : Quotient.mk (connSetoid G A) a = qv then ⟨qu, hne⟩
        else ⟨Quotient.mk (connSetoid G A) a, h⟩)
      fun a b hab => by
        have hab' := (edgeConn_insert_iff G A e a b).mp hab
        rcases hab' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hq : Quotient.mk (connSetoid G A) a = Quotient.mk (connSetoid G A) b :=
            Quotient.sound h
          simp only [hq]
        · have ha : Quotient.mk (connSetoid G A) a = qu := Quotient.sound h1
          have hb : Quotient.mk (connSetoid G A) b = qv := (Quotient.sound h2).symm
          simp only [ha, hb, hne, ↓reduceDIte]
        · have ha : Quotient.mk (connSetoid G A) a = qv := Quotient.sound h1
          have hb : Quotient.mk (connSetoid G A) b = qu := (Quotient.sound h2).symm
          simp only [ha, hb, hne, ↓reduceDIte]
  let ofSub : {q : Q // q ≠ qv} → Quotient (connSetoid G (insert e A)) :=
    fun s => Quotient.lift (Quotient.mk (connSetoid G (insert e A)))
      (fun a b h => Quotient.sound (edgeConn_mono (subset_insert e A) h)) s.val
  have hequiv : Quotient (connSetoid G (insert e A)) ≃ {q : Q // q ≠ qv} :=
    { toFun := toSub
      invFun := ofSub
      left_inv := fun x => Quotient.inductionOn x fun a => by
        simp only [toSub, ofSub, Quotient.lift_mk]
        split_ifs with ha
        · apply Quotient.sound
          change EdgeConn G (insert e A) (G.ends e).fst a
          rw [edgeConn_insert_iff]
          exact Or.inr (Or.inl ⟨Relation.EqvGen.refl _,
            Relation.EqvGen.symm _ _ (Quotient.exact ha)⟩)
        · rfl
      right_inv := fun ⟨q, hq⟩ => Quotient.inductionOn q (fun a ha => by
        simp only [toSub, ofSub, Quotient.lift_mk, ha, ↓reduceDIte]) hq }
  unfold compCount
  rw [Fintype.card_congr hequiv]
  have hsub : Fintype.card {q : Q // q ≠ qv} + 1 = Fintype.card Q := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨qu⟩
    omega
  exact hsub

private theorem compCount_le_card [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : compCount G A ≤ Fintype.card V := by
  classical
  induction A using Finset.induction_on with
  | empty => exact (compCount_empty G).le
  | insert e A _ ih =>
    by_cases hc : EdgeConn G A (G.ends e).fst (G.ends e).snd
    · rw [compCount_insert_of_conn G A e hc]; exact ih
    · have := compCount_insert_of_not_conn G A e hc; omega

private theorem edgeRank_insert [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (A : Finset E) (e : E) :
    edgeRank G (insert e A) =
      if EdgeConn G A (G.ends e).fst (G.ends e).snd then edgeRank G A else edgeRank G A + 1 := by
  unfold edgeRank
  split_ifs with hc
  · rw [compCount_insert_of_conn G A e hc]
  · have h1 := compCount_insert_of_not_conn G A e hc
    have h2 := compCount_le_card G A
    omega

private theorem edgeRank_le_card [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : edgeRank G A ≤ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [edgeRank_empty]; exact Nat.zero_le _
  | insert e A he ih =>
    rw [edgeRank_insert, card_insert_of_notMem he]
    split_ifs <;> omega

private theorem edgeNullity_insert [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (A : Finset E) {e : E} (he : e ∉ A) :
    edgeNullity G (insert e A) =
      if EdgeConn G A (G.ends e).fst (G.ends e).snd then edgeNullity G A + 1
      else edgeNullity G A := by
  have hle : edgeRank G A ≤ A.card := edgeRank_le_card G A
  unfold edgeNullity
  rw [card_insert_of_notMem he, edgeRank_insert]
  split_ifs <;> omega

private theorem edgeRank_mono [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) {A B : Finset E} (hAB : A ⊆ B) : edgeRank G A ≤ edgeRank G B := by
  classical
  have hB : B = A ∪ (B \ A) := (union_sdiff_of_subset hAB).symm
  rw [hB]
  generalize B \ A = D
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D _ ih =>
    rw [union_insert, edgeRank_insert]
    split_ifs <;> omega

/-- Embedding of `Finset {e' : E // e' ≠ e}` into `Finset E`. -/
private def liftDelSet {e : E} (B : Finset {e' : E // e' ≠ e}) : Finset E :=
  B.map ⟨Subtype.val, Subtype.val_injective⟩

private theorem mem_liftDelSet_iff {e : E} {B : Finset {e' : E // e' ≠ e}} {y : E} :
    y ∈ liftDelSet B ↔ ∃ x ∈ B, x.val = y := by
  simp only [liftDelSet, mem_map, Function.Embedding.coeFn_mk]

private theorem not_mem_liftDelSet {e : E} (B : Finset {e' : E // e' ≠ e}) :
    e ∉ liftDelSet B := by
  simp only [liftDelSet, mem_map, Function.Embedding.coeFn_mk]
  rintro ⟨⟨e', he'⟩, _, h⟩
  exact he' h

private theorem card_liftDelSet {e : E} (B : Finset {e' : E // e' ≠ e}) :
    (liftDelSet B).card = B.card :=
  card_map _

private theorem liftDelSet_univ [Fintype E] [DecidableEq E] (e : E) :
    liftDelSet (univ : Finset {e' : E // e' ≠ e}) = univ.erase e := by
  ext x
  simp only [liftDelSet, mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_erase,
    and_true]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

private theorem edgeAdj_deleteEdge_iff (G : EdgeGraph V E) (e : E)
    (B : Finset {e' : E // e' ≠ e}) (a b : V) :
    EdgeAdj (deleteEdge G e) B a b ↔ EdgeAdj G (liftDelSet B) a b := by
  simp only [EdgeAdj, deleteEdge, liftDelSet, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, hends⟩
    exact ⟨f.val, ⟨f, hf, rfl⟩, hends⟩
  · rintro ⟨f, ⟨f', hf', rfl⟩, hends⟩
    exact ⟨f', hf', hends⟩

private theorem edgeConn_deleteEdge_iff (G : EdgeGraph V E) (e : E)
    (B : Finset {e' : E // e' ≠ e}) (a b : V) :
    EdgeConn (deleteEdge G e) B a b ↔ EdgeConn G (liftDelSet B) a b := by
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact Relation.EqvGen.rel x y ((edgeAdj_deleteEdge_iff G e B x y).mp hxy)
    | refl x => exact Relation.EqvGen.refl x
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel x y hxy => exact Relation.EqvGen.rel x y ((edgeAdj_deleteEdge_iff G e B x y).mpr hxy)
    | refl x => exact Relation.EqvGen.refl x
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private theorem compCount_deleteEdge [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (e : E) (B : Finset {e' : E // e' ≠ e}) :
    compCount (deleteEdge G e) B = compCount G (liftDelSet B) := by
  classical
  unfold compCount
  refine Fintype.card_congr
    { toFun := Quotient.lift (Quotient.mk (connSetoid G (liftDelSet B))) fun a b h =>
        Quotient.sound ((edgeConn_deleteEdge_iff G e B a b).mp h)
      invFun := Quotient.lift (Quotient.mk (connSetoid (deleteEdge G e) B)) fun a b h =>
        Quotient.sound ((edgeConn_deleteEdge_iff G e B a b).mpr h)
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }

private theorem edgeRank_deleteEdge [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (e : E) (B : Finset {e' : E // e' ≠ e}) :
    edgeRank (deleteEdge G e) B = edgeRank G (liftDelSet B) := by
  classical
  rw [edgeRank, edgeRank, compCount_deleteEdge]

private theorem edgeNullity_deleteEdge [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (e : E) (B : Finset {e' : E // e' ≠ e}) :
    edgeNullity (deleteEdge G e) B = edgeNullity G (liftDelSet B) := by
  classical
  rw [edgeNullity, edgeNullity, card_liftDelSet, edgeRank_deleteEdge]

private theorem edgeConn_contractEdge_iff [DecidableEq E] (G : EdgeGraph V E) (e : E)
    (B : Finset {e' : E // e' ≠ e}) (a b : V) :
    EdgeConn (contractEdge G e) B (Quotient.mk (connSetoid G {e}) a)
        (Quotient.mk (connSetoid G {e}) b) ↔
      EdgeConn G (insert e (liftDelSet B)) a b := by
  constructor
  · intro h
    suffices ∀ x y : Quotient (connSetoid G {e}),
        EdgeConn (contractEdge G e) B x y →
        ∀ a b : V, Quotient.mk (connSetoid G {e}) a = x →
          Quotient.mk (connSetoid G {e}) b = y →
          EdgeConn G (insert e (liftDelSet B)) a b from
      this _ _ h a b rfl rfl
    intro x y hxy
    induction hxy with
    | rel x y hrel =>
      intro a b ha hb
      rcases hrel with ⟨f, hf, h1 | h2⟩
      · have hfa : EdgeConn G {e} a (G.ends f.val).fst :=
          Quotient.exact (ha.trans (Prod.ext_iff.mp h1).left.symm)
        have hfb : EdgeConn G {e} (G.ends f.val).snd b :=
          Quotient.exact ((Prod.ext_iff.mp h1).right.trans hb.symm)
        have hf_step : EdgeConn G (insert e (liftDelSet B)) (G.ends f.val).fst (G.ends f.val).snd :=
          Relation.EqvGen.rel _ _ ⟨f.val, mem_insert_of_mem (mem_map.mpr ⟨f, hf, rfl⟩),
            Or.inl Prod.mk.eta.symm⟩
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.trans _ _ _
            (edgeConn_mono (singleton_subset_iff.mpr (mem_insert_self _ _)) hfa)
            hf_step)
          (edgeConn_mono (singleton_subset_iff.mpr (mem_insert_self _ _)) hfb)
      · have hfa : EdgeConn G {e} a (G.ends f.val).snd :=
          Quotient.exact (ha.trans (Prod.ext_iff.mp h2).right.symm)
        have hfb : EdgeConn G {e} (G.ends f.val).fst b :=
          Quotient.exact ((Prod.ext_iff.mp h2).left.trans hb.symm)
        have hf_step : EdgeConn G (insert e (liftDelSet B)) (G.ends f.val).snd (G.ends f.val).fst :=
          Relation.EqvGen.rel _ _ ⟨f.val, mem_insert_of_mem (mem_map.mpr ⟨f, hf, rfl⟩),
            Or.inr Prod.mk.eta.symm⟩
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.trans _ _ _
            (edgeConn_mono (singleton_subset_iff.mpr (mem_insert_self _ _)) hfa)
            hf_step)
          (edgeConn_mono (singleton_subset_iff.mpr (mem_insert_self _ _)) hfb)
    | refl x =>
      intro a b ha hb
      exact edgeConn_mono (singleton_subset_iff.mpr (mem_insert_self _ _))
        (Quotient.exact (ha.trans hb.symm))
    | symm _ _ _ ih =>
      intro a b ha hb
      exact Relation.EqvGen.symm _ _ (ih b a hb ha)
    | trans _ y _ _ _ ih1 ih2 =>
      intro a b ha hb
      obtain ⟨c, rfl⟩ := Quotient.exists_rep y
      exact Relation.EqvGen.trans _ _ _ (ih1 a c ha rfl) (ih2 c b rfl hb)
  · intro h
    induction h with
    | rel x y hxy =>
      rcases hxy with ⟨f, hf, hends⟩
      rcases mem_insert.mp hf with hfe | hfB
      · rw [hfe] at hends
        have hq : Quotient.mk (connSetoid G {e}) x = Quotient.mk (connSetoid G {e}) y :=
          Quotient.sound (Relation.EqvGen.rel x y ⟨e, mem_singleton_self e, hends⟩)
        rw [hq]
        exact Relation.EqvGen.refl _
      · rcases mem_map.mp hfB with ⟨f', hf', rfl⟩
        rcases hends with h1 | h2
        · have hx : (G.ends f'.val).fst = x := (Prod.ext_iff.mp h1).left
          have hy : (G.ends f'.val).snd = y := (Prod.ext_iff.mp h1).right
          exact Relation.EqvGen.rel _ _ ⟨f', hf', Or.inl (by simp [contractEdge, hx, hy])⟩
        · have hx : (G.ends f'.val).fst = y := (Prod.ext_iff.mp h2).left
          have hy : (G.ends f'.val).snd = x := (Prod.ext_iff.mp h2).right
          exact Relation.EqvGen.rel _ _ ⟨f', hf', Or.inr (by simp [contractEdge, hx, hy])⟩
    | refl x => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private theorem compCount_contractEdge [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (e : E) (B : Finset {e' : E // e' ≠ e}) :
    compCount (contractEdge G e) B = compCount G (insert e (liftDelSet B)) := by
  unfold compCount
  refine Fintype.card_congr
    { toFun := Quotient.lift
        (Quotient.lift (Quotient.mk (connSetoid G (insert e (liftDelSet B))))
          fun a b h => Quotient.sound
            (edgeConn_mono (singleton_subset_iff.mpr (mem_insert_self _ _)) h))
        fun x y h => Quotient.inductionOn₂ x y (fun a b hab =>
          Quotient.sound ((edgeConn_contractEdge_iff G e B a b).mp hab)) h
      invFun := Quotient.lift
        (fun a => Quotient.mk (connSetoid (contractEdge G e) B) (Quotient.mk (connSetoid G {e}) a))
        fun a b h => Quotient.sound ((edgeConn_contractEdge_iff G e B a b).mpr h)
      left_inv := fun q => Quotient.inductionOn q fun x => Quotient.inductionOn x fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }

private theorem card_contractEdge_vertices [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e) :
    Fintype.card (Quotient (connSetoid G {e})) + 1 = Fintype.card V := by
  classical
  have hnot : ¬ EdgeConn G ∅ (G.ends e).fst (G.ends e).snd := by
    rw [edgeConn_empty_iff]; exact hnl
  have h1 := compCount_insert_of_not_conn G ∅ e hnot
  rw [insert_empty_eq, compCount_empty] at h1
  exact h1

private theorem edgeRank_contractEdge [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e) (B : Finset {e' : E // e' ≠ e}) :
    edgeRank (contractEdge G e) B + 1 = edgeRank G (insert e (liftDelSet B)) := by
  have hv := card_contractEdge_vertices G hnl
  have hc := compCount_contractEdge G e B
  have hle1 : compCount (contractEdge G e) B ≤ Fintype.card (Quotient (connSetoid G {e})) :=
    compCount_le_card (contractEdge G e) B
  unfold edgeRank
  omega

private theorem edgeNullity_contractEdge [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e) (B : Finset {e' : E // e' ≠ e}) :
    edgeNullity (contractEdge G e) B = edgeNullity G (insert e (liftDelSet B)) := by
  have hr := edgeRank_contractEdge G hnl B
  have hcard : (insert e (liftDelSet B)).card = B.card + 1 := by
    rw [card_insert_of_notMem (not_mem_liftDelSet B), card_liftDelSet]
  unfold edgeNullity
  omega

private theorem edgeConn_of_isLoop {G : EdgeGraph V E} {A : Finset E} {e : E} (h : IsLoop G e) :
    EdgeConn G A (G.ends e).fst (G.ends e).snd :=
  h ▸ Relation.EqvGen.refl _

private theorem edgeConn_singleton_iff (G : EdgeGraph V E) (e : E) (a b : V) :
    EdgeConn G {e} a b ↔
      a = b ∨ (a = (G.ends e).fst ∧ b = (G.ends e).snd) ∨
        (a = (G.ends e).snd ∧ b = (G.ends e).fst) := by
  classical
  have h := edgeConn_insert_iff G ∅ e a b
  simp only [insert_empty_eq, edgeConn_empty_iff] at h
  rw [h]
  exact ⟨fun hx => by rcases hx with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all,
    fun hx => by rcases hx with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all⟩

private theorem liftDelSet_injective {e : E} :
    Function.Injective (liftDelSet (e := e)) := fun B₁ B₂ h => by
  ext ⟨x, hx⟩
  have := Finset.ext_iff.mp h x
  simpa [liftDelSet, hx] using this

private theorem insert_liftDelSet_injective [DecidableEq E] {e : E} :
    Function.Injective (fun B : Finset {e' : E // e' ≠ e} => insert e (liftDelSet B)) :=
  fun B₁ B₂ h => by
    ext ⟨x, hx⟩
    have := Finset.ext_iff.mp h x
    simp only [mem_insert, liftDelSet, mem_map, Function.Embedding.coeFn_mk] at this
    simpa [hx] using this

private theorem liftDelSet_filter_of_notMem [Fintype E] [DecidableEq E]
    {e : E} {A : Finset E} (heA : e ∉ A) :
    liftDelSet (univ.filter fun y : {e' : E // e' ≠ e} => y.val ∈ A) = A := by
  ext x
  simp only [mem_liftDelSet_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨⟨x, fun hxe => heA (hxe ▸ hx)⟩, hx, rfl⟩⟩

private theorem insert_liftDelSet_filter_of_mem [Fintype E] [DecidableEq E]
    {e : E} {A : Finset E} (heA : e ∈ A) :
    insert e (liftDelSet (univ.filter fun y : {e' : E // e' ≠ e} => y.val ∈ A)) = A := by
  ext x
  simp only [mem_insert, mem_liftDelSet_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.elim (fun h => h ▸ heA) (fun ⟨_, hy, hxy⟩ => hxy ▸ hy),
    fun hx => if hxe : x = e then Or.inl hxe else Or.inr ⟨⟨x, hxe⟩, hx, rfl⟩⟩

private theorem edgeRank_deleteEdge_univ_of_edgeConn [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E}
    (hc : EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd) :
    edgeRank (deleteEdge G e) univ = edgeRank G univ := by
  rw [edgeRank_deleteEdge, liftDelSet_univ]
  conv_rhs => rw [← insert_erase (mem_univ e), edgeRank_insert]
  simp [hc]

private theorem edgeNullity_deleteEdge_univ_of_edgeConn [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E}
    (hc : EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd) :
    edgeNullity (deleteEdge G e) univ + 1 = edgeNullity G univ := by
  rw [edgeNullity_deleteEdge, liftDelSet_univ]
  conv_rhs =>
    rw [← insert_erase (mem_univ e), edgeNullity_insert G (univ.erase e) (notMem_erase e univ)]
  simp [hc]

private theorem edgeRank_deleteEdge_univ_of_isBridge [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E} (hbr : IsBridge G e) :
    edgeRank G univ = edgeRank (deleteEdge G e) univ + 1 := by
  rw [edgeRank_deleteEdge, liftDelSet_univ]
  conv_lhs => rw [← insert_erase (mem_univ e), edgeRank_insert]
  have hnot : ¬ EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd := hbr
  simp [hnot]

private theorem edgeNullity_deleteEdge_univ_of_isBridge [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E} (hbr : IsBridge G e) :
    edgeNullity G univ = edgeNullity (deleteEdge G e) univ := by
  rw [edgeNullity_deleteEdge, liftDelSet_univ]
  conv_lhs =>
    rw [← insert_erase (mem_univ e), edgeNullity_insert G (univ.erase e) (notMem_erase e univ)]
  have hnot : ¬ EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd := hbr
  simp [hnot]

private theorem not_edgeConn_liftDelSet_of_isBridge [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (hbr : IsBridge G e) (B : Finset {e' : E // e' ≠ e}) :
    ¬ EdgeConn G (liftDelSet B) (G.ends e).fst (G.ends e).snd := by
  have hsub : liftDelSet B ⊆ univ.erase e := by
    rw [← liftDelSet_univ e]
    exact map_subset_map.mpr (subset_univ B)
  exact fun hc => hbr (edgeConn_mono hsub hc)

private theorem edgeRank_contractEdge_univ [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e) :
    edgeRank (contractEdge G e) univ + 1 = edgeRank G univ := by
  have h1 := edgeRank_contractEdge G hnl (univ : Finset {e' : E // e' ≠ e})
  rwa [liftDelSet_univ, insert_erase (mem_univ e)] at h1

private theorem edgeNullity_contractEdge_univ [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e) :
    edgeNullity (contractEdge G e) univ = edgeNullity G univ := by
  have h1 := edgeNullity_contractEdge G hnl (univ : Finset {e' : E // e' ≠ e})
  rwa [liftDelSet_univ, insert_erase (mem_univ e)] at h1

private theorem sum_finset_split_edge [Fintype E] [DecidableEq E] {M : Type*} [AddCommMonoid M]
    (e : E) (f : Finset E → M) :
    ∑ A : Finset E, f A =
      ∑ B : Finset {e' : E // e' ≠ e}, (f (liftDelSet B) + f (insert e (liftDelSet B))) := by
  rw [Finset.sum_add_distrib]
  have hpart : (univ : Finset (Finset E)) =
      univ.filter (fun A => e ∉ A) ∪ univ.filter (fun A => e ∈ A) := by
    ext A; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
    exact (em (e ∈ A)).symm
  have hdisj : Disjoint (univ.filter fun A : Finset E => e ∉ A)
      (univ.filter fun A : Finset E => e ∈ A) := by
    rw [Finset.disjoint_left]; intro A h1 h2
    exact (mem_filter.mp h1).right (mem_filter.mp h2).right
  conv_lhs => rw [hpart, Finset.sum_union hdisj]
  congr 1
  · refine (Finset.sum_bij (fun (B : Finset {e' : E // e' ≠ e}) _ => liftDelSet B)
      (fun B _ => mem_filter.mpr ⟨mem_univ _, not_mem_liftDelSet B⟩)
      (fun _ _ _ _ h => liftDelSet_injective h)
      (fun A hA => ⟨univ.filter fun y => y.val ∈ A, mem_univ _,
        liftDelSet_filter_of_notMem (mem_filter.mp hA).right⟩)
      (fun _ _ => rfl)).symm
  · refine (Finset.sum_bij (fun (B : Finset {e' : E // e' ≠ e}) _ => insert e (liftDelSet B))
      (fun B _ => mem_filter.mpr ⟨mem_univ _, mem_insert_self e _⟩)
      (fun _ _ _ _ h => insert_liftDelSet_injective h)
      (fun A hA => ⟨univ.filter fun y => y.val ∈ A, mem_univ _,
        insert_liftDelSet_filter_of_mem (mem_filter.mp hA).right⟩)
      (fun _ _ => rfl)).symm

private theorem card_subtype_ne [Fintype E] [DecidableEq E] (e : E) :
    Fintype.card {e' : E // e' ≠ e} + 1 = Fintype.card E := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hpos : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
  omega

end RankNullity

/-! ### Part I: Tutte Polynomial, Deletion–Contraction, Universal Recipe, Crapo Activity & Atlas -/

/-- Corank–nullity definition of the multigraph Tutte polynomial `T_G(X, Y) ∈ ℤ[X, Y]`. -/
@[expose] noncomputable def tuttePoly [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) : MvPolynomial (Fin 2) ℤ :=
  ∑ A : Finset E,
    (MvPolynomial.X 0 - 1) ^ (edgeRank G univ - edgeRank G A) *
      (MvPolynomial.X 1 - 1) ^ (edgeNullity G A)

/-- An edgeless multigraph has Tutte polynomial `1`. -/
theorem tuttePoly_of_isEmpty [Fintype V] [DecidableEq V] [Fintype E]
    [IsEmpty E] (G : EdgeGraph V E) :
    tuttePoly G = 1 := by
  classical
  unfold tuttePoly
  have huniv : (univ : Finset (Finset E)) = {∅} := by
    ext A; simp [eq_empty_of_isEmpty]
  rw [huniv, Finset.sum_singleton, eq_empty_of_isEmpty (univ : Finset E),
    Nat.sub_self, edgeNullity_empty, pow_zero, pow_zero, mul_one]

/-- A loop multiplies the Tutte polynomial by `Y`. -/
theorem tuttePoly_of_isLoop [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (he : IsLoop G e) :
    tuttePoly G = MvPolynomial.X 1 * tuttePoly (deleteEdge G e) := by
  have hruniv : edgeRank G univ = edgeRank (deleteEdge G e) univ :=
    (edgeRank_deleteEdge_univ_of_edgeConn G (he ▸ Relation.EqvGen.refl _)).symm
  unfold tuttePoly
  rw [sum_finset_split_edge e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hconn : EdgeConn G (liftDelSet B) (G.ends e).fst (G.ends e).snd :=
    he ▸ Relation.EqvGen.refl _
  rw [edgeRank_insert, edgeNullity_insert G (liftDelSet B) (not_mem_liftDelSet B)]
  simp only [hconn, ↓reduceIte, hruniv, ← edgeRank_deleteEdge G e B, ← edgeNullity_deleteEdge G e B]
  rw [pow_succ]
  ring

/-- A bridge multiplies the Tutte polynomial by `X`. -/
theorem tuttePoly_of_isBridge [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (he : IsBridge G e) :
    tuttePoly G = MvPolynomial.X 0 * tuttePoly (deleteEdge G e) := by
  have hruniv := edgeRank_deleteEdge_univ_of_isBridge G he
  unfold tuttePoly
  rw [sum_finset_split_edge e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hnot := not_edgeConn_liftDelSet_of_isBridge G he B
  have hrle : edgeRank (deleteEdge G e) B ≤ edgeRank (deleteEdge G e) univ :=
    edgeRank_mono (deleteEdge G e) (subset_univ B)
  rw [edgeRank_insert, edgeNullity_insert G (liftDelSet B) (not_mem_liftDelSet B)]
  simp only [hnot, ↓reduceIte, hruniv, ← edgeRank_deleteEdge G e B, ← edgeNullity_deleteEdge G e B]
  have hsub1 : edgeRank (deleteEdge G e) univ + 1 - edgeRank (deleteEdge G e) B =
      (edgeRank (deleteEdge G e) univ - edgeRank (deleteEdge G e) B) + 1 := by omega
  have hsub2 : edgeRank (deleteEdge G e) univ + 1 - (edgeRank (deleteEdge G e) B + 1) =
      edgeRank (deleteEdge G e) univ - edgeRank (deleteEdge G e) B := by omega
  rw [hsub1, hsub2, pow_succ]
  ring

/-- Deletion–contraction recurrence `T_G = T_{G \ e} + T_{G / e}` for every ordinary edge `e`. -/
theorem tuttePoly_of_isOrdinary [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (he : IsOrdinary G e) :
    tuttePoly G = tuttePoly (deleteEdge G e) + tuttePoly (contractEdge G e) := by
  have hr_del := edgeRank_deleteEdge_univ_of_edgeConn G (by_contra he.right)
  have hr_con := edgeRank_contractEdge_univ G he.left
  unfold tuttePoly
  rw [sum_finset_split_edge e, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun B _ => ?_
    rw [hr_del, edgeRank_deleteEdge, edgeNullity_deleteEdge]
  · refine Finset.sum_congr rfl fun B _ => ?_
    have hrB := edgeRank_contractEdge G he.left B
    have hnB := edgeNullity_contractEdge G he.left B
    have hsub : edgeRank G univ - edgeRank G (insert e (liftDelSet B)) =
        edgeRank (contractEdge G e) univ - edgeRank (contractEdge G e) B := by omega
    rw [hsub, hnB]

/-- Multiplicativity of the Tutte polynomial on disjoint unions. -/
theorem tuttePoly_edgeDisjointUnion [Fintype V₁] [DecidableEq V₁] [Fintype E₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype E₂]
    (G₁ : EdgeGraph V₁ E₁) (G₂ : EdgeGraph V₂ E₂) :
    tuttePoly (edgeDisjointUnion G₁ G₂) = tuttePoly G₁ * tuttePoly G₂ := by
  classical
  let splitE : Finset (E₁ ⊕ E₂) ≃ Finset E₁ × Finset E₂ :=
    { toFun := fun A => (univ.filter fun e₁ => Sum.inl e₁ ∈ A, univ.filter fun e₂ => Sum.inr e₂ ∈ A)
      invFun := fun p => p.fst.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        p.snd.map ⟨Sum.inr, Sum.inr_injective⟩
      left_inv := fun A => by
        ext e; cases e <;> simp
      right_inv := fun ⟨A₁, A₂⟩ => by
        ext e <;> simp }
  have hcomp : ∀ (A₁ : Finset E₁) (A₂ : Finset E₂),
      compCount (edgeDisjointUnion G₁ G₂) (splitE.symm (A₁, A₂)) =
        compCount G₁ A₁ + compCount G₂ A₂ := by
    intro A₁ A₂
    let A := splitE.symm (A₁, A₂)
    have hconn_iff : ∀ x y : V₁ ⊕ V₂,
        EdgeConn (edgeDisjointUnion G₁ G₂) A x y ↔
          match x, y with
          | Sum.inl a, Sum.inl b => EdgeConn G₁ A₁ a b
          | Sum.inr a, Sum.inr b => EdgeConn G₂ A₂ a b
          | _, _ => False := by
      let R : (V₁ ⊕ V₂) → (V₁ ⊕ V₂) → Prop
        | Sum.inl a, Sum.inl b => EdgeConn G₁ A₁ a b
        | Sum.inr a, Sum.inr b => EdgeConn G₂ A₂ a b
        | _, _ => False
      intro x y
      constructor
      · intro h
        induction h with
        | rel a b hab =>
          rcases hab with ⟨e, he, hends⟩
          rcases e with e₁ | e₂
          · have he₁ : e₁ ∈ A₁ := by simpa [A, splitE] using he
            rcases hends with h1 | h2
            · rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂ <;>
                simp [edgeDisjointUnion] at h1
              exact Relation.EqvGen.rel a₁ b₁ ⟨e₁, he₁, Or.inl (Prod.ext h1.left h1.right)⟩
            · rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂ <;>
                simp [edgeDisjointUnion] at h2
              exact Relation.EqvGen.rel a₁ b₁ ⟨e₁, he₁, Or.inr (Prod.ext h2.left h2.right)⟩
          · have he₂ : e₂ ∈ A₂ := by simpa [A, splitE] using he
            rcases hends with h1 | h2
            · rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂ <;>
                simp [edgeDisjointUnion] at h1
              exact Relation.EqvGen.rel a₂ b₂ ⟨e₂, he₂, Or.inl (Prod.ext h1.left h1.right)⟩
            · rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂ <;>
                simp [edgeDisjointUnion] at h2
              exact Relation.EqvGen.rel a₂ b₂ ⟨e₂, he₂, Or.inr (Prod.ext h2.left h2.right)⟩
        | refl a => cases a <;> exact Relation.EqvGen.refl _
        | symm a b _ ih =>
          cases a <;> cases b
          · exact Relation.EqvGen.symm _ _ ih
          · exact ih
          · exact ih
          · exact Relation.EqvGen.symm _ _ ih
        | trans a b c _ _ ih1 ih2 =>
          cases a <;> cases b <;> cases c <;> try exact False.elim ih1
          · exact Relation.EqvGen.trans _ _ _ ih1 ih2
          · exact False.elim ih2
          · exact False.elim ih2
          · exact Relation.EqvGen.trans _ _ _ ih1 ih2
      · have hlift_conn : ∀ {W F : Type u} (H : EdgeGraph W F) (B : Finset F)
            (iV : W → V₁ ⊕ V₂) (iE : F → E₁ ⊕ E₂),
            (∀ e ∈ B, iE e ∈ A) →
            (∀ e, (edgeDisjointUnion G₁ G₂).ends (iE e) =
              (iV (H.ends e).fst, iV (H.ends e).snd)) →
            ∀ u v, EdgeConn H B u v → EdgeConn (edgeDisjointUnion G₁ G₂) A (iV u) (iV v) := by
          intro W F H B iV iE hmem hends u v h
          induction h with
          | rel x y hxy =>
            rcases hxy with ⟨e, he, h1 | h2⟩
            · exact Relation.EqvGen.rel _ _ ⟨iE e, hmem e he,
                Or.inl (by rw [hends e, h1])⟩
            · exact Relation.EqvGen.rel _ _ ⟨iE e, hmem e he,
                Or.inr (by rw [hends e, h2])⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        cases x with
        | inl a =>
          cases y with
          | inl b =>
            exact hlift_conn G₁ A₁ Sum.inl Sum.inl
              (fun e he => by simp [A, splitE, he]) (fun _ => rfl) a b
          | inr _ => exact False.elim
        | inr a =>
          cases y with
          | inl _ => exact False.elim
          | inr b =>
            exact hlift_conn G₂ A₂ Sum.inr Sum.inr
              (fun e he => by simp [A, splitE, he]) (fun _ => rfl) a b
    unfold compCount
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := Quotient.lift
          (fun x => match x with
            | Sum.inl a => Sum.inl (Quotient.mk (connSetoid G₁ A₁) a)
            | Sum.inr b => Sum.inr (Quotient.mk (connSetoid G₂ A₂) b))
          fun x y h => by
            have h' := (hconn_iff x y).mp h
            cases x <;> cases y <;> simp only at h'
            · exact congrArg Sum.inl (Quotient.sound h')
            · exact congrArg Sum.inr (Quotient.sound h')
        invFun := fun s => match s with
          | Sum.inl q₁ => Quotient.lift (fun a => Quotient.mk _ (Sum.inl a))
              (fun a b h => Quotient.sound ((hconn_iff (Sum.inl a) (Sum.inl b)).mpr h)) q₁
          | Sum.inr q₂ => Quotient.lift (fun a => Quotient.mk _ (Sum.inr a))
              (fun a b h => Quotient.sound ((hconn_iff (Sum.inr a) (Sum.inr b)).mpr h)) q₂
        left_inv := fun q => Quotient.inductionOn q fun x => by cases x <;> rfl
        right_inv := fun s => by
          cases s with
          | inl q₁ => exact Quotient.inductionOn q₁ fun _ => rfl
          | inr q₂ => exact Quotient.inductionOn q₂ fun _ => rfl }
  have hrank : ∀ (A₁ : Finset E₁) (A₂ : Finset E₂),
      edgeRank (edgeDisjointUnion G₁ G₂) (splitE.symm (A₁, A₂)) =
        edgeRank G₁ A₁ + edgeRank G₂ A₂ := by
    intro A₁ A₂
    have h1 := compCount_le_card G₁ A₁
    have h2 := compCount_le_card G₂ A₂
    unfold edgeRank
    rw [Fintype.card_sum, hcomp A₁ A₂]
    omega
  have hcardA : ∀ (A₁ : Finset E₁) (A₂ : Finset E₂),
      (splitE.symm (A₁, A₂)).card = A₁.card + A₂.card := by
    intro A₁ A₂
    dsimp only [splitE, Equiv.coe_fn_symm_mk]
    rw [card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_left]
      intro e h1 h2
      rcases mem_map.mp h1 with ⟨e₁, _, rfl⟩
      rcases mem_map.mp h2 with ⟨e₂, _, heq⟩
      cases heq
  have hnull : ∀ (A₁ : Finset E₁) (A₂ : Finset E₂),
      edgeNullity (edgeDisjointUnion G₁ G₂) (splitE.symm (A₁, A₂)) =
        edgeNullity G₁ A₁ + edgeNullity G₂ A₂ := by
    intro A₁ A₂
    have hr1 := edgeRank_le_card G₁ A₁
    have hr2 := edgeRank_le_card G₂ A₂
    unfold edgeNullity
    rw [hcardA, hrank]
    omega
  have huniv_eq : splitE.symm (univ, univ) = (univ : Finset (E₁ ⊕ E₂)) := by
    ext e; cases e <;> simp [splitE]
  unfold tuttePoly
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv splitE _ _ fun A => ?_
  have hA : splitE.symm (splitE A) = A := splitE.symm_apply_apply A
  set A₁ := (splitE A).fst
  set A₂ := (splitE A).snd
  have hrA : edgeRank (edgeDisjointUnion G₁ G₂) A = edgeRank G₁ A₁ + edgeRank G₂ A₂ := by
    conv_lhs => rw [← hA]
    exact hrank A₁ A₂
  have hrU : edgeRank (edgeDisjointUnion G₁ G₂) univ = edgeRank G₁ univ + edgeRank G₂ univ := by
    rw [← huniv_eq]; exact hrank univ univ
  have hnA : edgeNullity (edgeDisjointUnion G₁ G₂) A = edgeNullity G₁ A₁ + edgeNullity G₂ A₂ := by
    conv_lhs => rw [← hA]
    exact hnull A₁ A₂
  have hle1 : edgeRank G₁ A₁ ≤ edgeRank G₁ univ := edgeRank_mono G₁ (subset_univ A₁)
  have hle2 : edgeRank G₂ A₂ ≤ edgeRank G₂ univ := edgeRank_mono G₂ (subset_univ A₂)
  have hsub : edgeRank (edgeDisjointUnion G₁ G₂) univ - edgeRank (edgeDisjointUnion G₁ G₂) A =
      (edgeRank G₁ univ - edgeRank G₁ A₁) + (edgeRank G₂ univ - edgeRank G₂ A₂) := by omega
  rw [hsub, hnA, pow_add, pow_add]
  ring

/-- The Tutte polynomial is invariant under reversing edge orientations. -/
theorem tuttePoly_flipOrient [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (s : E → Bool) :
    tuttePoly (flipOrient G s) = tuttePoly G := by
  classical
  have hadj : ∀ A u v, EdgeAdj (flipOrient G s) A u v ↔ EdgeAdj G A u v := fun A u v => by
    simp only [EdgeAdj, flipOrient]
    refine exists_congr fun e => and_congr_right fun _ => ?_
    cases s e
    · simp
    · simp only [↓reduceIte, Prod.ext_iff]
      tauto
  have hconn : ∀ A u v, EdgeConn (flipOrient G s) A u v ↔ EdgeConn G A u v := fun A u v => by
    constructor
    · intro h
      induction h with
      | rel a b hab => exact Relation.EqvGen.rel a b ((hadj A a b).mp hab)
      | refl a => exact Relation.EqvGen.refl a
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · intro h
      induction h with
      | rel a b hab => exact Relation.EqvGen.rel a b ((hadj A a b).mpr hab)
      | refl a => exact Relation.EqvGen.refl a
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hcomp : ∀ A, compCount (flipOrient G s) A = compCount G A := fun A => by
    unfold compCount
    refine Fintype.card_congr
      { toFun := Quotient.lift (Quotient.mk (connSetoid G A)) fun a b h =>
          Quotient.sound ((hconn A a b).mp h)
        invFun := Quotient.lift (Quotient.mk (connSetoid (flipOrient G s) A)) fun a b h =>
          Quotient.sound ((hconn A a b).mpr h)
        left_inv := fun q => Quotient.inductionOn q fun _ => rfl
        right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
  unfold tuttePoly
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [edgeRank, edgeNullity, hcomp]

/-- Every coefficient of `tuttePoly G` is nonnegative. -/
theorem coeff_tuttePoly_nonneg [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (m : Fin 2 →₀ ℕ) :
    0 ≤ (tuttePoly G).coeff m := by
  classical
  suffices ∀ n : ℕ, ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      Fintype.card F = n → ∀ (G : EdgeGraph W F) (m : Fin 2 →₀ ℕ),
      0 ≤ (tuttePoly G).coeff m from
    this (Fintype.card E) rfl G m
  intro n
  induction n with
  | zero =>
    intro W F _ _ _ _ hcard G m
    have : IsEmpty F := Fintype.card_eq_zero_iff.mp hcard
    rw [tuttePoly_of_isEmpty, MvPolynomial.coeff_one]
    split_ifs <;> omega
  | succ n ih =>
    intro W F _ _ _ _ hcard G m
    have hne : Nonempty F := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨e⟩ := hne
    have hcard' : Fintype.card {e' : F // e' ≠ e} = n := by
      have := card_subtype_ne e; omega
    by_cases hloop : IsLoop G e
    · rw [tuttePoly_of_isLoop G hloop, MvPolynomial.coeff_X_mul']
      split_ifs
      · exact ih hcard' (deleteEdge G e) _
      · exact le_rfl
    · by_cases hbr : IsBridge G e
      · rw [tuttePoly_of_isBridge G hbr, MvPolynomial.coeff_X_mul']
        split_ifs
        · exact ih hcard' (deleteEdge G e) _
        · exact le_rfl
      · rw [tuttePoly_of_isOrdinary G ⟨hloop, hbr⟩, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact add_nonneg (ih hcard' (deleteEdge G e) m) (ih hcard' (contractEdge G e) m)

/-- Nonzero monomials of `tuttePoly G` have `X`-degree `≤ edgeRank G univ` and `Y`-degree
`≤ edgeNullity G univ`. -/
theorem degree_bounds_of_coeff_tuttePoly_ne_zero
    [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) {m : Fin 2 →₀ ℕ} (hm : (tuttePoly G).coeff m ≠ 0) :
    m 0 ≤ edgeRank G univ ∧ m 1 ≤ edgeNullity G univ := by
  classical
  suffices ∀ n : ℕ, ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      Fintype.card F = n → ∀ (G : EdgeGraph W F) {m : Fin 2 →₀ ℕ},
      (tuttePoly G).coeff m ≠ 0 → m 0 ≤ edgeRank G univ ∧ m 1 ≤ edgeNullity G univ from
    this (Fintype.card E) rfl G hm
  intro n
  induction n with
  | zero =>
    intro W F _ _ _ _ hcard G m hm
    have : IsEmpty F := Fintype.card_eq_zero_iff.mp hcard
    rw [tuttePoly_of_isEmpty, MvPolynomial.coeff_one] at hm
    split_ifs at hm with h0
    · subst h0; simp
    · exact absurd rfl hm
  | succ n ih =>
    intro W F _ _ _ _ hcard G m hm
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card F)
    have hcard' : Fintype.card {e' : F // e' ≠ e} = n := by
      have := card_subtype_ne e; omega
    by_cases hloop : IsLoop G e
    · have hruniv := (edgeRank_deleteEdge_univ_of_edgeConn G (edgeConn_of_isLoop hloop)).symm
      have hnuniv :=
        (edgeNullity_deleteEdge_univ_of_edgeConn G (edgeConn_of_isLoop hloop)).symm
      rw [tuttePoly_of_isLoop G hloop, MvPolynomial.coeff_X_mul'] at hm
      split_ifs at hm with h1
      · obtain ⟨hr, hn⟩ := ih hcard' (deleteEdge G e) hm
        have h0eq : (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = m 0 := by simp
        have h1eq : (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 + 1 = m 1 := by
          have hge : 1 ≤ m 1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h1)
          simp; omega
        omega
      · exact absurd rfl hm
    · by_cases hbr : IsBridge G e
      · have hruniv := edgeRank_deleteEdge_univ_of_isBridge G hbr
        have hnuniv := edgeNullity_deleteEdge_univ_of_isBridge G hbr
        rw [tuttePoly_of_isBridge G hbr, MvPolynomial.coeff_X_mul'] at hm
        split_ifs at hm with h0
        · obtain ⟨hr, hn⟩ := ih hcard' (deleteEdge G e) hm
          have h1eq : (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = m 1 := by simp
          have h0eq : (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 + 1 = m 0 := by
            have hge : 1 ≤ m 0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h0)
            simp; omega
          omega
        · exact absurd rfl hm
      · have hord : IsOrdinary G e := ⟨hloop, hbr⟩
        have hr_del := edgeRank_deleteEdge_univ_of_edgeConn G (by_contra hbr)
        have hn_del := edgeNullity_deleteEdge_univ_of_edgeConn G (by_contra hbr)
        have hr_con := edgeRank_contractEdge_univ G hloop
        have hn_con := edgeNullity_contractEdge_univ G hloop
        rw [tuttePoly_of_isOrdinary G hord, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm
        by_cases h1 : (tuttePoly (deleteEdge G e)).coeff m ≠ 0
        · obtain ⟨hr, hn⟩ := ih hcard' (deleteEdge G e) h1
          omega
        · have h2 : (tuttePoly (contractEdge G e)).coeff m ≠ 0 := by
            push Not at h1; rwa [h1, zero_add] at hm
          obtain ⟨hr, hn⟩ := ih hcard' (contractEdge G e) h2
          omega

/-- Division-free homogenized Tutte–Grothendieck recipe evaluation over an arbitrary commutative
ring `R` (matching `α ^ n(G) * β ^ r(G) * T_G(x₀ / β, y₀ / α)` when `α, β` are invertible). -/
@[expose] noncomputable def tutteRecipeEval {R : Type*} [CommRing R]
    [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (α β x₀ y₀ : R) : R :=
  ∑ i ∈ range (edgeRank G univ + 1),
    ∑ j ∈ range (edgeNullity G univ + 1),
      ((tuttePoly G).coeff (Finsupp.single 0 i + Finsupp.single 1 j) : R) *
        x₀ ^ i * y₀ ^ j * α ^ (edgeNullity G univ - j) * β ^ (edgeRank G univ - i)

private theorem coeff_X_zero_mul_single (p : MvPolynomial (Fin 2) ℤ) (i j : ℕ) :
    (MvPolynomial.X 0 * p).coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
      if i = 0 then 0 else p.coeff (Finsupp.single 0 (i - 1) + Finsupp.single 1 j) := by
  rw [MvPolynomial.coeff_X_mul']
  by_cases hi : i = 0
  · subst hi
    simp
  · have hsub : Finsupp.single 0 i + Finsupp.single 1 j - Finsupp.single (0 : Fin 2) 1 =
        Finsupp.single 0 (i - 1) + Finsupp.single 1 j := by
      ext a; fin_cases a <;> simp
    simp [hi, hsub]

private theorem coeff_X_one_mul_single (p : MvPolynomial (Fin 2) ℤ) (i j : ℕ) :
    (MvPolynomial.X 1 * p).coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
      if j = 0 then 0 else p.coeff (Finsupp.single 0 i + Finsupp.single 1 (j - 1)) := by
  rw [MvPolynomial.coeff_X_mul']
  by_cases hj : j = 0
  · subst hj
    simp
  · have hsub : Finsupp.single 0 i + Finsupp.single 1 j - Finsupp.single (1 : Fin 2) 1 =
        Finsupp.single 0 i + Finsupp.single 1 (j - 1) := by
      ext a; fin_cases a <;> simp
    simp [hj, hsub]

/-- **Universal Tutte–Grothendieck recipe theorem**: any multigraph invariant over any commutative
ring `R` obeying the empty, loop, bridge, and ordinary deletion–contraction recurrences equals
`tutteRecipeEval G α β x₀ y₀`. -/
theorem eq_tutteRecipeEval {R : Type*} [CommRing R] (α β x₀ y₀ : R)
    (inv : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      EdgeGraph W F → R)
    (hEmpty : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
      [IsEmpty F] (G : EdgeGraph W F), inv G = 1)
    (hLoop : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
      (G : EdgeGraph W F) (e : F), IsLoop G e → inv G = y₀ * inv (deleteEdge G e))
    (hBridge : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
      (G : EdgeGraph W F) (e : F), IsBridge G e → inv G = x₀ * inv (deleteEdge G e))
    (hOrd : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
      (G : EdgeGraph W F) (e : F), IsOrdinary G e →
        inv G = α * inv (deleteEdge G e) + β * inv (contractEdge G e))
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : EdgeGraph V E) :
    inv G = tutteRecipeEval G α β x₀ y₀ := by
  suffices ∀ n : ℕ, ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      Fintype.card F = n → ∀ (G : EdgeGraph W F), inv G = tutteRecipeEval G α β x₀ y₀ from
    this (Fintype.card E) rfl G
  intro n
  induction n with
  | zero =>
    intro W F _ _ _ _ hcard G
    have : IsEmpty F := Fintype.card_eq_zero_iff.mp hcard
    rw [hEmpty G, tutteRecipeEval, eq_empty_of_isEmpty (univ : Finset F),
      edgeRank_empty, edgeNullity_empty, tuttePoly_of_isEmpty]
    simp [MvPolynomial.coeff_one]
  | succ n ih =>
    intro W F _ _ _ _ hcard G
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card F)
    have hcard' : Fintype.card {e' : F // e' ≠ e} = n := by
      have := card_subtype_ne e; omega
    by_cases hloop : IsLoop G e
    · have hruniv := (edgeRank_deleteEdge_univ_of_edgeConn G (edgeConn_of_isLoop hloop)).symm
      have hnuniv :=
        (edgeNullity_deleteEdge_univ_of_edgeConn G (edgeConn_of_isLoop hloop)).symm
      rw [hLoop G e hloop, ih hcard' (deleteEdge G e), tutteRecipeEval, tutteRecipeEval,
        tuttePoly_of_isLoop G hloop, hruniv, hnuniv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [coeff_X_one_mul_single, ↓reduceIte, Int.cast_zero, zero_mul,
        add_zero, Nat.succ_ne_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    · by_cases hbr : IsBridge G e
      · have hruniv := edgeRank_deleteEdge_univ_of_isBridge G hbr
        have hnuniv := edgeNullity_deleteEdge_univ_of_isBridge G hbr
        rw [hBridge G e hbr, ih hcard' (deleteEdge G e), tutteRecipeEval, tutteRecipeEval,
          tuttePoly_of_isBridge G hbr, hruniv, hnuniv, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_range_succ']
        have h0 : ∑ j ∈ range (edgeNullity (deleteEdge G e) univ + 1),
            (((MvPolynomial.X 0 * tuttePoly (deleteEdge G e)).coeff
                (Finsupp.single 0 0 + Finsupp.single 1 j) : ℤ) : R) *
              x₀ ^ 0 * y₀ ^ j * α ^ (edgeNullity (deleteEdge G e) univ - j) *
              β ^ (edgeRank (deleteEdge G e) univ + 1 - 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [coeff_X_zero_mul_single]
          simp
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [coeff_X_zero_mul_single, Nat.succ_ne_zero, ↓reduceIte,
          Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        rw [pow_succ]; ring
      · have hord : IsOrdinary G e := ⟨hloop, hbr⟩
        have hr_del := edgeRank_deleteEdge_univ_of_edgeConn G (by_contra hbr)
        have hn_del := edgeNullity_deleteEdge_univ_of_edgeConn G (by_contra hbr)
        have hr_con := edgeRank_contractEdge_univ G hloop
        have hn_con := edgeNullity_contractEdge_univ G hloop
        rw [hOrd G e hord, ih hcard' (deleteEdge G e), ih hcard' (contractEdge G e),
          tutteRecipeEval, tutteRecipeEval, tutteRecipeEval,
          tuttePoly_of_isOrdinary G hord]
        have hdel_eq :
            α * ∑ i ∈ range (edgeRank (deleteEdge G e) univ + 1),
              ∑ j ∈ range (edgeNullity (deleteEdge G e) univ + 1),
                ((tuttePoly (deleteEdge G e)).coeff
                    (Finsupp.single 0 i + Finsupp.single 1 j) : R) *
                  x₀ ^ i * y₀ ^ j * α ^ (edgeNullity (deleteEdge G e) univ - j) *
                  β ^ (edgeRank (deleteEdge G e) univ - i) =
            ∑ i ∈ range (edgeRank G univ + 1),
              ∑ j ∈ range (edgeNullity G univ + 1),
                ((tuttePoly (deleteEdge G e)).coeff
                    (Finsupp.single 0 i + Finsupp.single 1 j) : R) *
                  x₀ ^ i * y₀ ^ j * α ^ (edgeNullity G univ - j) *
                  β ^ (edgeRank G univ - i) := by
          rw [hr_del, ← hn_del, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_range_succ]
          have htop : (tuttePoly (deleteEdge G e)).coeff
              (Finsupp.single 0 i +
                Finsupp.single 1 (edgeNullity (deleteEdge G e) univ + 1)) = 0 := by
            by_contra hne
            have hdeg := (degree_bounds_of_coeff_tuttePoly_ne_zero (deleteEdge G e) hne).right
            simp at hdeg
          rw [htop, Int.cast_zero, zero_mul, zero_mul, zero_mul, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_le : j ≤ edgeNullity (deleteEdge G e) univ := Nat.lt_succ_iff.mp (mem_range.mp hj)
          have hsub : edgeNullity (deleteEdge G e) univ + 1 - j =
              (edgeNullity (deleteEdge G e) univ - j) + 1 := by omega
          rw [hsub, pow_succ]; ring
        have hcon_eq :
            β * ∑ i ∈ range (edgeRank (contractEdge G e) univ + 1),
              ∑ j ∈ range (edgeNullity (contractEdge G e) univ + 1),
                ((tuttePoly (contractEdge G e)).coeff
                    (Finsupp.single 0 i + Finsupp.single 1 j) : R) *
                  x₀ ^ i * y₀ ^ j * α ^ (edgeNullity (contractEdge G e) univ - j) *
                  β ^ (edgeRank (contractEdge G e) univ - i) =
            ∑ i ∈ range (edgeRank G univ + 1),
              ∑ j ∈ range (edgeNullity G univ + 1),
                ((tuttePoly (contractEdge G e)).coeff
                    (Finsupp.single 0 i + Finsupp.single 1 j) : R) *
                  x₀ ^ i * y₀ ^ j * α ^ (edgeNullity G univ - j) *
                  β ^ (edgeRank G univ - i) := by
          rw [hn_con, ← hr_con, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_range_succ]
          have htop : ∑ j ∈ range (edgeNullity G univ + 1),
              ((tuttePoly (contractEdge G e)).coeff
                  (Finsupp.single 0 (edgeRank (contractEdge G e) univ + 1) +
                    Finsupp.single 1 j) : R) *
                x₀ ^ (edgeRank (contractEdge G e) univ + 1) * y₀ ^ j *
                α ^ (edgeNullity G univ - j) *
                β ^ (edgeRank (contractEdge G e) univ + 1 -
                  (edgeRank (contractEdge G e) univ + 1)) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have h0 : (tuttePoly (contractEdge G e)).coeff
                (Finsupp.single 0 (edgeRank (contractEdge G e) univ + 1) +
                  Finsupp.single 1 j) = 0 := by
              by_contra hne
              have hdeg := (degree_bounds_of_coeff_tuttePoly_ne_zero (contractEdge G e) hne).left
              simp at hdeg
            rw [h0, Int.cast_zero, zero_mul, zero_mul, zero_mul, zero_mul]
          rw [htop, add_zero]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_le : i ≤ edgeRank (contractEdge G e) univ := Nat.lt_succ_iff.mp (mem_range.mp hi)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsub : edgeRank (contractEdge G e) univ + 1 - i =
              (edgeRank (contractEdge G e) univ - i) + 1 := by omega
          rw [hsub, pow_succ]; ring
        rw [hdel_eq, hcon_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
        ring

/-- An edge subset `A` is an acyclic forest when its rank equals its cardinality. -/
@[expose] def IsEdgeForest [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : Prop :=
  edgeRank G A = A.card

/-- An edge subset `A` is a maximal (spanning) forest when its rank and cardinality both equal
`edgeRank G univ`. -/
@[expose] def IsMaxForest [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (A : Finset E) : Prop :=
  edgeRank G A = edgeRank G univ ∧ A.card = edgeRank G univ

/-- An edge subset `A` is rank-spanning when it attains full rank `edgeRank G univ`. -/
@[expose] def IsRankSpanning [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (A : Finset E) : Prop :=
  edgeRank G A = edgeRank G univ

instance instDecidableIsEdgeForest [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : Decidable (IsEdgeForest G A) :=
  inferInstanceAs (Decidable (edgeRank G A = A.card))

instance instDecidableIsMaxForest [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (A : Finset E) : Decidable (IsMaxForest G A) :=
  inferInstanceAs (Decidable (edgeRank G A = edgeRank G univ ∧ A.card = edgeRank G univ))

instance instDecidableIsRankSpanning [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (A : Finset E) : Decidable (IsRankSpanning G A) :=
  inferInstanceAs (Decidable (edgeRank G A = edgeRank G univ))

private theorem eval_tuttePoly_eq_card_filter [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (x y : ℤ) (P : Finset E → Prop) [DecidablePred P]
    (hterm : ∀ A : Finset E,
      (x - 1) ^ (edgeRank G univ - edgeRank G A) * (y - 1) ^ (edgeNullity G A) =
        if P A then 1 else 0) :
    MvPolynomial.eval ![x, y] (tuttePoly G) = ((univ.filter P).card : ℤ) := by
  classical
  unfold tuttePoly
  rw [map_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [map_mul, map_pow, map_sub, MvPolynomial.eval_X, map_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, hterm A, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

/-- `T_G(1, 1)` counts maximal spanning forests of `G`. -/
theorem eval_tuttePoly_one_one [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) :
    MvPolynomial.eval ![1, 1] (tuttePoly G) = ((univ.filter (IsMaxForest G)).card : ℤ) := by
  refine eval_tuttePoly_eq_card_filter G 1 1 (IsMaxForest G) fun A => ?_
  have hr1 : edgeRank G A ≤ edgeRank G univ := edgeRank_mono G (subset_univ A)
  have hr2 : edgeRank G A ≤ A.card := edgeRank_le_card G A
  simp only [sub_self, zero_pow_eq]
  by_cases h : IsMaxForest G A
  · have h1 := h.left; have h2 := h.right
    have hn : edgeNullity G A = 0 := by unfold edgeNullity; omega
    simp [h, h1, hn]
  · simp only [h, ↓reduceIte]
    by_cases h1 : edgeRank G univ - edgeRank G A = 0
    · have hneq : edgeNullity G A ≠ 0 := by
        intro hn; unfold edgeNullity at hn; exact h ⟨by omega, by omega⟩
      simp [h1, hneq]
    · simp [h1]

/-- `T_G(2, 1)` counts all edge forests of `G`. -/
theorem eval_tuttePoly_two_one [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) :
    MvPolynomial.eval ![2, 1] (tuttePoly G) = ((univ.filter (IsEdgeForest G)).card : ℤ) := by
  refine eval_tuttePoly_eq_card_filter G 2 1 (IsEdgeForest G) fun A => ?_
  have hr2 : edgeRank G A ≤ A.card := edgeRank_le_card G A
  have hiff : edgeNullity G A = 0 ↔ IsEdgeForest G A := by
    unfold edgeNullity IsEdgeForest; omega
  simp only [show (2 : ℤ) - 1 = 1 by norm_num, one_pow, one_mul, sub_self, zero_pow_eq]
  by_cases h : IsEdgeForest G A <;> simp [h, hiff]

/-- `T_G(1, 2)` counts all rank-spanning edge subsets of `G`. -/
theorem eval_tuttePoly_one_two [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) :
    MvPolynomial.eval ![1, 2] (tuttePoly G) = ((univ.filter (IsRankSpanning G)).card : ℤ) := by
  refine eval_tuttePoly_eq_card_filter G 1 2 (IsRankSpanning G) fun A => ?_
  have hr1 : edgeRank G A ≤ edgeRank G univ := edgeRank_mono G (subset_univ A)
  have hiff : edgeRank G univ - edgeRank G A = 0 ↔ IsRankSpanning G A := by
    unfold IsRankSpanning; omega
  simp only [show (2 : ℤ) - 1 = 1 by norm_num, one_pow, mul_one, sub_self, zero_pow_eq]
  by_cases h : IsRankSpanning G A <;> simp [h, hiff]

/-- `T_G(2, 2) = 2 ^ |E|`. -/
theorem eval_tuttePoly_two_two [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) :
    MvPolynomial.eval ![2, 2] (tuttePoly G) = (2 : ℤ) ^ Fintype.card E := by
  classical
  unfold tuttePoly
  rw [map_sum]
  have hterm : ∀ A : Finset E,
      MvPolynomial.eval ![2, 2]
        ((MvPolynomial.X 0 - 1) ^ (edgeRank G univ - edgeRank G A) *
          (MvPolynomial.X 1 - 1) ^ (edgeNullity G A)) = (1 : ℤ) := fun A => by
    simp only [map_mul, map_pow, map_sub, MvPolynomial.eval_X, map_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h21 : (2 : ℤ) - 1 = 1 := by norm_num
    rw [h21, one_pow, one_pow, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul, mul_one]
  norm_cast

/-- `T_G(0, 0) = 0` whenever `E` is nonempty. -/
theorem eval_tuttePoly_zero_zero [Fintype V] [DecidableEq V] [Fintype E]
    [Nonempty E] (G : EdgeGraph V E) :
    MvPolynomial.eval ![0, 0] (tuttePoly G) = 0 := by
  classical
  suffices ∀ n : ℕ, 1 ≤ n →
      ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      Fintype.card F = n → ∀ (G : EdgeGraph W F),
      MvPolynomial.eval ![0, 0] (tuttePoly G) = 0 from
    this (Fintype.card E) Fintype.card_pos rfl G
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    intro W F _ _ _ _ hcard G
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card F)
    by_cases hloop : IsLoop G e
    · rw [tuttePoly_of_isLoop G hloop, map_mul, MvPolynomial.eval_X]
      simp
    · by_cases hbr : IsBridge G e
      · rw [tuttePoly_of_isBridge G hbr, map_mul, MvPolynomial.eval_X]
        simp
      · have hn1 : 1 ≤ n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          have hcard1 : Fintype.card F = 1 := by omega
          have herase : univ.erase e = (∅ : Finset F) := by
            have hc : (univ.erase e).card = 0 := by
              rw [card_erase_of_mem (mem_univ e), card_univ, hcard1]
            exact card_eq_zero.mp hc
          have hconn : EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd := by_contra hbr
          rw [herase, edgeConn_empty_iff] at hconn
          exact hloop hconn
        have hcard' : Fintype.card {e' : F // e' ≠ e} = n := by
          have := card_subtype_ne e; omega
        rw [tuttePoly_of_isOrdinary G ⟨hloop, hbr⟩, map_add,
          ih hn1 hcard' (deleteEdge G e), ih hn1 hcard' (contractEdge G e), add_zero]

/-- Internal activity of a spanning forest `F` with respect to a linear order on `E`. -/
@[expose] def intActivity [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
    (G : EdgeGraph V E) (F : Finset E) : ℕ :=
  (F.filter fun e => ∀ e' : E, edgeRank G (F.erase e) < edgeRank G (insert e' (F.erase e)) →
    e ≤ e').card

/-- External activity of a spanning forest `F` with respect to a linear order on `E`. -/
@[expose] def extActivity [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
    (G : EdgeGraph V E) (F : Finset E) : ℕ :=
  ((univ \ F).filter fun e => ∀ f ∈ F, edgeRank G (insert e (F.erase f)) = edgeRank G F →
    e ≤ f).card

section CrapoActivity

private theorem edgeConn_of_isMaxForest [Fintype V] [DecidableEq V] [Fintype E]
    {G : EdgeGraph V E} {F : Finset E} (hF : IsMaxForest G F) {a b : V}
    (h : EdgeConn G univ a b) : EdgeConn G F a b := by
  classical
  have hc : compCount G F = compCount G univ := by
    have h1 := hF.left
    have h2 := compCount_le_card G F
    have h3 := compCount_le_card G univ
    unfold edgeRank at h1; omega
  have hsurj : Function.Surjective
      (Quotient.lift (Quotient.mk (connSetoid G univ))
        (fun x y hxy => Quotient.sound (edgeConn_mono (subset_univ F) hxy))) :=
    fun q => Quotient.inductionOn q fun x => ⟨Quotient.mk (connSetoid G F) x, rfl⟩
  have hbij : Function.Bijective
      (Quotient.lift (Quotient.mk (connSetoid G univ))
        (fun x y hxy => Quotient.sound (edgeConn_mono (subset_univ F) hxy))) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hc⟩
  exact Quotient.exact (hbij.injective (Quotient.sound h))

private theorem not_edgeConn_erase_of_isMaxForest [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {G : EdgeGraph V E} {F : Finset E} (hF : IsMaxForest G F)
    {f : E} (hfF : f ∈ F) :
    ¬ EdgeConn G (F.erase f) (G.ends f).fst (G.ends f).snd := by
  intro hc
  have h1 := edgeRank_insert G (F.erase f) f
  rw [insert_erase hfF] at h1
  simp only [hc, ↓reduceIte] at h1
  have hle := edgeRank_le_card G (F.erase f)
  have hlt : (F.erase f).card < F.card := card_erase_lt_of_mem hfF
  have hFeq : edgeRank G F = F.card := by rw [hF.left, hF.right]
  omega

private theorem exists_exchange_of_isMaxForest_insert [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : EdgeGraph V E} {F : Finset E} (hF : IsMaxForest G F)
    {e : E} (hnl : ¬ IsLoop G e) :
    ∃ f ∈ F, edgeRank G (insert e (F.erase f)) = edgeRank G F := by
  have huv_univ : EdgeConn G univ (G.ends e).fst (G.ends e).snd :=
    Relation.EqvGen.rel _ _ ⟨e, mem_univ e, Or.inl Prod.mk.eta.symm⟩
  have huv_F : EdgeConn G F (G.ends e).fst (G.ends e).snd := edgeConn_of_isMaxForest hF huv_univ
  -- Pick minimal `S ⊆ F` connecting `u` to `v`.
  have hex : ∃ S ∈ F.powerset, EdgeConn G S (G.ends e).fst (G.ends e).snd :=
    ⟨F, mem_powerset.mpr Subset.rfl, huv_F⟩
  obtain ⟨S, hSF_mem, hSmin⟩ :=
    Finset.exists_min_image (F.powerset.filter fun S => EdgeConn G S (G.ends e).fst (G.ends e).snd)
      Finset.card ⟨F, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, huv_F⟩⟩
  obtain ⟨hSF_pow, hSconn⟩ := mem_filter.mp hSF_mem
  have hSF : S ⊆ F := mem_powerset.mp hSF_pow
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, edgeConn_empty_iff] at hSconn
    exact hnl hSconn
  obtain ⟨f, hfS⟩ := hSne
  have hfF : f ∈ F := hSF hfS
  have hS_not : ¬ EdgeConn G (S.erase f) (G.ends e).fst (G.ends e).snd := by
    intro hc
    have hle := hSmin (S.erase f) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset f S).trans hSF), hc⟩)
    have hlt : (S.erase f).card < S.card := card_erase_lt_of_mem hfS
    omega
  have hf_not_conn := not_edgeConn_erase_of_isMaxForest hF hfF
  -- Since `S.erase f ⊆ F.erase f` and `S = insert f (S.erase f)` connects `u` and `v`,
  -- `(G.ends e)` are disconnected in `F.erase f`!
  have he_not_conn : ¬ EdgeConn G (F.erase f) (G.ends e).fst (G.ends e).snd := by
    intro hc
    have hins : EdgeConn G (insert f (S.erase f)) (G.ends e).fst (G.ends e).snd := by
      rwa [insert_erase hfS]
    rw [edgeConn_insert_iff] at hins
    rcases hins with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hS_not h0
    · have h1' := edgeConn_mono (erase_subset_erase f hSF) h1
      have h2' := edgeConn_mono (erase_subset_erase f hSF) h2
      exact hf_not_conn (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1')
        (Relation.EqvGen.trans _ _ _ hc (Relation.EqvGen.symm _ _ h2')))
    · have h1' := edgeConn_mono (erase_subset_erase f hSF) h1
      have h2' := edgeConn_mono (erase_subset_erase f hSF) h2
      exact hf_not_conn (Relation.EqvGen.trans _ _ _ h2'
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hc) h1'))
  refine ⟨f, hfF, ?_⟩
  rw [edgeRank_insert]
  simp only [he_not_conn, ↓reduceIte]
  have h1 := edgeRank_insert G (F.erase f) f
  rw [insert_erase hfF] at h1
  simp only [hf_not_conn, ↓reduceIte] at h1
  exact h1.symm

private theorem exists_cocircuit_exchange_of_not_isBridge [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : EdgeGraph V E} {F : Finset E} (hF : IsMaxForest G F)
    {e : E} (heF : e ∈ F) (hnb : ¬ IsBridge G e) :
    ∃ e' : E, e' ≠ e ∧ edgeRank G (F.erase e) < edgeRank G (insert e' (F.erase e)) := by
  have he_not_conn := not_edgeConn_erase_of_isMaxForest hF heF
  have huv_del : EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd := by_contra hnb
  -- A walk from `(G.ends e).fst` to `(G.ends e).snd` in `univ.erase e` must cross the
  -- `F.erase e` cut.
  have hcross : ∀ a b : V, EdgeConn G (univ.erase e) a b →
      ¬ EdgeConn G (F.erase e) a b →
      ∃ e' ∈ univ.erase e, ¬ EdgeConn G (F.erase e) (G.ends e').fst (G.ends e').snd := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      intro hnc
      rcases hxy with ⟨e', he', h1 | h2⟩
      · refine ⟨e', he', fun hc => hnc ?_⟩
        have hx : (G.ends e').fst = x := (Prod.ext_iff.mp h1).left
        have hy : (G.ends e').snd = y := (Prod.ext_iff.mp h1).right
        rwa [hx, hy] at hc
      · refine ⟨e', he', fun hc => hnc ?_⟩
        have hx : (G.ends e').fst = y := (Prod.ext_iff.mp h2).left
        have hy : (G.ends e').snd = x := (Prod.ext_iff.mp h2).right
        exact Relation.EqvGen.symm _ _ (by rwa [hx, hy] at hc)
    | refl _ => intro hnc; exact absurd (Relation.EqvGen.refl _) hnc
    | symm _ _ _ ih => intro hnc; exact ih (fun hc => hnc (Relation.EqvGen.symm _ _ hc))
    | trans x y z _ _ ih1 ih2 =>
      intro hnc
      by_cases hxy : EdgeConn G (F.erase e) x y
      · exact ih2 (fun hyz => hnc (Relation.EqvGen.trans _ _ _ hxy hyz))
      · exact ih1 hxy
  obtain ⟨e', he'mem, he'nc⟩ := hcross _ _ huv_del he_not_conn
  refine ⟨e', (mem_erase.mp he'mem).left, ?_⟩
  rw [edgeRank_insert]
  simp [he'nc]

end CrapoActivity

/-- **Crapo's (1969) spanning-forest activity theorem**: for any linear order on `E`,
`tuttePoly G = ∑ F ∈ univ.filter (IsMaxForest G), X ^ intActivity G F * Y ^ extActivity G F`. -/
theorem tuttePoly_eq_sum_activities [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
    (G : EdgeGraph V E) :
    tuttePoly G = ∑ F ∈ univ.filter (IsMaxForest G),
      MvPolynomial.X 0 ^ intActivity G F * MvPolynomial.X 1 ^ extActivity G F := by
  suffices ∀ n : ℕ, ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [LinearOrder F],
      Fintype.card F = n → ∀ (G : EdgeGraph W F),
      tuttePoly G = ∑ B ∈ univ.filter (IsMaxForest G),
        MvPolynomial.X 0 ^ intActivity G B * MvPolynomial.X 1 ^ extActivity G B from
    this (Fintype.card E) rfl G
  intro n
  induction n with
  | zero =>
    intro W F _ _ _ _ hcard G
    have : IsEmpty F := Fintype.card_eq_zero_iff.mp hcard
    rw [tuttePoly_of_isEmpty]
    have hfilt : (univ.filter (IsMaxForest G)) = {∅} := by
      ext A
      simp [eq_empty_of_isEmpty, IsMaxForest, edgeRank_empty]
    rw [hfilt, Finset.sum_singleton]
    simp [intActivity, extActivity]
  | succ n ih =>
    intro W F _ _ _ _ hcard G
    have hne : (univ : Finset F).Nonempty :=
      Finset.card_pos.mp (by rw [card_univ, hcard]; omega)
    let e : F := univ.max' hne
    have hmax : ∀ x : F, x ≤ e := fun x => le_max' univ x (mem_univ x)
    have hcard' : Fintype.card {e' : F // e' ≠ e} = n := by
      have := card_subtype_ne e; omega
    let _ : LinearOrder {e' : F // e' ≠ e} :=
      { (inferInstance : LinearOrder {e' : F // e' ≠ e}) with
        toDecidableEq := inferInstanceAs (DecidableEq {e' : F // e' ≠ e})
        compare_eq_compareOfLessAndEq := fun a b => by
          have h :=
            (inferInstance : LinearOrder {e' : F // e' ≠ e}).compare_eq_compareOfLessAndEq a b
          convert h }
    -- Helper: lift/unlift `Finset {e' // e' ≠ e}` to `Finset F` omitting `e`.
    have hlift_erase : ∀ (B : Finset {e' : F // e' ≠ e}) (x : {e' : F // e' ≠ e}),
        liftDelSet (B.erase x) = (liftDelSet B).erase x.val := fun B x => by
      ext y; simp only [liftDelSet, mem_map, mem_erase, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨z, ⟨hzx, hzB⟩, hzy⟩ => ⟨fun hy => hzx (Subtype.ext (hzy.trans hy)), z, hzB, hzy⟩,
        fun ⟨hyx, z, hzB, hzy⟩ => ⟨z,
          ⟨fun hz => hyx (hzy.symm.trans (congrArg Subtype.val hz)), hzB⟩, hzy⟩⟩
    have hlift_insert : ∀ (B : Finset {e' : F // e' ≠ e}) (x : {e' : F // e' ≠ e}),
        liftDelSet (insert x B) = insert x.val (liftDelSet B) := fun B x => by
      ext y; simp only [liftDelSet, mem_map, mem_insert, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨z, hz, hzy⟩ => hz.elim (fun h => Or.inl (hzy.symm.trans (congrArg Subtype.val h)))
        (fun h => Or.inr ⟨z, h, hzy⟩),
        fun h => h.elim (fun h => ⟨x, Or.inl rfl, h.symm⟩)
          (fun ⟨z, hz, hzy⟩ => ⟨z, Or.inr hz, hzy⟩)⟩
    have ih_del : tuttePoly (deleteEdge G e) =
        ∑ B ∈ univ.filter (IsMaxForest (deleteEdge G e)),
          MvPolynomial.X 0 ^ intActivity (deleteEdge G e) B *
            MvPolynomial.X 1 ^ extActivity (deleteEdge G e) B :=
      ih hcard' (deleteEdge G e)
    have ih_con : tuttePoly (contractEdge G e) =
        ∑ B ∈ univ.filter (IsMaxForest (contractEdge G e)),
          MvPolynomial.X 0 ^ intActivity (contractEdge G e) B *
            MvPolynomial.X 1 ^ extActivity (contractEdge G e) B :=
      ih hcard' (contractEdge G e)
    have hint_del : ∀ B : Finset {e' : F // e' ≠ e},
        intActivity (deleteEdge G e) B = intActivity G (liftDelSet B) := fun B => by
      unfold intActivity
      refine Finset.card_bij (fun (x : {e' : F // e' ≠ e}) _ => x.val)
        (fun x hx => by
          rw [mem_filter] at hx ⊢
          refine ⟨mem_liftDelSet_iff.mpr ⟨x, hx.left, rfl⟩, fun f hf => ?_⟩
          by_cases hfe : f = e
          · subst hfe; exact hmax x.val
          · exact hx.right ⟨f, hfe⟩ (by
              rw [edgeRank_deleteEdge, edgeRank_deleteEdge, hlift_insert, hlift_erase]
              exact hf))
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => by
          rw [mem_filter] at hy
          rcases mem_liftDelSet_iff.mp hy.left with ⟨x, hxB, rfl⟩
          refine ⟨x, mem_filter.mpr ⟨hxB, fun x' hx' => hy.right x'.val ?_⟩, rfl⟩
          rw [edgeRank_deleteEdge, edgeRank_deleteEdge, hlift_insert, hlift_erase] at hx'
          exact hx')
    by_cases hloop : IsLoop G e
    · have hruniv := (edgeRank_deleteEdge_univ_of_edgeConn G (edgeConn_of_isLoop hloop)).symm
      rw [tuttePoly_of_isLoop G hloop, ih_del, Finset.mul_sum]
      refine Finset.sum_bij (fun (B : Finset {e' : F // e' ≠ e}) _ => liftDelSet B)
        (fun B hB => by
          rw [mem_filter] at hB ⊢
          exact ⟨mem_univ _, by rw [← edgeRank_deleteEdge G e B, hB.right.left, hruniv],
            by rw [card_liftDelSet, hB.right.right, hruniv]⟩)
        (fun _ _ _ _ h => liftDelSet_injective h)
        (fun A hA => by
          rw [mem_filter] at hA
          have heA : e ∉ A := fun heA =>
            not_edgeConn_erase_of_isMaxForest hA.right heA (hloop ▸ Relation.EqvGen.refl _)
          let B : Finset {e' : F // e' ≠ e} := univ.filter fun y => y.val ∈ A
          have hlift : liftDelSet B = A := liftDelSet_filter_of_notMem heA
          exact ⟨B, mem_filter.mpr ⟨mem_univ _,
            by rw [edgeRank_deleteEdge, hlift, hA.right.left, hruniv],
            by rw [← card_liftDelSet, hlift, hA.right.right, hruniv]⟩, hlift⟩)
        (fun B hB => by
          have hext : extActivity G (liftDelSet B) = extActivity (deleteEdge G e) B + 1 := by
            unfold extActivity
            have he_ext : e ∈ (univ \ liftDelSet B).filter (fun x =>
                ∀ f ∈ liftDelSet B, edgeRank G (insert x ((liftDelSet B).erase f)) =
                  edgeRank G (liftDelSet B) → x ≤ f) := by
              rw [mem_filter, mem_sdiff]
              refine ⟨⟨mem_univ e, not_mem_liftDelSet B⟩, fun f hf heq => ?_⟩
              exfalso
              have hcl : EdgeConn G ((liftDelSet B).erase f) (G.ends e).fst (G.ends e).snd :=
                hloop ▸ Relation.EqvGen.refl _
              rw [edgeRank_insert] at heq
              simp only [hcl, ↓reduceIte] at heq
              have hB' := (mem_filter.mp hB).right
              have hle := edgeRank_le_card G ((liftDelSet B).erase f)
              have hlt : ((liftDelSet B).erase f).card < (liftDelSet B).card :=
                card_erase_lt_of_mem hf
              have hBeq : edgeRank G (liftDelSet B) = (liftDelSet B).card := by
                rw [← edgeRank_deleteEdge, card_liftDelSet, hB'.left, hB'.right]
              omega
            rw [← insert_erase he_ext, card_insert_of_notMem (notMem_erase _ _)]
            congr 1
            refine (Finset.card_bij (fun (x : {e' : F // e' ≠ e}) _ => x.val)
              (fun x hx => by
                rw [mem_filter, mem_sdiff] at hx
                rw [mem_erase, mem_filter, mem_sdiff]
                refine ⟨x.property, ⟨mem_univ _, fun hmem => hx.left.right (by
                    rcases mem_liftDelSet_iff.mp hmem with ⟨y, hy, hyx⟩
                    exact (Subtype.ext hyx) ▸ hy)⟩, fun f hf heq => ?_⟩
                rcases mem_liftDelSet_iff.mp hf with ⟨y, hyB, rfl⟩
                exact hx.right y hyB (by
                  rw [edgeRank_deleteEdge, edgeRank_deleteEdge, hlift_insert, hlift_erase]
                  exact heq))
              (fun _ _ _ _ h => Subtype.ext h)
              (fun y hy => by
                rw [mem_erase, mem_filter, mem_sdiff] at hy
                refine ⟨⟨y, hy.left⟩, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hmem =>
                  hy.right.left.right (mem_liftDelSet_iff.mpr ⟨⟨y, hy.left⟩, hmem, rfl⟩)⟩,
                  fun z hzB heq => ?_⟩, rfl⟩
                exact hy.right.right z.val (mem_liftDelSet_iff.mpr ⟨z, hzB, rfl⟩) (by
                  rw [edgeRank_deleteEdge, edgeRank_deleteEdge, hlift_insert, hlift_erase] at heq
                  exact heq))).symm
          rw [hint_del B, hext, pow_succ]; ring)
    · by_cases hbr : IsBridge G e
      · have hruniv := edgeRank_deleteEdge_univ_of_isBridge G hbr
        rw [tuttePoly_of_isBridge G hbr, ih_del, Finset.mul_sum]
        refine Finset.sum_bij (fun (B : Finset {e' : F // e' ≠ e}) _ => insert e (liftDelSet B))
          (fun B hB => by
            rw [mem_filter] at hB ⊢
            have hnot := not_edgeConn_liftDelSet_of_isBridge G hbr B
            refine ⟨mem_univ _, ?_, ?_⟩
            · rw [edgeRank_insert]; simp only [hnot, ↓reduceIte, ← edgeRank_deleteEdge G e B,
                hB.right.left, hruniv]
            · rw [card_insert_of_notMem (not_mem_liftDelSet B), card_liftDelSet,
                hB.right.right, hruniv])
          (fun _ _ _ _ h => insert_liftDelSet_injective h)
          (fun A hA => by
            rw [mem_filter] at hA
            have heA : e ∈ A := by
              by_contra heA
              have hsub : A ⊆ univ.erase e := fun x hx =>
                mem_erase.mpr ⟨fun h => heA (h ▸ hx), mem_univ x⟩
              have hle := edgeRank_mono G hsub
              rw [← liftDelSet_univ e, ← edgeRank_deleteEdge] at hle
              have := hA.right.left; omega
            let B : Finset {e' : F // e' ≠ e} := univ.filter fun y => y.val ∈ A
            have hlift : insert e (liftDelSet B) = A := insert_liftDelSet_filter_of_mem heA
            have hnot := not_edgeConn_liftDelSet_of_isBridge G hbr B
            refine ⟨B, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, hlift⟩
            · have hr := edgeRank_insert G (liftDelSet B) e
              rw [hlift, hA.right.left, hruniv] at hr
              simp only [hnot, ↓reduceIte, ← edgeRank_deleteEdge G e B] at hr
              omega
            · have hc := congrArg Finset.card hlift
              rw [card_insert_of_notMem (not_mem_liftDelSet B), card_liftDelSet,
                hA.right.right, hruniv] at hc
              omega)
          (fun B hB => by
            have hsub_all : ∀ S : Finset {e' : F // e' ≠ e},
                liftDelSet S ⊆ univ.erase e := fun S => by
              rw [← liftDelSet_univ e]; exact map_subset_map.mpr (subset_univ S)
            have hr_ins : ∀ S : Finset {e' : F // e' ≠ e},
                edgeRank G (insert e (liftDelSet S)) =
                  edgeRank (deleteEdge G e) S + 1 := fun S => by
              rw [edgeRank_insert]
              simp [not_edgeConn_liftDelSet_of_isBridge G hbr S, edgeRank_deleteEdge]
            have hint : intActivity G (insert e (liftDelSet B)) =
                intActivity (deleteEdge G e) B + 1 := by
              unfold intActivity
              have he_int : e ∈ (insert e (liftDelSet B)).filter (fun x =>
                  ∀ f : F, edgeRank G ((insert e (liftDelSet B)).erase x) <
                    edgeRank G (insert f ((insert e (liftDelSet B)).erase x)) → x ≤ f) := by
                rw [mem_filter]
                refine ⟨mem_insert_self e _, fun f hf => ?_⟩
                rw [erase_insert (not_mem_liftDelSet B)] at hf
                by_cases hfe : f = e
                · subst hfe; exact le_rfl
                · exfalso
                  have hf_in : f ∈ univ.erase e := mem_erase.mpr ⟨hfe, mem_univ f⟩
                  have hle1 : insert f (liftDelSet B) ⊆ univ.erase e :=
                    insert_subset hf_in (hsub_all B)
                  have hle2 := edgeRank_mono G hle1
                  rw [← liftDelSet_univ e, ← edgeRank_deleteEdge] at hle2
                  have hBeq := (mem_filter.mp hB).right.left
                  rw [edgeRank_deleteEdge] at hBeq
                  omega
              rw [← insert_erase he_int, card_insert_of_notMem (notMem_erase _ _)]
              congr 1
              refine (Finset.card_bij (fun (x : {e' : F // e' ≠ e}) _ => x.val)
                (fun x hx => by
                  rw [mem_filter] at hx
                  rw [mem_erase, mem_filter]
                  refine ⟨x.property, mem_insert_of_mem (mem_liftDelSet_iff.mpr ⟨x, hx.left, rfl⟩),
                    fun f hf => ?_⟩
                  by_cases hfe : f = e
                  · subst hfe; exact hmax x.val
                  · have her : (insert e (liftDelSet B)).erase x.val =
                        insert e (liftDelSet (B.erase x)) := by
                      rw [erase_insert_of_ne x.property.symm, hlift_erase]
                    rw [her] at hf
                    have hins : insert f (insert e (liftDelSet (B.erase x))) =
                        insert e (liftDelSet (insert ⟨f, hfe⟩ (B.erase x))) := by
                      rw [insert_comm, hlift_insert]
                    rw [hins, hr_ins, hr_ins] at hf
                    exact hx.right ⟨f, hfe⟩ (by omega))
                (fun _ _ _ _ h => Subtype.ext h)
                (fun y hy => by
                  rw [mem_erase, mem_filter] at hy
                  have hyB : y ∈ liftDelSet B := (mem_insert.mp hy.right.left).resolve_left hy.left
                  rcases mem_liftDelSet_iff.mp hyB with ⟨x, hxB, rfl⟩
                  refine ⟨x, mem_filter.mpr ⟨hxB, fun x' hx' => hy.right.right x'.val ?_⟩, rfl⟩
                  have her : (insert e (liftDelSet B)).erase x.val =
                      insert e (liftDelSet (B.erase x)) := by
                    rw [erase_insert_of_ne x.property.symm, hlift_erase]
                  have hins : insert x'.val (insert e (liftDelSet (B.erase x))) =
                      insert e (liftDelSet (insert x' (B.erase x))) := by
                    rw [insert_comm, hlift_insert]
                  rw [her, hins, hr_ins, hr_ins]
                  omega)).symm
            have hext : extActivity G (insert e (liftDelSet B)) =
                extActivity (deleteEdge G e) B := by
              unfold extActivity
              refine (Finset.card_bij (fun (x : {e' : F // e' ≠ e}) _ => x.val)
                (fun x hx => by
                  rw [mem_filter, mem_sdiff] at hx
                  rw [mem_filter, mem_sdiff]
                  refine ⟨⟨mem_univ _, fun hmem => by
                    rcases mem_insert.mp hmem with hxe | hmem'
                    · exact x.property hxe
                    · rcases mem_liftDelSet_iff.mp hmem' with ⟨y, hy, hyx⟩
                      exact hx.left.right ((Subtype.ext hyx) ▸ hy)⟩, fun f hf heq => ?_⟩
                  by_cases hfe : f = e
                  · subst hfe; exact hmax x.val
                  · have hfB : f ∈ liftDelSet B := (mem_insert.mp hf).resolve_left hfe
                    rcases mem_liftDelSet_iff.mp hfB with ⟨y, hyB, rfl⟩
                    have her : (insert e (liftDelSet B)).erase y.val =
                        insert e (liftDelSet (B.erase y)) := by
                      rw [erase_insert_of_ne y.property.symm, hlift_erase]
                    have hins : insert x.val (insert e (liftDelSet (B.erase y))) =
                        insert e (liftDelSet (insert x (B.erase y))) := by
                      rw [insert_comm, hlift_insert]
                    rw [her, hins, hr_ins, hr_ins] at heq
                    exact hx.right y hyB (by omega))
                (fun _ _ _ _ h => Subtype.ext h)
                (fun y hy => by
                  rw [mem_filter, mem_sdiff] at hy
                  have hye : y ≠ e := fun h => hy.left.right (h.symm ▸ mem_insert_self e _)
                  refine ⟨⟨y, hye⟩, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hmem =>
                    hy.left.right (mem_insert_of_mem
                      (mem_liftDelSet_iff.mpr ⟨⟨y, hye⟩, hmem, rfl⟩))⟩,
                    fun z hzB heq => ?_⟩, rfl⟩
                  exact hy.right z.val
                    (mem_insert_of_mem (mem_liftDelSet_iff.mpr ⟨z, hzB, rfl⟩)) (by
                    have her : (insert e (liftDelSet B)).erase z.val =
                        insert e (liftDelSet (B.erase z)) := by
                      rw [erase_insert_of_ne z.property.symm, hlift_erase]
                    have hins : insert y (insert e (liftDelSet (B.erase z))) =
                        insert e (liftDelSet (insert ⟨y, hye⟩ (B.erase z))) := by
                      rw [insert_comm, hlift_insert]
                    rw [her, hins, hr_ins, hr_ins, heq]))).symm
            rw [hint, hext, pow_succ]; ring)
      · -- Ordinary maximum edge `e = univ.max'`.
        have hord : IsOrdinary G e := ⟨hloop, hbr⟩
        have hr_del := edgeRank_deleteEdge_univ_of_edgeConn G (by_contra hbr)
        have hr_con := edgeRank_contractEdge_univ G hloop
        rw [tuttePoly_of_isOrdinary G hord, ih_del, ih_con]
        have hpart : univ.filter (IsMaxForest G) =
            (univ.filter fun A => IsMaxForest G A ∧ e ∉ A) ∪
            (univ.filter fun A => IsMaxForest G A ∧ e ∈ A) := by
          ext A; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
        have hdisj : Disjoint (univ.filter fun A => IsMaxForest G A ∧ e ∉ A)
            (univ.filter fun A => IsMaxForest G A ∧ e ∈ A) := by
          rw [Finset.disjoint_left]; intro A h1 h2
          exact (mem_filter.mp h1).right.right (mem_filter.mp h2).right.right
        rw [hpart, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_bij (fun (B : Finset {e' : F // e' ≠ e}) _ => liftDelSet B)
            (fun B hB => by
              rw [mem_filter] at hB ⊢
              exact ⟨mem_univ _, ⟨by rw [← edgeRank_deleteEdge G e B, hB.right.left, hr_del],
                by rw [card_liftDelSet, hB.right.right, hr_del]⟩, not_mem_liftDelSet B⟩)
            (fun _ _ _ _ h => liftDelSet_injective h)
            (fun A hA => by
              rw [mem_filter] at hA
              let B : Finset {e' : F // e' ≠ e} := univ.filter fun y => y.val ∈ A
              have hlift : liftDelSet B = A := liftDelSet_filter_of_notMem hA.right.right
              exact ⟨B, mem_filter.mpr ⟨mem_univ _,
                by rw [edgeRank_deleteEdge, hlift, hA.right.left.left, hr_del],
                by rw [← card_liftDelSet, hlift, hA.right.left.right, hr_del]⟩, hlift⟩)
            (fun B hB => by
              have hF_G : IsMaxForest G (liftDelSet B) := by
                rw [mem_filter] at hB
                exact ⟨by rw [← edgeRank_deleteEdge G e B, hB.right.left, hr_del],
                  by rw [card_liftDelSet, hB.right.right, hr_del]⟩
              have hext : extActivity (deleteEdge G e) B = extActivity G (liftDelSet B) := by
                unfold extActivity
                refine Finset.card_bij (fun (x : {e' : F // e' ≠ e}) _ => x.val)
                  (fun x hx => by
                    rw [mem_filter, mem_sdiff] at hx
                    rw [mem_filter, mem_sdiff]
                    refine ⟨⟨mem_univ _, fun hmem => hx.left.right (by
                        rcases mem_liftDelSet_iff.mp hmem with ⟨y, hy, hyx⟩
                        exact (Subtype.ext hyx) ▸ hy)⟩, fun f hf heq => ?_⟩
                    rcases mem_liftDelSet_iff.mp hf with ⟨y, hyB, rfl⟩
                    exact hx.right y hyB (by
                      rw [edgeRank_deleteEdge, edgeRank_deleteEdge, hlift_insert, hlift_erase]
                      exact heq))
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun y hy => by
                    rw [mem_filter, mem_sdiff] at hy
                    have hye : y ≠ e := by
                      rintro rfl
                      obtain ⟨f, hfB, hfeq⟩ := exists_exchange_of_isMaxForest_insert hF_G hloop
                      have hle : e ≤ f := hy.right f hfB hfeq
                      have hne : f ≠ e := fun h => not_mem_liftDelSet B (h ▸ hfB)
                      exact hne (le_antisymm (hmax f) hle)
                    refine ⟨⟨y, hye⟩, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hmem =>
                      hy.left.right (mem_liftDelSet_iff.mpr ⟨⟨y, hye⟩, hmem, rfl⟩)⟩,
                      fun z hzB heq => ?_⟩, rfl⟩
                    exact hy.right z.val (mem_liftDelSet_iff.mpr ⟨z, hzB, rfl⟩) (by
                      rw [edgeRank_deleteEdge, edgeRank_deleteEdge,
                        hlift_insert, hlift_erase] at heq
                      exact heq))
              rw [hint_del B, hext])
        · refine Finset.sum_bij (fun (B : Finset {e' : F // e' ≠ e}) _ => insert e (liftDelSet B))
            (fun B hB => by
              rw [mem_filter] at hB ⊢
              have hrB := edgeRank_contractEdge G hloop B
              have h1 := hB.right.left
              refine ⟨mem_univ _, ⟨by omega, ?_⟩, mem_insert_self e _⟩
              rw [card_insert_of_notMem (not_mem_liftDelSet B), card_liftDelSet, hB.right.right,
                hr_con])
            (fun _ _ _ _ h => insert_liftDelSet_injective h)
            (fun A hA => by
              rw [mem_filter] at hA
              let B : Finset {e' : F // e' ≠ e} := univ.filter fun y => y.val ∈ A
              have hlift : insert e (liftDelSet B) = A :=
                insert_liftDelSet_filter_of_mem hA.right.right
              have hrB := edgeRank_contractEdge G hloop B
              rw [hlift, hA.right.left.left] at hrB
              have hc := congrArg Finset.card hlift
              rw [card_insert_of_notMem (not_mem_liftDelSet B), card_liftDelSet,
                hA.right.left.right] at hc
              exact ⟨B, mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩, hlift⟩)
            (fun B hB => by
              have hF_G : IsMaxForest G (insert e (liftDelSet B)) := by
                rw [mem_filter] at hB
                have hrB := edgeRank_contractEdge G hloop B
                have h1 := hB.right.left
                refine ⟨by omega, ?_⟩
                rw [card_insert_of_notMem (not_mem_liftDelSet B), card_liftDelSet, hB.right.right,
                  hr_con]
              have hint : intActivity (contractEdge G e) B =
                  intActivity G (insert e (liftDelSet B)) := by
                unfold intActivity
                refine Finset.card_bij (fun (x : {e' : F // e' ≠ e}) _ => x.val)
                  (fun x hx => by
                    rw [mem_filter] at hx ⊢
                    refine ⟨mem_insert_of_mem (mem_liftDelSet_iff.mpr ⟨x, hx.left, rfl⟩),
                      fun f hf => ?_⟩
                    by_cases hfe : f = e
                    · subst hfe; exact hmax x.val
                    · have her : (insert e (liftDelSet B)).erase x.val =
                          insert e (liftDelSet (B.erase x)) := by
                        rw [erase_insert_of_ne x.property.symm, hlift_erase]
                      have hins : insert f (insert e (liftDelSet (B.erase x))) =
                          insert e (liftDelSet (insert ⟨f, hfe⟩ (B.erase x))) := by
                        rw [insert_comm, hlift_insert]
                      rw [her, hins, ← edgeRank_contractEdge G hloop,
                        ← edgeRank_contractEdge G hloop] at hf
                      exact hx.right ⟨f, hfe⟩ (by omega))
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun y hy => by
                    rw [mem_filter] at hy
                    have hye : y ≠ e := by
                      rintro rfl
                      obtain ⟨e', he'ne, he'gt⟩ :=
                        exists_cocircuit_exchange_of_not_isBridge hF_G (mem_insert_self e _) hbr
                      have hle : e ≤ e' := hy.right e' he'gt
                      exact he'ne (le_antisymm (hmax e') hle)
                    have hyB : y ∈ liftDelSet B := (mem_insert.mp hy.left).resolve_left hye
                    rcases mem_liftDelSet_iff.mp hyB with ⟨x, hxB, rfl⟩
                    refine ⟨x, mem_filter.mpr ⟨hxB, fun x' hx' => hy.right x'.val ?_⟩, rfl⟩
                    have her : (insert e (liftDelSet B)).erase x.val =
                        insert e (liftDelSet (B.erase x)) := by
                      rw [erase_insert_of_ne x.property.symm, hlift_erase]
                    have hins : insert x'.val (insert e (liftDelSet (B.erase x))) =
                        insert e (liftDelSet (insert x' (B.erase x))) := by
                      rw [insert_comm, hlift_insert]
                    rw [her, hins, ← edgeRank_contractEdge G hloop,
                      ← edgeRank_contractEdge G hloop]
                    omega)
              have hext : extActivity (contractEdge G e) B =
                  extActivity G (insert e (liftDelSet B)) := by
                unfold extActivity
                refine Finset.card_bij (fun (x : {e' : F // e' ≠ e}) _ => x.val)
                  (fun x hx => by
                    rw [mem_filter, mem_sdiff] at hx
                    rw [mem_filter, mem_sdiff]
                    refine ⟨⟨mem_univ _, fun hmem => by
                      rcases mem_insert.mp hmem with hxe | hmem'
                      · exact x.property hxe
                      · rcases mem_liftDelSet_iff.mp hmem' with ⟨y, hy, hyx⟩
                        exact hx.left.right ((Subtype.ext hyx) ▸ hy)⟩, fun f hf heq => ?_⟩
                    by_cases hfe : f = e
                    · subst hfe; exact hmax x.val
                    · have hfB : f ∈ liftDelSet B := (mem_insert.mp hf).resolve_left hfe
                      rcases mem_liftDelSet_iff.mp hfB with ⟨y, hyB, rfl⟩
                      have her : (insert e (liftDelSet B)).erase y.val =
                          insert e (liftDelSet (B.erase y)) := by
                        rw [erase_insert_of_ne y.property.symm, hlift_erase]
                      have hins : insert x.val (insert e (liftDelSet (B.erase y))) =
                          insert e (liftDelSet (insert x (B.erase y))) := by
                        rw [insert_comm, hlift_insert]
                      rw [her, hins, ← edgeRank_contractEdge G hloop,
                        ← edgeRank_contractEdge G hloop] at heq
                      exact hx.right y hyB (by omega))
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun y hy => by
                    rw [mem_filter, mem_sdiff] at hy
                    have hye : y ≠ e := fun h => hy.left.right (h.symm ▸ mem_insert_self e _)
                    refine ⟨⟨y, hye⟩, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hmem =>
                      hy.left.right (mem_insert_of_mem
                        (mem_liftDelSet_iff.mpr ⟨⟨y, hye⟩, hmem, rfl⟩))⟩,
                      fun z hzB heq => ?_⟩, rfl⟩
                    exact hy.right z.val (mem_insert_of_mem
                        (mem_liftDelSet_iff.mpr ⟨z, hzB, rfl⟩)) (by
                      have her : (insert e (liftDelSet B)).erase z.val =
                          insert e (liftDelSet (B.erase z)) := by
                        rw [erase_insert_of_ne z.property.symm, hlift_erase]
                      have hins : insert y (insert e (liftDelSet (B.erase z))) =
                          insert e (liftDelSet (insert ⟨y, hye⟩ (B.erase z))) := by
                        rw [insert_comm, hlift_insert]
                      rw [her, hins, ← edgeRank_contractEdge G hloop,
                        ← edgeRank_contractEdge G hloop, heq]))
              rw [hint, hext])

/-- Crapo's beta invariant `β(G) = [X] T_G(X, Y)`. -/
@[expose] noncomputable def betaInvariant [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) : ℤ :=
  (tuttePoly G).coeff (Finsupp.single 0 1)

private theorem coeff_zero_tuttePoly_eq_zero [Fintype V] [DecidableEq V] [Fintype E]
    [Nonempty E] (G : EdgeGraph V E) :
    (tuttePoly G).coeff 0 = 0 := by
  classical
  have h0 := eval_tuttePoly_zero_zero G
  have heval0 : MvPolynomial.eval ![0, 0] (tuttePoly G) = (tuttePoly G).coeff 0 := by
    rw [MvPolynomial.eval_eq']
    rw [Finset.sum_eq_single 0]
    · simp
    · intro d _ hd
      have hex : ∃ i : Fin 2, d i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hd (Finsupp.ext fun i => hall i)
      obtain ⟨i, hi⟩ := hex
      have hprod : ∏ j : Fin 2, (![(0 : ℤ), 0] j) ^ d j = 0 := by
        refine Finset.prod_eq_zero (mem_univ i) ?_
        fin_cases i
        · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
            Matrix.cons_val_zero, pow_eq_zero_iff', ne_eq, true_and]
          exact hi
        · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_eq_zero_iff', ne_eq, true_and]
          exact hi
      rw [hprod, mul_zero]
    · intro hnot
      simp only [MvPolynomial.mem_support_iff, ne_eq, Decidable.not_not] at hnot
      simp [hnot]
  omega

private theorem betaInvariant_duality_aux :
    ∀ n : ℕ, 2 ≤ n →
      ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F],
      Fintype.card F = n → ∀ (G : EdgeGraph W F),
      (tuttePoly G).coeff (Finsupp.single 0 1) = (tuttePoly G).coeff (Finsupp.single 1 1) := by
  classical
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    intro W F _ _ _ hcard G
    classical
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card F)
    have hcard' : Fintype.card {e' : F // e' ≠ e} = n := by
      have := card_subtype_ne e; omega
    have : Nonempty {e' : F // e' ≠ e} := Fintype.card_pos_iff.mp (by omega)
    by_cases hloop : IsLoop G e
    · rw [tuttePoly_of_isLoop G hloop]
      have hL : (MvPolynomial.X 1 * tuttePoly (deleteEdge G e)).coeff (Finsupp.single 0 1) = 0 := by
        have h := coeff_X_one_mul_single (tuttePoly (deleteEdge G e)) 1 0
        simpa using h
      have hR : (MvPolynomial.X 1 * tuttePoly (deleteEdge G e)).coeff (Finsupp.single 1 1) =
          (tuttePoly (deleteEdge G e)).coeff 0 := by
        have h := coeff_X_one_mul_single (tuttePoly (deleteEdge G e)) 0 1
        simpa using h
      rw [hL, hR, coeff_zero_tuttePoly_eq_zero]
    · by_cases hbr : IsBridge G e
      · rw [tuttePoly_of_isBridge G hbr]
        have hL : (MvPolynomial.X 0 * tuttePoly (deleteEdge G e)).coeff (Finsupp.single 0 1) =
            (tuttePoly (deleteEdge G e)).coeff 0 := by
          have h := coeff_X_zero_mul_single (tuttePoly (deleteEdge G e)) 1 0
          simpa using h
        have hR : (MvPolynomial.X 0 * tuttePoly (deleteEdge G e)).coeff (Finsupp.single 1 1) =
            0 := by
          have h := coeff_X_zero_mul_single (tuttePoly (deleteEdge G e)) 0 1
          simpa using h
        rw [hL, hR, coeff_zero_tuttePoly_eq_zero]
      · rw [tuttePoly_of_isOrdinary G ⟨hloop, hbr⟩, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, Finsupp.add_apply]
        by_cases hn2 : 2 ≤ n
        · rw [ih hn2 hcard' (deleteEdge G e), ih hn2 hcard' (contractEdge G e)]
        · have hn1 : n = 1 := by omega
          obtain ⟨f⟩ := (inferInstance : Nonempty {e' : F // e' ≠ e})
          have hsub_empty : IsEmpty {x : {e' : F // e' ≠ e} // x ≠ f} :=
            Fintype.card_eq_zero_iff.mp (by have := card_subtype_ne f; omega)
          have her_eq : univ.erase e = ({f.val} : Finset F) := by
            rw [← liftDelSet_univ e]
            have huniv_f : (univ : Finset {e' : F // e' ≠ e}) = {f} := by
              ext x; simp only [mem_univ, mem_singleton, true_iff]
              by_contra hne
              exact hsub_empty.false ⟨x, hne⟩
            rw [huniv_f]; simp [liftDelSet]
          have hconn_e : EdgeConn G {f.val} (G.ends e).fst (G.ends e).snd := by
            rw [← her_eq]; exact by_contra hbr
          have hf_del_br : IsBridge (deleteEdge G e) f := by
            have hnl_f : ¬ IsLoop G f.val := by
              intro hlf
              have : EdgeConn G ∅ (G.ends e).fst (G.ends e).snd := by
                have h := (edgeConn_insert_iff G ∅ f.val (G.ends e).fst (G.ends e).snd).mp
                  (by simpa using hconn_e)
                rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact h
                · exact Relation.EqvGen.trans _ _ _ h1 (hlf ▸ h2)
                · exact Relation.EqvGen.trans _ _ _ h1 (hlf.symm ▸ h2)
              rw [edgeConn_empty_iff] at this
              exact hloop this
            have her_f : (univ.erase f : Finset {e' : F // e' ≠ e}) = ∅ := by
              ext x; simp only [mem_erase, mem_univ, and_true, notMem_empty, iff_false]
              intro hne; exact hsub_empty.false ⟨x, hne⟩
            intro hc
            rw [her_f, edgeConn_deleteEdge_iff] at hc
            have hemp : liftDelSet (∅ : Finset {e' : F // e' ≠ e}) = ∅ := rfl
            rw [hemp, edgeConn_empty_iff] at hc
            exact hnl_f hc
          have hf_con_loop : IsLoop (contractEdge G e) f := by
            have h1 := (edgeConn_insert_iff G ∅ f.val (G.ends e).fst (G.ends e).snd).mp
              (by simpa using hconn_e)
            simp only [edgeConn_empty_iff] at h1
            unfold IsLoop contractEdge
            dsimp only
            apply Quotient.sound
            rcases h1 with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact absurd h0 hloop
            · exact Relation.EqvGen.rel _ _ ⟨e, mem_singleton_self e,
                Or.inl (Prod.ext h1 h2.symm)⟩
            · exact Relation.EqvGen.rel _ _ ⟨e, mem_singleton_self e,
                Or.inr (Prod.ext h1 h2.symm)⟩
          have hTdel : tuttePoly (deleteEdge G e) = MvPolynomial.X 0 := by
            rw [tuttePoly_of_isBridge (deleteEdge G e) hf_del_br,
              tuttePoly_of_isEmpty (deleteEdge (deleteEdge G e) f), mul_one]
          have hTcon : tuttePoly (contractEdge G e) = MvPolynomial.X 1 := by
            rw [tuttePoly_of_isLoop (contractEdge G e) hf_con_loop,
              tuttePoly_of_isEmpty (deleteEdge (contractEdge G e) f), mul_one]
          have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h => by
            have := DFunLike.congr_fun h 0; simp at this
          rw [hTdel, hTcon]
          simp [MvPolynomial.coeff_X, hne01, hne01.symm]

/-- **Crapo's (1967) beta-invariant nonnegativity, duality, and vanishing on loops/bridges**:
`β(G) ≥ 0`, `β(G) = [Y] T_G` for `|E| ≥ 2`, `β(G) = 0` in the presence of a loop, and `β(G) = 0`
in the presence of a bridge when `|E| ≥ 2`. -/
theorem betaInvariant_nonneg_and_duality [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) :
    0 ≤ betaInvariant G ∧
      (2 ≤ Fintype.card E →
        betaInvariant G = (tuttePoly G).coeff (Finsupp.single 1 1)) ∧
      ((∃ e : E, IsLoop G e) → betaInvariant G = 0) ∧
      (2 ≤ Fintype.card E → (∃ e : E, IsBridge G e) → betaInvariant G = 0) := by
  refine ⟨coeff_tuttePoly_nonneg G _, fun h2 => betaInvariant_duality_aux _ h2 rfl G, ?_, ?_⟩
  · rintro ⟨e, he⟩
    unfold betaInvariant
    rw [tuttePoly_of_isLoop G he]
    have h := coeff_X_one_mul_single (tuttePoly (deleteEdge G e)) 1 0
    simpa using h
  · rintro h2 ⟨e, he⟩
    have : Nonempty {e' : E // e' ≠ e} :=
      Fintype.card_pos_iff.mp (by have := card_subtype_ne e; omega)
    unfold betaInvariant
    rw [tuttePoly_of_isBridge G he]
    have h := coeff_X_zero_mul_single (tuttePoly (deleteEdge G e)) 1 0
    simpa [coeff_zero_tuttePoly_eq_zero] using h

/-! ### Part II: Chromatic Polynomial, Whitney NBC, Tutte Flows, & Stanley Reciprocity -/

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

private theorem poly_eval_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℤ) (z : ℤ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

/-- Evaluation of `chromPoly G` at natural `k` counts proper `k`-colorings, and at every `z : ℤ`
equals `(-1) ^ r(G) * z ^ c(G) * T_G(1 - z, 0)`. -/
theorem eval_chromPoly_nat_and_tutte [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (k : ℕ) (z : ℤ) :
    (chromPoly G).eval (k : ℤ) = ((univ.filter (IsProperEdgeColoring G (k := k))).card : ℤ) ∧
      (chromPoly G).eval z = (-1 : ℤ) ^ edgeRank G univ * z ^ compCount G univ *
        MvPolynomial.eval ![1 - z, 0] (tuttePoly G) := by
  constructor
  · have hprod_ind (c : V → Fin k) :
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
    have hcard_const (A : Finset E) :
        ((univ.filter fun c : V → Fin k => ∀ e ∈ A, c (G.ends e).fst = c (G.ends e).snd).card : ℤ) =
          (k : ℤ) ^ compCount G A := by
      have hconst_conn (c : V → Fin k)
          (hc : ∀ e ∈ A, c (G.ends e).fst = c (G.ends e).snd) :
          ∀ u v : V, EdgeConn G A u v → c u = c v := by
        intro u v huv
        induction huv with
        | rel a b hab =>
          rcases hab with ⟨e, he, h1 | h2⟩
          · have ha : (G.ends e).fst = a := (Prod.ext_iff.mp h1).left
            have hb : (G.ends e).snd = b := (Prod.ext_iff.mp h1).right
            rw [← ha, ← hb]; exact hc e he
          · have ha : (G.ends e).fst = b := (Prod.ext_iff.mp h2).left
            have hb : (G.ends e).snd = a := (Prod.ext_iff.mp h2).right
            rw [← ha, ← hb]; exact (hc e he).symm
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      let eqv : {c : V → Fin k // ∀ e ∈ A, c (G.ends e).fst = c (G.ends e).snd} ≃
          (Quotient (connSetoid G A) → Fin k) :=
        { toFun := fun s => Quotient.lift s.val (hconst_conn s.val s.property)
          invFun := fun f => ⟨fun v => f (Quotient.mk _ v), fun e he =>
            congrArg f (Quotient.sound (Relation.EqvGen.rel _ _
              ⟨e, he, Or.inl Prod.mk.eta.symm⟩))⟩
          left_inv := fun ⟨c, _⟩ => Subtype.ext rfl
          right_inv := fun f => funext fun q => Quotient.inductionOn q fun _ => rfl }
      have hc : (univ.filter fun c : V → Fin k =>
            ∀ e ∈ A, c (G.ends e).fst = c (G.ends e).snd).card = k ^ compCount G A := by
        rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_fin]
        rfl
      exact_mod_cast hc
    calc (chromPoly G).eval (k : ℤ)
        = ∑ A : Finset E, (-1 : ℤ) ^ A.card * (k : ℤ) ^ compCount G A := by
            unfold chromPoly
            rw [poly_eval_finset_sum]
            refine Finset.sum_congr rfl fun A _ => by simp
      _ = ∑ A : Finset E, (-1 : ℤ) ^ A.card *
            ((univ.filter fun c : V → Fin k =>
              ∀ e ∈ A, c (G.ends e).fst = c (G.ends e).snd).card : ℤ) :=
            Finset.sum_congr rfl fun A _ => by rw [hcard_const A]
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
            have hcomm :
                ∏ e : E, ((1 : ℤ) + if c (G.ends e).fst = c (G.ends e).snd then -1 else 0) =
                  ∏ e : E, ((if c (G.ends e).fst = c (G.ends e).snd then (-1 : ℤ) else 0) + 1) :=
              Finset.prod_congr rfl fun e _ => add_comm _ _
            rw [hcomm, Finset.prod_add]
            have hpow : (univ : Finset E).powerset = univ := by ext A; simp
            rw [hpow]
            refine Finset.sum_congr rfl fun A _ => by simp
      _ = ∑ c : V → Fin k, (if IsProperEdgeColoring G c then (1 : ℤ) else 0) :=
            Finset.sum_congr rfl fun c _ => (hprod_ind c).symm
      _ = ((univ.filter (IsProperEdgeColoring G (k := k))).card : ℤ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  · unfold chromPoly tuttePoly
    rw [poly_eval_finset_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_X, map_mul, map_pow, map_sub, MvPolynomial.eval_X, map_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub]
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
        unfold edgeNullity; omega
      rw [hexp, pow_add, pow_mul]
      have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
      rw [hsq, one_pow, one_mul]
    calc (-1 : ℤ) ^ A.card * z ^ compCount G A
        = ((-1 : ℤ) ^ edgeRank G univ * (-1 : ℤ) ^ (edgeRank G univ - edgeRank G A) *
            (-1 : ℤ) ^ edgeNullity G A) *
            (z ^ compCount G univ * z ^ (edgeRank G univ - edgeRank G A)) := by
          rw [hsign_eq, ← pow_add, hcomp_eq]
      _ = (-1 : ℤ) ^ edgeRank G univ * z ^ compCount G univ *
            ((-1 : ℤ) ^ (edgeRank G univ - edgeRank G A) * z ^ (edgeRank G univ - edgeRank G A) *
              (-1 : ℤ) ^ edgeNullity G A) := by ring

/-- A graphic circuit is a minimal dependent edge subset. -/
@[expose] def IsCircuit [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (C : Finset E) : Prop :=
  ¬ IsEdgeForest G C ∧ ∀ e ∈ C, IsEdgeForest G (C.erase e)

/-- An edge subset `A` contains no broken circuit with respect to a linear order on `E`. -/
@[expose] def IsNBC [Fintype V] [DecidableEq V] [LinearOrder E]
    (G : EdgeGraph V E) (A : Finset E) : Prop :=
  ∀ C : Finset E, IsCircuit G C → ∀ hC : C.Nonempty, ¬ (C.erase (C.min' hC) ⊆ A)

instance instDecidableIsNBC [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
    (G : EdgeGraph V E) (A : Finset E) : Decidable (IsNBC G A) := by
  letI : ∀ C : Finset E, Decidable (IsCircuit G C) := fun C =>
    inferInstanceAs (Decidable (¬ IsEdgeForest G C ∧ ∀ e ∈ C, IsEdgeForest G (C.erase e)))
  exact Fintype.decidableForallFintype

/-- Number of no-broken-circuit subsets of `G` of exact cardinality `j`. -/
@[expose] def nbcCount [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
    (G : EdgeGraph V E) (j : ℕ) : ℕ :=
  (univ.filter fun A : Finset E => IsNBC G A ∧ A.card = j).card

section WhitneyNBC

private theorem edgeConn_of_isCircuit_erase [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {C : Finset E} (hC : IsCircuit G C) {e : E} (he : e ∈ C) :
    EdgeConn G (C.erase e) (G.ends e).fst (G.ends e).snd := by
  by_contra hnot
  have h1 := edgeRank_insert G (C.erase e) e
  rw [insert_erase he] at h1
  simp only [hnot, ↓reduceIte] at h1
  have hfor := hC.right e he
  unfold IsEdgeForest at hfor
  have hcard : (C.erase e).card + 1 = C.card := by
    have := card_erase_add_one he; omega
  exact hC.left (by unfold IsEdgeForest; omega)

private theorem isEdgeForest_of_isNBC [Fintype V] [DecidableEq V] [LinearOrder E]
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

end WhitneyNBC

/-- **Whitney's (1932) no-broken-circuit theorem**: the coefficients of `chromPoly G` count
no-broken-circuit subsets of each cardinality `j ≤ edgeRank G univ`. -/
theorem chromPoly_eq_sum_nbcCount [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
    (G : EdgeGraph V E) :
    chromPoly G = ∑ j ∈ range (edgeRank G univ + 1),
      (-1 : Polynomial ℤ) ^ j * Polynomial.C (nbcCount G j : ℤ) *
        Polynomial.X ^ (Fintype.card V - j) := by
  classical
  -- Split `chromPoly G` into NBC subsets and non-NBC subsets.
  unfold chromPoly
  have hpart : (univ : Finset (Finset E)) =
      univ.filter (IsNBC G) ∪ univ.filter (fun A => ¬ IsNBC G A) := by
    ext A; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]; exact em _
  have hdisj : Disjoint (univ.filter (IsNBC G)) (univ.filter fun A => ¬ IsNBC G A) := by
    rw [Finset.disjoint_left]; intro A h1 h2
    exact (mem_filter.mp h2).right (mem_filter.mp h1).right
  rw [hpart, Finset.sum_union hdisj]
  -- Blass–Sagan largest-`min'` sign-reversing involution kills all non-NBC subsets.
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
  let toggle (e : E) (A : Finset E) : Finset E := if e ∈ A then A.erase e else insert e A
  have htoggle_toggle (e : E) (A : Finset E) : toggle e (toggle e A) = A := by
    dsimp only [toggle]
    split_ifs with h1 h2 h3
    · exact absurd h2 (notMem_erase e A)
    · exact insert_erase h1
    · exact erase_insert h1
    · exact absurd (mem_insert_self e A) h3
  have hsub_toggle_iff (e : E) (A S : Finset E) (heS : e ∉ S) : S ⊆ toggle e A ↔ S ⊆ A := by
    dsimp only [toggle]
    split_ifs with h1
    · exact ⟨fun h => h.trans (erase_subset e A),
        fun h x hx => mem_erase.mpr ⟨fun hxe => heS (hxe ▸ hx), h hx⟩⟩
    · exact ⟨fun h x hx => (mem_insert.mp (h hx)).resolve_left (fun hxe => heS (hxe ▸ hx)),
        fun h => h.trans (subset_insert e A)⟩
  let τ (A : Finset E) : Finset E :=
    if h : (bcMins A).Nonempty then toggle ((bcMins A).max' h) A else A
  have hτ_props (A : Finset E) (hA : ¬ IsNBC G A) :
      ¬ IsNBC G (τ A) ∧ τ (τ A) = A ∧
        (-1 : Polynomial ℤ) ^ (τ A).card * Polynomial.X ^ compCount G (τ A) =
          -((-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ compCount G A) := by
    have hne : (bcMins A).Nonempty := (hbc_nonempty A).mp hA
    let e₀ := (bcMins A).max' hne
    have hτA : τ A = toggle e₀ A := by simp only [τ, hne, ↓reduceDIte, e₀]
    have he₀_mem : e₀ ∈ bcMins A := max'_mem _ hne
    obtain ⟨C₀, hC₀_circ, hC₀_ne, hC₀_min, hC₀_sub⟩ := (mem_filter.mp he₀_mem).right
    have he₀_in_τ : e₀ ∈ bcMins (τ A) := by
      rw [hτA]
      refine mem_filter.mpr ⟨mem_univ _, C₀, hC₀_circ, hC₀_ne, hC₀_min, ?_⟩
      exact (hsub_toggle_iff e₀ A (C₀.erase e₀) (notMem_erase e₀ C₀)).mpr hC₀_sub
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
        rw [hτA, hsub_toggle_iff e₀ A (C₁.erase e₁) he₀_not_C₁] at hC₁_sub
        have he₁_A : e₁ ∈ bcMins A :=
          mem_filter.mpr ⟨mem_univ _, C₁, hC₁_circ, hC₁_ne, hC₁_min, hC₁_sub⟩
        exact not_lt_of_ge (le_max' (bcMins A) e₁ he₁_A) hlt
      · exact le_max' (bcMins (τ A)) e₀ he₀_in_τ
    have hinv : τ (τ A) = A := by
      calc τ (τ A) = toggle ((bcMins (τ A)).max' hne') (τ A) := by
              simp only [τ, hne', ↓reduceDIte]
        _ = toggle e₀ (toggle e₀ A) := by rw [hmax', hτA]
        _ = A := htoggle_toggle e₀ A
    have hconn_e₀ : EdgeConn G (C₀.erase e₀) (G.ends e₀).fst (G.ends e₀).snd :=
      edgeConn_of_isCircuit_erase hC₀_circ (hC₀_min ▸ min'_mem C₀ hC₀_ne)
    have hcomp : compCount G (τ A) = compCount G A := by
      rw [hτA]
      dsimp only [toggle]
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
      dsimp only [toggle]
      split_ifs with hin
      · have hcard := card_erase_add_one hin
        rw [← hcard, pow_succ]; ring
      · rw [card_insert_of_notMem hin, pow_succ]; ring
    refine ⟨(hbc_nonempty (τ A)).mpr hne', hinv, ?_⟩
    rw [hcomp, hsign]; ring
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
              (fun A hA => mem_filter.mpr ⟨mem_univ _, (hτ_props A (mem_filter.mp hA).right).left⟩)
              (fun A₁ hA₁ A₂ hA₂ h => by
                have h1 := (hτ_props A₁ (mem_filter.mp hA₁).right).right.left
                have h2 := (hτ_props A₂ (mem_filter.mp hA₂).right).right.left
                rw [← h1, ← h2, h])
              (fun A hA => ⟨τ A, mem_filter.mpr ⟨mem_univ _,
                (hτ_props A (mem_filter.mp hA).right).left⟩,
                (hτ_props A (mem_filter.mp hA).right).right.left⟩)
              (fun _ _ => rfl)).symm
        _ = ∑ A ∈ univ.filter (fun A : Finset E => ¬ IsNBC G A),
            -((-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ compCount G A) :=
            Finset.sum_congr rfl fun A hA => (hτ_props A (mem_filter.mp hA).right).right.right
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
      norm_num at hc
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  rw [hnon_nbc_zero, add_zero]
  -- Group NBC subsets (all of which are forests!) by cardinality `j ≤ edgeRank G univ`.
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
    ext A; simp
  rw [hfilt]
  have hterm : ∀ A ∈ univ.filter (fun A : Finset E => IsNBC G A ∧ A.card = j),
      (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ compCount G A =
        (-1 : Polynomial ℤ) ^ j * Polynomial.X ^ (Fintype.card V - j) := by
    intro A hA
    obtain ⟨hnbc, hcard⟩ := (mem_filter.mp hA).right
    have hfor : IsEdgeForest G A := isEdgeForest_of_isNBC hnbc
    have hle := compCount_le_card G A
    have hcomp : compCount G A = Fintype.card V - j := by
      unfold IsEdgeForest edgeRank at hfor; omega
    rw [hcard, hcomp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, nbcCount]
  rw [map_natCast]
  ring

/-- Nowhere-zero `H`-flow on `G` with Kirchhoff conservation at every vertex. -/
@[expose] def IsNowhereZeroFlow [DecidableEq V] [Fintype E] [AddCommGroup H]
    (G : EdgeGraph V E) (f : E → H) : Prop :=
  (∀ v : V, ∑ e ∈ univ.filter (fun e => (G.ends e).fst = v), f e =
    ∑ e ∈ univ.filter (fun e => (G.ends e).snd = v), f e) ∧
    ∀ e : E, f e ≠ 0

instance instDecidableIsNowhereZeroFlow [Fintype V] [DecidableEq V] [Fintype E]
    [AddCommGroup H] [DecidableEq H] (G : EdgeGraph V E) (f : E → H) :
    Decidable (IsNowhereZeroFlow G f) :=
  inferInstanceAs (Decidable
    ((∀ v : V, ∑ e ∈ univ.filter (fun e => (G.ends e).fst = v), f e =
      ∑ e ∈ univ.filter (fun e => (G.ends e).snd = v), f e) ∧
      ∀ e : E, f e ≠ 0))

section TutteFlows

private def flowEnd [DecidableEq V] [Fintype E] [AddCommGroup H]
    (endFn : V × V → V) (G : EdgeGraph V E) (f : E → H) (v : V) : H :=
  ∑ e ∈ univ.filter (fun e => endFn (G.ends e) = v), f e

private def flowOut [DecidableEq V] [Fintype E] [AddCommGroup H]
    (G : EdgeGraph V E) (f : E → H) (v : V) : H :=
  flowEnd Prod.fst G f v

private def flowIn [DecidableEq V] [Fintype E] [AddCommGroup H]
    (G : EdgeGraph V E) (f : E → H) (v : V) : H :=
  flowEnd Prod.snd G f v

private theorem sum_flowEnd [DecidableEq V] [Fintype E] [AddCommGroup H]
    (endFn : V × V → V) (G : EdgeGraph V E) (f : E → H) (S : Finset V) :
    ∑ v ∈ S, flowEnd endFn G f v =
      ∑ e ∈ univ.filter (fun e => endFn (G.ends e) ∈ S), f e := by
  unfold flowEnd
  have hfib := Finset.sum_fiberwise_of_maps_to (s := univ.filter fun e => endFn (G.ends e) ∈ S)
    (t := S) (g := fun e => endFn (G.ends e)) (f := f) (fun e he => (mem_filter.mp he).right)
  rw [← hfib]
  refine Finset.sum_congr rfl fun v hv => ?_
  congr 1; ext e
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ hv, h⟩, fun h => h.right⟩

private theorem flowEnd_deleteEdge_split [DecidableEq V] [Fintype E] [DecidableEq E]
    [AddCommGroup H] (endFn : V × V → V) (G : EdgeGraph V E) (e : E) (f : E → H) (v : V) :
    flowEnd endFn G f v = (if endFn (G.ends e) = v then f e else 0) +
      flowEnd endFn (deleteEdge G e) (fun e' => f e'.val) v := by
  unfold flowEnd
  have h1 : univ.filter (fun x : E => endFn (G.ends x) = v) =
      (if endFn (G.ends e) = v then {e} else ∅) ∪
      (univ.filter (fun x : {e' : E // e' ≠ e} => endFn ((deleteEdge G e).ends x) = v)).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext x
    split_ifs with h
    · simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, mem_map,
        Function.Embedding.coeFn_mk]
      dsimp only [deleteEdge]
      exact ⟨fun hx => if hxe : x = e then Or.inl hxe else Or.inr ⟨⟨x, hxe⟩, hx, rfl⟩,
        fun hx => hx.elim (fun hxe => hxe ▸ h) (fun ⟨y, hy, hyx⟩ => hyx ▸ hy)⟩
    · simp only [mem_filter, mem_univ, true_and, empty_union, mem_map,
        Function.Embedding.coeFn_mk]
      dsimp only [deleteEdge]
      exact ⟨fun hx => ⟨⟨x, fun hxe => h (hxe ▸ hx)⟩, hx, rfl⟩,
        fun ⟨y, hy, hyx⟩ => hyx ▸ hy⟩
  have hdisj : Disjoint (if endFn (G.ends e) = v then ({e} : Finset E) else ∅)
      ((univ.filter (fun x : {e' : E // e' ≠ e} => endFn ((deleteEdge G e).ends x) = v)).map
        ⟨Subtype.val, Subtype.val_injective⟩) := by
    split_ifs
    · rw [Finset.disjoint_singleton_left, mem_map]
      rintro ⟨y, _, hy⟩; exact y.property hy
    · simp
  rw [h1, Finset.sum_union hdisj, Finset.sum_map]
  split_ifs <;> simp

private theorem flowEnd_contractEdge_other [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [AddCommGroup H] (endFn : ∀ {W : Type u}, W × W → W)
    (hend_map : ∀ {W₁ W₂ : Type u} (φ : W₁ → W₂) (p : W₁ × W₁),
      endFn (φ p.fst, φ p.snd) = φ (endFn p))
    (G : EdgeGraph V E) {e : E} (f' : {e' : E // e' ≠ e} → H)
    {w : V} (hwu : w ≠ (G.ends e).fst) (hwv : w ≠ (G.ends e).snd) :
    flowEnd endFn (contractEdge G e) f' (Quotient.mk _ w) =
      flowEnd endFn (deleteEdge G e) f' w := by
  unfold flowEnd
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_univ, true_and]
  dsimp only [contractEdge, deleteEdge]
  rw [hend_map]
  constructor
  · intro h
    rcases (edgeConn_singleton_iff G e _ _).mp (Quotient.exact h) with h0 | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h0
    · exact absurd h2 hwv
    · exact absurd h2 hwu
  · intro h; rw [h]

private theorem flowEnd_contractEdge_uv [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [AddCommGroup H] (endFn : ∀ {W : Type u}, W × W → W)
    (hend_map : ∀ {W₁ W₂ : Type u} (φ : W₁ → W₂) (p : W₁ × W₁),
      endFn (φ p.fst, φ p.snd) = φ (endFn p))
    (G : EdgeGraph V E) {e : E} (huv : (G.ends e).fst ≠ (G.ends e).snd)
    (f' : {e' : E // e' ≠ e} → H) :
    flowEnd endFn (contractEdge G e) f' (Quotient.mk _ (G.ends e).fst) =
      flowEnd endFn (deleteEdge G e) f' (G.ends e).fst +
        flowEnd endFn (deleteEdge G e) f' (G.ends e).snd := by
  unfold flowEnd
  let u := (G.ends e).fst
  let v := (G.ends e).snd
  have hsplit : univ.filter (fun x : {e' : E // e' ≠ e} =>
      endFn ((contractEdge G e).ends x) = Quotient.mk _ u) =
      univ.filter (fun x : {e' : E // e' ≠ e} => endFn ((deleteEdge G e).ends x) = u) ∪
      univ.filter (fun x : {e' : E // e' ≠ e} => endFn ((deleteEdge G e).ends x) = v) := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_union]
    dsimp only [contractEdge, deleteEdge]
    rw [hend_map]
    constructor
    · intro h
      rcases (edgeConn_singleton_iff G e _ _).mp (Quotient.exact h) with h0 | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inl h0
      · exact absurd h2 huv
      · exact Or.inr h1
    · rintro (h | h)
      · rw [h]
      · rw [h]
        exact Quotient.sound ((edgeConn_singleton_iff G e _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hdisj : Disjoint
      (univ.filter fun x : {e' : E // e' ≠ e} => endFn ((deleteEdge G e).ends x) = u)
      (univ.filter fun x : {e' : E // e' ≠ e} => endFn ((deleteEdge G e).ends x) = v) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact huv ((mem_filter.mp h1).right.symm.trans (mem_filter.mp h2).right)
  rw [hsplit, Finset.sum_union hdisj]

private theorem flowEnd_update_sub [DecidableEq V] [Fintype E] [DecidableEq E] [AddCommGroup H]
    (endFn : V × V → V) (G : EdgeGraph V E) (g' : E → H) (e : E) (val : H) (w : V) :
    flowEnd endFn G (Function.update g' e val) w - flowEnd endFn G g' w =
      if endFn (G.ends e) = w then val - g' e else 0 := by
  unfold flowEnd
  rw [← Finset.sum_sub_distrib]
  by_cases h : endFn (G.ends e) = w
  · rw [Finset.sum_eq_single e]
    · rw [Function.update_self]; simp [h]
    · intro x _ hxe; rw [Function.update_of_ne hxe, sub_self]
    · intro hnot; exact absurd (mem_filter.mpr ⟨mem_univ e, h⟩) hnot
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxe : x ≠ e := fun hxe => h (hxe ▸ (mem_filter.mp hx).right)
    rw [Function.update_of_ne hxe, sub_self]

private theorem sum_flowOut_sub_flowIn [DecidableEq V] [Fintype E]
    [AddCommGroup H] (G : EdgeGraph V E) (f : E → H) (S : Finset V) :
    ∑ v ∈ S, (flowOut G f v - flowIn G f v) =
      (∑ e ∈ univ.filter (fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∉ S), f e) -
      (∑ e ∈ univ.filter (fun e => (G.ends e).fst ∉ S ∧ (G.ends e).snd ∈ S), f e) := by
  classical
  have hout := sum_flowEnd Prod.fst G f S
  have hin := sum_flowEnd Prod.snd G f S
  change ∑ v ∈ S, flowOut G f v = _ at hout
  change ∑ v ∈ S, flowIn G f v = _ at hin
  have hsplit_out :
      univ.filter (fun e => (G.ends e).fst ∈ S) =
        univ.filter (fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∈ S) ∪
        univ.filter (fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∉ S) := by
    ext e; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
  have hdisj_out : Disjoint (univ.filter fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∈ S)
      (univ.filter fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∉ S) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (mem_filter.mp h2).right.right (mem_filter.mp h1).right.right
  have hsplit_in :
      univ.filter (fun e => (G.ends e).snd ∈ S) =
        univ.filter (fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∈ S) ∪
        univ.filter (fun e => (G.ends e).fst ∉ S ∧ (G.ends e).snd ∈ S) := by
    ext e; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
  have hdisj_in : Disjoint (univ.filter fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∈ S)
      (univ.filter fun e => (G.ends e).fst ∉ S ∧ (G.ends e).snd ∈ S) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (mem_filter.mp h2).right.left (mem_filter.mp h1).right.left
  rw [Finset.sum_sub_distrib, hout, hin, hsplit_out, hsplit_in,
    Finset.sum_union hdisj_out, Finset.sum_union hdisj_in]
  abel

private theorem sum_univ_flowOut_sub_flowIn [Fintype V] [DecidableEq V] [Fintype E]
    [AddCommGroup H] (G : EdgeGraph V E) (f : E → H) :
    ∑ v : V, (flowOut G f v - flowIn G f v) = 0 := by
  rw [sum_flowOut_sub_flowIn]
  simp

private theorem card_nowhereZeroFlows_isEmpty [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [AddCommGroup H] [Fintype H] [DecidableEq H] [IsEmpty E]
    (G : EdgeGraph V E) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) = 1 := by
  have huniv : univ.filter (IsNowhereZeroFlow (H := H) G) = {isEmptyElim} := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; funext e; exact isEmptyElim e
    · rintro rfl
      exact ⟨fun v => by simp [eq_empty_of_isEmpty], fun e => isEmptyElim e⟩
  rw [huniv, card_singleton, Nat.cast_one]

private theorem card_nowhereZeroFlows_isLoop [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [AddCommGroup H] [Fintype H] [DecidableEq H]
    (G : EdgeGraph V E) {e : E} (he : IsLoop G e) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) =
      ((Fintype.card H : ℤ) - 1) *
        ((univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card : ℤ) := by
  have hiff (f : E → H) :
      IsNowhereZeroFlow G f ↔
        f e ≠ 0 ∧ IsNowhereZeroFlow (deleteEdge G e) (fun e' => f e'.val) := by
    have hout_eq (v : V) :
        flowOut G f v = (if (G.ends e).fst = v then f e else 0) +
          flowOut (deleteEdge G e) (fun e' => f e'.val) v :=
      flowEnd_deleteEdge_split Prod.fst G e f v
    have hin_eq (v : V) :
        flowIn G f v = (if (G.ends e).snd = v then f e else 0) +
          flowIn (deleteEdge G e) (fun e' => f e'.val) v :=
      flowEnd_deleteEdge_split Prod.snd G e f v
    constructor
    · rintro ⟨hkir, hnz⟩
      refine ⟨hnz e, fun v => ?_, fun e' => hnz e'.val⟩
      have hv := hkir v
      change flowOut G f v = flowIn G f v at hv
      rw [hout_eq v, hin_eq v, he] at hv
      exact add_left_cancel hv
    · rintro ⟨hne, hkir, hnz⟩
      refine ⟨fun v => ?_, fun x => if hx : x = e then hx ▸ hne else hnz ⟨x, hx⟩⟩
      change flowOut G f v = flowIn G f v
      rw [hout_eq v, hin_eq v, he]
      exact congrArg _ (hkir v)
  let eqv : {f : E → H // IsNowhereZeroFlow G f} ≃
      {a : H // a ≠ 0} × {f' : {e' : E // e' ≠ e} → H // IsNowhereZeroFlow (deleteEdge G e) f'} :=
    { toFun := fun ⟨f, hf⟩ =>
        let h := (hiff f).mp hf
        (⟨f e, h.left⟩, ⟨fun e' => f e'.val, h.right⟩)
      invFun := fun ⟨⟨a, ha⟩, ⟨f', hf'⟩⟩ =>
        ⟨fun x => if hx : x = e then a else f' ⟨x, hx⟩, (hiff _).mpr
          ⟨by simp [ha], by
            have heq : (fun e' : {e' : E // e' ≠ e} =>
                if hx : e'.val = e then a else f' ⟨e'.val, hx⟩) = f' := by
              funext ⟨x, hx⟩; simp [hx]
            rw [heq]; exact hf'⟩⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (funext fun x => by by_cases h : x = e <;> simp [h])
      right_inv := fun ⟨⟨a, _⟩, ⟨f', _⟩⟩ => by
        refine Prod.ext (Subtype.ext (by simp)) (Subtype.ext (funext fun ⟨x, hx⟩ => by simp [hx])) }
  have hcard : (univ.filter (IsNowhereZeroFlow (H := H) G)).card =
      (Fintype.card H - 1) * (univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card := by
    rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_prod,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_subtype]
  have hH1 : 1 ≤ Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcast : ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) =
      (((Fintype.card H - 1 : ℕ) *
        (univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card : ℕ) : ℤ) :=
    congrArg Nat.cast hcard
  rw [hcast, Nat.cast_mul, Nat.cast_sub hH1, Nat.cast_one]

private theorem card_nowhereZeroFlows_isBridge [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [AddCommGroup H] [Fintype H] [DecidableEq H]
    (G : EdgeGraph V E) {e : E} (he : IsBridge G e) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) = 0 := by
  have hemp : univ.filter (IsNowhereZeroFlow (H := H) G) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨hkir, hnz⟩ := (mem_filter.mp hf).right
    let S : Finset V := univ.filter fun w => EdgeConn G (univ.erase e) w (G.ends e).fst
    have hsum0 : ∑ v ∈ S, (flowOut G f v - flowIn G f v) = 0 := by
      refine Finset.sum_eq_zero fun v _ => sub_eq_zero.mpr (hkir v)
    rw [sum_flowOut_sub_flowIn] at hsum0
    have hcross_out : univ.filter (fun x : E => (G.ends x).fst ∈ S ∧ (G.ends x).snd ∉ S) = {e} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton, S]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra hxe
        have hadj : EdgeAdj G (univ.erase e) (G.ends x).fst (G.ends x).snd :=
          ⟨x, mem_erase.mpr ⟨hxe, mem_univ x⟩, Or.inl Prod.mk.eta.symm⟩
        exact h2 (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hadj)) h1)
      · rintro rfl
        exact ⟨Relation.EqvGen.refl _, fun hc => he (Relation.EqvGen.symm _ _ hc)⟩
    have hcross_in : univ.filter (fun x : E => (G.ends x).fst ∉ S ∧ (G.ends x).snd ∈ S) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨h1, h2⟩ := (mem_filter.mp hx).right
      simp only [mem_filter, mem_univ, true_and, S] at h1 h2
      by_cases hxe : x = e
      · subst hxe; exact h1 (Relation.EqvGen.refl _)
      · have hadj : EdgeAdj G (univ.erase e) (G.ends x).fst (G.ends x).snd :=
          ⟨x, mem_erase.mpr ⟨hxe, mem_univ x⟩, Or.inl Prod.mk.eta.symm⟩
        exact h1 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hadj) h2)
    rw [hcross_out, hcross_in, Finset.sum_singleton, Finset.sum_empty, sub_zero] at hsum0
    exact hnz e hsum0
  rw [hemp, card_empty, Nat.cast_zero]

private theorem card_nowhereZeroFlows_isOrdinary [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [AddCommGroup H] [Fintype H] [DecidableEq H]
    (G : EdgeGraph V E) {e : E} (he : IsOrdinary G e) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) =
      (-1 : ℤ) * ((univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card : ℤ) +
      (1 : ℤ) * ((univ.filter (IsNowhereZeroFlow (H := H) (contractEdge G e))).card : ℤ) := by
  let u := (G.ends e).fst
  let v := (G.ends e).snd
  have huv : u ≠ v := he.left
  have heconn_sing := edgeConn_singleton_iff G e
  -- For any `f' : {e' // e' ≠ e} → H`, relate `flowOut`/`flowIn` on `G / e` to `G \ e`.
  have hq_out_other (f' : {e' : E // e' ≠ e} → H) {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
      flowOut (contractEdge G e) f' (Quotient.mk _ w) = flowOut (deleteEdge G e) f' w :=
    flowEnd_contractEdge_other (fun p => p.fst) (fun _ _ => rfl) G f' hwu hwv
  have hq_in_other (f' : {e' : E // e' ≠ e} → H) {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
      flowIn (contractEdge G e) f' (Quotient.mk _ w) = flowIn (deleteEdge G e) f' w :=
    flowEnd_contractEdge_other (fun p => p.snd) (fun _ _ => rfl) G f' hwu hwv
  have hq_out_uv (f' : {e' : E // e' ≠ e} → H) :
      flowOut (contractEdge G e) f' (Quotient.mk _ u) =
        flowOut (deleteEdge G e) f' u + flowOut (deleteEdge G e) f' v :=
    flowEnd_contractEdge_uv (fun p => p.fst) (fun _ _ => rfl) G huv f'
  have hq_in_uv (f' : {e' : E // e' ≠ e} → H) :
      flowIn (contractEdge G e) f' (Quotient.mk _ u) =
        flowIn (deleteEdge G e) f' u + flowIn (deleteEdge G e) f' v :=
    flowEnd_contractEdge_uv (fun p => p.snd) (fun _ _ => rfl) G huv f'
  -- Relate `flowOut`/`flowIn` of any `f : E → H` on `G` to `f' = f ∘ Subtype.val` on `G \ e`.
  have hout_G (f : E → H) (w : V) :
      flowOut G f w = (if u = w then f e else 0) +
        flowOut (deleteEdge G e) (fun x => f x.val) w :=
    flowEnd_deleteEdge_split Prod.fst G e f w
  have hin_G (f : E → H) (w : V) :
      flowIn G f w = (if v = w then f e else 0) +
        flowIn (deleteEdge G e) (fun x => f x.val) w :=
    flowEnd_deleteEdge_split Prod.snd G e f w
  -- Partition `IsNowhereZeroFlow (contractEdge G e)` by whether `δ f' = 0` or `δ f' ≠ 0`.
  let δ (f' : {e' : E // e' ≠ e} → H) : H :=
    flowIn (deleteEdge G e) f' u - flowOut (deleteEdge G e) f' u
  have hpart : univ.filter (IsNowhereZeroFlow (H := H) (contractEdge G e)) =
      (univ.filter fun f' => IsNowhereZeroFlow (contractEdge G e) f' ∧ δ f' = 0) ∪
      (univ.filter fun f' => IsNowhereZeroFlow (contractEdge G e) f' ∧ δ f' ≠ 0) := by
    ext f'; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
  have hdisj : Disjoint
      (univ.filter fun f' => IsNowhereZeroFlow (contractEdge G e) f' ∧ δ f' = 0)
      (univ.filter fun f' => IsNowhereZeroFlow (contractEdge G e) f' ∧ δ f' ≠ 0) := by
    rw [Finset.disjoint_left]; intro f' h1 h2
    exact (mem_filter.mp h2).right.right (mem_filter.mp h1).right.right
  have hdel_eq :
      (univ.filter fun f' => IsNowhereZeroFlow (contractEdge G e) f' ∧ δ f' = 0) =
        univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e)) := by
    ext f'
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hkir, hnz⟩, hδ⟩
      refine ⟨fun w => ?_, hnz⟩
      change flowOut (deleteEdge G e) f' w = flowIn (deleteEdge G e) f' w
      have hδ' : flowOut (deleteEdge G e) f' u = flowIn (deleteEdge G e) f' u :=
        (sub_eq_zero.mp hδ).symm
      by_cases hwu : w = u
      · subst hwu; exact hδ'
      · by_cases hwv : w = v
        · subst hwv
          have huv_k := hkir (Quotient.mk _ u)
          change flowOut (contractEdge G e) f' (Quotient.mk _ u) =
            flowIn (contractEdge G e) f' (Quotient.mk _ u) at huv_k
          rw [hq_out_uv, hq_in_uv, hδ'] at huv_k
          exact add_left_cancel huv_k
        · have hw_k := hkir (Quotient.mk _ w)
          change flowOut (contractEdge G e) f' (Quotient.mk _ w) =
            flowIn (contractEdge G e) f' (Quotient.mk _ w) at hw_k
          rwa [hq_out_other f' hwu hwv, hq_in_other f' hwu hwv] at hw_k
    · rintro ⟨hkir, hnz⟩
      refine ⟨⟨fun q => Quotient.inductionOn q fun w => ?_, hnz⟩, sub_eq_zero.mpr (hkir u).symm⟩
      change flowOut (contractEdge G e) f' (Quotient.mk _ w) =
        flowIn (contractEdge G e) f' (Quotient.mk _ w)
      by_cases hwu : w = u
      · subst hwu; rw [hq_out_uv, hq_in_uv]
        exact congrArg₂ (· + ·) (hkir u) (hkir v)
      · by_cases hwv : w = v
        · subst hwv
          have hq : Quotient.mk (connSetoid G {e}) v = Quotient.mk (connSetoid G {e}) u :=
            Quotient.sound ((heconn_sing v u).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          rw [hq, hq_out_uv, hq_in_uv]
          exact congrArg₂ (· + ·) (hkir u) (hkir v)
        · rw [hq_out_other f' hwu hwv, hq_in_other f' hwu hwv]; exact hkir w
  have hG_card :
      (univ.filter fun f' => IsNowhereZeroFlow (contractEdge G e) f' ∧ δ f' ≠ 0).card =
        (univ.filter (IsNowhereZeroFlow (H := H) G)).card := by
    refine Finset.card_bij
      (fun f' _ => fun x : E => if hx : x = e then δ f' else f' ⟨x, hx⟩)
      (fun f' hf' => by
        obtain ⟨⟨hkir, hnz⟩, hδ⟩ := (mem_filter.mp hf').right
        have hres : (fun x : {e' : E // e' ≠ e} =>
            if hx : x.val = e then δ f' else f' ⟨x.val, hx⟩) = f' := by
          funext ⟨x, hx⟩; simp [hx]
        rw [mem_filter]
        refine ⟨mem_univ _, fun w => ?_, fun x => if hx : x = e then by simp [hx, hδ] else by
            simp [hx, hnz ⟨x, hx⟩]⟩
        change flowOut G _ w = flowIn G _ w
        rw [hout_G, hin_G, hres]
        simp only [↓reduceDIte]
        by_cases hwu : w = u
        · subst hwu
          simp only [↓reduceIte, huv.symm, zero_add, δ]
          abel
        · by_cases hwv : w = v
          · subst hwv
            simp only [huv, ↓reduceIte, zero_add]
            have huv_k := hkir (Quotient.mk _ u)
            change flowOut (contractEdge G e) f' (Quotient.mk _ u) =
              flowIn (contractEdge G e) f' (Quotient.mk _ u) at huv_k
            rw [hq_out_uv, hq_in_uv] at huv_k
            dsimp only [δ]
            exact eq_add_of_sub_eq (by
              calc flowOut (deleteEdge G e) f' v - flowIn (deleteEdge G e) f' v
                  = (flowOut (deleteEdge G e) f' u + flowOut (deleteEdge G e) f' v) -
                      flowOut (deleteEdge G e) f' u - flowIn (deleteEdge G e) f' v := by abel
                _ = (flowIn (deleteEdge G e) f' u + flowIn (deleteEdge G e) f' v) -
                      flowOut (deleteEdge G e) f' u - flowIn (deleteEdge G e) f' v := by rw [huv_k]
                _ = flowIn (deleteEdge G e) f' u - flowOut (deleteEdge G e) f' u := by abel)
          · have h1 : ¬ u = w := Ne.symm hwu
            have h2 : ¬ v = w := Ne.symm hwv
            simp only [h1, h2, ↓reduceIte, zero_add]
            have hw_k := hkir (Quotient.mk _ w)
            change flowOut (contractEdge G e) f' (Quotient.mk _ w) =
              flowIn (contractEdge G e) f' (Quotient.mk _ w) at hw_k
            rwa [hq_out_other f' hwu hwv, hq_in_other f' hwu hwv] at hw_k)
      (fun f₁ _ f₂ _ h => by
        funext ⟨x, hx⟩
        have := congrFun h x
        simpa [hx] using this)
      (fun f hf => by
        obtain ⟨hkir, hnz⟩ := (mem_filter.mp hf).right
        let f' : {e' : E // e' ≠ e} → H := fun x => f x.val
        have hfe : f e = δ f' := by
          have hu := hkir u
          change flowOut G f u = flowIn G f u at hu
          rw [hout_G f u, hin_G f u] at hu
          simp only [↓reduceIte, huv.symm, zero_add] at hu
          exact eq_sub_of_add_eq hu
        refine ⟨f', mem_filter.mpr ⟨mem_univ _, ⟨fun q => Quotient.inductionOn q fun w => ?_,
            fun x => hnz x.val⟩, hfe ▸ hnz e⟩,
          funext fun x => by split_ifs with hx <;> simp [hx, hfe, f']⟩
        change flowOut (contractEdge G e) f' (Quotient.mk _ w) =
          flowIn (contractEdge G e) f' (Quotient.mk _ w)
        by_cases hwu : w = u
        · subst hwu
          rw [hq_out_uv, hq_in_uv]
          have hu := hkir u; have hv := hkir v
          change flowOut G f u = flowIn G f u at hu
          change flowOut G f v = flowIn G f v at hv
          rw [hout_G f u, hin_G f u] at hu
          rw [hout_G f v, hin_G f v] at hv
          simp only [↓reduceIte, huv, huv.symm, zero_add] at hu hv
          calc flowOut (deleteEdge G e) f' u + flowOut (deleteEdge G e) f' v
              = flowOut (deleteEdge G e) f' u + (f e + flowIn (deleteEdge G e) f' v) := by rw [hv]
            _ = (f e + flowOut (deleteEdge G e) f' u) + flowIn (deleteEdge G e) f' v := by abel
            _ = flowIn (deleteEdge G e) f' u + flowIn (deleteEdge G e) f' v := by rw [hu]
        · by_cases hwv : w = v
          · subst hwv
            have hq : Quotient.mk (connSetoid G {e}) v = Quotient.mk (connSetoid G {e}) u :=
              Quotient.sound ((heconn_sing v u).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
            rw [hq, hq_out_uv, hq_in_uv]
            have hu := hkir u; have hv := hkir v
            change flowOut G f u = flowIn G f u at hu
            change flowOut G f v = flowIn G f v at hv
            rw [hout_G f u, hin_G f u] at hu
            rw [hout_G f v, hin_G f v] at hv
            simp only [↓reduceIte, huv, huv.symm, zero_add] at hu hv
            calc flowOut (deleteEdge G e) f' u + flowOut (deleteEdge G e) f' v
                = flowOut (deleteEdge G e) f' u + (f e + flowIn (deleteEdge G e) f' v) := by rw [hv]
              _ = (f e + flowOut (deleteEdge G e) f' u) + flowIn (deleteEdge G e) f' v := by abel
              _ = flowIn (deleteEdge G e) f' u + flowIn (deleteEdge G e) f' v := by rw [hu]
          · rw [hq_out_other f' hwu hwv, hq_in_other f' hwu hwv]
            have hw := hkir w
            change flowOut G f w = flowIn G f w at hw
            rw [hout_G f w, hin_G f w] at hw
            have h1 : ¬ u = w := Ne.symm hwu
            have h2 : ¬ v = w := Ne.symm hwv
            simpa only [h1, h2, ↓reduceIte, zero_add] using hw)
  have hsum_card :
      (univ.filter (IsNowhereZeroFlow (H := H) (contractEdge G e))).card =
        (univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card +
        (univ.filter (IsNowhereZeroFlow (H := H) G)).card := by
    rw [hpart, card_union_of_disjoint hdisj, hdel_eq, hG_card]
  have hcast : ((univ.filter (IsNowhereZeroFlow (H := H) (contractEdge G e))).card : ℤ) =
      ((univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card : ℤ) +
      ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) := by
    exact_mod_cast hsum_card
  linarith

end TutteFlows

/-- **Tutte's (1954) group-independent nowhere-zero `H`-flow theorem**: over every finite abelian
group `H`, the number of nowhere-zero `H`-flows depends only on `|H|` and equals
`(-1) ^ n(G) * T_G(0, 1 - |H|)`. -/
theorem card_nowhereZeroFlows_eq_tuttePoly [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (G : EdgeGraph V E) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) =
      (-1 : ℤ) ^ edgeNullity G univ *
        MvPolynomial.eval ![0, 1 - (Fintype.card H : ℤ)] (tuttePoly G) := by
  have hrec := eq_tutteRecipeEval (R := ℤ) (-1) 1 0 ((Fintype.card H : ℤ) - 1)
    (fun {W F} _ _ _ _ G' => ((univ.filter (IsNowhereZeroFlow (H := H) G')).card : ℤ))
    (fun G' => card_nowhereZeroFlows_isEmpty (H := H) G')
    (fun G' _ h => card_nowhereZeroFlows_isLoop (H := H) G' h)
    (fun G' _ h => by rw [card_nowhereZeroFlows_isBridge (H := H) G' h, zero_mul])
    (fun G' _ h => card_nowhereZeroFlows_isOrdinary (H := H) G' h)
    G
  rw [hrec, tutteRecipeEval]
  simp only [Int.cast_id]
  rw [Finset.sum_range_succ']
  have hpos_zero : ∑ k ∈ range (edgeRank G univ),
      ∑ j ∈ range (edgeNullity G univ + 1),
        (tuttePoly G).coeff (Finsupp.single 0 (k + 1) + Finsupp.single 1 j) *
          (0 : ℤ) ^ (k + 1) * ((Fintype.card H : ℤ) - 1) ^ j *
          (-1 : ℤ) ^ (edgeNullity G univ - j) * (1 : ℤ) ^ (edgeRank G univ - (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
    simp [zero_pow (Nat.succ_ne_zero k)]
  rw [hpos_zero, zero_add]
  have heval_eq :
      MvPolynomial.eval ![0, 1 - (Fintype.card H : ℤ)] (tuttePoly G) =
        ∑ j ∈ range (edgeNullity G univ + 1),
          (tuttePoly G).coeff (Finsupp.single 1 j) * (1 - (Fintype.card H : ℤ)) ^ j := by
    rw [MvPolynomial.eval_eq']
    let S := (range (edgeNullity G univ + 1)).image (Finsupp.single (1 : Fin 2))
    have hsum_S : ∑ d ∈ (tuttePoly G).support,
        (tuttePoly G).coeff d * ∏ i : Fin 2, (![0, 1 - (Fintype.card H : ℤ)] i) ^ d i =
        ∑ d ∈ S, (tuttePoly G).coeff d *
          ∏ i : Fin 2, (![0, 1 - (Fintype.card H : ℤ)] i) ^ d i := by
      calc ∑ d ∈ (tuttePoly G).support,
            (tuttePoly G).coeff d * ∏ i : Fin 2, (![0, 1 - (Fintype.card H : ℤ)] i) ^ d i
          = ∑ d ∈ (tuttePoly G).support ∩ S,
              (tuttePoly G).coeff d * ∏ i : Fin 2, (![0, 1 - (Fintype.card H : ℤ)] i) ^ d i := by
            symm
            refine Finset.sum_subset_zero_on_sdiff inter_subset_left (fun d hd => ?_)
              (fun _ _ => rfl)
            rw [mem_sdiff, mem_inter] at hd
            have hmem : d ∈ (tuttePoly G).support := hd.left
            have hnotS : d ∉ S := fun h => hd.right ⟨hmem, h⟩
            have hdeg := degree_bounds_of_coeff_tuttePoly_ne_zero G
              (MvPolynomial.mem_support_iff.mp hmem)
            have hd0 : d 0 ≠ 0 := by
              intro h0
              apply hnotS
              rw [mem_image]
              refine ⟨d 1, mem_range.mpr (Nat.lt_succ_of_le hdeg.right), ?_⟩
              ext i; fin_cases i <;> simp [h0]
            have hprod : ∏ i : Fin 2, (![(0 : ℤ), 1 - (Fintype.card H : ℤ)] i) ^ d i = 0 := by
              refine Finset.prod_eq_zero (mem_univ (0 : Fin 2)) ?_
              simp only [Matrix.cons_val_zero, zero_pow hd0]
            rw [hprod, mul_zero]
        _ = ∑ d ∈ S, (tuttePoly G).coeff d *
              ∏ i : Fin 2, (![0, 1 - (Fintype.card H : ℤ)] i) ^ d i := by
            refine Finset.sum_subset_zero_on_sdiff inter_subset_right (fun d hd => ?_)
              (fun _ _ => rfl)
            rw [mem_sdiff, mem_inter] at hd
            have hnot : d ∉ (tuttePoly G).support := fun h => hd.right ⟨h, hd.left⟩
            simp only [MvPolynomial.mem_support_iff, ne_eq, Decidable.not_not] at hnot
            simp [hnot]
    rw [hsum_S, Finset.sum_image (fun a _ b _ h => by
      have := DFunLike.congr_fun h 1; simpa using this)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_two]
    simp
  rw [heval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ edgeNullity G univ := Nat.lt_succ_iff.mp (mem_range.mp hj)
  simp only [Finsupp.single_zero, zero_add, pow_zero, mul_one, one_pow]
  have h1 : (1 - (Fintype.card H : ℤ)) = (-1 : ℤ) * ((Fintype.card H : ℤ) - 1) := by ring
  rw [h1, mul_pow]
  have hpow : (-1 : ℤ) ^ edgeNullity G univ * (-1 : ℤ) ^ j =
      (-1 : ℤ) ^ (edgeNullity G univ - j) := by
    have hsplit : edgeNullity G univ = (edgeNullity G univ - j) + j :=
      (Nat.sub_add_cancel hj_le).symm
    conv_lhs => rw [hsplit, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
    rw [hsq, one_pow, mul_one]
  calc (tuttePoly G).coeff (Finsupp.single 1 j) * ((Fintype.card H : ℤ) - 1) ^ j *
          (-1 : ℤ) ^ (edgeNullity G univ - j)
      = (-1 : ℤ) ^ (edgeNullity G univ - j) *
          ((tuttePoly G).coeff (Finsupp.single 1 j) * ((Fintype.card H : ℤ) - 1) ^ j) := by ring
    _ = ((-1 : ℤ) ^ edgeNullity G univ * (-1 : ℤ) ^ j) *
          ((tuttePoly G).coeff (Finsupp.single 1 j) * ((Fintype.card H : ℤ) - 1) ^ j) := by
        rw [hpow]
    _ = (-1 : ℤ) ^ edgeNullity G univ *
          ((tuttePoly G).coeff (Finsupp.single 1 j) *
            ((-1 : ℤ) ^ j * ((Fintype.card H : ℤ) - 1) ^ j)) := by ring

/-- Integer nowhere-zero `k`-flow (`0 < |f e| < k` and Kirchhoff conservation in `ℤ`). -/
@[expose] def IsIntNowhereZeroKFlow [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (k : ℕ) (f : E → ℤ) : Prop :=
  (∀ v : V, ∑ e ∈ univ.filter (fun e => (G.ends e).fst = v), f e =
    ∑ e ∈ univ.filter (fun e => (G.ends e).snd = v), f e) ∧
    ∀ e : E, f e ≠ 0 ∧ (f e).natAbs < k

/-- **Tutte's (1950) integer `k`-flow equivalence**: for `k ≥ 2`, `G` admits an integer
nowhere-zero `k`-flow iff `0 < (-1) ^ n(G) * T_G(0, 1 - k)`. -/
theorem exists_intNowhereZeroKFlow_iff [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) {k : ℕ} (hk : 2 ≤ k) :
    (∃ f : E → ℤ, IsIntNowhereZeroKFlow G k f) ↔
      0 < (-1 : ℤ) ^ edgeNullity G univ * MvPolynomial.eval ![0, 1 - (k : ℤ)] (tuttePoly G) := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hcard_zmod := card_nowhereZeroFlows_eq_tuttePoly (H := ZMod k) G
  rw [ZMod.card k] at hcard_zmod
  rw [← hcard_zmod]
  have hpos_iff :
      (0 : ℤ) < ((univ.filter (IsNowhereZeroFlow (H := ZMod k) G)).card : ℤ) ↔
        ∃ g : E → ZMod k, IsNowhereZeroFlow G g := by
    rw [Int.natCast_pos, Finset.card_pos]
    exact ⟨fun ⟨g, hg⟩ => ⟨g, (mem_filter.mp hg).right⟩,
      fun ⟨g, hg⟩ => ⟨g, mem_filter.mpr ⟨mem_univ g, hg⟩⟩⟩
  rw [hpos_iff]
  constructor
  · rintro ⟨f, hkir, hbd⟩
    refine ⟨fun e => (f e : ZMod k), fun v => ?_, fun e he0 => ?_⟩
    · have h := congrArg (Int.castRingHom (ZMod k)) (hkir v)
      simpa only [map_sum, Int.coe_castRingHom] using h
    · have hdvd : (k : ℤ) ∣ f e := (ZMod.intCast_zmod_eq_zero_iff_dvd (f e) k).mp he0
      have hdvd_nat : k ∣ (f e).natAbs := Int.natCast_dvd.mp hdvd
      have hpos : 0 < (f e).natAbs := Int.natAbs_pos.mpr (hbd e).left
      have hle : k ≤ (f e).natAbs := Nat.le_of_dvd hpos hdvd_nat
      have hlt := (hbd e).right
      omega
  · rintro ⟨g, hkir_g, hnz_g⟩
    let exc (f : E → ℤ) (v : V) : ℤ := flowOut G f v - flowIn G f v
    let Valid (f : E → ℤ) : Prop :=
      (∀ e : E, f e ≠ 0 ∧ (f e).natAbs < k) ∧ (∀ v : V, (k : ℤ) ∣ exc f v)
    let totExc (f : E → ℤ) : ℕ := ∑ v : V, (exc f v).natAbs
    -- Initial lift `f₀ e := (g e).val ∈ {1, ..., k - 1}`.
    let f₀ : E → ℤ := fun e => ((g e).val : ℤ)
    have hf₀_valid : Valid f₀ := by
      refine ⟨fun e => ?_, fun v => ?_⟩
      · have hval_pos : 0 < (g e).val := Nat.pos_of_ne_zero fun h0 =>
          hnz_g e (by rw [← ZMod.natCast_zmod_val (g e), h0]; simp)
        have hval_lt : (g e).val < k := ZMod.val_lt (g e)
        exact ⟨by dsimp only [f₀]; omega,
          by dsimp only [f₀]; rw [Int.natAbs_natCast]; exact hval_lt⟩
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [exc, flowOut, flowIn, flowEnd, Int.cast_sub, Int.cast_sum, f₀, Int.cast_natCast,
          ZMod.natCast_zmod_val]
        exact sub_eq_zero.mpr (hkir_g v)
    -- Pick a valid lift `f` minimizing `totExc f`.
    let m₀ := Nat.find (⟨totExc f₀, f₀, hf₀_valid, rfl⟩ : ∃ m, ∃ f, Valid f ∧ totExc f = m)
    obtain ⟨f, hf_valid, hfm⟩ :=
      Nat.find_spec (⟨totExc f₀, f₀, hf₀_valid, rfl⟩ : ∃ m, ∃ f, Valid f ∧ totExc f = m)
    have hf_min : ∀ f', Valid f' → totExc f ≤ totExc f' := fun f' hf' => by
      rw [hfm]; exact Nat.find_min' _ ⟨f', hf', rfl⟩
    by_cases hzero : totExc f = 0
    · refine ⟨f, fun v => ?_, hf_valid.left⟩
      have hv0 : (exc f v).natAbs = 0 :=
        Finset.sum_eq_zero_iff.mp hzero v (mem_univ v)
      exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hv0)
    · exfalso
      -- Some vertex has `exc f s > 0` since `∑ v, exc f v = 0` and `totExc f ≠ 0`.
      have hsum_exc : ∑ v : V, exc f v = 0 := sum_univ_flowOut_sub_flowIn G f
      have hex_pos : ∃ s : V, 0 < exc f s := by
        by_contra hall
        push Not at hall
        have hall0 : ∀ v : V, exc f v = 0 := fun v => by
          have hle := hall v
          have hsum_le : ∑ w ∈ univ.erase v, exc f w ≤ 0 :=
            Finset.sum_nonpos fun w _ => hall w
          have hsplit : exc f v + ∑ w ∈ univ.erase v, exc f w = 0 := by
            rw [Finset.add_sum_erase univ _ (mem_univ v)]; exact hsum_exc
          linarith
        apply hzero
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [hall0 v]; rfl
      obtain ⟨s, hs_pos⟩ := hex_pos
      -- Residual digraph: `a → b` if some edge `e` can shift `k` units of excess from `a` to `b`.
      let Res (a b : V) : Prop :=
        ∃ e : E, (G.ends e = (a, b) ∧ 0 < f e) ∨ (G.ends e = (b, a) ∧ f e < 0)
      let R : Finset V := univ.filter fun v => Relation.ReflTransGen Res s v
      have hsR : s ∈ R := mem_filter.mpr ⟨mem_univ s, Relation.ReflTransGen.refl⟩
      have hex_neg : ∃ t ∈ R, exc f t < 0 := by
        by_contra hnone
        push Not at hnone
        have hpos_sum : 0 < ∑ v ∈ R, exc f v := by
          have hrest : 0 ≤ ∑ v ∈ R.erase s, exc f v :=
            Finset.sum_nonneg fun v hv => hnone v (mem_of_mem_erase hv)
          rw [← Finset.add_sum_erase R (exc f) hsR]
          linarith
        have hcut := sum_flowOut_sub_flowIn G f R
        have hout_le : ∑ e ∈ univ.filter (fun e => (G.ends e).fst ∈ R ∧ (G.ends e).snd ∉ R),
            f e ≤ 0 := by
          refine Finset.sum_nonpos fun e he => ?_
          obtain ⟨h1, h2⟩ := (mem_filter.mp he).right
          by_contra hgt; push Not at hgt
          have hreach : Relation.ReflTransGen Res s (G.ends e).snd :=
            Relation.ReflTransGen.tail (mem_filter.mp h1).right
              ⟨e, Or.inl ⟨Prod.mk.eta.symm, hgt⟩⟩
          exact h2 (mem_filter.mpr ⟨mem_univ _, hreach⟩)
        have hin_ge : 0 ≤ ∑ e ∈ univ.filter (fun e => (G.ends e).fst ∉ R ∧ (G.ends e).snd ∈ R),
            f e := by
          refine Finset.sum_nonneg fun e he => ?_
          obtain ⟨h1, h2⟩ := (mem_filter.mp he).right
          by_contra hlt; push Not at hlt
          have hreach : Relation.ReflTransGen Res s (G.ends e).fst :=
            Relation.ReflTransGen.tail (mem_filter.mp h2).right
              ⟨e, Or.inr ⟨Prod.mk.eta.symm, hlt⟩⟩
          exact h1 (mem_filter.mpr ⟨mem_univ _, hreach⟩)
        change ∑ v ∈ R, exc f v = _ at hcut
        linarith
      obtain ⟨t, htR, ht_neg⟩ := hex_neg
      -- Single-edge push along residual edge `e` from `a` to `b`.
      have hpush_one (g' : E → ℤ) (e : E) (a b : V) (fwd : Bool)
          (hends : if fwd then G.ends e = (a, b) else G.ends e = (b, a))
          (hsign : if fwd then 0 < g' e else g' e < 0)
          (hbd : (g' e).natAbs < k) :
          let g'' := Function.update g' e (if fwd then g' e - (k : ℤ) else g' e + (k : ℤ))
          (g'' e ≠ 0 ∧ (g'' e).natAbs < k) ∧
          (∀ w : V, exc g'' w =
            exc g' w - (if w = a then (k : ℤ) else 0) + (if w = b then (k : ℤ) else 0)) := by
        intro g''
        have hnz_bd : g'' e ≠ 0 ∧ (g'' e).natAbs < k := by
          dsimp only [g'']; rw [Function.update_self]
          cases fwd <;> simp only [↓reduceIte, Bool.false_eq_true] at hsign ⊢ <;> omega
        refine ⟨hnz_bd, fun w => ?_⟩
        have hdiff_out : flowOut G g'' w - flowOut G g' w =
            if (G.ends e).fst = w then (if fwd then -(k : ℤ) else (k : ℤ)) else 0 := by
          have h := flowEnd_update_sub Prod.fst G g' e
            (if fwd then g' e - (k : ℤ) else g' e + (k : ℤ)) w
          change flowOut G g'' w - flowOut G g' w = _ at h
          rw [h]; cases fwd <;> simp
        have hdiff_in : flowIn G g'' w - flowIn G g' w =
            if (G.ends e).snd = w then (if fwd then -(k : ℤ) else (k : ℤ)) else 0 := by
          have h := flowEnd_update_sub Prod.snd G g' e
            (if fwd then g' e - (k : ℤ) else g' e + (k : ℤ)) w
          change flowIn G g'' w - flowIn G g' w = _ at h
          rw [h]; cases fwd <;> simp
        have hstep : exc g'' w - exc g' w =
            (flowOut G g'' w - flowOut G g' w) - (flowIn G g'' w - flowIn G g' w) := by
          dsimp only [exc]; abel
        rw [hdiff_out, hdiff_in] at hstep
        cases fwd
        · simp only [Bool.false_eq_true, ↓reduceIte] at hends hstep
          have hfst : (G.ends e).fst = b := (Prod.ext_iff.mp hends).left
          have hsnd : (G.ends e).snd = a := (Prod.ext_iff.mp hends).right
          rw [hfst, hsnd] at hstep
          have h1 : (b = w) ↔ (w = b) := eq_comm
          have h2 : (a = w) ↔ (w = a) := eq_comm
          simp only [h1, h2] at hstep
          split_ifs at hstep ⊢ <;> linarith
        · simp only [↓reduceIte] at hends hstep
          have hfst : (G.ends e).fst = a := (Prod.ext_iff.mp hends).left
          have hsnd : (G.ends e).snd = b := (Prod.ext_iff.mp hends).right
          rw [hfst, hsnd] at hstep
          have h1 : (a = w) ↔ (w = a) := eq_comm
          have h2 : (b = w) ↔ (w = b) := eq_comm
          simp only [h1, h2] at hstep
          split_ifs at hstep ⊢ <;> linarith
      -- Convert `ReflTransGen Res s t` into a shortest simple edge-disjoint walk and push `k`.
      have hwalk_push :
          ∀ (L : ℕ) (a b : V),
            (∃ vs : List V, vs.length = L + 1 ∧ vs.head? = some a ∧ vs.getLast? = some b ∧
              vs.Nodup ∧ vs.IsChain Res) →
            ∃ f' : E → ℤ,
              (∀ e : E, f' e ≠ 0 ∧ (f' e).natAbs < k) ∧
              (∀ w : V, exc f' w =
                exc f w - (if w = a then (k : ℤ) else 0) + (if w = b then (k : ℤ) else 0)) := by
        -- Prove a stronger form tracking the untouched edges outside the simple path.
        suffices ∀ (vs : List V) (a b : V),
            vs.head? = some a → vs.getLast? = some b → vs.Nodup → vs.IsChain Res →
            ∃ f' : E → ℤ,
              (∀ e : E, f' e ≠ 0 ∧ (f' e).natAbs < k) ∧
              (∀ e : E, ((G.ends e).fst ∉ vs ∨ (G.ends e).snd ∉ vs) → f' e = f e) ∧
              (∀ w : V, exc f' w =
                exc f w - (if w = a then (k : ℤ) else 0) + (if w = b then (k : ℤ) else 0)) from
          fun _ a b ⟨vs, _, h1, h2, h3, h4⟩ => by
            obtain ⟨f', hf1, _, hf3⟩ := this vs a b h1 h2 h3 h4
            exact ⟨f', hf1, hf3⟩
        intro vs
        induction vs with
        | nil => intro a _ h; simp at h
        | cons x rest ih =>
          intro a b hhead hlast hnd hch
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          cases rest with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            subst hlast
            exact ⟨f, hf_valid.left, fun _ _ => rfl, fun w => by abel⟩
          | cons y ys =>
            rw [List.nodup_cons] at hnd
            rw [List.isChain_cons_cons] at hch
            have hlast' : (y :: ys).getLast? = some b := by simpa using hlast
            obtain ⟨f₁, hf1_bd, hf1_eq, hf1_exc⟩ := ih y b rfl hlast' hnd.right hch.right
            obtain ⟨e, he_res⟩ := hch.left
            have he_untouched : f₁ e = f e := by
              refine hf1_eq e ?_
              rcases he_res with ⟨hends, _⟩ | ⟨hends, _⟩
              · exact Or.inl (by rw [(Prod.ext_iff.mp hends).left]; exact hnd.left)
              · exact Or.inr (by rw [(Prod.ext_iff.mp hends).right]; exact hnd.left)
            rcases he_res with ⟨hends, hpos⟩ | ⟨hends, hneg⟩
            · obtain ⟨hbd_e, hexc⟩ := hpush_one f₁ e x y true hends
                (by simpa [he_untouched] using hpos) (hf1_bd e).right
              simp only [↓reduceIte] at hbd_e hexc
              refine ⟨Function.update f₁ e (f₁ e - (k : ℤ)),
                fun e' => if h : e' = e then h ▸ hbd_e else by
                  rw [Function.update_of_ne h]; exact hf1_bd e',
                fun e' he' => ?_, fun w => ?_⟩
              · have hne : e' ≠ e := by
                  intro hEq
                  have h1 : (G.ends e').fst = x := hEq ▸ (Prod.ext_iff.mp hends).left
                  have h2 : (G.ends e').snd = y := hEq ▸ (Prod.ext_iff.mp hends).right
                  rcases he' with h | h
                  · exact h (h1 ▸ List.mem_cons_self)
                  · exact h (h2 ▸ List.mem_cons_of_mem x List.mem_cons_self)
                rw [Function.update_of_ne hne]
                exact hf1_eq e' (he'.imp (fun h hm => h (List.mem_cons_of_mem x hm))
                  (fun h hm => h (List.mem_cons_of_mem x hm)))
              · rw [hexc w, hf1_exc w]; abel
            · obtain ⟨hbd_e, hexc⟩ := hpush_one f₁ e x y false hends
                (by simpa [he_untouched] using hneg) (hf1_bd e).right
              simp only [Bool.false_eq_true, ↓reduceIte] at hbd_e hexc
              refine ⟨Function.update f₁ e (f₁ e + (k : ℤ)),
                fun e' => if h : e' = e then h ▸ hbd_e else by
                  rw [Function.update_of_ne h]; exact hf1_bd e',
                fun e' he' => ?_, fun w => ?_⟩
              · have hne : e' ≠ e := by
                  intro hEq
                  have h1 : (G.ends e').fst = y := hEq ▸ (Prod.ext_iff.mp hends).left
                  have h2 : (G.ends e').snd = x := hEq ▸ (Prod.ext_iff.mp hends).right
                  rcases he' with h | h
                  · exact h (h1 ▸ List.mem_cons_of_mem x List.mem_cons_self)
                  · exact h (h2 ▸ List.mem_cons_self)
                rw [Function.update_of_ne hne]
                exact hf1_eq e' (he'.imp (fun h hm => h (List.mem_cons_of_mem x hm))
                  (fun h hm => h (List.mem_cons_of_mem x hm)))
              · rw [hexc w, hf1_exc w]; abel
      -- Extract a simple (`Nodup`) residual chain from `s` to `t`.
      have hchain_all : ∀ v : V, Relation.ReflTransGen Res s v →
          ∃ vs : List V, vs.head? = some s ∧ vs.getLast? = some v ∧ vs.IsChain Res := by
        intro v hrt
        induction hrt with
        | refl => exact ⟨[s], rfl, rfl, List.isChain_singleton s⟩
        | @tail b c _ hbc ih =>
          obtain ⟨vs, hhd, hlt, hch⟩ := ih
          refine ⟨vs ++ [c], ?_, by simp, ?_⟩
          · cases vs with
            | nil => simp at hhd
            | cons a rest => simpa using hhd
          · rw [List.isChain_append]
            refine ⟨hch, List.isChain_singleton c, fun x hx y hy => ?_⟩
            rw [hlt, Option.mem_def, Option.some.injEq] at hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hx; subst hy; exact hbc
      have hchain_ex : ∃ vs : List V, vs.head? = some s ∧ vs.getLast? = some t ∧
          vs.IsChain Res := hchain_all t (mem_filter.mp htR).right
      -- Shorten to minimal-length chain, which must be `Nodup`.
      let Lmin := Nat.find (⟨hchain_ex.choose.length, hchain_ex.choose,
        hchain_ex.choose_spec.left, hchain_ex.choose_spec.right.left,
        hchain_ex.choose_spec.right.right, rfl⟩ :
        ∃ L, ∃ vs : List V, vs.head? = some s ∧ vs.getLast? = some t ∧
          vs.IsChain Res ∧ vs.length = L)
      obtain ⟨vs, hhd, hlt, hch, hlen⟩ :=
        Nat.find_spec (⟨hchain_ex.choose.length, hchain_ex.choose,
          hchain_ex.choose_spec.left, hchain_ex.choose_spec.right.left,
          hchain_ex.choose_spec.right.right, rfl⟩ :
          ∃ L, ∃ vs : List V, vs.head? = some s ∧ vs.getLast? = some t ∧
            vs.IsChain Res ∧ vs.length = L)
      have hnd : vs.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        have hcut : ∀ i j : Fin vs.length, vs[i.val] = vs[j.val] → i.val < j.val → False := by
          intro i j hij hlt_ij
          let vs' := vs.take i.val ++ vs.drop j.val
          have hlen_lt : vs'.length < vs.length := by
            dsimp only [vs']
            rw [List.length_append, List.length_take, List.length_drop]
            have := i.isLt; have := j.isLt; omega
          have hhd' : vs'.head? = some s := by
            dsimp only [vs']
            by_cases hi0 : i.val = 0
            · simp only [hi0, List.take_zero, List.nil_append]
              rw [List.head?_drop, List.getElem?_eq_getElem j.isLt, ← hij]
              have h0 : vs[0]'(by have := i.isLt; omega) = s := by
                rw [← Option.some_inj, ← List.getElem?_eq_getElem (by have := i.isLt; omega),
                  ← List.head?_eq_getElem?]
                exact hhd
              simpa [hi0] using congrArg some h0
            · have htake_ne : vs.take i.val ≠ [] := by
                intro hnil
                have hlen0 := congrArg List.length hnil
                rw [List.length_take, List.length_nil] at hlen0
                have := i.isLt; omega
              rw [List.head?_append_of_ne_nil _ htake_ne, List.head?_take]
              simp [hi0, hhd]
          have hlt' : vs'.getLast? = some t := by
            dsimp only [vs']
            have hdrop_ne : vs.drop j.val ≠ [] := by
              simp only [ne_eq, List.drop_eq_nil_iff, not_le]; exact j.isLt
            rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop]
            have hnot : ¬ vs.length ≤ j.val := not_le.mpr j.isLt
            simp [hnot, hlt]
          have hch' : vs'.IsChain Res := by
            dsimp only [vs']
            rw [List.isChain_append]
            refine ⟨hch.take i.val, hch.drop j.val, fun x hx y hy => ?_⟩
            have hi_pos : 0 < i.val := by
              by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hx
            have hx_eq : x = vs[i.val - 1]'(by have := i.isLt; omega) := by
              rw [List.getLast?_eq_getElem?] at hx
              have hlen_t : (vs.take i.val).length = i.val := by
                rw [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt i.isLt)
              rw [hlen_t, List.getElem?_take_of_lt (by omega),
                List.getElem?_eq_getElem (by have := i.isLt; omega),
                Option.mem_def, Option.some.injEq] at hx
              exact hx.symm
            have hy_eq : y = vs[j.val] := by
              rw [List.head?_drop, List.getElem?_eq_getElem j.isLt, Option.mem_def,
                Option.some.injEq] at hy
              exact hy.symm
            rw [hx_eq, hy_eq, ← hij]
            have hrel := List.isChain_iff_getElem.mp hch (i.val - 1) (by have := i.isLt; omega)
            have hidx : i.val - 1 + 1 = i.val := by omega
            simpa only [hidx] using hrel
          have hmin := Nat.find_min' (⟨hchain_ex.choose.length, hchain_ex.choose,
            hchain_ex.choose_spec.left, hchain_ex.choose_spec.right.left,
            hchain_ex.choose_spec.right.right, rfl⟩ :
            ∃ L, ∃ vs : List V, vs.head? = some s ∧ vs.getLast? = some t ∧
              vs.IsChain Res ∧ vs.length = L) ⟨vs', hhd', hlt', hch', rfl⟩
          omega
        intro i j hij
        by_contra hne
        have hval_ne : i.val ≠ j.val := Fin.val_ne_of_ne hne
        rcases lt_or_gt_of_ne hval_ne with hlt_ij | hgt_ij
        · exact hcut i j hij hlt_ij
        · exact hcut j i hij.symm hgt_ij
      have hvs_len : ∃ L, vs.length = L + 1 := by
        cases vs with
        | nil => simp at hhd
        | cons a rest => exact ⟨rest.length, rfl⟩
      obtain ⟨L, hL⟩ := hvs_len
      obtain ⟨f', hf'_bd, hf'_exc⟩ := hwalk_push L s t ⟨vs, hL, hhd, hlt, hnd, hch⟩
      have hf'_valid : Valid f' := by
        refine ⟨hf'_bd, fun w => ?_⟩
        rw [hf'_exc w]
        refine dvd_add (dvd_sub (hf_valid.right w) ?_) ?_
        · split_ifs <;> simp
        · split_ifs <;> simp
      -- Show `totExc f' < totExc f`, contradicting minimality!
      have hst_ne : s ≠ t := fun h => by subst h; linarith
      have hs_ge : (k : ℤ) ≤ exc f s := by
        obtain ⟨q, hq⟩ := hf_valid.right s
        have hqpos : 0 < q := by nlinarith
        nlinarith
      have ht_le : exc f t ≤ -(k : ℤ) := by
        obtain ⟨q, hq⟩ := hf_valid.right t
        have hqneg : q < 0 := by nlinarith
        nlinarith
      have hlt_tot : totExc f' < totExc f := by
        have hle_each : ∀ w : V, (exc f' w).natAbs ≤ (exc f w).natAbs := fun w => by
          rw [hf'_exc w]
          by_cases hws : w = s
          · subst hws; simp only [↓reduceIte, hst_ne, add_zero]; omega
          · by_cases hwt : w = t
            · subst hwt; simp only [hws, ↓reduceIte, sub_zero]; omega
            · simp only [hws, hwt, ↓reduceIte, sub_zero, add_zero, le_rfl]
        have hlt_s : (exc f' s).natAbs < (exc f s).natAbs := by
          rw [hf'_exc s]; simp only [↓reduceIte, hst_ne, add_zero]; omega
        exact Finset.sum_lt_sum (fun w _ => hle_each w) ⟨s, mem_univ s, hlt_s⟩
      exact absurd (hf_min f' hf'_valid) (not_le.mpr hlt_tot)

/-- Acyclic orientation `D : V → V → Bool` of the multigraph adjacency relation. -/
@[expose] def IsAcyclicOrient [Fintype E]
    (G : EdgeGraph V E) (D : V → V → Bool) : Prop :=
  (∀ e : E, D (G.ends e).fst (G.ends e).snd = true ∨ D (G.ends e).snd (G.ends e).fst = true) ∧
    (∀ u v : V, D u v = true → EdgeAdj G univ u v) ∧
    ∀ v : V, ¬ Relation.TransGen (fun a b => D a b = true) v v

instance instDecidableIsAcyclicOrient [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (D : V → V → Bool) : Decidable (IsAcyclicOrient G D) := by
  let DirStep : ℕ → V → V → Prop := fun k u v =>
    Nat.rec (fun a b => a = b) (fun _ ih a b => ∃ w : V, ih a w ∧ D w b = true) k u v
  letI instDecDir : ∀ k u v, Decidable (DirStep k u v) := fun k =>
    Nat.rec (fun u v => inferInstanceAs (Decidable (u = v)))
      (fun _ ih _ _ => letI := ih; Fintype.decidableExistsFintype) k
  letI : ∀ u v : V, Decidable (Relation.TransGen (fun a b => D a b = true) u v) := fun u v =>
    letI : Decidable (∃ k ∈ Icc 1 (Fintype.card V), DirStep k u v) :=
      @Finset.decidableExistsAndFinset _ _ _ (fun k => instDecDir k u v)
    decidable_of_iff (∃ k ∈ Icc 1 (Fintype.card V), DirStep k u v) (by
      have hadd : ∀ {k₁ k₂ : ℕ} {a b c : V},
          DirStep k₁ a b → DirStep k₂ b c → DirStep (k₁ + k₂) a c := by
        intro k₁ k₂ a b c h₁ h₂
        induction k₂ generalizing c with
        | zero => change b = c at h₂; subst h₂; exact h₁
        | succ k₂ ih => rcases h₂ with ⟨z, hz, hzc⟩; exact ⟨z, ih hz, hzc⟩
      have hto : ∀ {k : ℕ} {a b : V}, DirStep k a b →
          ∃ f : Fin (k + 1) → V, f 0 = a ∧ f (Fin.last k) = b ∧
            ∀ i : Fin k, D (f i.castSucc) (f i.succ) = true := by
        intro k
        induction k with
        | zero =>
          intro a b h0; change a = b at h0; subst h0
          exact ⟨fun _ => a, rfl, rfl, fun i => i.elim0⟩
        | succ k ih =>
          intro a b ⟨w, hw, hwb⟩
          obtain ⟨f, h0, hlast, hstep⟩ := ih hw
          refine ⟨Fin.snoc f b, by simp [Fin.snoc, h0], by simp [Fin.snoc], fun i => ?_⟩
          induction i using Fin.lastCases with
          | last => simpa [Fin.snoc, hlast] using hwb
          | cast j =>
            simpa [Fin.snoc] using (by
              convert hstep j using 2
              exact congrArg f (Fin.ext rfl) :
                D (f j.castSucc) (f (j.castSucc.succ.castPred (by
                  have := j.isLt; simp [Fin.ext_iff]; omega))) = true)
      have hof : ∀ {k : ℕ} (f : Fin (k + 1) → V),
          (∀ i : Fin k, D (f i.castSucc) (f i.succ) = true) →
          DirStep k (f 0) (f (Fin.last k)) := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro f hstep
          exact ⟨f (Fin.last k).castSucc, ih (fun i => f i.castSucc) (fun i => hstep i.castSucc),
            hstep (Fin.last k)⟩
      constructor
      · rintro ⟨k, hk, hwalk⟩
        have hk1 : 1 ≤ k := (mem_Icc.mp hk).left
        clear hk
        induction k generalizing v with
        | zero => omega
        | succ k ih =>
          rcases hwalk with ⟨w, hw, hwv⟩
          by_cases hk0 : k = 0
          · subst hk0; change u = w at hw; subst hw; exact Relation.TransGen.single hwv
          · exact Relation.TransGen.tail (ih w hw (by omega)) hwv
      · intro h
        have hex : ∃ k, 1 ≤ k ∧ DirStep k u v := by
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
          · obtain ⟨f, h0, hlast, hstep⟩ := hto hk
            -- Look at the first `k` vertices `f 0, ..., f (k - 1)`: since `|V| < k`, two repeat!
            let f' : Fin k → V := fun t => f t.castSucc
            have hcard : Fintype.card V < Fintype.card (Fin k) := by
              rw [Fintype.card_fin]; omega
            obtain ⟨i, j, hij_ne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f' hcard
            wlog hij : i < j generalizing i j
            · exact this j i hij_ne.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
            let k' := k - (j.val - i.val)
            have hlen_lt : k' < k := by
              have := j.isLt; have : i.val < j.val := hij; dsimp only [k']; omega
            have hlen_pos : 1 ≤ k' := by
              have := j.isLt; have : i.val < j.val := hij; dsimp only [k']; omega
            have hk'_eq : i.val + (k - j.val) = k' := by
              have := j.isLt; have : i.val < j.val := hij; dsimp only [k']; omega
            have hw1 : DirStep i.val u (f i.castSucc) := by
              let f1 : Fin (i.val + 1) → V :=
                fun t => f ⟨t.val, by have := t.isLt; have := i.isLt; omega⟩
              have hs1 := hof f1 fun t =>
                hstep ⟨t.val, by have := t.isLt; have := i.isLt; omega⟩
              have hf1_0 : f1 0 = u := h0
              have hf1_last : f1 (Fin.last i.val) = f i.castSucc :=
                congrArg f (Fin.ext rfl)
              rwa [hf1_0, hf1_last] at hs1
            have hw2 : DirStep (k - j.val) (f j.castSucc) v := by
              let f2 : Fin (k - j.val + 1) → V :=
                fun t => f ⟨j.val + t.val, by have := t.isLt; have := j.isLt; omega⟩
              have hs2 := hof f2 fun t => by
                have := hstep ⟨j.val + t.val, by have := t.isLt; have := j.isLt; omega⟩
                simpa [f2, Nat.add_assoc] using this
              have hf2_last : f2 (Fin.last (k - j.val)) = v := by
                have heq : (⟨j.val + (k - j.val), by have := j.isLt; omega⟩ : Fin (k + 1)) =
                    Fin.last k := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
                calc f2 (Fin.last (k - j.val)) =
                      f ⟨j.val + (k - j.val), by have := j.isLt; omega⟩ := rfl
                  _ = f (Fin.last k) := congrArg f heq
                  _ = v := hlast
              have hf2_0 : f2 0 = f j.castSucc := congrArg f (Fin.ext (by simp))
              rwa [hf2_0, hf2_last] at hs2
            have hfij' : f i.castSucc = f j.castSucc := hfij
            rw [← hfij'] at hw2
            exact ih k' hlen_lt hlen_pos (hk'_eq ▸ hadd hw1 hw2))
  exact inferInstanceAs (Decidable
    ((∀ e : E, D (G.ends e).fst (G.ends e).snd = true ∨ D (G.ends e).snd (G.ends e).fst = true) ∧
      (∀ u v : V, D u v = true → EdgeAdj G univ u v) ∧
      ∀ v : V, ¬ Relation.TransGen (fun a b => D a b = true) v v))

/-- Weakly compatible `(D, c)` pair of an acyclic orientation `D` and a `k`-coloring `c`. -/
@[expose] def IsStanleyCompatible [Fintype E]
    (G : EdgeGraph V E) {k : ℕ} (p : (V → V → Bool) × (V → Fin k)) : Prop :=
  IsAcyclicOrient G p.fst ∧ ∀ u v : V, p.fst u v = true → p.snd u ≤ p.snd v

instance instDecidableIsStanleyCompatible [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) {k : ℕ} (p : (V → V → Bool) × (V → Fin k)) :
    Decidable (IsStanleyCompatible G p) :=
  inferInstanceAs (Decidable
    (IsAcyclicOrient G p.fst ∧ ∀ u v : V, p.fst u v = true → p.snd u ≤ p.snd v))

section StanleyReciprocity

private theorem poly_eq_of_nat_eval_eq {p q : Polynomial ℤ}
    (h : ∀ k : ℕ, p.eval (k : ℤ) = q.eval (k : ℤ)) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  let R := (p - q).roots.toFinset
  have hlt : R.card < (range (R.card + 1)).card := by rw [card_range]; omega
  obtain ⟨m, hm_range, hm_not⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card
      (s := R) (t := (range (R.card + 1)).image (Nat.cast : ℕ → ℤ))
      (by rw [card_image_of_injective _ Nat.cast_injective, card_range]; omega)
  rcases mem_image.mp hm_range with ⟨k, _, rfl⟩
  have hroot : (k : ℤ) ∈ (p - q).roots := by
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub, h k, sub_self]
  exact hm_not (Multiset.mem_toFinset.mpr hroot)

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

private theorem chromPoly_of_parallel [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E}
    (hpar : EdgeAdj (deleteEdge G e) univ (G.ends e).fst (G.ends e).snd) :
    chromPoly G = chromPoly (deleteEdge G e) := by
  refine poly_eq_of_nat_eval_eq fun k => ?_
  rw [(eval_chromPoly_nat_and_tutte G k 0).left,
    (eval_chromPoly_nat_and_tutte (deleteEdge G e) k 0).left]
  congr 1; congr 1; ext c
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h x; exact h x.val
  · intro h x
    by_cases hx : x = e
    · rw [hx]
      rcases hpar with ⟨f, _, h1 | h2⟩
      · have hne := h f
        have h1a : (G.ends f.val).fst = (G.ends e).fst := (Prod.ext_iff.mp h1).left
        have h1b : (G.ends f.val).snd = (G.ends e).snd := (Prod.ext_iff.mp h1).right
        simpa [deleteEdge, h1a, h1b] using hne
      · have hne := h f
        have h2a : (G.ends f.val).fst = (G.ends e).snd := (Prod.ext_iff.mp h2).left
        have h2b : (G.ends f.val).snd = (G.ends e).fst := (Prod.ext_iff.mp h2).right
        exact (by simpa [deleteEdge, h2a, h2b] using hne : c (G.ends e).snd ≠ c (G.ends e).fst).symm
    · exact h ⟨x, hx⟩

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
    ext c; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
  have hdisj : Disjoint
      (univ.filter fun c : V → Fin k => IsProperEdgeColoring (deleteEdge G e) c ∧ c u ≠ c v)
      (univ.filter fun c : V → Fin k => IsProperEdgeColoring (deleteEdge G e) c ∧ c u = c v) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    exact (mem_filter.mp h1).right.right (mem_filter.mp h2).right.right
  have hG_eq :
      (univ.filter fun c : V → Fin k => IsProperEdgeColoring (deleteEdge G e) c ∧ c u ≠ c v) =
        univ.filter (IsProperEdgeColoring G (k := k)) := by
    ext c; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ x => if hx : x = e then hx ▸ h2 else h1 ⟨x, hx⟩,
      fun h => ⟨fun x => h x.val, h e⟩⟩
  have hcon_card :
      (univ.filter fun c : V → Fin k => IsProperEdgeColoring (deleteEdge G e) c ∧ c u = c v).card =
        (univ.filter (IsProperEdgeColoring (contractEdge G e) (k := k))).card := by
    refine Finset.card_bij
      (fun c hc => Quotient.lift c fun a b hab => by
        rcases (heconn_sing a b).mp hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (mem_filter.mp hc).right.right
        · exact (mem_filter.mp hc).right.right.symm)
      (fun c hc => by
        rw [mem_filter]
        exact ⟨mem_univ _, fun x => (mem_filter.mp hc).right.left x⟩)
      (fun c₁ _ c₂ _ h => funext fun w => congrFun h (Quotient.mk _ w))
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

private theorem transGen_le_of_compatible {k : ℕ} {D : V → V → Bool} {c : V → Fin k}
    (hcomp : ∀ u v : V, D u v = true → c u ≤ c v) {a b : V}
    (h : Relation.TransGen (fun x y => D x y = true) a b) : c a ≤ c b := by
  induction h with
  | single hxy => exact hcomp _ _ hxy
  | tail _ hyz ih => exact ih.trans (hcomp _ _ hyz)

private theorem transGen_addDir_iff [DecidableEq V] (D : V → V → Bool) (a b : V) :
    let D' : V → V → Bool := fun x y => if x = a ∧ y = b then true else D x y
    ∀ u v : V, Relation.TransGen (fun x y => D' x y = true) u v ↔
      Relation.TransGen (fun x y => D x y = true) u v ∨
      (Relation.ReflTransGen (fun x y => D x y = true) u a ∧
       Relation.ReflTransGen (fun x y => D x y = true) b v) := by
  intro D' u v
  constructor
  · intro h
    induction h with
    | single hxy =>
      dsimp only [D'] at hxy
      split_ifs at hxy with hab
      · exact Or.inr ⟨hab.left ▸ Relation.ReflTransGen.refl, hab.right ▸ Relation.ReflTransGen.refl⟩
      · exact Or.inl (Relation.TransGen.single hxy)
    | tail _ hbc ih =>
      dsimp only [D'] at hbc
      split_ifs at hbc with hab
      · rcases ih with h1 | ⟨h1, _⟩
        · exact Or.inr ⟨hab.left ▸ Relation.TransGen.to_reflTransGen h1,
            hab.right ▸ Relation.ReflTransGen.refl⟩
        · exact Or.inr ⟨h1, hab.right ▸ Relation.ReflTransGen.refl⟩
      · rcases ih with h1 | ⟨h1, h2⟩
        · exact Or.inl (Relation.TransGen.tail h1 hbc)
        · exact Or.inr ⟨h1, Relation.ReflTransGen.tail h2 hbc⟩
  · have hmono : ∀ x y, Relation.TransGen (fun p q => D p q = true) x y →
        Relation.TransGen (fun p q => D' p q = true) x y := fun x y h => by
      induction h with
      | single hpq =>
        exact Relation.TransGen.single (by dsimp only [D']; split_ifs <;> simp [hpq])
      | tail _ hqr ih =>
        exact Relation.TransGen.tail ih (by dsimp only [D']; split_ifs <;> simp [hqr])
    have hmonoRT : ∀ x y, Relation.ReflTransGen (fun p q => D p q = true) x y →
        Relation.ReflTransGen (fun p q => D' p q = true) x y := fun x y h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hqr ih =>
        exact Relation.ReflTransGen.tail ih (by dsimp only [D']; split_ifs <;> simp [hqr])
    rintro (h | ⟨h1, h2⟩)
    · exact hmono u v h
    · have hab : D' a b = true := by simp [D']
      have hstep : Relation.TransGen (fun p q => D' p q = true) a v :=
        Relation.TransGen.head' hab (hmonoRT b v h2)
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp (hmonoRT u a h1) with rfl | h1'
      · exact hstep
      · exact h1'.trans hstep

private theorem acyclic_addDir [DecidableEq V] {D : V → V → Bool}
    (hacyc : ∀ w : V, ¬ Relation.TransGen (fun x y => D x y = true) w w)
    {a b : V} (hab : a ≠ b) (hnot : ¬ Relation.TransGen (fun x y => D x y = true) b a) :
    let D' : V → V → Bool := fun x y => if x = a ∧ y = b then true else D x y
    ∀ w : V, ¬ Relation.TransGen (fun x y => D' x y = true) w w := by
  intro D' w hw
  rcases (transGen_addDir_iff D a b w w).mp hw with h0 | ⟨h1, h2⟩
  · exact hacyc w h0
  · have hba : Relation.ReflTransGen (fun x y => D x y = true) b a := h2.trans h1
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hba with heq | htr
    · exact hab heq
    · exact hnot htr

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
      have huniv : (univ : Finset (Finset F)) = {∅} := by ext A; simp [eq_empty_of_isEmpty]
      rw [huniv, Finset.sum_singleton, card_empty, compCount_empty, pow_zero, one_mul]
    rw [hchi, Polynomial.eval_pow, Polynomial.eval_X]
    have hlhs : (-1 : ℤ) ^ Fintype.card W * (-(k : ℤ)) ^ Fintype.card W =
        (k : ℤ) ^ Fintype.card W := by
      rw [← mul_pow]; simp
    rw [hlhs]
    have hcard_eq : (univ.filter (IsStanleyCompatible G (k := k))).card =
        (univ : Finset (W → Fin k)).card := by
      refine Finset.card_bij (fun p _ => p.snd) (fun _ _ => mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ hc => by
          refine Prod.ext (funext fun u => funext fun v => ?_) hc
          have h1 := (mem_filter.mp hp₁).right.left.right.left u v
          have h2 := (mem_filter.mp hp₂).right.left.right.left u v
          cases hp1 : p₁.fst u v <;> cases hp2 : p₂.fst u v
          · rfl
          · rcases h2 hp2 with ⟨e, _, _⟩; exact isEmptyElim e
          · rcases h1 hp1 with ⟨e, _, _⟩; exact isEmptyElim e
          · rfl)
        (fun c _ => ⟨(fun _ _ => false, c), mem_filter.mpr ⟨mem_univ _,
          ⟨⟨fun e => isEmptyElim e, (fun _ _ h => by cases h), (fun v hv => by
            cases hv with
            | single h => cases h
            | tail _ h => cases h)⟩,
          fun _ _ h => by cases h⟩⟩, rfl⟩)
    rw [hcard_eq, card_univ, Fintype.card_fun, Fintype.card_fin]
    norm_cast
  | succ n ih =>
    intro W F _ _ _ _ hcard G
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card F)
    have hcard' : Fintype.card {e' : F // e' ≠ e} = n := by
      have := card_subtype_ne e; omega
    by_cases hloop : IsLoop G e
    · rw [chromPoly_of_isLoop G hloop, Polynomial.eval_zero, mul_zero]
      have hemp : univ.filter (IsStanleyCompatible G (k := k)) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro ⟨D, c⟩ hp
        obtain ⟨⟨hcov, _, hacyc⟩, _⟩ := (mem_filter.mp hp).right
        have hself : D (G.ends e).fst (G.ends e).fst = true := by
          rcases hcov e with h | h <;> (rw [hloop] at h ⊢; exact h)
        exact hacyc _ (Relation.TransGen.single hself)
      rw [hemp, card_empty, Nat.cast_zero]
    · by_cases hpar : EdgeAdj (deleteEdge G e) univ (G.ends e).fst (G.ends e).snd
      · rw [chromPoly_of_parallel G hpar, ih hcard' (deleteEdge G e)]
        congr 1; congr 1; ext ⟨D, c⟩
        simp only [mem_filter, mem_univ, true_and, IsStanleyCompatible, IsAcyclicOrient]
        have hadj_iff : ∀ a b : W, EdgeAdj G univ a b ↔ EdgeAdj (deleteEdge G e) univ a b := by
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
          · rintro ⟨x, _, hx⟩; exact ⟨x.val, mem_univ _, hx⟩
        constructor
        · rintro ⟨⟨hcov, hadj, hacyc⟩, hcomp⟩
          refine ⟨⟨fun x => ?_, fun a b h => (hadj_iff a b).mpr (hadj a b h), hacyc⟩, hcomp⟩
          by_cases hxe : x = e
          · rw [hxe]
            rcases hpar with ⟨f, _, h1 | h2⟩
            · have hf := hcov f
              have ha : (G.ends f.val).fst = (G.ends e).fst := (Prod.ext_iff.mp h1).left
              have hb : (G.ends f.val).snd = (G.ends e).snd := (Prod.ext_iff.mp h1).right
              simpa [deleteEdge, ha, hb] using hf
            · have hf := hcov f
              have ha : (G.ends f.val).fst = (G.ends e).snd := (Prod.ext_iff.mp h2).left
              have hb : (G.ends f.val).snd = (G.ends e).fst := (Prod.ext_iff.mp h2).right
              exact (by simpa [deleteEdge, ha, hb] using hf : _ ∨ _).symm
          · exact hcov ⟨x, hxe⟩
        · rintro ⟨⟨hcov, hadj, hacyc⟩, hcomp⟩
          exact ⟨⟨fun x => hcov x.val, fun a b h => (hadj_iff a b).mp (hadj a b h), hacyc⟩, hcomp⟩
      · -- Simple non-loop edge `e = (u, v)` with no parallel edge in `G \ e`.
        let u := (G.ends e).fst
        let v := (G.ends e).snd
        have huv : u ≠ v := hloop
        have hV_con : Fintype.card (Quotient (connSetoid G {e})) + 1 = Fintype.card W :=
          card_contractEdge_vertices G hloop
        have hlhs : (-1 : ℤ) ^ Fintype.card W * (chromPoly G).eval (-(k : ℤ)) =
            ((-1 : ℤ) ^ Fintype.card W * (chromPoly (deleteEdge G e)).eval (-(k : ℤ))) +
            ((-1 : ℤ) ^ Fintype.card (Quotient (connSetoid G {e})) *
              (chromPoly (contractEdge G e)).eval (-(k : ℤ))) := by
          rw [chromPoly_deletion_contraction G hloop, Polynomial.eval_sub, mul_sub]
          have hsign : (-1 : ℤ) ^ Fintype.card W =
              -((-1 : ℤ) ^ Fintype.card (Quotient (connSetoid G {e}))) := by
            rw [← hV_con, pow_succ]; ring
          rw [hsign]
          ring
        rw [hlhs, ih hcard' (deleteEdge G e), ih hcard' (contractEdge G e)]
        -- Bijection: `IsStanleyCompatible G` has card `= #Del + #Extra`, where `#Extra = #Con`.
        let addDir (a b : W) (D : W → W → Bool) : W → W → Bool :=
          fun x y => if x = a ∧ y = b then true else D x y
        let dropUV (D : W → W → Bool) : W → W → Bool :=
          fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then false else D x y
        let Del := univ.filter (IsStanleyCompatible (deleteEdge G e) (k := k))
        let Extra := Del.filter fun p =>
          p.snd u = p.snd v ∧
          ¬ Relation.TransGen (fun a b => p.fst a b = true) u v ∧
          ¬ Relation.TransGen (fun a b => p.fst a b = true) v u
        have hdel_no_uv : ∀ p ∈ Del, p.fst u v = false ∧ p.fst v u = false := by
          intro p hp
          have hadj := (mem_filter.mp hp).right.left.right.left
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
        have hdel_ext (a₀ b₀ : W) (hab₀ : a₀ ≠ b₀)
            (he_ends : (G.ends e = (a₀, b₀) ∨ G.ends e = (b₀, a₀)))
            (p : (W → W → Bool) × (W → Fin k)) (hp : p ∈ Del) :
            IsStanleyCompatible G (addDir a₀ b₀ p.fst, p.snd) ↔
              ¬ Relation.TransGen (fun a b => p.fst a b = true) b₀ a₀ ∧ p.snd a₀ ≤ p.snd b₀ := by
          obtain ⟨⟨hcov, hadj, hacyc⟩, hcomp⟩ := (mem_filter.mp hp).right
          constructor
          · rintro ⟨⟨_, _, hacyc'⟩, hcomp'⟩
            refine ⟨fun hba => hacyc' a₀ ?_, hcomp' a₀ b₀ (by simp [addDir])⟩
            exact (transGen_addDir_iff p.fst a₀ b₀ a₀ a₀).mpr
              (Or.inr ⟨Relation.ReflTransGen.refl, Relation.TransGen.to_reflTransGen hba⟩)
          · rintro ⟨hnot, hle⟩
            refine ⟨⟨fun x => ?_, fun a b h => ?_, acyclic_addDir hacyc hab₀ hnot⟩, fun a b h => ?_⟩
            · by_cases hxe : x = e
              · rw [hxe]
                rcases he_ends with h1 | h2
                · exact Or.inl (by simp [addDir, h1])
                · exact Or.inr (by simp [addDir, h2])
              · rcases hcov ⟨x, hxe⟩ with h1 | h2
                · exact Or.inl (by dsimp only [addDir]; split_ifs <;> first | rfl | exact h1)
                · exact Or.inr (by dsimp only [addDir]; split_ifs <;> first | rfl | exact h2)
            · dsimp only [addDir] at h
              split_ifs at h with hab
              · refine ⟨e, mem_univ e, ?_⟩
                rcases he_ends with h1 | h2
                · exact Or.inl (by rw [h1, hab.left, hab.right])
                · exact Or.inr (by rw [h2, hab.left, hab.right])
              · rcases hadj a b h with ⟨x, _, hx⟩; exact ⟨x.val, mem_univ _, hx⟩
            · dsimp only [addDir] at h
              split_ifs at h with hab
              · rwa [hab.left, hab.right]
              · exact hcomp a b h
        have hdel_ext_uv (p : (W → W → Bool) × (W → Fin k)) (hp : p ∈ Del) :=
          hdel_ext u v huv (Or.inl Prod.mk.eta.symm) p hp
        have hdel_ext_vu (p : (W → W → Bool) × (W → Fin k)) (hp : p ∈ Del) :=
          hdel_ext v u huv.symm (Or.inr Prod.mk.eta.symm) p hp
        -- Count `IsStanleyCompatible G` as `Del.card + Extra.card`.
        have hG_eq_del_add_extra :
            (univ.filter (IsStanleyCompatible G (k := k))).card = Del.card + Extra.card := by
          have hfiber := Finset.card_eq_sum_card_fiberwise
            (s := univ.filter (IsStanleyCompatible G (k := k))) (t := Del)
            (f := fun p => (dropUV p.fst, p.snd)) fun p hp => by
              obtain ⟨⟨hcov, hadj, hacyc⟩, hcomp⟩ := (mem_filter.mp hp).right
              simp only [Finset.mem_coe, Del, mem_filter, mem_univ, true_and]
              have hdrop_imp : ∀ a b : W, dropUV p.fst a b = true → p.fst a b = true := by
                intro a b h
                by_cases h1 : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
                · simp only [dropUV, h1, ↓reduceIte] at h; cases h
                · simpa only [dropUV, h1, ↓reduceIte] using h
              refine ⟨⟨fun x => ?_, fun a b h => ?_, fun w hw =>
                hacyc w (Relation.TransGen.mono hdrop_imp w w hw)⟩,
                fun a b h => hcomp a b (hdrop_imp a b h)⟩
              · have hnot_uv : ¬ (((G.ends x.val).fst = u ∧ (G.ends x.val).snd = v) ∨
                    ((G.ends x.val).fst = v ∧ (G.ends x.val).snd = u)) := by
                  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                  · exact hpar ⟨x, mem_univ x, Or.inl (Prod.ext h1 h2)⟩
                  · exact hpar ⟨x, mem_univ x, Or.inr (Prod.ext h1 h2)⟩
                have hnot_vu : ¬ (((G.ends x.val).snd = u ∧ (G.ends x.val).fst = v) ∨
                    ((G.ends x.val).snd = v ∧ (G.ends x.val).fst = u)) := by tauto
                rcases hcov x.val with h1 | h2
                · exact Or.inl (by dsimp only [dropUV, deleteEdge]; simp [hnot_uv, h1])
                · exact Or.inr (by dsimp only [dropUV, deleteEdge]; simp [hnot_vu, h2])
              · by_cases h1 : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
                · simp only [dropUV, h1, ↓reduceIte] at h; cases h
                · simp only [dropUV, h1, ↓reduceIte] at h
                  rcases hadj a b h with ⟨x, _, hx⟩
                  have hxe : x ≠ e := by
                    rintro rfl
                    rcases hx with h2 | h2
                    · exact h1 (Or.inl ⟨(Prod.ext_iff.mp h2).left.symm,
                        (Prod.ext_iff.mp h2).right.symm⟩)
                    · exact h1 (Or.inr ⟨(Prod.ext_iff.mp h2).right.symm,
                        (Prod.ext_iff.mp h2).left.symm⟩)
                  exact ⟨⟨x, hxe⟩, mem_univ _, hx⟩
          rw [hfiber]
          have hfiber_card : ∀ p ∈ Del,
              ((univ.filter (IsStanleyCompatible G (k := k))).filter
                (fun q => (dropUV q.fst, q.snd) = p)).card =
                1 + if p ∈ Extra then 1 else 0 := by
            intro p hp
            have hnouv := hdel_no_uv p hp
            have hdrop_add : ∀ a₀ b₀ : W, ((a₀ = u ∧ b₀ = v) ∨ (a₀ = v ∧ b₀ = u)) →
                dropUV (addDir a₀ b₀ p.fst) = p.fst := by
              intro a₀ b₀ hpair
              funext a b
              dsimp only [dropUV, addDir]
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              · by_cases h1 : a = u ∧ b = v
                · rcases h1 with ⟨rfl, rfl⟩; simp [hnouv.left]
                · by_cases h2 : a = v ∧ b = u
                  · rcases h2 with ⟨rfl, rfl⟩; simp [hnouv.right]
                  · simp only [h1, h2, or_self, ↓reduceIte]
            have hsub_fiber :
                (univ.filter (IsStanleyCompatible G (k := k))).filter
                  (fun q => (dropUV q.fst, q.snd) = p) =
                (if IsStanleyCompatible G (addDir u v p.fst, p.snd) then
                    {(addDir u v p.fst, p.snd)} else ∅) ∪
                (if IsStanleyCompatible G (addDir v u p.fst, p.snd) then
                    {(addDir v u p.fst, p.snd)} else ∅) := by
              ext q
              simp only [mem_filter, mem_univ, true_and, mem_union]
              constructor
              · rintro ⟨hq, hdrop⟩
                have hc_eq : q.snd = p.snd := (Prod.ext_iff.mp hdrop).right
                have hD_eq : dropUV q.fst = p.fst := (Prod.ext_iff.mp hdrop).left
                have hnot_both : ¬ (q.fst u v = true ∧ q.fst v u = true) := fun ⟨h1, h2⟩ =>
                  hq.left.right.right u (Relation.TransGen.tail (Relation.TransGen.single h1) h2)
                have hrec : ∀ a₀ b₀ : W, ((a₀ = u ∧ b₀ = v) ∨ (a₀ = v ∧ b₀ = u)) →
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
                  dsimp only [dropUV, addDir] at hd ⊢
                  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · by_cases h1 : a = u ∧ b = v
                    · rcases h1 with ⟨rfl, rfl⟩; simpa using ht
                    · by_cases h2 : a = v ∧ b = u
                      · rcases h2 with ⟨rfl, rfl⟩; simp [huv.symm, hba_f, hnouv.right]
                      · simp only [h1, h2, or_self, ↓reduceIte] at hd ⊢; exact hd
                  · by_cases h2 : a = v ∧ b = u
                    · rcases h2 with ⟨rfl, rfl⟩; simpa using ht
                    · by_cases h1 : a = u ∧ b = v
                      · rcases h1 with ⟨rfl, rfl⟩; simp [huv, hba_f, hnouv.left]
                      · simp only [h1, h2, or_self, ↓reduceIte] at hd ⊢; exact hd
                rcases hq.left.left e with huv_t | hvu_t
                · have hq_eq := hrec u v (Or.inl ⟨rfl, rfl⟩) huv_t
                  rw [hq_eq] at hq ⊢; exact Or.inl (by simp [hq])
                · have hq_eq := hrec v u (Or.inr ⟨rfl, rfl⟩) hvu_t
                  rw [hq_eq] at hq ⊢; exact Or.inr (by simp [hq])
              · rintro (h | h) <;> split_ifs at h with hcompat
                · rw [mem_singleton] at h; subst h
                  exact ⟨hcompat, Prod.ext (hdrop_add u v (Or.inl ⟨rfl, rfl⟩)) rfl⟩
                · exact absurd h (notMem_empty _)
                · rw [mem_singleton] at h; subst h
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
                (x : (W → W → Bool) × (W → Fin k)),
                (P ↔ Q) → (if P then ({x} : Finset _) else ∅).card = if Q then 1 else 0 := by
              intro P Q _ _ x hPQ
              by_cases hP : P
              · simp [hP, hPQ.mp hP]
              · have hQ : ¬ Q := fun h => hP (hPQ.mpr h)
                simp [hP, hQ]
            rw [hcard_ite _ (hdel_ext_uv p hp), hcard_ite _ (hdel_ext_vu p hp)]
            have hnot_both_tr : ¬ (Relation.TransGen (fun a b => p.fst a b = true) u v ∧
                Relation.TransGen (fun a b => p.fst a b = true) v u) := fun ⟨h1, h2⟩ =>
              (mem_filter.mp hp).right.left.right.right u (h1.trans h2)
            have hcompat_p := (mem_filter.mp hp).right.right
            have hEx_iff : p ∈ Extra ↔
                (¬ Relation.TransGen (fun a b => p.fst a b = true) v u ∧ p.snd u ≤ p.snd v) ∧
                (¬ Relation.TransGen (fun a b => p.fst a b = true) u v ∧ p.snd v ≤ p.snd u) := by
              simp only [Extra, mem_filter, hp, true_and]
              exact ⟨fun ⟨heq, h1, h2⟩ => ⟨⟨h2, le_of_eq heq⟩, ⟨h1, le_of_eq heq.symm⟩⟩,
                fun ⟨⟨h2, hle1⟩, ⟨h1, hle2⟩⟩ => ⟨le_antisymm hle1 hle2, h1, h2⟩⟩
            have hor : (¬ Relation.TransGen (fun a b => p.fst a b = true) v u ∧ p.snd u ≤ p.snd v) ∨
                (¬ Relation.TransGen (fun a b => p.fst a b = true) u v ∧ p.snd v ≤ p.snd u) := by
              rcases lt_trichotomy (p.snd u) (p.snd v) with hlt | heq | hgt
              · refine Or.inl ⟨fun hvu =>
                  not_le_of_gt hlt (transGen_le_of_compatible hcompat_p hvu), hlt.le⟩
              · by_cases hvu : Relation.TransGen (fun a b => p.fst a b = true) v u
                · exact Or.inr ⟨fun huv_t => hnot_both_tr ⟨huv_t, hvu⟩, le_of_eq heq.symm⟩
                · exact Or.inl ⟨hvu, le_of_eq heq⟩
              · refine Or.inr ⟨fun huv_t =>
                  not_le_of_gt hgt (transGen_le_of_compatible hcompat_p huv_t), hgt.le⟩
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
          congr 1; congr 1
          ext p; simp only [mem_filter, Extra]
          exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h1, h2⟩⟩
        -- Biject `Extra` with `univ.filter (IsStanleyCompatible (contractEdge G e) (k := k))`.
        have heconn_sing := edgeConn_singleton_iff G e
        have hExtra_eq_con : Extra.card =
            (univ.filter (IsStanleyCompatible (contractEdge G e) (k := k))).card := by
          let toQ (p : (W → W → Bool) × (W → Fin k)) (hp : p ∈ Extra) :
              (Quotient (connSetoid G {e}) → Quotient (connSetoid G {e}) → Bool) ×
              (Quotient (connSetoid G {e}) → Fin k) :=
            (fun q₁ q₂ => decide (∃ a b : W, Quotient.mk _ a = q₁ ∧ Quotient.mk _ b = q₂ ∧
                p.fst a b = true),
             Quotient.lift p.snd fun a b hab => by
               have heq := (mem_filter.mp hp).right.left
               rcases (heconn_sing a b).mp hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
               · rfl
               · exact heq
               · exact heq.symm)
          have hlift_q (p : (W → W → Bool) × (W → Fin k)) (hp : p ∈ Extra) :
              let Dq := (toQ p hp).fst
              ∀ q₁ q₂ : Quotient (connSetoid G {e}),
                Relation.TransGen (fun x y => Dq x y = true) q₁ q₂ →
                (∃ a b : W, Quotient.mk _ a = q₁ ∧ Quotient.mk _ b = q₂ ∧
                  Relation.TransGen (fun x y => p.fst x y = true) a b) ∨
                ((∃ a : W, Quotient.mk _ a = q₁ ∧
                  (Relation.TransGen (fun x y => p.fst x y = true) a u ∨
                   Relation.TransGen (fun x y => p.fst x y = true) a v)) ∧
                 (∃ b : W, Quotient.mk _ b = q₂ ∧
                  (Relation.TransGen (fun x y => p.fst x y = true) u b ∨
                   Relation.TransGen (fun x y => p.fst x y = true) v b))) := by
            intro Dq q₁ q₂ htr
            induction htr with
            | single h12 =>
              simp only [Dq, toQ, decide_eq_true_eq] at h12
              obtain ⟨a, b, ha, hb, hab⟩ := h12
              exact Or.inl ⟨a, b, ha, hb, Relation.TransGen.single hab⟩
            | @tail qm q₂ _ hm2 ih =>
              simp only [Dq, toQ, decide_eq_true_eq] at hm2
              obtain ⟨c, d, hc, hd, hcd⟩ := hm2
              rcases ih with ⟨a, b, ha, hb, hab⟩ | ⟨hstart, ⟨b, hb, h_uv_b⟩⟩
              · have hbc : EdgeConn G {e} b c := Quotient.exact (hb.trans hc.symm)
                rcases (heconn_sing b c).mp hbc with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨a, d, ha, hd, Relation.TransGen.tail hab hcd⟩
                · exact Or.inr ⟨⟨a, ha, Or.inl hab⟩, ⟨d, hd, Or.inr (Relation.TransGen.single hcd)⟩⟩
                · exact Or.inr ⟨⟨a, ha, Or.inr hab⟩, ⟨d, hd, Or.inl (Relation.TransGen.single hcd)⟩⟩
              · have hbc : EdgeConn G {e} b c := Quotient.exact (hb.trans hc.symm)
                rcases (heconn_sing b c).mp hbc with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases h_uv_b with hub | hvb
                  · exact Or.inr ⟨hstart, ⟨d, hd, Or.inl (Relation.TransGen.tail hub hcd)⟩⟩
                  · exact Or.inr ⟨hstart, ⟨d, hd, Or.inr (Relation.TransGen.tail hvb hcd)⟩⟩
                · exact Or.inr ⟨hstart, ⟨d, hd, Or.inr (Relation.TransGen.single hcd)⟩⟩
                · exact Or.inr ⟨hstart, ⟨d, hd, Or.inl (Relation.TransGen.single hcd)⟩⟩
          have hDq_acyc (p : (W → W → Bool) × (W → Fin k)) (hp : p ∈ Extra) :
              ∀ q : Quotient (connSetoid G {e}),
                ¬ Relation.TransGen (fun x y => (toQ p hp).fst x y = true) q q := by
            intro q hq
            obtain ⟨hDel, _, hno_uv, hno_vu⟩ := mem_filter.mp hp
            have hacyc := (mem_filter.mp hDel).right.left.right.right
            have hno_pair : ∀ x y : W, (x = u ∨ x = v) → (y = u ∨ y = v) →
                ¬ Relation.TransGen (fun a b => p.fst a b = true) x y := by
              rintro x y (rfl | rfl) (rfl | rfl)
              · exact hacyc u
              · exact hno_uv
              · exact hno_vu
              · exact hacyc v
            rcases hlift_q p hp q q hq with ⟨a, b, ha, hb, hab⟩ | ⟨⟨a, ha, ha_uv⟩, ⟨b, hb, h_uv_b⟩⟩
            · have hrel : EdgeConn G {e} a b := Quotient.exact (ha.trans hb.symm)
              rcases (heconn_sing a b).mp hrel with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hacyc a hab
              · exact hno_uv hab
              · exact hno_vu hab
            · have hrel : EdgeConn G {e} a b := Quotient.exact (ha.trans hb.symm)
              rcases (heconn_sing a b).mp hrel with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases h_uv_b with h1 | h1 <;> rcases ha_uv with h2 | h2
                · exact hno_pair u u (Or.inl rfl) (Or.inl rfl) (h1.trans h2)
                · exact hno_pair u v (Or.inl rfl) (Or.inr rfl) (h1.trans h2)
                · exact hno_pair v u (Or.inr rfl) (Or.inl rfl) (h1.trans h2)
                · exact hno_pair v v (Or.inr rfl) (Or.inr rfl) (h1.trans h2)
              · rcases h_uv_b with h1 | h1
                · exact hno_pair u v (Or.inl rfl) (Or.inr rfl) h1
                · exact hno_pair v v (Or.inr rfl) (Or.inr rfl) h1
              · rcases h_uv_b with h1 | h1
                · exact hno_pair u u (Or.inl rfl) (Or.inl rfl) h1
                · exact hno_pair v u (Or.inr rfl) (Or.inl rfl) h1
          have htoQ_mem : ∀ p (hp : p ∈ Extra),
              toQ p hp ∈ univ.filter (IsStanleyCompatible (contractEdge G e) (k := k)) := by
            intro p hp
            obtain ⟨hDel, _, _, _⟩ := mem_filter.mp hp
            obtain ⟨⟨hcov, hadj, _⟩, hcomp⟩ := (mem_filter.mp hDel).right
            rw [mem_filter]
            refine ⟨mem_univ _, ⟨fun x => ?_, fun q₁ q₂ h => ?_, hDq_acyc p hp⟩, fun q₁ q₂ h => ?_⟩
            · rcases hcov x with h1 | h2
              · exact Or.inl (by simp only [toQ, decide_eq_true_eq]; exact ⟨_, _, rfl, rfl, h1⟩)
              · exact Or.inr (by simp only [toQ, decide_eq_true_eq]; exact ⟨_, _, rfl, rfl, h2⟩)
            · simp only [toQ, decide_eq_true_eq] at h
              obtain ⟨a, b, rfl, rfl, hab⟩ := h
              rcases hadj a b hab with ⟨x, _, h1 | h2⟩
              · refine ⟨x, mem_univ x, Or.inl (Prod.ext ?_ ?_)⟩
                · exact congrArg (Quotient.mk _) (Prod.ext_iff.mp h1).left
                · exact congrArg (Quotient.mk _) (Prod.ext_iff.mp h1).right
              · refine ⟨x, mem_univ x, Or.inr (Prod.ext ?_ ?_)⟩
                · exact congrArg (Quotient.mk _) (Prod.ext_iff.mp h2).left
                · exact congrArg (Quotient.mk _) (Prod.ext_iff.mp h2).right
            · simp only [toQ, decide_eq_true_eq] at h
              obtain ⟨a, b, rfl, rfl, hab⟩ := h
              exact hcomp a b hab
          have hquv : (Quotient.mk (connSetoid G {e}) u) = Quotient.mk (connSetoid G {e}) v :=
            Quotient.sound ((heconn_sing u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          refine Finset.card_bij toQ htoQ_mem ?_ ?_
          · intro p₁ hp₁ p₂ hp₂ heq
            have hD_eq : (toQ p₁ hp₁).fst = (toQ p₂ hp₂).fst := (Prod.ext_iff.mp heq).left
            have hc_eq : (toQ p₁ hp₁).snd = (toQ p₂ hp₂).snd := (Prod.ext_iff.mp heq).right
            refine Prod.ext (funext fun a => funext fun b => ?_)
              (funext fun w => congrFun hc_eq (Quotient.mk _ w))
            apply Bool.eq_iff_iff.mpr
            have himp : ∀ q₁ q₂ (hq₁ : q₁ ∈ Extra) (hq₂ : q₂ ∈ Extra),
                (toQ q₁ hq₁).fst = (toQ q₂ hq₂).fst →
                q₁.fst a b = true → q₂.fst a b = true := by
              intro q₁ q₂ hq₁ hq₂ hD h1ab
              have h1 := (mem_filter.mp (mem_filter.mp hq₁).left).right.left
              have h2 := (mem_filter.mp (mem_filter.mp hq₂).left).right.left
              have hDq_ab : (toQ q₂ hq₂).fst (Quotient.mk _ a) (Quotient.mk _ b) = true := by
                rw [← hD]; simp only [toQ, decide_eq_true_eq]; exact ⟨a, b, rfl, rfl, h1ab⟩
              have hor : q₂.fst a b = true ∨ q₂.fst b a = true := by
                rcases h1.right.left a b h1ab with ⟨x, _, hx | hx⟩
                · have hx' := h2.left x
                  rwa [(Prod.ext_iff.mp hx).left, (Prod.ext_iff.mp hx).right] at hx'
                · have hx' := h2.left x
                  rw [(Prod.ext_iff.mp hx).left, (Prod.ext_iff.mp hx).right] at hx'
                  exact hx'.symm
              rcases hor with h2ab | h2ba
              · exact h2ab
              · have hDq_ba : (toQ q₂ hq₂).fst (Quotient.mk _ b) (Quotient.mk _ a) = true := by
                  simp only [toQ, decide_eq_true_eq]; exact ⟨b, a, rfl, rfl, h2ba⟩
                exact absurd
                  (Relation.TransGen.tail (r := fun x y => (toQ q₂ hq₂).fst x y = true)
                    (Relation.TransGen.single hDq_ab) hDq_ba)
                  (hDq_acyc q₂ hq₂ (Quotient.mk _ a))
            exact ⟨himp p₁ p₂ hp₁ hp₂ hD_eq, himp p₂ p₁ hp₂ hp₁ hD_eq.symm⟩
          · rintro ⟨Dq, cq⟩ hq_mem
            obtain ⟨⟨hcov_q, hadj_q, hacyc_q⟩, hcomp_q⟩ := (mem_filter.mp hq_mem).right
            let D0 : W → W → Bool := fun a b =>
              decide (EdgeAdj (deleteEdge G e) univ a b ∧
                Dq (Quotient.mk (connSetoid G {e}) a) (Quotient.mk (connSetoid G {e}) b) = true)
            let c0 : W → Fin k := fun w => cq (Quotient.mk (connSetoid G {e}) w)
            have hD0_to_Dq : ∀ a b : W,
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
            have hp_mem : (D0, c0) ∈ Extra := by
              simp only [Extra, Del, mem_filter, mem_univ, true_and]
              refine ⟨⟨⟨fun x => ?_, fun a b h => ?_, fun w hw => hacyc_q _ (hD0_to_Dq w w hw)⟩,
                fun a b h => ?_⟩, congrArg cq hquv,
                fun huv_tr => hacyc_q _ (hquv ▸ hD0_to_Dq u v huv_tr),
                fun hvu_tr => hacyc_q _ (hquv.symm ▸ hD0_to_Dq v u hvu_tr)⟩
              · rcases hcov_q x with h1 | h2
                · exact Or.inl (by
                    simp only [D0, decide_eq_true_eq]
                    exact ⟨⟨x, mem_univ x, Or.inl rfl⟩, h1⟩)
                · exact Or.inr (by
                    simp only [D0, decide_eq_true_eq]
                    exact ⟨⟨x, mem_univ x, Or.inr rfl⟩, h2⟩)
              · simp only [D0, decide_eq_true_eq] at h; exact h.left
              · simp only [D0, decide_eq_true_eq] at h; exact hcomp_q _ _ h.right
            refine ⟨(D0, c0), hp_mem, Prod.ext (funext fun q₁ => funext fun q₂ => ?_)
              (funext fun q => Quotient.inductionOn q fun _ => rfl)⟩
            apply Bool.eq_iff_iff.mpr
            simp only [toQ, decide_eq_true_eq]
            constructor
            · rintro ⟨a, b, rfl, rfl, hab⟩
              simp only [D0, decide_eq_true_eq] at hab
              exact hab.right
            · intro hq12
              rcases hadj_q q₁ q₂ hq12 with ⟨x, _, h1 | h2⟩
              · refine ⟨(G.ends x.val).fst, (G.ends x.val).snd,
                  (Prod.ext_iff.mp h1).left, (Prod.ext_iff.mp h1).right, ?_⟩
                simp only [D0, decide_eq_true_eq]
                refine ⟨⟨x, mem_univ x, Or.inl rfl⟩, ?_⟩
                change Dq ((contractEdge G e).ends x).fst ((contractEdge G e).ends x).snd = true
                rw [(Prod.ext_iff.mp h1).left, (Prod.ext_iff.mp h1).right]; exact hq12
              · refine ⟨(G.ends x.val).snd, (G.ends x.val).fst,
                  (Prod.ext_iff.mp h2).right, (Prod.ext_iff.mp h2).left, ?_⟩
                simp only [D0, decide_eq_true_eq]
                refine ⟨⟨x, mem_univ x, Or.inr rfl⟩, ?_⟩
                change Dq ((contractEdge G e).ends x).snd ((contractEdge G e).ends x).fst = true
                rw [(Prod.ext_iff.mp h2).right, (Prod.ext_iff.mp h2).left]; exact hq12
        have hcast : ((univ.filter (IsStanleyCompatible G (k := k))).card : ℤ) =
            (Del.card : ℤ) +
            ((univ.filter (IsStanleyCompatible (contractEdge G e) (k := k))).card : ℤ) := by
          rw [← hExtra_eq_con]; exact_mod_cast hG_eq_del_add_extra
        exact hcast.symm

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
      (fun D hD => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hD).right, fun _ _ _ => le_rfl⟩)
      (fun _ _ _ _ h => (Prod.ext_iff.mp h).left)
      (fun ⟨D, c⟩ hp => ⟨D, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).right.left⟩,
        Prod.ext rfl (funext fun v => Subsingleton.elim _ _)⟩)
  have hAO_chi : ((univ.filter (IsAcyclicOrient G)).card : ℤ) =
      (-1 : ℤ) ^ Fintype.card V * (chromPoly G).eval (-1) := by
    rw [hcard]; simpa using h1.symm
  refine ⟨hAO_chi, ?_⟩
  rw [hAO_chi, (eval_chromPoly_nat_and_tutte G 0 (-1)).right]
  have h12 : (1 : ℤ) - (-1) = 2 := by norm_num
  rw [h12, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  have hexp : Fintype.card V + edgeRank G univ + compCount G univ = 2 * Fintype.card V := by
    have hle := compCount_le_card G univ
    unfold edgeRank; omega
  rw [hexp, pow_mul]
  have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
  rw [hsq, one_pow, one_mul]

end Cslib.Combinatorics.TuttePolynomial
