/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Locality.Gaifman
public import CslibFrontier.Logics.FirstOrder.QuantifierRank
public import Mathlib.ModelTheory.Substructures
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.DisjointUnion
import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.Hintikka
import CslibFrontier.Logics.FirstOrder.Interpretation
import CslibFrontier.Logics.FirstOrder.Locality.Hanf
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Gaifman's normal form

Gaifman's theorem ([Gaifman, Main Theorem, pp. 109–110][Gaifman1982];
[Libkin, Theorem 4.22][Libkin2004]) says what a first-order formula `φ(x₁, …, x_k)` can express in
terms of the distance in the Gaifman graph. It is equivalent to a Boolean combination of

* *local formulas*, in which every quantifier ranges over the ball of some radius around
  `x₁, …, x_k` (`relativizeBall`), and
* *basic local sentences* `∃ z₁ … z_s, ⋀ᵢ χ^(r)(zᵢ) ∧ ⋀_{i < j} d(zᵢ, zⱼ) > 2r`, which say that
  there are `s` points with pairwise disjoint radius-`r` balls whose neighborhoods satisfy `χ`
  (`basicLocal`).

For a formula of quantifier rank `n` with `k` free variables, the local formulas have radius
`(7 ^ n - 1) / 2`, and the basic local sentences have radius at most `7 ^ (n - 1)` and at most
`n + k` points (`exists_gaifmanNormalForm`). For a sentence, basic local sentences suffice
(`exists_gaifmanNormalForm_sentence`).

## The proof

The proof is a statement about Ehrenfeucht–Fraïssé games. Let `r ↦ R = 7r + 3`. If the
radius-`R` neighborhoods of `a` and `b` are equivalent for sufficiently many rounds, and the two
structures satisfy the same of finitely many basic local sentences, then every `c` has a counterpart
`d` such that the radius-`r` neighborhoods of `a, c` and of `b, d` are equivalent for a given number
of rounds (`exists_forall_nbhdEquiv_snoc`). Write `t = 2r + 1`.

* If `c` is within `3t` of `a`, its radius-`r` neighborhood lies inside the radius-`R` neighborhood
  of `a`, and `d` is the answer in the game on the two neighborhoods.
* If `c` is farther away, it is enough to find a point `d` farther than `t` from `b` whose own
  radius-`r` neighborhood looks like that of `c`. No tuple of a relation meets both the
  neighborhood of `b` and that of `d` then, so the games on the two parts combine
  (`DuplicatorWins.disjointUnion`). If there is no such `d`, then all points of this type lie within
  `t` of `b`. A set of such points at pairwise distance more than `2t` can be copied from `b` to
  `a`, where `c` is one more point of this kind. Basic local sentences of radius `t` carry the
  larger set back. So there are `k + 1` such points within `t` of the `k` entries of `b`, and two
  of them are at distance at most `2t`, a contradiction.

Starting from radius `0`, after `n` steps the radius is `(7 ^ n - 1) / 2`, and `t` is a power of
`7`. The normal form follows because there are finitely many rank types. The recursion for the radii
and the argument with scattered points are those of [Gaifman, pp. 111–115][Gaifman1982], who
eliminates quantifiers and also outlines a proof by games on `ω`-saturated models, without bounds
(pp. 117–118). [Keisler and Lotfallah][KeislerLotfallah2004] prove the theorem for sentences by
games, with the smaller radius `4 ^ (n - 1)`.

## Conventions

The vocabulary is relational, because the Gaifman graph ignores function symbols, and finite,
because the formula for the distance mentions every relation symbol. Structures are arbitrary,
finite or infinite. Relation symbols may have arity `0`. Two empty structures can disagree on such a
symbol, but they satisfy the same basic local sentences. This is why the theorem for sentences
assumes `[Nonempty M]`; the theorem for formulas covers empty structures. The proofs select the
types that occur in some structure, so they do not give an algorithm that computes the normal form.
The bound on the radius is not optimal.

## Main definitions

* `Cslib.Logic.FO.Locality.edistLE`: the formula `d(x₀, x₁) ≤ r`.
* `Cslib.Logic.FO.Locality.relativizeBall`: restriction of all quantifiers to a ball.
* `Cslib.Logic.FO.Locality.basicLocal`, `Cslib.Logic.FO.Locality.basicLocalSentences`: basic local
  sentences.
* `Cslib.Logic.FO.Locality.nbhd`: the neighborhood of a tuple as a structure.
* `Cslib.Logic.FO.Locality.IsBooleanCombination`: Boolean combinations of a set of formulas.

## Main results

* `Cslib.Logic.FO.Locality.exists_gaifmanNormalForm`,
  `Cslib.Logic.FO.Locality.exists_gaifmanNormalForm_sentence`: **Gaifman's normal form theorem** for
  formulas and for sentences.
* `Cslib.Logic.FO.Locality.realize_relativizeBall`: a formula with quantifiers restricted to a ball
  says about the structure what the original formula says about the neighborhood.

## References

* [H. Gaifman, *On local and non-local properties*][Gaifman1982], §1.
* [H. J. Keisler, W. B. Lotfallah, *Shrinking games and local formulas*][KeislerLotfallah2004].
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], §4.5, Theorem 4.22.
-/

public section

open FirstOrder Language Structure Filter

namespace Cslib.Logic.FO.Locality

universe u v w w'

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-! ### Formulas with quantifiers bounded to a ball -/

section Formulas

variable [Finite (Σ l, L.Relations l)]

/-- The variables `0` and `1` are entries of a common tuple in some relation. -/
private noncomputable def coOccur : L.Formula (Fin 2) :=
  Formula.iSup fun p : Σ R : (Σ l, L.Relations l), Fin R.1 × Fin R.1 =>
    Formula.iExs (Fin p.1.1)
      (p.1.2.formula (fun i => Term.var (Sum.inr i)) ⊓
        (Term.equal (Term.var (Sum.inr p.2.1)) (Term.var (Sum.inl 0)) ⊓
          Term.equal (Term.var (Sum.inr p.2.2)) (Term.var (Sum.inl 1))) :
        L.Formula (Fin 2 ⊕ Fin p.1.1))

private theorem realize_coOccur (x : Fin 2 → M) :
    (coOccur : L.Formula (Fin 2)).Realize x ↔ ∃ (l : ℕ) (R : L.Relations l) (t : Fin l → M),
      RelMap R t ∧ (∃ i, t i = x 0) ∧ ∃ j, t j = x 1 := by
  simp only [coOccur, Formula.realize_iSup, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_rel, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Formula.realize_equal]
  constructor
  · rintro ⟨⟨⟨l, R⟩, i, j⟩, t, hR, hi, hj⟩
    exact ⟨l, R, t, hR, ⟨i, hi⟩, j, hj⟩
  · rintro ⟨l, R, t, hR, ⟨i, hi⟩, j, hj⟩
    exact ⟨⟨⟨l, R⟩, i, j⟩, t, hR, hi, hj⟩

variable (L) in
/-- The formula `d(x₀, x₁) ≤ r` for the distance in the Gaifman graph, by recursion on `r`: either
`d(x₀, x₁) ≤ r - 1`, or some `z` with `d(x₀, z) ≤ r - 1` shares a tuple of a relation with `x₁`
([Gaifman, pp. 107–108][Gaifman1982]). For graphs, `Cslib.Logic.FO.Locality.distLE` expresses
distance at most `2 ^ k` with quantifier rank `k`. -/
noncomputable def edistLE : ℕ → L.Formula (Fin 2)
  | 0 => Term.equal (Term.var 0) (Term.var 1)
  | r + 1 => edistLE r ⊔ Formula.iExs (Fin 1)
      ((edistLE r).relabel ![Sum.inl 0, Sum.inr 0] ⊓
        coOccur.relabel ![Sum.inr 0, Sum.inl 1] : L.Formula (Fin 2 ⊕ Fin 1))

theorem realize_edistLE (r : ℕ) (x : Fin 2 → M) :
    (edistLE L r).Realize x ↔ (gaifmanGraph L M).edist (x 0) (x 1) ≤ r := by
  induction r generalizing x with
  | zero => simp [edistLE, SimpleGraph.edist_eq_zero_iff]
  | succ r ih =>
    simp only [edistLE, Formula.realize_sup, Formula.realize_iExs, Formula.realize_inf,
      Formula.realize_relabel, ih, realize_coOccur, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro (h | ⟨z, h, l, R, t, hR, ⟨i, hi⟩, j, hj⟩)
      · exact h.trans (by exact_mod_cast r.le_succ)
      · refine (SimpleGraph.edist_triangle (v := z 0)).trans ?_
        push_cast
        exact add_le_add h (hi ▸ hj ▸ edist_le_one_of_relMap hR i j)
    · intro h
      obtain ⟨z, h1, h2⟩ := SimpleGraph.exists_edist_le_of_edist_le_add
        (a := r) (b := 1) (by exact_mod_cast h)
      rcases SimpleGraph.edist_le_one_iff_adj_or_eq.1 (by exact_mod_cast h2) with h3 | rfl
      · exact .inr ⟨fun _ => z, h1, (gaifmanGraph_adj.1 h3).2⟩
      · exact .inl h1

/-- The last bound variable lies in the ball of radius `r` around the free variables. -/
private noncomputable def ballGuard (k r n : ℕ) : L.BoundedFormula (Fin k) (n + 1) :=
  BoundedFormula.iSup fun i : Fin k =>
    BoundedFormula.relabel (n := n + 1) ![Sum.inl i, Sum.inr (Fin.last n)] (edistLE L r)

/-- Restrict every quantifier of a formula to the ball of radius `r` around the free variables:
`∀ y, φ` becomes `∀ y, y ∈ B_r(x) → φ`. The results are the `r`-local formulas around `x` of
[Gaifman, p. 108][Gaifman1982] and [Libkin, p. 60][Libkin2004]. -/
noncomputable def relativizeBall {k : ℕ} (r : ℕ) :
    ∀ {n : ℕ}, L.BoundedFormula (Fin k) n → L.BoundedFormula (Fin k) n
  | _, .falsum => .falsum
  | _, .equal t u => .equal t u
  | _, .rel R ts => .rel R ts
  | _, .imp φ ψ => .imp (relativizeBall r φ) (relativizeBall r ψ)
  | n, .all φ => .all (.imp (ballGuard k r n) (relativizeBall r φ))

/-- The basic local sentence `∃ x₁ … xₛ, ⋀ᵢ χ^(r)(xᵢ) ∧ ⋀_{i < j} d(xᵢ, xⱼ) > 2r`: there are `s`
points at pairwise distance more than `2r`, each satisfying the `r`-local formula obtained from
`χ` by restricting the quantifiers to the ball of radius `r` around the free variable
([Gaifman, Main Theorem, p. 109][Gaifman1982]; [Libkin, Theorem 4.22][Libkin2004]). -/
noncomputable def basicLocal (r s : ℕ) (χ : L.Formula (Fin 1)) : L.Sentence :=
  Formula.iExs (Fin s)
    (Formula.iInf (fun i : Fin s => Formula.relabel (fun _ => Sum.inr i) (relativizeBall r χ)) ⊓
      Formula.iInf fun p : {p : Fin s × Fin s // p.1 < p.2} =>
        ((edistLE L (2 * r)).relabel ![Sum.inr p.val.1, Sum.inr p.val.2]).not :
      L.Formula (Empty ⊕ Fin s))

theorem realize_basicLocal {r s : ℕ} {χ : L.Formula (Fin 1)} :
    M ⊨ basicLocal r s χ ↔ ∃ z : Fin s → M,
      (∀ i, Formula.Realize (relativizeBall r χ : L.Formula (Fin 1)) fun _ => z i) ∧
        ∀ i j, i < j → ((2 * r : ℕ) : ℕ∞) < (gaifmanGraph L M).edist (z i) (z j) := by
  simp [Sentence.Realize, basicLocal, Formula.realize_iExs, Formula.realize_iInf,
    Formula.realize_relabel, realize_edistLE, Function.comp_def]

end Formulas

/-! ### The neighborhood as a structure -/

section Neighborhood

variable [L.IsRelational]

variable (L) in
/-- The radius-`r` neighborhood of `a`, the structure `N_r(a)` of
[Libkin, Definition 4.2][Libkin2004] without its constants: the substructure induced on the
ball. -/
def nbhd {k : ℕ} (a : Fin k → M) (r : ℕ) : L.Substructure M where
  carrier := ball L a r
  fun_mem f := isEmptyElim f

theorem mem_nbhd {k r : ℕ} {a : Fin k → M} {x : M} : x ∈ nbhd L a r ↔ x ∈ ball L a r := Iff.rfl

variable (L) in
/-- The tuple `a` inside its own neighborhood. -/
def nbhdTuple {k : ℕ} (a : Fin k → M) (r : ℕ) (i : Fin k) : nbhd L a r := ⟨a i, mem_ball_self a r i⟩

@[simp] theorem coe_nbhdTuple {k r : ℕ} (a : Fin k → M) (i : Fin k) :
    (nbhdTuple L a r i : M) = a i := by rfl

/-- A shortest path of length `s` from a point of the radius-`l` ball stays, with all tuples that
witness its edges, in the radius-`r` neighborhood when `l + s ≤ r`. -/
private theorem edist_nbhd_le {k r l : ℕ} {a : Fin k → M} {x : nbhd L a r}
    (hx : (x : M) ∈ ball L a l) : ∀ {s : ℕ} {y : nbhd L a r}, l + s ≤ r →
      (gaifmanGraph L M).edist (x : M) y ≤ s → (gaifmanGraph L (nbhd L a r)).edist x y ≤ s
  | 0, y, _, h => by
    obtain rfl : x = y :=
      Subtype.ext (SimpleGraph.edist_eq_zero_iff.1 (nonpos_iff_eq_zero.1 (by exact_mod_cast h)))
    simp
  | s + 1, y, hs, h => by
    obtain ⟨z, h1, h2⟩ := SimpleGraph.exists_edist_le_of_edist_le_add
      (a := s) (b := 1) (by exact_mod_cast h)
    have hz := mem_ball_of_edist_le hx h1
    have h1' := edist_nbhd_le hx (y := ⟨z, ball_mono (by omega) hz⟩) (by omega) h1
    rcases SimpleGraph.edist_le_one_iff_adj_or_eq.1 (by exact_mod_cast h2) with h3 | rfl
    · obtain ⟨-, m, R, t, hR, ⟨p, rfl⟩, q, hq⟩ := gaifmanGraph_adj.1 h3
      have ht (j) : t j ∈ ball L a r := ball_mono hs
        (mem_ball_of_edist_le hz (s := 1) (by exact_mod_cast edist_le_one_of_relMap hR p j))
      have h4 := edist_le_one_of_relMap (L := L) (M := nbhd L a r) (R := R)
        (t := fun j => ⟨t j, ht j⟩) hR p q
      rw [show (⟨t q, ht q⟩ : nbhd L a r) = y from Subtype.ext hq] at h4
      exact SimpleGraph.edist_triangle.trans (by push_cast; exact add_le_add h1' h4)
    · exact h1'.trans (by exact_mod_cast s.le_succ)

private theorem mem_ball_nbhdTuple {k r l : ℕ} {a : Fin k → M} {x : nbhd L a r}
    (hx : (x : M) ∈ ball L a l) (hl : l ≤ r) : x ∈ ball L (nbhdTuple L a r) l :=
  let ⟨i, hi⟩ := mem_ball.1 hx
  mem_ball.2 ⟨i, edist_nbhd_le (l := 0) (mem_ball_self a 0 i) (by omega) hi⟩

/-- The inclusion of a neighborhood is a neighborhood isomorphism. -/
private theorem isNbhdIso_val {k : ℕ} (a : Fin k → M) (r : ℕ) :
    IsNbhdIso L r (nbhdTuple L a r) a (Subtype.val : nbhd L a r → M) where
  bijOn := ⟨fun x _ => x.property, Subtype.val_injective.injOn,
    fun x hx => ⟨⟨x, hx⟩, mem_ball_nbhdTuple hx le_rfl, rfl⟩⟩
  map_tuple _ := rfl
  relMap_iff _ _ _ := Iff.rfl

/-- Distances up to `s` from points of the radius-`l` ball are the same in the neighborhood and in
the whole structure, when `l + s ≤ r`. -/
private theorem edist_nbhd_le_iff {k r l s : ℕ} {a : Fin k → M} {x y : nbhd L a r}
    (hx : (x : M) ∈ ball L a l) (hs : l + s ≤ r) : (gaifmanGraph L (nbhd L a r)).edist x y ≤ s ↔
      (gaifmanGraph L M).edist (x : M) y ≤ s :=
  ⟨(isNbhdIso_val a r).edist_le hs (mem_ball_nbhdTuple hx (by omega)), edist_nbhd_le hx hs⟩

variable (L) in
/-- Duplicator wins the `n`-round game on the radius-`r` neighborhoods of `a` and `b`. -/
private def NbhdEquiv (n r : ℕ) {k : ℕ} (a : Fin k → M) (b : Fin k → N) : Prop :=
  DuplicatorWins L n (nbhdTuple L a r) (nbhdTuple L b r)

private theorem NbhdEquiv.partialIso {n k r : ℕ} {a : Fin k → M} {b : Fin k → N}
    (h : NbhdEquiv L n r a b) : PartialIso L a b :=
  (isNbhdIso_val a r).partialIso.symm.trans <|
    (DuplicatorWins.partialIso h).trans (isNbhdIso_val b r).partialIso

/-- Isomorphic neighborhoods are equivalent for every number of rounds. -/
private theorem IsNbhdIso.nbhdEquiv {k r : ℕ} {a : Fin k → M} {b : Fin k → N} {h : M → N}
    (H : IsNbhdIso L r a b h) (n : ℕ) : NbhdEquiv L n r a b := by
  let e : nbhd L a r ≃[L] nbhd L b r :=
    { H.bijOn.equiv h with
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun R t => H.relMap_iff R (fun i => (t i : M)) fun i => (t i).property }
  rw [NbhdEquiv, show nbhdTuple L b r = e ∘ nbhdTuple L a r from
    funext fun i => Subtype.ext (H.map_tuple i).symm]
  exact e.duplicatorWins n _

/-- Small neighborhoods may be computed inside a large one. -/
private theorem nbhdEquiv_val {k p r l R : ℕ} {a : Fin k → M} {x : Fin p → nbhd L a R}
    (hx : ∀ i, (x i : M) ∈ ball L a l) (hl : l + r ≤ R) (n : ℕ) :
    NbhdEquiv L n r x (Subtype.val ∘ x) :=
  ((isNbhdIso_val a R).restrict (fun i => mem_ball_nbhdTuple (hx i) (by omega)) hl).nbhdEquiv n

private theorem nbhdEquiv_append {k s p r l R : ℕ} {a : Fin k → M} {y : Fin s → nbhd L a R}
    (hy : ∀ j, (y j : M) ∈ ball L a l) (hl : l + r ≤ R) (n : ℕ) (f : Fin p → Fin (k + s)) :
    NbhdEquiv L n r (Fin.append (nbhdTuple L a R) y ∘ f) (Fin.append a (Subtype.val ∘ y) ∘ f) := by
  have e : Fin.append a (Subtype.val ∘ y) = Subtype.val ∘ Fin.append (nbhdTuple L a R) y :=
    funext fun i => by induction i using Fin.addCases <;> simp
  rw [e]
  refine nbhdEquiv_val (fun i => ?_) hl n
  rw [Function.comp_apply]
  induction f i using Fin.addCases with
  | left j => simpa using mem_ball_self a l j
  | right j => simpa using hy j

variable [Finite (Σ l, L.Relations l)]

omit [L.IsRelational] in
private theorem realize_ballGuard {k r n : ℕ} (a : Fin k → M) (xs : Fin (n + 1) → M) :
    (ballGuard (L := L) k r n).Realize a xs ↔ xs (Fin.last n) ∈ ball L a r := by
  simp only [ballGuard, BoundedFormula.realize_iSup, mem_ball]
  refine exists_congr fun i => ?_
  rw [BoundedFormula.realize_relabel,
    Subsingleton.elim (xs ∘ Fin.natAdd (n + 1) : Fin 0 → M) default]
  refine (realize_edistLE r _).trans ?_
  simp

private theorem realize_relativizeBall_aux {k r n : ℕ} (φ : L.BoundedFormula (Fin k) n)
    (a : Fin k → M) (xs : Fin n → nbhd L a r) :
    (relativizeBall r φ).Realize a (Subtype.val ∘ xs) ↔ φ.Realize (nbhdTuple L a r) xs := by
  have ht {n : ℕ} (xs : Fin n → nbhd L a r) (t : L.Term (Fin k ⊕ Fin n)) :
      t.realize (Sum.elim a (Subtype.val ∘ xs)) =
        (t.realize (Sum.elim (nbhdTuple L a r) xs) : nbhd L a r) := by
    rw [realize_termVar, realize_termVar]
    cases termVar t <;> rfl
  induction φ with
  | falsum => rfl
  | equal t u => simp only [relativizeBall, BoundedFormula.Realize, ht, Subtype.ext_iff]
  | rel R ts =>
    simp only [relativizeBall, BoundedFormula.Realize, ht]
    rfl
  | imp φ ψ ih₁ ih₂ => simp only [relativizeBall, BoundedFormula.realize_imp, ih₁, ih₂]
  | all φ ih =>
    simp only [relativizeBall, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_ballGuard, Fin.snoc_last, ← ih, Fin.comp_snoc, Subtype.forall]
    exact Iff.rfl

/-- A formula with quantifiers restricted to the radius-`r` ball holds of `a` exactly when the
original formula holds of `a` in the radius-`r` neighborhood. -/
theorem realize_relativizeBall {k r : ℕ} {φ : L.Formula (Fin k)} {a : Fin k → M} :
    Formula.Realize (relativizeBall r φ : L.Formula (Fin k)) a ↔ φ.Realize (nbhdTuple L a r) := by
  have := realize_relativizeBall_aux (r := r) φ a default
  rwa [Subsingleton.elim (Subtype.val ∘ default) default] at this

/-! ### Neighborhood types -/

/-- The Hintikka formula of a rank type, with the pebbles as free variables. -/
private noncomputable def typeFormula {n k : ℕ} (T : RankType L n k) : L.Formula (Fin k) :=
  (hintikka T).toFormula.relabel (Sum.elim Empty.elim id)

private theorem realize_typeFormula {n k r : ℕ} {T : RankType L n k} {a : Fin k → M} :
    Formula.Realize (relativizeBall r (typeFormula T) : L.Formula (Fin k)) a ↔
      rankType n (nbhdTuple L a r) = T := by
  rw [realize_relativizeBall, typeFormula, realize_toFormula_relabel, realize_hintikka]

/-- A position that is won for sufficiently many rounds has equivalent neighborhoods of a given
radius and rank, and the same small distances: both are expressed by finitely many formulas. -/
private theorem eventually_nbhdEquiv_comp (m r D k p : ℕ) : ∀ᶠ n in atTop,
    ∀ (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] (x : Fin k → M) (y : Fin k → N),
      DuplicatorWins L n x y → (∀ f : Fin p → Fin k, NbhdEquiv L m r (x ∘ f) (y ∘ f)) ∧
        ∀ i j, ∀ d ≤ D, (gaifmanGraph L M).edist (x i) (x j) ≤ d ↔
          (gaifmanGraph L N).edist (y i) (y j) ≤ d := by
  have h1 : ∀ᶠ n in atTop, ∀ T : RankType L m p,
      quantifierRank (relativizeBall r (typeFormula T)) ≤ n :=
    eventually_all.2 fun T => eventually_ge_atTop _
  have h2 : ∀ᶠ n in atTop, ∀ d ≤ D, quantifierRank (edistLE L d) ≤ n :=
    (Set.finite_Iic D).eventually_all.2 fun d _ => eventually_ge_atTop _
  filter_upwards [h1, h2] with n h1 h2 M N _ _ x y h
  refine ⟨fun f => rankType_eq_iff.1 ?_, fun i j d hd => ?_⟩
  · have := h.formula_realize_iff
      (φ := Formula.relabel f (relativizeBall r (typeFormula (rankType m (nbhdTuple L (x ∘ f) r)))))
      ((quantifierRank_formula_relabel _ _).trans_le (h1 _))
    rw [Formula.realize_relabel, Formula.realize_relabel, realize_typeFormula,
      realize_typeFormula] at this
    exact (this.1 rfl).symm
  · simpa [Formula.realize_relabel, realize_edistLE] using h.formula_realize_iff
      (φ := (edistLE L d).relabel ![i, j]) ((quantifierRank_formula_relabel _ _).trans_le (h2 d hd))

omit [L.IsRelational] [Finite (Σ l, L.Relations l)] in
/-- Duplicator answers `s` moves in the same structure at once. -/
private theorem exists_duplicatorWins_append {n s k : ℕ} {a : Fin k → M} {b : Fin k → N}
    (h : DuplicatorWins L (n + s) a b) (z : Fin s → M) :
    ∃ w : Fin s → N, DuplicatorWins L n (Fin.append a z) (Fin.append b w) := by
  induction s generalizing n with
  | zero => exact ⟨Fin.elim0, by simpa [Fin.append_right_nil] using h⟩
  | succ s ih =>
    obtain ⟨w, hw⟩ := ih (n := n + 1) (by rwa [add_assoc, add_comm 1]) (Fin.init z)
    obtain ⟨d, hd⟩ := hw.forth (z (Fin.last s))
    refine ⟨Fin.snoc w d, ?_⟩
    rwa [Fin.append_snoc, ← Fin.snoc_init_self z, Fin.append_snoc]

/-- If large neighborhoods of `a` and `b` are equivalent for sufficiently many rounds, then points
`z` of the radius-`l` ball around `a` have counterparts `w` around `b`: neighborhoods of `a, z` and
`b, w`, and distances inside `z` and `w`, agree as far as the large neighborhood shows them. -/
private theorem eventually_exists_append (m r l D : ℕ) {R : ℕ} (s k p : ℕ) (hr : l + r ≤ R)
    (hD : l + D ≤ R) : ∀ᶠ n in atTop, ∀ (M : Type w) (N : Type w') [L.Structure M] [L.Structure N]
      (a : Fin k → M) (b : Fin k → N), NbhdEquiv L n R a b → ∀ z : Fin s → M,
        (∀ j, z j ∈ ball L a l) → ∃ w : Fin s → N, (∀ j, w j ∈ ball L b l) ∧
          (∀ f : Fin p → Fin (k + s), NbhdEquiv L m r (Fin.append a z ∘ f) (Fin.append b w ∘ f)) ∧
            ∀ i j, (gaifmanGraph L M).edist (z i) (z j) ≤ D ↔
              (gaifmanGraph L N).edist (w i) (w j) ≤ D := by
  obtain ⟨n₀, h₀⟩ := (eventually_nbhdEquiv_comp.{u, v, w, w'} (L := L) m r R (k + s) p).exists
  filter_upwards [eventually_ge_atTop (n₀ + s)] with n hn M N _ _ a b hab z hz
  let z' (j : Fin s) : nbhd L a R := ⟨z j, ball_mono (by omega) (hz j)⟩
  obtain ⟨w, hw⟩ := exists_duplicatorWins_append (DuplicatorWins.mono hn hab) z'
  obtain ⟨h1, h2⟩ := h₀ _ _ _ _ hw
  have hwl (j) : (w j : N) ∈ ball L b l := by
    obtain ⟨i, hi⟩ := mem_ball.1 (hz j)
    have := h2 (Fin.castAdd s i) (Fin.natAdd k j) l (by omega)
    rw [Fin.append_left, Fin.append_left, Fin.append_right, Fin.append_right,
      edist_nbhd_le_iff (l := 0) (mem_ball_self a 0 i) (by omega),
      edist_nbhd_le_iff (l := 0) (mem_ball_self b 0 i) (by omega)] at this
    exact mem_ball.2 ⟨i, this.1 hi⟩
  refine ⟨Subtype.val ∘ w, hwl, fun f => ((nbhdEquiv_append (L := L) (y := z') hz hr m f).symm.trans
    (h1 f)).trans (nbhdEquiv_append hwl hr m f), fun i j => ?_⟩
  have := h2 (Fin.natAdd k i) (Fin.natAdd k j) D (by omega)
  rwa [Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right,
    edist_nbhd_le_iff (hz i) hD, edist_nbhd_le_iff (hwl i) hD] at this

/-! ### Far points -/

omit [Finite (Σ l, L.Relations l)] in
private theorem nbhd_le_snoc {k : ℕ} (a : Fin k → M) (c : M) (r : ℕ) :
    nbhd L a r ≤ nbhd L (Fin.snoc a c : Fin (k + 1) → M) r := fun _ h =>
  mem_nbhd.2 (mem_ball_snoc.2 (.inl (mem_nbhd.1 h)))

omit [Finite (Σ l, L.Relations l)] in
private theorem nbhd_const_le_snoc {k : ℕ} (a : Fin k → M) (c : M) (r : ℕ) :
    nbhd L (fun _ : Fin 1 => c) r ≤ nbhd L (Fin.snoc a c : Fin (k + 1) → M) r := fun _ h =>
  mem_nbhd.2 (mem_ball_snoc.2 (.inr (mem_nbhd.1 h)))

omit [Finite (Σ l, L.Relations l)] in
/-- If `c` is farther than `2r + 1` from `a`, then the radius-`r` neighborhood of `a, c` is the
disjoint union of those of `a` and of `c`. -/
private theorem isDisjointUnion_nbhd {k r : ℕ} {a : Fin k → M} {c : M}
    (hc : c ∉ ball L a (2 * r + 1)) : IsDisjointUnion
      (Substructure.inclusion (nbhd_le_snoc (L := L) a c r))
      (Substructure.inclusion (nbhd_const_le_snoc a c r)) := by
  have far {y z : M} (hy : y ∈ ball L a r) (hz : z ∈ ball L (fun _ : Fin 1 => c) r) :
      ¬ (gaifmanGraph L M).edist y z ≤ (1 : ℕ) := fun h => hc <| by
    have := mem_ball_of_edist_le (mem_ball_of_edist_le hy h)
      (SimpleGraph.edist_comm.trans_le (mem_ball_const.1 hz))
    exact (by omega : r + 1 + r = 2 * r + 1) ▸ this
  have h₁ (x) : x ∈ Set.range (Substructure.inclusion (nbhd_le_snoc (L := L) a c r)) ↔
      (x : M) ∈ ball L a r :=
    ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  have h₂ (x) : x ∈ Set.range (Substructure.inclusion (nbhd_const_le_snoc (L := L) a c r)) ↔
      (x : M) ∈ ball L (fun _ : Fin 1 => c) r :=
    ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  refine ⟨⟨Set.disjoint_left.2 fun x hx hx' => far ((h₁ x).1 hx) ((h₂ x).1 hx') (by simp),
    codisjoint_iff_le_sup.2 fun x _ => (mem_ball_snoc.1 x.property).imp (h₁ x).2 (h₂ x).2⟩,
    fun {l R t} ht => ?_⟩
  simp only [h₁, h₂]
  by_contra! h
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h
  exact far ((mem_ball_snoc.1 (t j).property).resolve_right hj)
    ((mem_ball_snoc.1 (t i).property).resolve_left hi)
    (edist_le_one_of_relMap (L := L) (M := M) (R := R) (t := fun p => (t p : M)) ht j i)

omit [Finite (Σ l, L.Relations l)] in
private theorem nbhdTuple_snoc {k : ℕ} (a : Fin k → M) (c : M) (r : ℕ) :
    nbhdTuple L (Fin.snoc a c : Fin (k + 1) → M) r =
      Sum.elim (Substructure.inclusion (nbhd_le_snoc a c r) ∘ nbhdTuple L a r)
        (Substructure.inclusion (nbhd_const_le_snoc a c r) ∘ nbhdTuple L (fun _ : Fin 1 => c) r) ∘
          (Fin.snoc Sum.inl (Sum.inr 0) : Fin (k + 1) → Fin k ⊕ Fin 1) := by
  refine funext (Fin.lastCases ?_ fun i => ?_) <;> refine Subtype.ext ?_ <;> simp

omit [Finite (Σ l, L.Relations l)] in
/-- Equivalent neighborhoods of tuples and of points far from them combine. -/
private theorem NbhdEquiv.snoc {n k r : ℕ} {a : Fin k → M} {b : Fin k → N} {c : M} {d : N}
    (h : NbhdEquiv L n r a b) (h' : NbhdEquiv L n r (fun _ : Fin 1 => c) fun _ : Fin 1 => d)
    (hc : c ∉ ball L a (2 * r + 1)) (hd : d ∉ ball L b (2 * r + 1)) :
    NbhdEquiv L n r (Fin.snoc a c : Fin (k + 1) → M) (Fin.snoc b d : Fin (k + 1) → N) := by
  rw [NbhdEquiv, nbhdTuple_snoc, nbhdTuple_snoc]
  exact DuplicatorWins.disjointUnion (isDisjointUnion_nbhd hc) (isDisjointUnion_nbhd hd) h h' _

/-! ### One move of the game -/

/-- `s` points whose radius-`r` neighborhoods have type `T`, at pairwise distance more than
`2(2r + 1)`. -/
private theorem realize_basicLocal_typeFormula {m r s : ℕ} {T : RankType L m 1} :
    M ⊨ basicLocal (2 * r + 1) s (relativizeBall r (typeFormula T)) ↔ ∃ z : Fin s → M,
      (∀ i, rankType m (nbhdTuple L (fun _ : Fin 1 => z i) r) = T) ∧ ∀ i j, i < j →
        ((2 * (2 * r + 1) : ℕ) : ℕ∞) < (gaifmanGraph L M).edist (z i) (z j) := by
  rw [realize_basicLocal]
  refine exists_congr fun z => and_congr (forall_congr' fun i => ?_) Iff.rfl
  rw [realize_relativizeBall, realize_typeFormula, rankType_eq_iff.2 (nbhdEquiv_val (l := 0)
    (fun j => mem_ball_self (L := L) (fun _ => z i) 0 j) (by omega) m)]
  exact Iff.rfl

/-- The answer to one move. Let the radius-`(7r + 3)` neighborhoods of `a` and `b` be equivalent
for sufficiently many rounds, and let `N` satisfy the basic local sentences of radius `2r + 1`,
with at most `k + 1` points and given by a rank-`m` type, that `M` satisfies. Then each `c` has a
counterpart `d` such that the radius-`r` neighborhoods of `a, c` and `b, d` are equivalent for `m`
rounds. -/
private theorem exists_forall_nbhdEquiv_snoc (m r k : ℕ) : ∃ n, ∀ (M N : Type w) [L.Structure M]
    [L.Structure N] (a : Fin k → M) (b : Fin k → N), NbhdEquiv L n (7 * r + 3) a b →
      (∀ (T : RankType L m 1), ∀ e ≤ k,
        M ⊨ basicLocal (2 * r + 1) (e + 1) (relativizeBall r (typeFormula T)) →
          N ⊨ basicLocal (2 * r + 1) (e + 1) (relativizeBall r (typeFormula T))) →
      ∀ c, ∃ d, NbhdEquiv L m r (Fin.snoc a c : Fin (k + 1) → M)
        (Fin.snoc b d : Fin (k + 1) → N) := by
  have near := eventually_exists_append.{u, v, w, w} (L := L) m r (3 * (2 * r + 1)) 0
    (R := 7 * r + 3) 1 k (k + 1) (by omega) (by omega)
  have self := eventually_exists_append.{u, v, w, w} (L := L) m r 0 0 (R := 7 * r + 3) 0 k k
    (by omega) (by omega)
  have scat := (Set.finite_Iic k).eventually_all.2 fun e _ =>
    eventually_exists_append.{u, v, w, w} (L := L) m r (2 * r + 1) (2 * (2 * r + 1))
      (R := 7 * r + 3) e k 1 (by omega) (by omega)
  obtain ⟨n, near, self, scat⟩ := (near.and (self.and scat)).exists
  refine ⟨n, fun M N _ _ a b hab hS c => ?_⟩
  by_cases hc : c ∈ ball L a (3 * (2 * r + 1))
  · obtain ⟨w, -, hw, -⟩ := near M N a b hab (fun _ => c) fun _ => hc
    refine ⟨w 0, ?_⟩
    simpa only [Function.comp_id, Fin.append_right_eq_snoc] using hw id
  obtain ⟨d, hd, hdc⟩ : ∃ d, d ∉ ball L b (2 * r + 1) ∧ rankType (L := L) m
      (nbhdTuple L (fun _ : Fin 1 => d) r) = rankType m (nbhdTuple L (fun _ : Fin 1 => c) r) := by
    by_contra! hno
    have scattered : ∀ e ≤ k + 1, ∃ y : Fin e → N, (∀ j, rankType (L := L) m
        (nbhdTuple L (fun _ : Fin 1 => y j) r) = rankType m (nbhdTuple L (fun _ : Fin 1 => c) r)) ∧
          ∀ i j, i < j →
            ((2 * (2 * r + 1) : ℕ) : ℕ∞) < (gaifmanGraph L N).edist (y i) (y j) := by
      intro e he
      induction e with
      | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
      | succ e ih =>
        obtain ⟨y, hyT, hy⟩ := ih (by omega)
        obtain ⟨x, hx, hxy, hdist⟩ := scat e (by simpa using he) N M b a hab.symm y
          fun j => by_contra fun h => hno _ h (hyT j)
        refine realize_basicLocal_typeFormula.1 (hS _ e (by omega)
          (realize_basicLocal_typeFormula.2 ⟨Fin.snoc x c, fun j => ?_, fun i j => ?_⟩))
        · refine j.lastCases (by rw [Fin.snoc_last]) fun j => ?_
          have := hxy fun _ => Fin.natAdd k j
          simp only [Function.comp_def, Fin.append_right] at this
          rw [Fin.snoc_castSucc, ← hyT j]
          exact (rankType_eq_iff.2 this).symm
        refine j.lastCases (fun hi => ?_) fun j hij => ?_
        · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi.ne
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          refine not_le.1 fun h => hc ?_
          exact (by omega : 2 * r + 1 + 2 * (2 * r + 1) = 3 * (2 * r + 1)) ▸
            mem_ball_of_edist_le (hx i) h
        · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans (Fin.castSucc_lt_last j)).ne
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact not_le.1 fun h => (hy i j (by simpa using hij)).not_ge ((hdist i j).2 h)
    obtain ⟨y, hyT, hy⟩ := scattered (k + 1) le_rfl
    choose f hf using fun j => mem_ball.1 (by_contra fun h => hno (y j) h (hyT j))
    obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hfij.symm (hij.lt_or_gt.resolve_left hlt)
    refine (hy i j hlt).not_ge (SimpleGraph.edist_triangle (v := b (f i)) |>.trans ?_)
    rw [two_mul, Nat.cast_add]
    exact add_le_add (SimpleGraph.edist_comm ▸ hf i) (hfij ▸ hf j)
  refine ⟨d, NbhdEquiv.snoc ?_ (rankType_eq_iff.1 hdc.symm)
    (fun h => hc (ball_mono (by omega) h)) hd⟩
  obtain ⟨w, -, hw, -⟩ := self M N a b hab Fin.elim0 fun j => j.elim0
  simpa only [Function.comp_def, Fin.append_left] using hw (Fin.castAdd 0)

end Neighborhood

/-! ### The normal form -/

section NormalForm

variable {α : Type*}

/-- Boolean combinations of the formulas in `S`: the formulas built from `S` and `⊥` with
implication, through which Mathlib defines the other connectives. -/
inductive IsBooleanCombination (S : Set (L.Formula α)) : L.Formula α → Prop
  /-- Each formula of `S` is a Boolean combination. -/
  | of {φ : L.Formula α} (h : φ ∈ S) : IsBooleanCombination S φ
  /-- The empty disjunction. -/
  | falsum : IsBooleanCombination S ⊥
  /-- Closure under implication. -/
  | imp {φ ψ : L.Formula α} (h₁ : IsBooleanCombination S φ) (h₂ : IsBooleanCombination S ψ) :
      IsBooleanCombination S (φ.imp ψ)

namespace IsBooleanCombination

variable {S S' : Set (L.Formula α)} {φ ψ : L.Formula α}

theorem mono (h : IsBooleanCombination S φ) (hS : S ⊆ S') : IsBooleanCombination S' φ := by
  induction h with
  | of h => exact .of (hS h)
  | falsum => exact .falsum
  | imp _ _ h₁ h₂ => exact .imp h₁ h₂

theorem not (h : IsBooleanCombination S φ) : IsBooleanCombination S φ.not := h.imp falsum

theorem inf (h₁ : IsBooleanCombination S φ) (h₂ : IsBooleanCombination S ψ) :
    IsBooleanCombination S (φ ⊓ ψ) := (h₁.imp h₂.not).not

theorem sup (h₁ : IsBooleanCombination S φ) (h₂ : IsBooleanCombination S ψ) :
    IsBooleanCombination S (φ ⊔ ψ) := h₁.not.imp h₂

theorem iInf {ι : Type*} [Finite ι] {f : ι → L.Formula α}
    (h : ∀ i, IsBooleanCombination S (f i)) : IsBooleanCombination S (Formula.iInf f) := by
  have (l : List ι) : IsBooleanCombination S ((l.map f).foldr (· ⊓ ·) ⊤) := by
    induction l with
    | nil => exact falsum.not
    | cons i l ih => exact (h i).inf ih
  exact this _

theorem iSup {ι : Type*} [Finite ι] {f : ι → L.Formula α}
    (h : ∀ i, IsBooleanCombination S (f i)) : IsBooleanCombination S (Formula.iSup f) := by
  have (l : List ι) : IsBooleanCombination S ((l.map f).foldr (· ⊔ ·) ⊥) := by
    induction l with
    | nil => exact falsum
    | cons i l ih => exact (h i).sup ih
  exact this _

end IsBooleanCombination

/-- If the truth values of finitely many formulas determine that of `φ`, in all structures whose
universe satisfies `K`, then `φ` is equivalent there to a Boolean combination of them. -/
private theorem exists_isBooleanCombination {S : Set (L.Formula α)} (hS : S.Finite)
    (K : Type w → Prop) (φ : L.Formula α) (h : ∀ (M N : Type w) [L.Structure M] [L.Structure N]
      (x : α → M) (y : α → N), K M → K N → (∀ ψ ∈ S, ψ.Realize x ↔ ψ.Realize y) →
        φ.Realize x → φ.Realize y) :
    ∃ φ', IsBooleanCombination S φ' ∧ ∀ (M : Type w) [L.Structure M] (x : α → M), K M →
      (φ.Realize x ↔ φ'.Realize x) := by
  classical
  have := hS.to_subtype
  let lit (τ : Set S) (ψ : S) : L.Formula α := if ψ ∈ τ then ψ.val else ψ.val.not
  have hlit {M : Type w} [L.Structure M] (x : α → M) (τ : Set S) :
      (∀ ψ, (lit τ ψ).Realize x) ↔ {ψ : S | ψ.val.Realize x} = τ := by
    rw [Set.ext_iff]
    refine forall_congr' fun ψ => ?_
    by_cases hψ : ψ ∈ τ <;> simp [lit, hψ]
  let T : Set (Set S) := {τ | ∃ (M : Type w) (_ : L.Structure M) (x : α → M), K M ∧
    φ.Realize x ∧ {ψ : S | ψ.val.Realize x} = τ}
  refine ⟨Formula.iSup fun τ : T => Formula.iInf (lit τ), .iSup fun τ => .iInf fun ψ => ?_,
    fun M _ x hM => ?_⟩
  · by_cases hψ : ψ ∈ τ.val
    · simpa only [lit, hψ, ite_true] using .of ψ.property
    · simpa only [lit, hψ, ite_false] using .not (.of ψ.property)
  · simp only [Formula.realize_iSup, Formula.realize_iInf, hlit]
    constructor
    · exact fun hx => ⟨⟨_, M, _, x, hM, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨_, N, _, y, hN, hy, rfl⟩, hτ⟩
      exact h N M y x hN hM (fun ψ hψ => (Set.ext_iff.1 hτ ⟨ψ, hψ⟩).symm) hy

variable [Finite (Σ l, L.Relations l)]

variable (L) in
/-- The basic local sentences of radius at most `ρ` with at most `s` points, the set `LS(ρ, s)` of
[Gaifman, p. 115][Gaifman1982]. The sentence with `0` points, which holds everywhere, is
included. -/
@[expose] def basicLocalSentences (ρ s : ℕ) : Set L.Sentence :=
  {σ | ∃ r ≤ ρ, ∃ t ≤ s, ∃ χ : L.Formula (Fin 1), σ = basicLocal r t χ}

theorem basicLocalSentences_mono {ρ ρ' s s' : ℕ} (hρ : ρ ≤ ρ') (hs : s ≤ s') :
    basicLocalSentences L ρ s ⊆ basicLocalSentences L ρ' s' :=
  fun _ ⟨r, hr, t, ht, χ, h⟩ => ⟨r, hr.trans hρ, t, ht.trans hs, χ, h⟩

variable [L.IsRelational]

/-- The normal form as a statement about games: if large neighborhoods of `a` and `b` are equivalent
for sufficiently many rounds, and `M` and `N` agree on finitely many basic local sentences, then
Duplicator wins the `q`-round game. -/
private theorem exists_forall_duplicatorWins : ∀ q k : ℕ,
    ∃ S ⊆ basicLocalSentences L (7 ^ q / 7) (q + k), S.Finite ∧ ∃ n, ∀ (M N : Type w)
      [L.Structure M] [L.Structure N] (a : Fin k → M) (b : Fin k → N),
        NbhdEquiv L n ((7 ^ q - 1) / 2) a b → (∀ σ ∈ S, M ⊨ σ ↔ N ⊨ σ) → DuplicatorWins L q a b
  | 0, k => ⟨∅, Set.empty_subset _, Set.finite_empty, 0, fun M N _ _ a b h _ =>
      duplicatorWins_zero.2 h.partialIso⟩
  | q + 1, k => by
    obtain ⟨S, hS, hfin, m, hm⟩ := exists_forall_duplicatorWins q (k + 1)
    obtain ⟨n, hn⟩ := exists_forall_nbhdEquiv_snoc.{u, v, w} (L := L) m ((7 ^ q - 1) / 2) k
    obtain ⟨j, hj⟩ : Odd (7 ^ q) := Odd.pow (by decide)
    have hr : (7 ^ q - 1) / 2 = j := by omega
    have hR : (7 ^ (q + 1) - 1) / 2 = 7 * j + 3 := by rw [pow_succ]; omega
    rw [hr] at hm hn
    rw [hR]
    let σ (p : RankType L m 1 × Fin (k + 1)) : L.Sentence :=
      basicLocal (2 * j + 1) (p.2 + 1) (relativizeBall j (typeFormula p.1))
    have forth (M N : Type w) [L.Structure M] [L.Structure N] (a : Fin k → M) (b : Fin k → N)
        (hab : NbhdEquiv L n (7 * j + 3) a b) (h : ∀ τ ∈ S ∪ Set.range σ, M ⊨ τ ↔ N ⊨ τ) (c : M) :
        ∃ d, DuplicatorWins L q (Fin.snoc a c : Fin (k + 1) → M) (Fin.snoc b d) := by
      obtain ⟨d, hd⟩ := hn M N a b hab
        (fun T e he => (h _ (.inr ⟨(T, ⟨e, by omega⟩), rfl⟩)).1) c
      exact ⟨d, hm _ _ _ _ hd fun τ hτ => h τ (.inl hτ)⟩
    refine ⟨S ∪ Set.range σ, Set.union_subset (hS.trans (basicLocalSentences_mono
      (by rw [pow_succ]; omega) (by omega))) ?_,
      hfin.union (Set.finite_range σ), n, fun M N _ _ a b hab h => duplicatorWins_succ.2
        ⟨hab.partialIso, forth M N a b hab h, fun d => ?_⟩⟩
    · rintro _ ⟨⟨T, e⟩, rfl⟩
      exact ⟨2 * j + 1, by rw [pow_succ]; omega, e + 1, by omega, _, rfl⟩
    · exact (forth N M b a hab.symm (fun τ hτ => (h τ hτ).symm) d).imp fun _ h => h.symm

/-- **Gaifman's normal form theorem** ([Gaifman, Main Theorem, pp. 109–110][Gaifman1982];
[Libkin, Theorem 4.22][Libkin2004]). Over a finite relational vocabulary, every first-order formula
`φ` of quantifier rank `n` with `k` free variables is equivalent, in all structures, to a Boolean
combination of

* formulas whose quantifiers range over the ball of radius `(7 ^ n - 1) / 2` around the free
  variables, and
* basic local sentences of radius at most `7 ^ (n - 1)` with at most `n + k` points.

The bound `7 ^ n / 7` is `7 ^ (n - 1)` for `n ≥ 1` and `0` for `n = 0`. -/
theorem exists_gaifmanNormalForm {k : ℕ} (φ : L.Formula (Fin k)) :
    ∃ φ' : L.Formula (Fin k), IsBooleanCombination
        ({ψ | ∃ χ : L.Formula (Fin k), ψ = relativizeBall ((7 ^ quantifierRank φ - 1) / 2) χ} ∪
          Formula.relabel Empty.elim ''
            basicLocalSentences L (7 ^ quantifierRank φ / 7) (quantifierRank φ + k)) φ' ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin k → M), φ.Realize a ↔ φ'.Realize a := by
  obtain ⟨S, hS, hfin, n, hn⟩ :=
    exists_forall_duplicatorWins.{u, v, w} (L := L) (quantifierRank φ) k
  have hrel (σ : L.Sentence) {M : Type w} [L.Structure M] (a : Fin k → M) :
      (Formula.relabel Empty.elim σ : L.Formula (Fin k)).Realize a ↔ M ⊨ σ := by
    rw [Formula.realize_relabel, Sentence.Realize, Subsingleton.elim (a ∘ Empty.elim) default]
  obtain ⟨φ', h1, h2⟩ := exists_isBooleanCombination.{u, v, w}
    (S := (Set.range fun T : RankType L n k => relativizeBall ((7 ^ quantifierRank φ - 1) / 2)
      (typeFormula T)) ∪ Formula.relabel Empty.elim '' S)
    ((Set.finite_range _).union (hfin.image _)) (fun _ => True) φ fun M N _ _ a b _ _ h => by
      refine ((hn M N a b (rankType_eq_iff.1 (Eq.symm ?_)) fun σ hσ => ?_).formula_realize_iff
        le_rfl).1
      · exact realize_typeFormula.1 ((h _ (.inl ⟨rankType n (nbhdTuple L a _), rfl⟩)).1
          (realize_typeFormula.2 rfl))
      · rw [← hrel σ a, ← hrel σ b]
        exact h _ (.inr ⟨σ, hσ, rfl⟩)
  refine ⟨φ', h1.mono (Set.union_subset_union ?_ (Set.image_mono hS)),
    fun M _ a => h2 M a trivial⟩
  rintro _ ⟨T, rfl⟩
  exact ⟨_, rfl⟩

/-- All empty structures satisfy the same Boolean combinations of basic local sentences. So
`[Nonempty M]` is needed in `exists_gaifmanNormalForm_sentence`: two empty structures may disagree
on a relation symbol of arity `0`. -/
private example [IsEmpty M] [IsEmpty N] {ρ s : ℕ} {φ : L.Sentence}
    (h : IsBooleanCombination (basicLocalSentences L ρ s) φ) : M ⊨ φ ↔ N ⊨ φ := by
  induction h with
  | of h =>
    obtain ⟨r, -, t, -, χ, rfl⟩ := h
    rw [realize_basicLocal, realize_basicLocal]
    cases t with
    | zero => simp
    | succ t => exact iff_of_false (fun ⟨z, _⟩ => isEmptyElim (z 0)) fun ⟨z, _⟩ => isEmptyElim (z 0)
  | falsum => exact Iff.rfl
  | imp _ _ h₁ h₂ => exact imp_congr h₁ h₂

/-- **Gaifman's normal form theorem for sentences** ([Gaifman, Main Theorem, pp. 109–110]
[Gaifman1982]; [Libkin, Theorem 4.22][Libkin2004]). Over a finite relational vocabulary, every
first-order sentence of quantifier rank `n` is equivalent, in all nonempty structures, to a Boolean
combination of basic local sentences of radius at most `7 ^ (n - 1)` with at most `n` points. For
`n = 0`, where `φ` is a combination of relation symbols of arity `0`, the radius is `0` and one
point is needed: such a symbol `P` becomes `∃ x, P`. -/
theorem exists_gaifmanNormalForm_sentence (φ : L.Sentence) :
    ∃ φ' : L.Sentence, IsBooleanCombination
        (basicLocalSentences L (7 ^ quantifierRank φ / 7) (max (quantifierRank φ) 1)) φ' ∧
      ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ φ ↔ M ⊨ φ' := by
  obtain ⟨S, hS, hfin, n, hn⟩ :=
    exists_forall_duplicatorWins.{u, v, w} (L := L) (quantifierRank φ) 0
  obtain ⟨φ', h1, h2⟩ := exists_isBooleanCombination.{u, v, w}
    (S := S ∪ Set.range fun T : RankType L 0 1 => basicLocal 0 1 (typeFormula T))
    (hfin.union (Set.finite_range _)) Nonempty φ fun M N _ _ x y hM hN h => by
      obtain rfl : x = default := Subsingleton.elim _ _
      obtain rfl : y = default := Subsingleton.elim _ _
      have z := Classical.arbitrary M
      obtain ⟨z', hz', -⟩ := realize_basicLocal.1 ((h _ (.inr ⟨rankType 0
        (nbhdTuple L (fun _ : Fin 1 => z) 0), rfl⟩)).1 (realize_basicLocal.2
          ⟨fun _ => z, fun _ => realize_typeFormula.2 rfl, fun i j hij => by omega⟩))
      have hz : NbhdEquiv L 0 0 (fun _ : Fin 1 => z) fun _ : Fin 1 => z' 0 :=
        rankType_eq_iff.1 (realize_typeFormula.1 (hz' 0)).symm
      have empty {X : Type w} [L.Structure X] (r : ℕ) (x : X) :
          x ∉ ball L (default : Fin 0 → X) r := fun hx =>
        (mem_ball.1 hx).elim fun i _ => i.elim0
      have iso (r : ℕ) : IsNbhdIso L r (default : Fin 0 → M) default fun _ => z' 0 := by
        refine ⟨⟨fun x hx => (empty r x hx).elim, fun x hx => (empty r x hx).elim,
          fun x hx => (empty r x hx).elim⟩, fun i => i.elim0, fun {l} R t ht => ?_⟩
        cases l with
        | zero =>
          rw [Subsingleton.elim t ((fun _ : Fin 1 => z) ∘ Fin.elim0)]
          exact (hz.partialIso.relMap_iff R Fin.elim0).symm
        | succ l => exact (empty r _ (ht 0)).elim
      exact (duplicatorWins_iff_forall_sentence.1 (hn M N _ _ ((iso _).nbhdEquiv n)
        fun σ hσ => h σ (.inl hσ)) φ le_rfl).1
  refine ⟨φ', h1.mono (Set.union_subset (hS.trans (basicLocalSentences_mono le_rfl
    (le_max_left _ _))) ?_), fun M _ hM => h2 M default hM⟩
  rintro _ ⟨T, rfl⟩
  exact ⟨0, Nat.zero_le _, 1, le_max_right _ _, _, rfl⟩

end NormalForm

end Cslib.Logic.FO.Locality
