/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import Mathlib.Data.Finsupp.Weight
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Logics.Propositional.Algebraic.Boolean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Boolean box inequalities, single-variable restriction, and multilinear normal form

Shared algebraic primitives over the Boolean cube `{0, 1} ^ V` used by primal size–degree tradeoffs
for Polynomial Calculus, Positivstellensatz, and static Sherali–Adams:

* **Box inequalities and active-variable support:** `boxIneqsOn`, `boolAxiomsOn`, `SupportedOn`,
  and `cnfIneqs_eq_clauseIneqs_union_boxIneqs` (extending `boxIneqs` and `booleanAxioms`).
* **Single-variable Boolean restriction:** `restrictPoly v b` substituting `0` or `1` for `X v`,
  together with degree bounds, support contraction, Boolean-axiom vanishing, `(1 - X v)` restriction
  cancellation (`one_sub_X_mul_sub_restrictPoly_false`), affine restriction identities
  (`affine_sub_restrict_false`, `affine_sub_restrict_true`), and preimage/sign helpers on
  restricted inequality sets (`restrictedIneqs_const_nonneg`, `restrictedIneqs_exists_preimage`).
* **Multilinear normal form modulo `X v ^ 2 - X v`:** `mlMonom` and `mlPoly`, commuting with
  `restrictPoly`, annihilating multiples of Boolean axioms, and admitting an exact bounded-degree
  stepwise decomposition (`exists_boolAxiom_steps_sub_mlMonom`, `exists_eqTerms_sub_mlPoly`,
  `exists_eqTerms_of_mlPoly_eq_zero`).
* **Wide multilinear monomials and greedy hit-tree induction:** `wideMonoms`,
  `exists_var_in_many_wide`, and `wideMonoms_hitTree_induction`
  ([Impagliazzo, Pudlák and Sgall, Theorem 6.2][ImpagliazzoPudlakSgall1999];
  [Atserias and Hakoniemi][AtseriasHakoniemi2019]).

## Main definitions

* `Cslib.Logic.PL.SOS.Psatz.SupportedOn`, `Cslib.Logic.PL.SOS.Psatz.boxIneqsOn`,
  `Cslib.Logic.PL.SOS.Psatz.boolAxiomsOn`: active-variable support and restricted constraint sets.
* `Cslib.Logic.PL.SOS.Psatz.restrictPoly`: single-variable Boolean restriction homomorphism.
* `Cslib.Logic.PL.SOS.Psatz.mlMonom`, `Cslib.Logic.PL.SOS.Psatz.mlPoly`: squarefree monomial core
  and multilinear normal form modulo `X v ^ 2 - X v`.
* `Cslib.Logic.PL.SOS.Psatz.wideMonoms`: squarefree monomials of degree `> d` occurring in the
  multilinearized supports of a polynomial list.

## Main results

* `Cslib.Logic.PL.SOS.Psatz.one_sub_X_mul_sub_restrictPoly_false`: `(1 - X v) * (p - p|_{X v = 0})`
  decomposes as bounded-degree monomial multiples of `boolAxiom v`.
* `Cslib.Logic.PL.SOS.Psatz.exists_boolAxiom_steps_sub_mlMonom`,
  `Cslib.Logic.PL.SOS.Psatz.exists_eqTerms_sub_mlPoly`: bounded-degree reduction to `mlMonom` and
  `mlPoly` modulo active Boolean axioms.
* `Cslib.Logic.PL.SOS.Psatz.wideMonoms_hitTree_induction`: abstract greedy pigeonhole hit-tree
  induction over wide multilinear monomials.

## References

* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
* [A. Atserias, T. Hakoniemi, *Size-degree trade-offs for sums-of-squares and Positivstellensatz
  proofs*][AtseriasHakoniemi2019]
-/

public section

namespace Cslib.Logic.PL

open Finset MvPolynomial Cslib.Logic.PL.Algebraic

namespace SOS.Psatz

/-! ### 1. Boolean box inequalities and active-variable support -/

section BoxAndSupport

variable {V R : Type*} [CommRing R]

theorem cnfIneqs_eq_clauseIneqs_union_boxIneqs [DecidableEq V] (φ : CNF V) :
    (cnfIneqs φ : Set (MvPolynomial V R)) =
      ((fun c : Clause V => (c.toIneq.toPoly : MvPolynomial V R)) '' {c | c ∈ φ}) ∪
        boxIneqs V R := by
  refine Set.Subset.antisymm ?_ ?_
  · exact forall_mem_cnfIneqs_iff.2 ⟨fun c hc => Or.inl ⟨c, hc, rfl⟩,
      fun v => Or.inr (X_mem_boxIneqs v), fun v => Or.inr (one_sub_X_mem_boxIneqs v)⟩
  · rintro _ (⟨c, hc, rfl⟩ | hbox)
    exacts [toPoly_mem_cnfIneqs hc, boxIneqs_subset_cnfIneqs φ hbox]

/-- `p` depends only on variables in the active set `S`. -/
@[expose] def SupportedOn (S : Finset V) (p : MvPolynomial V R) : Prop :=
  ∀ m ∈ p.support, m.support ⊆ S

theorem supportedOn_zero (S : Finset V) : SupportedOn S (0 : MvPolynomial V R) := by
  intro m hm; simp at hm

theorem supportedOn_C (S : Finset V) (c : R) : SupportedOn S (C c : MvPolynomial V R) := by
  intro m hm
  rw [← monomial_zero'] at hm
  have hm0 : m = 0 := Finset.mem_singleton.mp (support_monomial_subset hm)
  subst hm0; simp

theorem supportedOn_one (S : Finset V) : SupportedOn S (1 : MvPolynomial V R) :=
  supportedOn_C S 1

theorem supportedOn_X {S : Finset V} {v : V} (hv : v ∈ S) :
    SupportedOn S (X v : MvPolynomial V R) := by
  intro m hm
  have hm' : m = Finsupp.single v 1 := Finset.mem_singleton.mp (support_monomial_subset hm)
  subst hm'
  exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hv)

theorem supportedOn_add {S : Finset V} {p q : MvPolynomial V R}
    (hp : SupportedOn S p) (hq : SupportedOn S q) : SupportedOn S (p + q) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with h | h
  exacts [hp m h, hq m h]

theorem supportedOn_neg {S : Finset V} {p : MvPolynomial V R} (hp : SupportedOn S p) :
    SupportedOn S (-p) := by
  intro m hm; rw [support_neg] at hm; exact hp m hm

theorem supportedOn_sub {S : Finset V} {p q : MvPolynomial V R}
    (hp : SupportedOn S p) (hq : SupportedOn S q) : SupportedOn S (p - q) := by
  rw [sub_eq_add_neg]; exact supportedOn_add hp (supportedOn_neg hq)

theorem supportedOn_mul {S : Finset V} {p q : MvPolynomial V R}
    (hp : SupportedOn S p) (hq : SupportedOn S q) : SupportedOn S (p * q) := by
  classical
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul p q hm)
  exact Finsupp.support_add.trans (Finset.union_subset (hp m₁ hm₁) (hq m₂ hm₂))

theorem supportedOn_pow {S : Finset V} {p : MvPolynomial V R} (hp : SupportedOn S p) (n : ℕ) :
    SupportedOn S (p ^ n) := by
  induction n with
  | zero => exact supportedOn_one S
  | succ n ih => rw [pow_succ]; exact supportedOn_mul ih hp

theorem supportedOn_finset_sum {ι : Type*} {S : Finset V} {t : Finset ι}
    {f : ι → MvPolynomial V R} (hf : ∀ i ∈ t, SupportedOn S (f i)) :
    SupportedOn S (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact supportedOn_zero S
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact supportedOn_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem supportedOn_finset_prod {ι : Type*} {S : Finset V} {t : Finset ι}
    {f : ι → MvPolynomial V R} (hf : ∀ i ∈ t, SupportedOn S (f i)) :
    SupportedOn S (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact supportedOn_one S
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact supportedOn_mul (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem supportedOn_list_sum {S : Finset V} {L : List (MvPolynomial V R)}
    (hL : ∀ p ∈ L, SupportedOn S p) : SupportedOn S L.sum := by
  induction L with
  | nil => simp only [List.sum_nil]; exact supportedOn_zero S
  | cons p L ih =>
    rw [List.sum_cons]
    exact supportedOn_add (hL p List.mem_cons_self)
      (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))

theorem supportedOn_mono {S T : Finset V} (hST : S ⊆ T) {p : MvPolynomial V R}
    (hp : SupportedOn S p) : SupportedOn T p :=
  fun m hm => (hp m hm).trans hST

/-- Boolean box inequalities `X u ≥ 0`, `1 - X u ≥ 0` restricted to variables `u ∈ S`. -/
@[expose] noncomputable def boxIneqsOn (S : Finset V) (R : Type*) [CommRing R] :
    Set (MvPolynomial V R) :=
  {p | ∃ u ∈ S, p = X u ∨ p = 1 - X u}

/-- Boolean axioms `X u ^ 2 - X u = 0` restricted to variables `u ∈ S`. -/
@[expose] noncomputable def boolAxiomsOn (S : Finset V) (R : Type*) [CommRing R] :
    Set (MvPolynomial V R) :=
  {p | ∃ u ∈ S, p = X u ^ 2 - X u}

theorem boxIneqsOn_univ [Fintype V] :
    boxIneqsOn (Finset.univ : Finset V) R = boxIneqs V R := by
  ext p
  rw [mem_boxIneqs]
  simp only [boxIneqsOn, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, rfl | rfl⟩
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨u, rfl⟩
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact ⟨u, Or.inl rfl⟩
    · exact ⟨u, Or.inr rfl⟩

theorem boolAxiomsOn_univ [Fintype V] :
    boolAxiomsOn (Finset.univ : Finset V) R = booleanAxioms V R := by
  ext p
  rw [mem_booleanAxioms]
  simp only [boolAxiomsOn, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩

theorem totalDegree_le_iff_degree {p : MvPolynomial V R} {d : ℕ} :
    p.totalDegree ≤ d ↔ ∀ m ∈ p.support, m.degree ≤ d := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  rfl

theorem totalDegree_one_sub_X_le (v : V) :
    (1 - X v : MvPolynomial V R).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; exact Nat.zero_le 1)
    (totalDegree_X_le v))

theorem totalDegree_one_sub_X [Nontrivial R] (v : V) :
    (1 - X v : MvPolynomial V R).totalDegree = 1 := by
  classical
  refine le_antisymm (totalDegree_one_sub_X_le v) ?_
  have h0 : Finsupp.single v 1 ≠ (0 : V →₀ ℕ) := Finsupp.single_ne_zero.2 one_ne_zero
  have hc : (1 - X v : MvPolynomial V R).coeff (Finsupp.single v 1) ≠ 0 := by
    rw [AddMonoidAlgebra.coeff_sub_apply, coeff_one, coeff_X, ite_eq_right h0.symm,
      ite_eq_left rfl, zero_sub]
    exact neg_ne_zero.2 one_ne_zero
  simpa only [Finsupp.sum_single_index] using le_totalDegree (mem_support_iff.2 hc)

theorem totalDegree_boxIneqsOn_le {S : Finset V} {f : MvPolynomial V R}
    (hf : f ∈ boxIneqsOn S R) : f.totalDegree ≤ 1 := by
  obtain ⟨u, _, rfl | rfl⟩ := hf
  · exact totalDegree_X_le u
  · exact totalDegree_one_sub_X_le u

theorem supportedOn_boxIneqsOn {S : Finset V} {f : MvPolynomial V R}
    (hf : f ∈ boxIneqsOn S R) : SupportedOn S f := by
  obtain ⟨u, hu, rfl | rfl⟩ := hf
  · exact supportedOn_X hu
  · exact supportedOn_sub (supportedOn_one S) (supportedOn_X hu)

theorem totalDegree_list_sum_le {L : List (MvPolynomial V R)} {d : ℕ}
    (hL : ∀ p ∈ L, p.totalDegree ≤ d) : L.sum.totalDegree ≤ d := by
  induction L with
  | nil => simp only [List.sum_nil, totalDegree_zero, Nat.zero_le]
  | cons p L ih =>
    rw [List.sum_cons]
    exact (totalDegree_add _ _).trans
      (max_le (hL p List.mem_cons_self) (ih fun q hq => hL q (List.mem_cons_of_mem _ hq)))

end BoxAndSupport

/-! ### 2. Single-variable Boolean restriction -/

section RestrictPoly

variable {V R : Type*} [CommRing R]

/-- Substituting `0` (`false`) or `1` (`true`) for a single variable `v`. -/
@[expose] noncomputable def restrictPoly [DecidableEq V] (v : V) (b : Bool) :
    MvPolynomial V R →ₐ[R] MvPolynomial V R :=
  MvPolynomial.aeval fun u => if u = v then (if b then 1 else 0) else X u

theorem restrictPoly_X_eq [DecidableEq V] (v : V) (b : Bool) :
    restrictPoly (R := R) v b (X v) = if b then 1 else 0 := by
  simp only [restrictPoly, aeval_X, ↓reduceIte]

theorem restrictPoly_X_ne [DecidableEq V] {v u : V} (h : u ≠ v) (b : Bool) :
    restrictPoly (R := R) v b (X u) = X u := by
  simp only [restrictPoly, aeval_X, h, ↓reduceIte]

theorem restrictPoly_boolAxiom_self [DecidableEq V] (v : V) (b : Bool) :
    restrictPoly (R := R) v b (X v ^ 2 - X v) = 0 := by
  cases b <;> simp [restrictPoly_X_eq]

theorem restrictPoly_boolAxiom_ne [DecidableEq V] {v u : V} (h : u ≠ v) (b : Bool) :
    restrictPoly (R := R) v b (X u ^ 2 - X u) = X u ^ 2 - X u := by
  simp [restrictPoly_X_ne h]

theorem totalDegree_restrictPoly_le [DecidableEq V] (v : V) (b : Bool)
    (p : MvPolynomial V R) : (restrictPoly v b p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_aeval_le (fun u => ?_) p
  split_ifs
  · rw [totalDegree_one]; exact Nat.zero_le 1
  · rw [totalDegree_zero]; exact Nat.zero_le 1
  · exact totalDegree_X_le u

theorem restrictPoly_monomial_false [DecidableEq V] (v : V) (m : V →₀ ℕ) (a : R) :
    restrictPoly v false (monomial m a) = if v ∈ m.support then 0 else monomial m a := by
  rw [restrictPoly, aeval_monomial, algebraMap_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hv : v ∈ m.support
  · simp only [hv, ↓reduceIte]
    have h0 : ∏ u ∈ m.support, (if u = v then (0 : MvPolynomial V R) else X u) ^ m u = 0 :=
      Finset.prod_eq_zero hv (by
        simp only [↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp hv)])
    rw [Finsupp.prod, h0, mul_zero]
  · simp only [hv, ↓reduceIte]
    have hprod : ∏ u ∈ m.support, (if u = v then (0 : MvPolynomial V R) else X u) ^ m u =
        ∏ u ∈ m.support, (X u : MvPolynomial V R) ^ m u :=
      Finset.prod_congr rfl fun u hu => by
        have hne : u ≠ v := fun h => hv (h ▸ hu)
        simp only [hne, ↓reduceIte]
    rw [monomial_eq, Finsupp.prod, Finsupp.prod, hprod]

theorem restrictPoly_monomial_true [DecidableEq V] (v : V) (m : V →₀ ℕ) (a : R) :
    restrictPoly v true (monomial m a) = monomial (m.erase v) a := by
  rw [restrictPoly, aeval_monomial, algebraMap_eq, monomial_eq]
  simp only [↓reduceIte]
  congr 1
  simp only [Finsupp.prod, Finsupp.support_erase]
  by_cases hv : v ∈ m.support
  · rw [← Finset.mul_prod_erase _ _ hv]
    simp only [↓reduceIte, one_pow, one_mul]
    exact Finset.prod_congr rfl fun u hu => by
      have hne : u ≠ v := (Finset.mem_erase.mp hu).1
      simp only [hne, ↓reduceIte, Finsupp.erase_ne hne]
  · rw [Finset.erase_eq_of_notMem hv]
    exact Finset.prod_congr rfl fun u hu => by
      have hne : u ≠ v := fun h => hv (h ▸ hu)
      simp only [hne, ↓reduceIte, Finsupp.erase_ne hne]

theorem restrictPoly_false_eq_sum [DecidableEq V] (v : V) (p : MvPolynomial V R) :
    restrictPoly v false p =
      ∑ m ∈ p.support, if v ∈ m.support then 0 else monomial m (p.coeff m) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => restrictPoly_monomial_false v m (p.coeff m)

theorem restrictPoly_true_eq_sum [DecidableEq V] (v : V) (p : MvPolynomial V R) :
    restrictPoly v true p = ∑ m ∈ p.support, monomial (m.erase v) (p.coeff m) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => restrictPoly_monomial_true v m (p.coeff m)

theorem support_restrictPoly_false_subset [DecidableEq V] (v : V) (p : MvPolynomial V R) :
    (restrictPoly v false p).support ⊆ p.support.filter fun m => v ∉ m.support := by
  intro m hm
  rw [restrictPoly_false_eq_sum] at hm
  obtain ⟨m', hm', hmm'⟩ := Finset.mem_biUnion.mp (support_sum hm)
  by_cases hv : v ∈ m'.support
  · simp only [hv, ↓reduceIte, support_zero, notMem_empty] at hmm'
  · simp only [hv, ↓reduceIte] at hmm'
    have hEq := Finset.mem_singleton.mp (support_monomial_subset hmm')
    subst hEq
    exact Finset.mem_filter.mpr ⟨hm', hv⟩

theorem support_restrictPoly_true_subset [DecidableEq V] (v : V) (p : MvPolynomial V R) :
    (restrictPoly v true p).support ⊆ p.support.image fun m => m.erase v := by
  intro m hm
  rw [restrictPoly_true_eq_sum] at hm
  obtain ⟨m', hm', hmm'⟩ := Finset.mem_biUnion.mp (support_sum hm)
  have hEq := Finset.mem_singleton.mp (support_monomial_subset hmm')
  subst hEq
  exact Finset.mem_image.mpr ⟨m', hm', rfl⟩

theorem supportedOn_restrictPoly [DecidableEq V] {v : V} {b : Bool} {S : Finset V}
    {p : MvPolynomial V R} (hp : SupportedOn S p) :
    SupportedOn (S.erase v) (restrictPoly v b p) := by
  intro m hm u hu
  cases b
  · have hfilt := Finset.mem_filter.mp (support_restrictPoly_false_subset v p hm)
    exact Finset.mem_erase.mpr ⟨fun h => hfilt.2 (h ▸ hu), hp m hfilt.1 hu⟩
  · obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp (support_restrictPoly_true_subset v p hm)
    rw [Finsupp.support_erase, Finset.mem_erase] at hu
    exact Finset.mem_erase.mpr ⟨hu.1, hp m' hm' hu.2⟩

theorem restrictPoly_eq_self_of_notMem [DecidableEq V] {v : V} {S : Finset V} (hv : v ∉ S)
    {p : MvPolynomial V R} (hp : SupportedOn S p) (b : Bool) :
    restrictPoly v b p = p := by
  cases b
  · rw [restrictPoly_false_eq_sum]
    conv_rhs => rw [p.as_sum]
    exact Finset.sum_congr rfl fun m hm => by
      have hvm : v ∉ m.support := fun h => hv (hp m hm h)
      simp only [hvm, ↓reduceIte]
  · rw [restrictPoly_true_eq_sum]
    conv_rhs => rw [p.as_sum]
    exact Finset.sum_congr rfl fun m hm => by
      have hvm : v ∉ m.support := fun h => hv (hp m hm h)
      rw [Finsupp.erase_of_notMem_support hvm]

/-- For an affine polynomial `f` (`f.totalDegree ≤ 1`),
`f - restrictPoly v false f = C (f.coeff (single v 1)) * X v`. -/
theorem affine_sub_restrict_false [DecidableEq V] {f : MvPolynomial V R}
    (hf : f.totalDegree ≤ 1) (v : V) :
    f - restrictPoly v false f = C (f.coeff (Finsupp.single v 1)) * X v := by
  have h1 : f - restrictPoly v false f =
      ∑ m ∈ f.support, if v ∈ m.support then monomial m (f.coeff m) else 0 := by
    conv_lhs => arg 1; rw [f.as_sum]
    rw [restrictPoly_false_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  rw [h1]
  have honly : ∀ m ∈ f.support, v ∈ m.support → m = Finsupp.single v 1 := fun m hm hvm => by
    have hdeg : m.degree ≤ 1 := (totalDegree_le_iff_degree.mp hf) m hm
    have hmv : 1 ≤ m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvm)
    ext u
    by_cases huv : u = v
    · subst huv
      have hle : m u ≤ m.degree := by
        change m u ≤ ∑ w ∈ m.support, m w
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hvm
      rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne huv]
      by_contra hne
      have hum : u ∈ m.support := Finsupp.mem_support_iff.mpr hne
      have hle : m u + m v ≤ m.degree := by
        change m u + m v ≤ ∑ w ∈ m.support, m w
        have hsub : ({u, v} : Finset V) ⊆ m.support := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have hsum := Finset.sum_le_sum_of_subset (f := fun w => m w) hsub
        rw [Finset.sum_pair huv] at hsum
        exact hsum
      have hu1 : 1 ≤ m u := Nat.pos_of_ne_zero hne
      omega
  by_cases hmem : Finsupp.single v 1 ∈ f.support
  · rw [Finset.sum_eq_single (Finsupp.single v 1)]
    · have hv1 : v ∈ (Finsupp.single v (1 : ℕ)).support :=
        Finsupp.mem_support_iff.mpr (by simp)
      rw [ite_eq_left hv1, X, C_mul_monomial, mul_one]
    · intro m hm hne
      by_cases hvm : v ∈ m.support
      · exact absurd (honly m hm hvm) hne
      · simp only [hvm, ↓reduceIte]
    · intro hnot; exact absurd hmem hnot
  · have hzero : f.coeff (Finsupp.single v 1) = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hzero, map_zero, zero_mul]
    refine Finset.sum_eq_zero fun m hm => ?_
    by_cases hvm : v ∈ m.support
    · exact absurd (honly m hm hvm ▸ hm) hmem
    · simp only [hvm, ↓reduceIte]

/-- For an affine polynomial `f` (`f.totalDegree ≤ 1`),
`f - restrictPoly v true f = -C (f.coeff (single v 1)) * (1 - X v)`. -/
theorem affine_sub_restrict_true [DecidableEq V] {f : MvPolynomial V R}
    (hf : f.totalDegree ≤ 1) (v : V) :
    f - restrictPoly v true f = -C (f.coeff (Finsupp.single v 1)) * (1 - X v) := by
  have h0 := affine_sub_restrict_false hf v
  have h1 : restrictPoly v true f - restrictPoly v false f = C (f.coeff (Finsupp.single v 1)) := by
    have htr := congrArg (restrictPoly v true) h0
    rw [map_sub, map_mul, restrictPoly_X_eq, ite_eq_left rfl, mul_one] at htr
    have hC : restrictPoly v true (C (f.coeff (Finsupp.single v 1))) =
        C (f.coeff (Finsupp.single v 1)) := by
      rw [restrictPoly, aeval_C, algebraMap_eq]
    rw [hC] at htr
    have hrf : restrictPoly v true (restrictPoly v false f) = restrictPoly v false f := by
      rw [restrictPoly_false_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hv
      · simp only [map_zero]
      · rw [restrictPoly_monomial_true, Finsupp.erase_of_notMem_support hv]
    rw [hrf] at htr
    exact htr
  linear_combination h0 - h1

theorem restrictedIneqs_const_nonneg [DecidableEq V] [LinearOrder R] [Nontrivial R]
    {I₀ : Set (MvPolynomial V R)} {S : Finset V} {v : V} {γ : Bool}
    (hneg : ∀ f ∈ I₀, (restrictPoly v γ f).totalDegree = 0 → 0 ≤ (restrictPoly v γ f).coeff 0) :
    ∀ g ∈ (restrictPoly v γ '' I₀) ∪ boxIneqsOn (S.erase v) R,
      g.totalDegree = 0 → 0 ≤ g.coeff 0 := by
  rintro g (⟨f, hfI₀, rfl⟩ | ⟨u, _, rfl | rfl⟩) hg0
  · exact hneg f hfI₀ hg0
  · exfalso; have h1 : (X u : MvPolynomial V R).totalDegree = 1 := totalDegree_X u; omega
  · exfalso
    have h1 : (1 - X u : MvPolynomial V R).totalDegree = 1 := totalDegree_one_sub_X u
    omega

theorem restrictedIneqs_exists_preimage [DecidableEq V]
    {I₀ : Set (MvPolynomial V R)} {S : Finset V} {v : V} {γ : Bool} :
    ∀ g ∈ (restrictPoly v γ '' I₀) ∪ boxIneqsOn (S.erase v) R,
      ∃ f ∈ I₀ ∪ boxIneqsOn S R, restrictPoly v γ f = g := by
  rintro g (⟨f, hfI₀, rfl⟩ | ⟨u, hu, rfl | rfl⟩)
  · exact ⟨f, Or.inl hfI₀, rfl⟩
  · exact ⟨X u, Or.inr ⟨u, Finset.mem_of_mem_erase hu, Or.inl rfl⟩,
      restrictPoly_X_ne (Finset.mem_erase.1 hu).1 γ⟩
  · exact ⟨1 - X u, Or.inr ⟨u, Finset.mem_of_mem_erase hu, Or.inr rfl⟩,
      by rw [map_sub, map_one, restrictPoly_X_ne (Finset.mem_erase.1 hu).1 γ]⟩

end RestrictPoly

/-! ### 3. Squarefree monomial core and multilinear normal form -/

section Multilinear

variable {V R : Type*} [CommRing R]

/-- Squarefree core of a monomial exponent vector. -/
@[expose] noncomputable def mlMonom (m : V →₀ ℕ) : V →₀ ℕ :=
  m.support.sum fun v => Finsupp.single v 1

theorem mlMonom_apply [DecidableEq V] (m : V →₀ ℕ) (v : V) :
    mlMonom m v = if v ∈ m.support then 1 else 0 := by
  simp [mlMonom, Finsupp.single_apply]

theorem support_mlMonom (m : V →₀ ℕ) : (mlMonom m).support = m.support := by
  classical
  ext v
  simp only [Finsupp.mem_support_iff, mlMonom_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
    imp_false, Classical.not_not]

theorem degree_mlMonom (m : V →₀ ℕ) : (mlMonom m).degree = m.support.card := by
  classical
  change ∑ v ∈ (mlMonom m).support, mlMonom m v = m.support.card
  rw [support_mlMonom]
  calc ∑ v ∈ m.support, mlMonom m v = ∑ _ ∈ m.support, (1 : ℕ) :=
        Finset.sum_congr rfl fun v hv => by rw [mlMonom_apply, ite_eq_left hv]
    _ = m.support.card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]

theorem degree_mlMonom_le (m : V →₀ ℕ) : (mlMonom m).degree ≤ m.degree := by
  rw [degree_mlMonom]
  change m.support.card ≤ ∑ v ∈ m.support, m v
  calc m.support.card = ∑ _ ∈ m.support, (1 : ℕ) := by
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ v ∈ m.support, m v := Finset.sum_le_sum fun v hv =>
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)

theorem mlMonom_add_mlMonom (m₁ m₂ : V →₀ ℕ) :
    mlMonom (mlMonom m₁ + m₂) = mlMonom (m₁ + m₂) := by
  classical
  ext v
  by_cases h1 : m₁ v = 0 <;> by_cases h2 : m₂ v = 0 <;> simp [mlMonom_apply, h1, h2]

theorem mlMonom_add_single_two (m : V →₀ ℕ) (v : V) :
    mlMonom (m + Finsupp.single v 2) = mlMonom (m + Finsupp.single v 1) := by
  classical
  ext u
  simp only [mlMonom_apply, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
  by_cases huv : v = u
  · subst huv; simp only [↓reduceIte, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      one_ne_zero, not_false_eq_true]
  · simp only [huv, ↓reduceIte, add_zero]

theorem mlMonom_erase (v : V) (m : V →₀ ℕ) :
    mlMonom (m.erase v) = (mlMonom m).erase v := by
  classical
  ext u
  by_cases h : u = v
  · subst h; simp only [mlMonom_apply, Finsupp.support_erase, Finset.notMem_erase, ↓reduceIte,
      Finsupp.erase_same]
  · simp only [mlMonom_apply, Finsupp.support_erase, Finset.mem_erase, h, ne_eq,
      not_false_eq_true, true_and, Finsupp.erase_ne h]

theorem degree_erase_le (v : V) (m : V →₀ ℕ) : (m.erase v).degree ≤ m.degree := by
  classical
  change ∑ u ∈ (m.erase v).support, (m.erase v) u ≤ ∑ u ∈ m.support, m u
  rw [Finsupp.support_erase]
  calc ∑ u ∈ m.support.erase v, (m.erase v) u
      = ∑ u ∈ m.support.erase v, m u :=
        Finset.sum_congr rfl fun u hu => Finsupp.erase_ne (Finset.mem_erase.mp hu).1
    _ ≤ ∑ u ∈ m.support, m u := Finset.sum_le_sum_of_subset (Finset.erase_subset v m.support)

theorem degree_tsub_single_one {m : V →₀ ℕ} {v : V} (hv : v ∈ m.support) :
    (m - Finsupp.single v 1).degree + 1 = m.degree := by
  classical
  let m' : V →₀ ℕ := m - Finsupp.single v 1
  change (∑ u ∈ m'.support, m' u) + 1 = ∑ u ∈ m.support, m u
  have hsub : m'.support ⊆ m.support := fun u hu => by
    rw [Finsupp.mem_support_iff] at hu ⊢
    intro h0; apply hu; simp [m', h0]
  rw [Finset.sum_subset hsub (fun u _ hu => Finsupp.notMem_support_iff.mp hu),
    ← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ _ hv]
  have hrest : ∑ u ∈ m.support.erase v, m' u = ∑ u ∈ m.support.erase v, m u :=
    Finset.sum_congr rfl fun u hu => by simp [m', (Finset.mem_erase.mp hu).1]
  rw [hrest]
  have hpos : 1 ≤ m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hmv' : m' v = m v - 1 := by simp [m']
  omega

/-- Multilinear normal form modulo `X v ^ 2 - X v`. -/
@[expose] noncomputable def mlPoly (p : MvPolynomial V R) : MvPolynomial V R :=
  ∑ m ∈ p.support, monomial (mlMonom m) (p.coeff m)

theorem mlPoly_eq_sum_subset {p : MvPolynomial V R} {s : Finset (V →₀ ℕ)}
    (hs : p.support ⊆ s) : mlPoly p = ∑ m ∈ s, monomial (mlMonom m) (p.coeff m) := by
  unfold mlPoly
  exact Finset.sum_subset hs fun m _ hm => by
    rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]

theorem mlPoly_zero : mlPoly (0 : MvPolynomial V R) = 0 := by
  simp only [mlPoly, support_zero, Finset.sum_empty]

theorem mlPoly_monomial (m : V →₀ ℕ) (a : R) :
    mlPoly (monomial m a) = monomial (mlMonom m) a := by
  classical
  by_cases ha : a = 0
  · subst ha; simp only [map_zero, mlPoly_zero]
  · rw [mlPoly_eq_sum_subset (s := {m}) support_monomial_subset, Finset.sum_singleton,
      coeff_monomial, ite_eq_left rfl]

theorem mlPoly_C (a : R) : mlPoly (C a : MvPolynomial V R) = C a := by
  rw [← monomial_zero', mlPoly_monomial]
  have h0 : mlMonom (0 : V →₀ ℕ) = 0 := by
    simp only [mlMonom, Finsupp.support_zero, Finset.sum_empty]
  rw [h0]

theorem mlPoly_one : mlPoly (1 : MvPolynomial V R) = 1 := mlPoly_C 1

theorem mlPoly_add (p q : MvPolynomial V R) : mlPoly (p + q) = mlPoly p + mlPoly q := by
  classical
  rw [mlPoly_eq_sum_subset (s := p.support ∪ q.support) support_add,
    mlPoly_eq_sum_subset (s := p.support ∪ q.support) Finset.subset_union_left,
    mlPoly_eq_sum_subset (s := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hca : (p + q).coeff m = p.coeff m + q.coeff m := rfl
  rw [hca, map_add]

theorem mlPoly_neg (p : MvPolynomial V R) : mlPoly (-p) = -mlPoly p := by
  have h := mlPoly_add p (-p)
  rw [add_neg_cancel, mlPoly_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem mlPoly_C_mul (a : R) (p : MvPolynomial V R) :
    mlPoly (C a * p) = C a * mlPoly p := by
  induction p using MvPolynomial.induction_on' with
  | add p q ihp ihq => simp only [mul_add, mlPoly_add, ihp, ihq]
  | monomial m b => rw [C_mul_monomial, mlPoly_monomial, mlPoly_monomial, C_mul_monomial]

theorem mlPoly_list_sum (L : List (MvPolynomial V R)) :
    mlPoly L.sum = (L.map mlPoly).sum := by
  induction L with
  | nil => simp only [List.sum_nil, List.map_nil, mlPoly_zero]
  | cons p L ih => simp only [List.sum_cons, List.map_cons, mlPoly_add, ih]

theorem mlPoly_mul_mlPoly_left (p q : MvPolynomial V R) :
    mlPoly (mlPoly p * q) = mlPoly (p * q) := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp only [mlPoly_add, add_mul, ih₁, ih₂]
  | monomial m₁ a₁ =>
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => simp only [mul_add, mlPoly_add, ih₁, ih₂]
    | monomial m₂ a₂ =>
      rw [mlPoly_monomial, monomial_mul_monomial, monomial_mul_monomial, mlPoly_monomial,
        mlPoly_monomial, mlMonom_add_mlMonom]

theorem mlPoly_mul_mlPoly_right (p q : MvPolynomial V R) :
    mlPoly (p * mlPoly q) = mlPoly (p * q) := by
  rw [mul_comm, mlPoly_mul_mlPoly_left, mul_comm]

theorem mlPoly_mul_boolAxiom (q : MvPolynomial V R) (v : V) :
    mlPoly (q * (X v ^ 2 - X v)) = 0 := by
  induction q using MvPolynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ => rw [add_mul, mlPoly_add, ih₁, ih₂, add_zero]
  | monomial m a =>
    rw [mul_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial, mul_one,
      sub_eq_add_neg, mlPoly_add, mlPoly_neg, mlPoly_monomial, mlPoly_monomial,
      mlMonom_add_single_two, add_neg_cancel]

theorem support_mlPoly_subset [DecidableEq V] (p : MvPolynomial V R) :
    (mlPoly p).support ⊆ p.support.image mlMonom := by
  intro m hm
  unfold mlPoly at hm
  obtain ⟨m₀, hm₀, hmm⟩ := Finset.mem_biUnion.mp (support_sum hm)
  have hEq := Finset.mem_singleton.mp (support_monomial_subset hmm)
  subst hEq
  exact Finset.mem_image.mpr ⟨m₀, hm₀, rfl⟩

theorem card_support_mlPoly_le (p : MvPolynomial V R) :
    (mlPoly p).support.card ≤ p.support.card := by
  classical
  exact (Finset.card_le_card (support_mlPoly_subset p)).trans Finset.card_image_le

theorem degree_eq_card_support_of_mem_support_mlPoly {p : MvPolynomial V R} {m : V →₀ ℕ}
    (hm : m ∈ (mlPoly p).support) : m.degree = m.support.card := by
  classical
  obtain ⟨m₀, _, rfl⟩ := Finset.mem_image.mp (support_mlPoly_subset p hm)
  rw [degree_mlMonom, support_mlMonom]

theorem supportedOn_mlPoly {S : Finset V} {p : MvPolynomial V R} (hp : SupportedOn S p) :
    SupportedOn S (mlPoly p) := by
  classical
  intro m hm
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp (support_mlPoly_subset p hm)
  rw [support_mlMonom]
  exact hp m₀ hm₀

theorem mlPoly_restrictPoly_false [DecidableEq V] (v : V) (p : MvPolynomial V R) :
    mlPoly (restrictPoly v false p) = restrictPoly v false (mlPoly p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, mlPoly_add, ihp, ihq]
  | monomial m a =>
    rw [restrictPoly_monomial_false, mlPoly_monomial, restrictPoly_monomial_false, support_mlMonom]
    split_ifs with hv
    · exact mlPoly_zero
    · exact mlPoly_monomial m a

theorem mlPoly_restrictPoly_true [DecidableEq V] (v : V) (p : MvPolynomial V R) :
    mlPoly (restrictPoly v true p) = restrictPoly v true (mlPoly p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, mlPoly_add, ihp, ihq]
  | monomial m a =>
    rw [restrictPoly_monomial_true, mlPoly_monomial, mlPoly_monomial,
      restrictPoly_monomial_true, mlMonom_erase]

/-- Evaluation at the all-zeros point ignores multilinearization. -/
theorem eval_zero_mlPoly (p : MvPolynomial V R) :
    eval (fun _ : V => (0 : R)) (mlPoly p) = eval (fun _ : V => (0 : R)) p := by
  induction p using MvPolynomial.induction_on' with
  | add p q ihp ihq => simp only [mlPoly_add, map_add, ihp, ihq]
  | monomial m a =>
    rw [mlPoly_monomial, eval_monomial, eval_monomial]
    congr 1
    simp only [Finsupp.prod, support_mlMonom]
    by_cases h : m.support = ∅
    · simp only [h, Finset.prod_empty]
    · obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp h
      rw [Finset.prod_eq_zero hv (by
          rw [zero_pow (Finsupp.mem_support_iff.mp (support_mlMonom m ▸ hv))]),
        Finset.prod_eq_zero hv (by rw [zero_pow (Finsupp.mem_support_iff.mp hv)])]

theorem eval_zero_eq_coeff_zero (p : MvPolynomial V R) :
    eval (fun _ : V => (0 : R)) p = p.coeff 0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  by_cases h0 : (0 : V →₀ ℕ) ∈ p.support
  · rw [Finset.sum_eq_single 0]
    · rw [eval_monomial, Finsupp.prod_zero_index, mul_one]
    · intro m _ hne
      rw [eval_monomial]
      have hne_s : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
      obtain ⟨v, hv⟩ := hne_s
      rw [Finsupp.prod, Finset.prod_eq_zero hv (zero_pow (Finsupp.mem_support_iff.mp hv)), mul_zero]
    · intro hnot; exact absurd h0 hnot
  · rw [MvPolynomial.notMem_support_iff.mp h0]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne : m ≠ 0 := fun h => h0 (h ▸ hm)
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
    rw [eval_monomial, Finsupp.prod,
      Finset.prod_eq_zero hv (zero_pow (Finsupp.mem_support_iff.mp hv)), mul_zero]

theorem map_scale_eqTerms (a : MvPolynomial V R)
    (L : List (MvPolynomial V R × MvPolynomial V R)) :
    ((L.map fun q => (a * q.1, q.2)).map fun q => q.1 * q.2).sum =
      a * (L.map fun q => q.1 * q.2).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ← ih]
    ring

theorem mlPoly_mul_mlPoly_sq (a b c : MvPolynomial V R) :
    mlPoly (a * (mlPoly b) ^ 2 * c) = mlPoly (a * b ^ 2 * c) := by
  calc mlPoly (a * (mlPoly b) ^ 2 * c)
      = mlPoly (mlPoly b * (a * mlPoly b * c)) := by ring_nf
    _ = mlPoly (b * (a * mlPoly b * c)) := mlPoly_mul_mlPoly_left _ _
    _ = mlPoly (mlPoly b * (a * b * c)) := by ring_nf
    _ = mlPoly (b * (a * b * c)) := mlPoly_mul_mlPoly_left _ _
    _ = mlPoly (a * b ^ 2 * c) := by ring_nf

/-- Multiplying `p - restrictPoly v false p` by `1 - X v` expresses every `v`-containing monomial
of `p` as a bounded-degree monomial multiple of `X v ^ 2 - X v`. -/
theorem one_sub_X_mul_sub_restrictPoly_false [DecidableEq V] (v : V) (p : MvPolynomial V R) :
    (1 - X v) * (p - restrictPoly v false p) =
      ∑ m ∈ p.support.filter (fun m => v ∈ m.support),
        -(C (p.coeff m) * (monomial (m - Finsupp.single v 1) 1 * (X v ^ 2 - X v))) := by
  have hdiff : p - restrictPoly v false p =
      ∑ m ∈ p.support.filter (fun m => v ∈ m.support), monomial m (p.coeff m) := by
    conv_lhs => arg 1; rw [p.as_sum]
    rw [restrictPoly_false_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
    exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  rw [hdiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hv1 : 1 ≤ m v :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hm).2)
  have hmul : X v * monomial (m - Finsupp.single v 1) (1 : R) = monomial m 1 := by
    rw [X, monomial_mul_monomial, one_mul]
    refine congrArg (fun d => monomial d (1 : R)) (Finsupp.ext fun u => ?_)
    by_cases hu : u = v
    · subst hu; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hu,
        Nat.sub_zero, zero_add]
  have hmc : monomial m (p.coeff m) =
      C (p.coeff m) * (X v * monomial (m - Finsupp.single v 1) 1) := by
    rw [hmul, C_mul_monomial, mul_one]
  rw [hmc]
  ring

/-- Every monomial `monomial m a` supported on `S` reduces to `monomial (mlMonom m) a` via an
explicit list of steps `(m'', v)` with `v ∈ S`, `m''.degree + 2 ≤ m.degree`, and
`∑ (monomial m'' a * (X v ^ 2 - X v)) = monomial m a - monomial (mlMonom m) a`. -/
theorem exists_boolAxiom_steps_sub_mlMonom {S : Finset V} (m : V →₀ ℕ)
    (hmS : m.support ⊆ S) (a : R) :
    ∃ L : List ((V →₀ ℕ) × V),
      (∀ q ∈ L, q.2 ∈ S ∧ q.1.degree + 2 ≤ m.degree) ∧
      (L.map fun q => monomial q.1 a * (X q.2 ^ 2 - X q.2)).sum =
        monomial m a - monomial (mlMonom m) a := by
  classical
  suffices hmon : ∀ (n : ℕ) (m : V →₀ ℕ), m.degree ≤ n → m.support ⊆ S →
      ∃ L : List ((V →₀ ℕ) × V),
        (∀ q ∈ L, q.2 ∈ S ∧ q.1.degree + 2 ≤ m.degree) ∧
        (L.map fun q => monomial q.1 a * (X q.2 ^ 2 - X q.2)).sum =
          monomial m a - monomial (mlMonom m) a from
    hmon m.degree m le_rfl hmS
  intro n
  induction n with
  | zero =>
    intro m hm _
    have hm0 : m = 0 := by
      ext u
      by_contra hu
      have hle : m u ≤ m.degree :=
        Finset.single_le_sum (f := fun w => m w) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hu)
      have : 1 ≤ m u := Nat.pos_of_ne_zero hu
      omega
    subst hm0
    have hml0 : mlMonom (0 : V →₀ ℕ) = 0 := by
      simp only [mlMonom, Finsupp.support_zero, Finset.sum_empty]
    exact ⟨[], by simp, by simp [hml0]⟩
  | succ n ih =>
    intro m hm hms
    by_cases hex : ∃ v ∈ m.support, 2 ≤ m v
    · obtain ⟨v, hv, hv2⟩ := hex
      let m' : V →₀ ℕ := m - Finsupp.single v 1
      have hdeg' : m'.degree + 1 = m.degree := degree_tsub_single_one hv
      have hsupp' : m'.support = m.support := by
        ext u
        simp only [m', Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases huv : v = u
        · subst huv; simp only [↓reduceIte]; omega
        · simp only [huv, ↓reduceIte, Nat.sub_zero]
      have hml' : mlMonom m' = mlMonom m := by
        ext u; simp only [mlMonom_apply, hsupp']
      obtain ⟨L, hL, hLsum⟩ := ih m' (by omega) (hsupp' ▸ hms)
      let m'' : V →₀ ℕ := m' - Finsupp.single v 1
      have hv' : v ∈ m'.support := hsupp'.symm ▸ hv
      have hdeg'' : m''.degree + 1 = m'.degree := degree_tsub_single_one hv'
      have hm_eq : m'' + Finsupp.single v 2 = m := by
        ext u
        simp only [m'', m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases huv : v = u
        · subst huv; simp only [↓reduceIte]; omega
        · simp only [huv, ↓reduceIte, Nat.sub_zero, add_zero]
      have hm'_eq : m'' + Finsupp.single v 1 = m' := by
        ext u
        simp only [m'', m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases huv : v = u
        · subst huv; simp only [↓reduceIte]; omega
        · simp only [huv, ↓reduceIte, Nat.sub_zero, add_zero]
      have hstep : monomial m'' a * (X v ^ 2 - X v) = monomial m a - monomial m' a := by
        rw [mul_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial,
          mul_one, hm_eq, hm'_eq]
      refine ⟨(m'', v) :: L, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hms hv, by dsimp only; omega⟩
        · exact ⟨(hL q hq').1, (hL q hq').2.trans (by omega)⟩
      · rw [List.map_cons, List.sum_cons, hstep, hLsum, hml']
        ring
    · push Not at hex
      have hml_eq : mlMonom m = m := by
        ext u
        rw [mlMonom_apply]
        by_cases hu : u ∈ m.support
        · rw [ite_eq_left hu]
          have h1 : 1 ≤ m u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
          have h2 := hex u hu
          omega
        · rw [ite_eq_right hu, Finsupp.notMem_support_iff.mp hu]
      exact ⟨[], by simp, by simp [hml_eq]⟩

/-- Every polynomial `p` supported on `S` equals `mlPoly p` modulo degree-`≤ p.totalDegree`
multiples of `X u ^ 2 - X u` (`u ∈ S`). -/
theorem exists_eqTerms_sub_mlPoly {S : Finset V} {p : MvPolynomial V R}
    (hp : SupportedOn S p) :
    ∃ L : List (MvPolynomial V R × MvPolynomial V R),
      (∀ q ∈ L, q.2 ∈ boolAxiomsOn S R ∧ (q.1 * q.2).totalDegree ≤ p.totalDegree) ∧
      (L.map fun q => q.1 * q.2).sum = p - mlPoly p := by
  classical
  have hsum : ∀ s : Finset (V →₀ ℕ), (∀ m ∈ s, m.support ⊆ S ∧ m.degree ≤ p.totalDegree) →
      ∃ L : List (MvPolynomial V R × MvPolynomial V R),
        (∀ q ∈ L, q.2 ∈ boolAxiomsOn S R ∧ (q.1 * q.2).totalDegree ≤ p.totalDegree) ∧
        (L.map fun q => q.1 * q.2).sum =
          ∑ m ∈ s, (monomial m (p.coeff m) - monomial (mlMonom m) (p.coeff m)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp⟩
    | insert m s hm ih =>
      obtain ⟨L₀, hL₀, hsum₀⟩ :=
        exists_boolAxiom_steps_sub_mlMonom m (hs m (Finset.mem_insert_self m s)).1 (p.coeff m)
      let L₁ : List (MvPolynomial V R × MvPolynomial V R) :=
        L₀.map fun q => (monomial q.1 (p.coeff m), X q.2 ^ 2 - X q.2)
      obtain ⟨L₂, hL₂, hsum₂⟩ := ih fun m' hm' => hs m' (Finset.mem_insert_of_mem hm')
      refine ⟨L₁ ++ L₂, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨step, hstep, rfl⟩ := List.mem_map.mp hq
          refine ⟨⟨step.2, (hL₀ step hstep).1, rfl⟩, ?_⟩
          dsimp only
          have h1 : (monomial step.1 (p.coeff m) : MvPolynomial V R).totalDegree ≤ step.1.degree :=
            totalDegree_monomial_le (R := R) step.1 (c := p.coeff m)
          have h2 : (X step.2 ^ 2 - X step.2 : MvPolynomial V R).totalDegree ≤ 2 :=
            Algebraic.totalDegree_boolAxiom_le (R := R) step.2
          have h3 := (hL₀ step hstep).2
          have h4 := (hs m (Finset.mem_insert_self m s)).2
          exact (totalDegree_mul _ _).trans (by omega)
        · exact hL₂ q hq
      · rw [List.map_append, List.sum_append, List.map_map, Function.comp_def, hsum₀, hsum₂,
          Finset.sum_insert hm]
  obtain ⟨L, hL, hLsum⟩ := hsum p.support fun m hm => ⟨hp m hm, MvPolynomial.le_totalDegree hm⟩
  refine ⟨L, hL, hLsum.trans ?_⟩
  rw [Finset.sum_sub_distrib, ← p.as_sum, mlPoly]

/-- Any polynomial `p` supported on `S` with `mlPoly p = 0` lies in the ideal of
`boolAxiomsOn S R` within degree `p.totalDegree`. -/
theorem exists_eqTerms_of_mlPoly_eq_zero {S : Finset V} {p : MvPolynomial V R}
    (hp : SupportedOn S p) (hml : mlPoly p = 0) :
    ∃ L : List (MvPolynomial V R × MvPolynomial V R),
      (∀ q ∈ L, q.2 ∈ boolAxiomsOn S R ∧ (q.1 * q.2).totalDegree ≤ p.totalDegree) ∧
      (L.map fun q => q.1 * q.2).sum = p := by
  obtain ⟨L, hL, hsum⟩ := exists_eqTerms_sub_mlPoly hp
  rw [hml, sub_zero] at hsum
  exact ⟨L, hL, hsum⟩

end Multilinear

/-! ### 4. Wide multilinear monomials and greedy hit-tree induction -/

section WideMonoms

variable {V R : Type*} [CommRing R]

/-- Distinct squarefree monomials of degree `> d` occurring in the multilinearized supports of
the polynomials in `ps`. -/
@[expose] noncomputable def wideMonoms [DecidableEq V] (d : ℕ)
    (ps : List (MvPolynomial V R)) : Finset (V →₀ ℕ) :=
  (ps.foldr (fun p acc => (mlPoly p).support ∪ acc) ∅).filter fun m => d < m.degree

theorem mem_wideMonoms [DecidableEq V] {d : ℕ} {ps : List (MvPolynomial V R)} {m : V →₀ ℕ} :
    m ∈ wideMonoms d ps ↔ (∃ p ∈ ps, m ∈ (mlPoly p).support) ∧ d < m.degree := by
  unfold wideMonoms
  rw [Finset.mem_filter]
  refine and_congr_left fun _ => ?_
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

theorem card_wideMonoms_le_sum_support [DecidableEq V] (d : ℕ) (ps : List (MvPolynomial V R)) :
    (wideMonoms d ps).card ≤ (ps.map fun p => p.support.card).sum := by
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (card_support_mlPoly_le p) ih)

theorem wideMonoms_eq_empty_of_card_le [DecidableEq V] {d : ℕ} {S : Finset V}
    {ps : List (MvPolynomial V R)} (hsupp : ∀ p ∈ ps, SupportedOn S p) (hd : S.card ≤ d) :
    wideMonoms d ps = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  obtain ⟨⟨p, hp, hmp⟩, hdeg⟩ := mem_wideMonoms.mp hm
  have hcard : m.support.card ≤ d :=
    (Finset.card_le_card (supportedOn_mlPoly (hsupp p hp) m hmp)).trans hd
  have hm_eq := degree_eq_card_support_of_mem_support_mlPoly hmp
  omega

/-- Double counting on heavy multilinear monomials: if `M` is nonempty and every `m ∈ M` has
`m.support ⊆ S` and `d < m.support.card`, then some `v ∈ S` lies in strictly more than a `d / |S|`
fraction of `M`. -/
theorem exists_var_in_many_wide [DecidableEq V] {S : Finset V} {M : Finset (V →₀ ℕ)} {d : ℕ}
    (hMne : M.Nonempty) (hMsub : ∀ m ∈ M, m.support ⊆ S)
    (hMd : ∀ m ∈ M, d < m.support.card) :
    ∃ v ∈ S, d * M.card < (M.filter fun m => v ∈ m.support).card * S.card := by
  by_contra! h
  have hdouble : ∑ v ∈ S, (M.filter fun m => v ∈ m.support).card = ∑ m ∈ M, m.support.card := by
    calc ∑ v ∈ S, (M.filter fun m => v ∈ m.support).card
        = ∑ v ∈ S, ∑ m ∈ M, if v ∈ m.support then 1 else 0 :=
          Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
      _ = ∑ m ∈ M, ∑ v ∈ S, if v ∈ m.support then 1 else 0 := Finset.sum_comm
      _ = ∑ m ∈ M, m.support.card := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [← Finset.card_filter]
          congr 1
          ext v
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun hv => ⟨hMsub m hm hv, hv⟩⟩
  have hle : (∑ m ∈ M, m.support.card) * S.card ≤ S.card * (d * M.card) := by
    rw [← hdouble, Finset.sum_mul]
    exact (Finset.sum_le_sum h).trans (by simp only [Finset.sum_const, smul_eq_mul, le_rfl])
  have hge : M.card * (d + 1) ≤ ∑ m ∈ M, m.support.card := by
    calc M.card * (d + 1) = ∑ _ ∈ M, (d + 1) := by
          simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ m ∈ M, m.support.card := Finset.sum_le_sum fun m hm => hMd m hm
  obtain ⟨m₀, hm₀⟩ := hMne
  have hSpos : 0 < S.card :=
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le d) (hMd m₀ hm₀))
      (Finset.card_le_card (hMsub m₀ hm₀))
  have hMpos : 0 < M.card := Finset.card_pos.mpr ⟨m₀, hm₀⟩
  have key := (Nat.mul_le_mul_right S.card hge).trans hle
  have := Nat.mul_pos hMpos hSpos
  nlinarith

/-- **Greedy pigeonhole hit-tree induction on wide multilinear monomials**
([Impagliazzo, Pudlák and Sgall, Theorem 6.2][ImpagliazzoPudlakSgall1999];
[Atserias and Hakoniemi][AtseriasHakoniemi2019]): given an abstract proof state `α` over an
active variable set `S` (`S.card ≤ N₀`) whose tracked polynomials `polys x` are supported on `S`,
if empty `wideMonoms d (polys x)` establishes `Goal S x h` for every hit budget `h` and branching
on any `v ∈ S` produces restricted states `x₀` (`X v = 0`, budget `h`) and `x₁` (`X v = 1`, budget
`h + 1`) that lift to `Goal S x (h + 1)`, then
`(wideMonoms d (polys x)).card * (N₀ - d) ^ h < N₀ ^ h` implies `Goal S x h`. -/
theorem wideMonoms_hitTree_induction [DecidableEq V]
    {α : Type*} {Valid : Finset V → α → Prop}
    {polys : α → List (MvPolynomial V R)}
    {Goal : Finset V → α → ℕ → Prop} {d : ℕ}
    (hsupp : ∀ {S x}, Valid S x → ∀ p ∈ polys x, SupportedOn S p)
    (hbase : ∀ {S x h}, Valid S x → wideMonoms d (polys x) = ∅ → Goal S x h)
    (hstep : ∀ {S x v h}, Valid S x → v ∈ S →
      ∃ x₀ x₁,
        Valid (S.erase v) x₀ ∧
        (∀ q ∈ polys x₀, ∃ p ∈ polys x, q = restrictPoly v false p) ∧
        Valid (S.erase v) x₁ ∧
        (∀ q ∈ polys x₁, ∃ p ∈ polys x, q = restrictPoly v true p) ∧
        (Goal (S.erase v) x₀ h → Goal (S.erase v) x₁ (h + 1) → Goal S x (h + 1)))
    {N₀ h : ℕ} {S : Finset V} {x : α}
    (hSN₀ : S.card ≤ N₀) (hx : Valid S x)
    (hlt : (wideMonoms d (polys x)).card * (N₀ - d) ^ h < N₀ ^ h) :
    Goal S x h := by
  suffices hrec : ∀ (n : ℕ) (S : Finset V), S.card ≤ n → n ≤ N₀ →
      ∀ (h : ℕ) (x : α), Valid S x →
        (wideMonoms d (polys x)).card * (N₀ - d) ^ h < N₀ ^ h → Goal S x h from
    hrec S.card S le_rfl hSN₀ h x hx hlt
  intro n
  induction n with
  | zero =>
    intro S hSn _ h x hx _
    exact hbase hx (wideMonoms_eq_empty_of_card_le (hsupp hx) (hSn.trans (Nat.zero_le d)))
  | succ n ih =>
    intro S hSn hnN₀ h x hx hlt
    set M := wideMonoms d (polys x) with hM_def
    by_cases htriv : M.card = 0 ∨ N₀ ≤ d
    · refine hbase hx ?_
      rcases htriv with h0 | hdN
      · exact Finset.card_eq_zero.mp h0
      · exact wideMonoms_eq_empty_of_card_le (hsupp hx) ((hSn.trans hnN₀).trans hdN)
    push Not at htriv
    obtain ⟨hMpos, hdN⟩ := htriv
    obtain ⟨h', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := h) fun hh => by
      simp only [hh, pow_zero, mul_one, Nat.lt_one_iff] at hlt
      omega
    have hMne : M.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hMpos)
    have hMsub : ∀ m ∈ M, m.support ⊆ S := fun m hm => by
      obtain ⟨⟨p, hp, hmp⟩, _⟩ := mem_wideMonoms.mp hm
      exact supportedOn_mlPoly (hsupp hx p hp) m hmp
    have hMd : ∀ m ∈ M, d < m.support.card := fun m hm => by
      obtain ⟨⟨_, _, hmp⟩, hdeg⟩ := mem_wideMonoms.mp hm
      rwa [← degree_eq_card_support_of_mem_support_mlPoly hmp]
    obtain ⟨v, hvS, hmany⟩ := exists_var_in_many_wide hMne hMsub hMd
    have hS_er : (S.erase v).card ≤ n := by
      have := Finset.card_erase_of_mem hvS
      omega
    obtain ⟨x₀, x₁, hx₀, hsub₀, hx₁, hsub₁, hlift⟩ := hstep (h := h') hx hvS
    have hM0_sub : wideMonoms d (polys x₀) ⊆ M.filter fun m => v ∉ m.support := by
      intro m hm
      obtain ⟨⟨q, hq, hmq⟩, hdeg⟩ := mem_wideMonoms.mp hm
      obtain ⟨p, hp, rfl⟩ := hsub₀ q hq
      rw [mlPoly_restrictPoly_false] at hmq
      have hfilt := support_restrictPoly_false_subset v (mlPoly p) hmq
      rw [Finset.mem_filter] at hfilt ⊢
      exact ⟨mem_wideMonoms.mpr ⟨⟨p, hp, hfilt.1⟩, hdeg⟩, hfilt.2⟩
    have hM0_card : (wideMonoms d (polys x₀)).card * N₀ < M.card * (N₀ - d) := by
      have hpart := Finset.card_filter_add_card_filter_not (s := M) (p := fun m => v ∈ m.support)
      have hle0 : (wideMonoms d (polys x₀)).card ≤
          (M.filter fun m => v ∉ m.support).card := Finset.card_le_card hM0_sub
      have hmany' : d * M.card < (M.filter fun m => v ∈ m.support).card * N₀ :=
        lt_of_lt_of_le hmany (Nat.mul_le_mul_left _ (hSn.trans hnN₀))
      rw [Nat.mul_sub, Nat.lt_sub_iff_add_lt]
      nlinarith
    have hlt0 : (wideMonoms d (polys x₀)).card * (N₀ - d) ^ h' < N₀ ^ h' := by
      refine Nat.lt_of_mul_lt_mul_right (a := N₀) ?_
      rw [pow_succ, pow_succ] at hlt
      have hpos : 0 < (N₀ - d) ^ h' := Nat.pow_pos (by omega)
      have h1 := Nat.mul_lt_mul_of_pos_right hM0_card hpos
      have h2 : (wideMonoms d (polys x₀)).card * (N₀ - d) ^ h' * N₀ =
          (wideMonoms d (polys x₀)).card * N₀ * (N₀ - d) ^ h' := by ring
      have h3 : M.card * (N₀ - d) * (N₀ - d) ^ h' = M.card * ((N₀ - d) ^ h' * (N₀ - d)) := by
        ring
      linarith
    have hM1_card : (wideMonoms d (polys x₁)).card ≤ M.card := by
      refine (Finset.card_le_card (t := M.image fun m => m.erase v) fun m hm => ?_).trans
        Finset.card_image_le
      obtain ⟨⟨q, hq, hmq⟩, hdeg⟩ := mem_wideMonoms.mp hm
      obtain ⟨p, hp, rfl⟩ := hsub₁ q hq
      rw [mlPoly_restrictPoly_true] at hmq
      obtain ⟨m', hm', rfl⟩ :=
        Finset.mem_image.mp (support_restrictPoly_true_subset v (mlPoly p) hmq)
      have := degree_erase_le v m'
      exact Finset.mem_image.mpr ⟨m', mem_wideMonoms.mpr ⟨⟨p, hp, hm'⟩, by omega⟩, rfl⟩
    have hlt1 : (wideMonoms d (polys x₁)).card * (N₀ - d) ^ (h' + 1) < N₀ ^ (h' + 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hM1_card) hlt
    exact hlift (ih (S.erase v) hS_er (by omega) h' x₀ hx₀ hlt0)
      (ih (S.erase v) hS_er (by omega) (h' + 1) x₁ hx₁ hlt1)

end WideMonoms

end SOS.Psatz

end Cslib.Logic.PL
