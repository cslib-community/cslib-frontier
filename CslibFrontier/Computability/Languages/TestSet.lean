/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.LanguageHom
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Set.Finite.Basic

import CslibFrontier.Foundations.Data.List.UnaryCode
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Finite test sets for morphism equality (Ehrenfeucht's Conjecture)

Ehrenfeucht's Conjecture — proved independently by Albert and Lawrence [AlbertLawrence1985] and
Guba [Guba1986], and presented in Harju and Karhumäki [HarjuKarhumaki1997, Chapter 7, Section 6.2,
Theorem 6.1] — states that every language `L` over a finite alphabet `α` possesses a finite subset
`F ⊆ L` (a *test set* for `L`) such that any two free-monoid morphisms `g, h : FreeMonoid α →*
FreeMonoid β` agree on all of `L` if and only if they agree on `F`.

We establish this theorem via the algebraic compactness proof:
1. Embed `FreeMonoid Bool` injectively into `Matrix (Fin 2) (Fin 2) ℤ` using the elementary
   `SL₂(ℕ)` generators `!![1, 1; 0, 1]` and `!![1, 0; 1, 1]`, whose row sums strictly distinguish
   empty words, words starting with `false`, and words starting with `true`.
2. Combine this with the prefix-free unary code `List.unaryCode`
   (`List.flatMap_unaryCode_injective`) to separate any two distinct words over an arbitrary target
   alphabet `β` by a monoid homomorphism `FreeMonoid β →* Matrix (Fin 2) (Fin 2) ℤ`.
3. Apply Hilbert's Basis Theorem (`MvPolynomial.isNoetherianRing`) in the Noetherian polynomial
   ring `ℤ[x_{a, i, j}]` (with finitely many variables indexed by `α × Fin 2 × Fin 2`) to reduce
   any system of word equations `E ⊆ FreeMonoid α × FreeMonoid α` to an equivalent finite subsystem
   `F ⊆ E` (`exists_finite_equivalent_subsystem`).
4. Reduce morphism equality on `L ⊆ FreeMonoid α` to a system of equations on the doubled alphabet
   `α ⊕ α` (`exists_finite_testSet`), and bridge to CSLib's `Language` and `Language.Hom` API
   (`exists_finite_testSet_language`).

The proof is inherently non-constructive (via Hilbert's Basis Theorem) and makes no claim of an
effective test-set construction for general languages. Finiteness of the domain alphabet `α` is
sharp (`not_exists_finite_testSet_of_infinite`), while the target alphabet `β` is completely
arbitrary (and `F` is chosen independently of `β`).

## Main results

* `Cslib.Language.exists_finite_equivalent_subsystem`: every system of word equations over a finite
  alphabet has an equivalent finite subsystem across all target alphabets.
* `Cslib.Language.exists_finite_testSet`: **Ehrenfeucht's Conjecture** — every language over a
  finite alphabet has a finite test set for equality of `FreeMonoid` morphisms.
* `Cslib.Language.exists_finite_testSet_language`: the finite test-set theorem for CSLib's
  `Language` and `Language.Hom`.
* `Cslib.Language.not_exists_finite_testSet_of_infinite`: over any infinite alphabet, the
  single-letter language has no finite test set (even into a unary target alphabet).

## References

* [M. H. Albert and J. Lawrence, *A Proof of Ehrenfeucht's Conjecture*][AlbertLawrence1985]
* [V. S. Guba, *Equivalence of Infinite Systems of Equations in Free Groups and Semigroups to
  Finite Subsystems*][Guba1986]
* [T. Harju and J. Karhumäki, *Morphisms*, Handbook of Formal Languages, Vol. 1, Chapter 7,
  Section 6.2, Theorem 6.1][HarjuKarhumaki1997]
-/

public section

namespace Cslib.Language

universe u v

/-! ### Injective embedding of `FreeMonoid Bool` into `M₂(ℤ)` -/

private def sl2Gen (b : Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 0, 1 => if b then 0 else 1
    | 1, 0 => if b then 1 else 0
    | 1, 1 => 1

private def sl2GenInv (b : Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 0, 1 => if b then 0 else -1
    | 1, 0 => if b then -1 else 0
    | 1, 1 => 1

private theorem sl2GenInv_mul_sl2Gen (b : Bool) : sl2GenInv b * sl2Gen b = 1 := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sl2GenInv, sl2Gen, Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2Gen_mul_left_cancel (b : Bool) {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h : sl2Gen b * A = sl2Gen b * B) : A = B := by
  have h' := congrArg (sl2GenInv b * ·) h
  simpa only [← Matrix.mul_assoc, sl2GenInv_mul_sl2Gen, Matrix.one_mul] using h'

private def sl2Hom : FreeMonoid Bool →* Matrix (Fin 2) (Fin 2) ℤ :=
  FreeMonoid.lift sl2Gen

private theorem sl2Hom_ofList_cons (b : Bool) (w : List Bool) :
    sl2Hom (FreeMonoid.ofList (b :: w)) = sl2Gen b * sl2Hom (FreeMonoid.ofList w) := by
  change sl2Hom (FreeMonoid.of b * FreeMonoid.ofList w) = _
  rw [map_mul]
  exact congrArg (· * _) (FreeMonoid.lift_eval_of sl2Gen b)

private theorem sl2Gen_false_mul_rows (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (sl2Gen false * M) 0 0 + (sl2Gen false * M) 0 1 =
        (M 0 0 + M 0 1) + (M 1 0 + M 1 1) ∧
      (sl2Gen false * M) 1 0 + (sl2Gen false * M) 1 1 = M 1 0 + M 1 1 := by
  simp only [sl2Gen, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Bool.false_eq_true,
    ↓reduceIte]
  omega

private theorem sl2Gen_true_mul_rows (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (sl2Gen true * M) 0 0 + (sl2Gen true * M) 0 1 = M 0 0 + M 0 1 ∧
      (sl2Gen true * M) 1 0 + (sl2Gen true * M) 1 1 =
        (M 0 0 + M 0 1) + (M 1 0 + M 1 1) := by
  simp only [sl2Gen, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte]
  omega

private theorem sl2Hom_row_sums_pos (w : List Bool) :
    0 < sl2Hom (FreeMonoid.ofList w) 0 0 + sl2Hom (FreeMonoid.ofList w) 0 1 ∧
      0 < sl2Hom (FreeMonoid.ofList w) 1 0 + sl2Hom (FreeMonoid.ofList w) 1 1 := by
  induction w with
  | nil =>
    change 0 < (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ∧
      0 < (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 + (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1
    simp
  | cons b w ih =>
    rw [sl2Hom_ofList_cons]
    cases b with
    | false =>
      obtain ⟨h0, h1⟩ := sl2Gen_false_mul_rows (sl2Hom (FreeMonoid.ofList w))
      omega
    | true =>
      obtain ⟨h0, h1⟩ := sl2Gen_true_mul_rows (sl2Hom (FreeMonoid.ofList w))
      omega

private theorem sl2Hom_ofList_false_row_gt (w : List Bool) :
    sl2Hom (FreeMonoid.ofList (false :: w)) 1 0 + sl2Hom (FreeMonoid.ofList (false :: w)) 1 1 <
      sl2Hom (FreeMonoid.ofList (false :: w)) 0 0 +
        sl2Hom (FreeMonoid.ofList (false :: w)) 0 1 := by
  rw [sl2Hom_ofList_cons]
  obtain ⟨h0, h1⟩ := sl2Gen_false_mul_rows (sl2Hom (FreeMonoid.ofList w))
  obtain ⟨hp0, _⟩ := sl2Hom_row_sums_pos w
  omega

private theorem sl2Hom_ofList_true_row_lt (w : List Bool) :
    sl2Hom (FreeMonoid.ofList (true :: w)) 0 0 + sl2Hom (FreeMonoid.ofList (true :: w)) 0 1 <
      sl2Hom (FreeMonoid.ofList (true :: w)) 1 0 +
        sl2Hom (FreeMonoid.ofList (true :: w)) 1 1 := by
  rw [sl2Hom_ofList_cons]
  obtain ⟨h0, h1⟩ := sl2Gen_true_mul_rows (sl2Hom (FreeMonoid.ofList w))
  obtain ⟨_, hp1⟩ := sl2Hom_row_sums_pos w
  omega

private theorem sl2Hom_ofList_injective :
    ∀ u v : List Bool, sl2Hom (FreeMonoid.ofList u) = sl2Hom (FreeMonoid.ofList v) → u = v
  | [], [], _ => rfl
  | [], false :: v, h => by
    have hgt := sl2Hom_ofList_false_row_gt v
    rw [← h] at hgt
    change (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 + (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 <
      (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 at hgt
    simp at hgt
  | [], true :: v, h => by
    have hlt := sl2Hom_ofList_true_row_lt v
    rw [← h] at hlt
    change (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 <
      (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 + (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 at hlt
    simp at hlt
  | false :: u, [], h =>
    (sl2Hom_ofList_injective [] (false :: u) h.symm).symm
  | true :: u, [], h =>
    (sl2Hom_ofList_injective [] (true :: u) h.symm).symm
  | false :: u, false :: v, h => by
    rw [sl2Hom_ofList_cons, sl2Hom_ofList_cons] at h
    exact congrArg (false :: ·) (sl2Hom_ofList_injective u v (sl2Gen_mul_left_cancel false h))
  | true :: u, true :: v, h => by
    rw [sl2Hom_ofList_cons, sl2Hom_ofList_cons] at h
    exact congrArg (true :: ·) (sl2Hom_ofList_injective u v (sl2Gen_mul_left_cancel true h))
  | false :: u, true :: v, h => by
    have hgt := sl2Hom_ofList_false_row_gt u
    have hlt := sl2Hom_ofList_true_row_lt v
    rw [h] at hgt
    omega
  | true :: u, false :: v, h => by
    have hlt := sl2Hom_ofList_true_row_lt u
    have hgt := sl2Hom_ofList_false_row_gt v
    rw [h] at hlt
    omega

private theorem sl2Hom_injective : Function.Injective sl2Hom := by
  intro u v h
  have hlist := sl2Hom_ofList_injective u.toList v.toList h
  exact FreeMonoid.ext_iff.mpr hlist

/-! ### Separating distinct words over any alphabet via `M₂(ℤ)` -/

private def unaryHom : FreeMonoid ℕ →* FreeMonoid Bool :=
  FreeMonoid.lift fun n => FreeMonoid.ofList (List.unaryCode n)

private theorem toList_unaryHom (w : List ℕ) :
    (unaryHom (FreeMonoid.ofList w)).toList = w.flatMap List.unaryCode := by
  induction w with
  | nil => rfl
  | cons n w ih =>
    change (unaryHom (FreeMonoid.of n * FreeMonoid.ofList w)).toList = _
    have hof : unaryHom (FreeMonoid.of n) = FreeMonoid.ofList (List.unaryCode n) :=
      FreeMonoid.lift_eval_of _ n
    rw [map_mul, FreeMonoid.toList_mul, hof, FreeMonoid.toList_ofList, ih, List.flatMap_cons]

private theorem unaryHom_injective : Function.Injective unaryHom := by
  intro u v h
  have hlist : u.toList.flatMap List.unaryCode = v.toList.flatMap List.unaryCode := by
    rw [← toList_unaryHom, ← toList_unaryHom]
    exact congrArg FreeMonoid.toList h
  exact FreeMonoid.ext_iff.mpr (List.flatMap_unaryCode_injective hlist)

private theorem list_eq_of_map_eq_on {β γ : Type*} {s : Set β} {e : β → γ} (he : Set.InjOn e s) :
    ∀ {l₁ l₂ : List β}, (∀ a ∈ l₁, a ∈ s) → (∀ b ∈ l₂, b ∈ s) → l₁.map e = l₂.map e → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hab : a = b := he (h₁ a List.mem_cons_self) (h₂ b List.mem_cons_self) h.1
    have htail := list_eq_of_map_eq_on he (fun x hx => h₁ x (List.mem_cons_of_mem a hx))
      (fun x hx => h₂ x (List.mem_cons_of_mem b hx)) h.2
    rw [hab, htail]

private theorem exists_hom_matrix_ne_of_ne {β : Type v} {u v : FreeMonoid β} (huv : u ≠ v) :
    ∃ ψ : FreeMonoid β →* Matrix (Fin 2) (Fin 2) ℤ, ψ u ≠ ψ v := by
  classical
  let s : Finset β := u.toList.toFinset ∪ v.toList.toFinset
  let e : β → ℕ := fun b => if hb : b ∈ s then (Fintype.equivFin s ⟨b, hb⟩ : ℕ) else 0
  have he : Set.InjOn e (s : Set β) := by
    intro a ha b hb hab
    have ha' : a ∈ s := ha
    have hb' : b ∈ s := hb
    simp only [e, ha', hb', ↓reduceDIte, Fin.val_inj] at hab
    exact congrArg Subtype.val ((Fintype.equivFin s).injective hab)
  refine ⟨sl2Hom.comp (unaryHom.comp (FreeMonoid.map e)), fun h => huv ?_⟩
  have hmap : FreeMonoid.map e u = FreeMonoid.map e v :=
    unaryHom_injective (sl2Hom_injective h)
  have hlist : u.toList.map e = v.toList.map e := by
    simpa only [FreeMonoid.toList_map] using congrArg FreeMonoid.toList hmap
  refine FreeMonoid.ext_iff.mpr (list_eq_of_map_eq_on he ?_ ?_ hlist)
  · intro a ha
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (List.mem_toFinset.mpr ha))
  · intro b hb
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (List.mem_toFinset.mpr hb))

/-! ### Hilbert Basis compactness for matrix equations -/

private structure MatVar (α : Type u) where
  letter : α
  row : Fin 2
  col : Fin 2

private theorem matVar_finite (α : Type u) [Finite α] : Finite (MatVar α) :=
  Finite.of_injective (fun v : MatVar α => (v.letter, (v.row, v.col))) fun a b h => by
    cases a
    cases b
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

private noncomputable def genericMat (α : Type u) :
    FreeMonoid α →* Matrix (Fin 2) (Fin 2) (MvPolynomial (MatVar α) ℤ) :=
  FreeMonoid.lift fun a => Matrix.of fun i j => MvPolynomial.X ⟨a, i, j⟩

private noncomputable def evalMat {α : Type u}
    (ρ : FreeMonoid α →* Matrix (Fin 2) (Fin 2) ℤ) :
    MvPolynomial (MatVar α) ℤ →+* ℤ :=
  MvPolynomial.eval fun v => ρ (FreeMonoid.of v.letter) v.row v.col

private theorem evalMat_genericMat {α : Type u}
    (ρ : FreeMonoid α →* Matrix (Fin 2) (Fin 2) ℤ) (w : FreeMonoid α) (i j : Fin 2) :
    evalMat ρ (genericMat α w i j) = ρ w i j := by
  have h : (evalMat ρ).mapMatrix.toMonoidHom.comp (genericMat α) = ρ := by
    apply FreeMonoid.hom_eq
    intro a
    ext r c
    simp [genericMat, evalMat]
  have hw := DFunLike.congr_fun h w
  simpa [RingHom.mapMatrix_apply] using congrFun (congrFun hw i) j

private noncomputable def eqPolys {α : Type u} (A : Set (FreeMonoid α × FreeMonoid α)) :
    Set (MvPolynomial (MatVar α) ℤ) :=
  {f | ∃ p ∈ A, ∃ i j : Fin 2, f = genericMat α p.1 i j - genericMat α p.2 i j}

private theorem exists_finite_equivalent_matrix_equations {α : Type u} [Finite α]
    (E : Set (FreeMonoid α × FreeMonoid α)) :
    ∃ F ⊆ E, F.Finite ∧
      ∀ ρ : FreeMonoid α →* Matrix (Fin 2) (Fin 2) ℤ,
        (∀ p ∈ E, ρ p.1 = ρ p.2) ↔ (∀ p ∈ F, ρ p.1 = ρ p.2) := by
  have : Finite (MatVar α) := matVar_finite α
  have hfg : (Ideal.span (eqPolys E)).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs_sub, hs_span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (eqPolys E)).mp hfg
  let F : Set (FreeMonoid α × FreeMonoid α) := Set.range fun f : s => (hs_sub f.property).choose
  have hFE : F ⊆ E := by
    rintro _ ⟨f, rfl⟩
    exact (hs_sub f.property).choose_spec.1
  have hs_le : (s : Set (MvPolynomial (MatVar α) ℤ)) ⊆ eqPolys F := by
    intro f hf
    exact ⟨(hs_sub hf).choose, ⟨⟨f, hf⟩, rfl⟩, (hs_sub hf).choose_spec.2⟩
  have hspan_le : Ideal.span (eqPolys E) ≤ Ideal.span (eqPolys F) := by
    change Submodule.span _ (eqPolys E) ≤ Submodule.span _ (eqPolys F)
    rw [hs_span]
    exact Submodule.span_mono hs_le
  refine ⟨F, hFE, Set.finite_range _, fun ρ => ⟨fun h p hp => h p (hFE hp), fun hF p hp => ?_⟩⟩
  have hkerF : eqPolys F ⊆ RingHom.ker (evalMat ρ) := by
    rintro f ⟨q, hq, i, j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, evalMat_genericMat, hF q hq, sub_self]
  have hkerE : Ideal.span (eqPolys E) ≤ RingHom.ker (evalMat ρ) :=
    hspan_le.trans (Ideal.span_le.mpr hkerF)
  ext i j
  have hmem : genericMat α p.1 i j - genericMat α p.2 i j ∈ RingHom.ker (evalMat ρ) :=
    hkerE (Ideal.subset_span ⟨p, hp, i, j, rfl⟩)
  simp only [RingHom.mem_ker, map_sub, evalMat_genericMat, sub_eq_zero] at hmem
  exact hmem

/-! ### Main results: compactness of word equations and Ehrenfeucht's Conjecture -/

/-- **Compactness of systems of word equations** ([AlbertLawrence1985]; [Guba1986];
[HarjuKarhumaki1997, Section 6.2]): for every finite alphabet `α` and every system of word
equations `E ⊆ FreeMonoid α × FreeMonoid α`, there exists a finite subsystem `F ⊆ E` having the
same solutions `σ : FreeMonoid α →* FreeMonoid β` over every target alphabet `β`. -/
theorem exists_finite_equivalent_subsystem {α : Type u} [Finite α]
    (E : Set (FreeMonoid α × FreeMonoid α)) :
    ∃ F ⊆ E, F.Finite ∧
      ∀ {β : Type v} (σ : FreeMonoid α →* FreeMonoid β),
        (∀ p ∈ E, σ p.1 = σ p.2) ↔ (∀ p ∈ F, σ p.1 = σ p.2) := by
  obtain ⟨F, hFE, hFfin, hmat⟩ := exists_finite_equivalent_matrix_equations E
  refine ⟨F, hFE, hFfin, fun σ => ⟨fun h p hp => h p (hFE hp), fun hF p hp => ?_⟩⟩
  by_contra hne
  obtain ⟨ψ, hψ⟩ := exists_hom_matrix_ne_of_ne hne
  have hρF : ∀ q ∈ F, (ψ.comp σ) q.1 = (ψ.comp σ) q.2 := fun q hq => by
    simp only [MonoidHom.comp_apply, hF q hq]
  exact hψ ((hmat (ψ.comp σ)).mpr hρF p hp)

/-- **Ehrenfeucht's Conjecture (Finite Test-Set Theorem)** ([HarjuKarhumaki1997, Chapter 7,
Section 6.2, Theorem 6.1]; [AlbertLawrence1985]; [Guba1986]): every language `L ⊆ FreeMonoid α`
over a finite alphabet `α` has a finite subset `F ⊆ L` (a *test set*) such that for every target
alphabet `β` and any two morphisms `g, h : FreeMonoid α →* FreeMonoid β`, `g` and `h` agree on
`L` if and only if they agree on `F`. -/
theorem exists_finite_testSet {α : Type u} [Finite α] (L : Set (FreeMonoid α)) :
    ∃ F ⊆ L, F.Finite ∧
      ∀ {β : Type v} (g h : FreeMonoid α →* FreeMonoid β),
        (∀ w ∈ L, g w = h w) ↔ (∀ w ∈ F, g w = h w) := by
  let embed : FreeMonoid α → FreeMonoid (α ⊕ α) × FreeMonoid (α ⊕ α) :=
    fun w => (FreeMonoid.map Sum.inl w, FreeMonoid.map Sum.inr w)
  have hembed_inj : Function.Injective embed := fun u v h => by
    have hinl : FreeMonoid.map (Sum.inl : α → α ⊕ α) u = FreeMonoid.map Sum.inl v :=
      congrArg Prod.fst h
    exact FreeMonoid.ext_iff.mpr
      ((List.map_injective_iff.mpr Sum.inl_injective) (by
        simpa only [FreeMonoid.toList_map] using congrArg FreeMonoid.toList hinl))
  obtain ⟨FE, hFE_sub, hFE_fin, hFE_eq⟩ := exists_finite_equivalent_subsystem (embed '' L)
  let F : Set (FreeMonoid α) := embed ⁻¹' FE
  have hFL : F ⊆ L := by
    intro w hw
    obtain ⟨w', hw', hww'⟩ := hFE_sub hw
    exact hembed_inj hww' ▸ hw'
  have hF_img : embed '' F = FE := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hp
      obtain ⟨w, _, rfl⟩ := hFE_sub hp
      exact ⟨w, hp, rfl⟩
  refine ⟨F, hFL, hFE_fin.preimage hembed_inj.injOn, fun g h => ?_⟩
  let σ : FreeMonoid (α ⊕ α) →* FreeMonoid _ :=
    FreeMonoid.lift (Sum.elim (fun a => g (FreeMonoid.of a)) (fun a => h (FreeMonoid.of a)))
  have hσ_inl : ∀ w : FreeMonoid α, σ (FreeMonoid.map Sum.inl w) = g w := fun w => by
    have heq : σ.comp (FreeMonoid.map Sum.inl) = g := by
      apply FreeMonoid.hom_eq
      intro a
      simp [σ]
    exact DFunLike.congr_fun heq w
  have hσ_inr : ∀ w : FreeMonoid α, σ (FreeMonoid.map Sum.inr w) = h w := fun w => by
    have heq : σ.comp (FreeMonoid.map Sum.inr) = h := by
      apply FreeMonoid.hom_eq
      intro a
      simp [σ]
    exact DFunLike.congr_fun heq w
  have hiff := hFE_eq σ
  rw [← hF_img] at hiff
  simpa only [Set.forall_mem_image, embed, hσ_inl, hσ_inr] using hiff

private def homToFreeMonoidHom {α : Type u} {β : Type v} (f : _root_.Language.Hom α β) :
    FreeMonoid α →* FreeMonoid β where
  toFun w := FreeMonoid.ofList (f w.toList)
  map_one' := by simp [FreeMonoid.toList_one]
  map_mul' u v := by
    change FreeMonoid.ofList (f (u.toList ++ v.toList)) = _
    rw [f.map_append]
    rfl

/-- **Finite Test-Set Theorem for CSLib `Language` and `Language.Hom`** ([HarjuKarhumaki1997,
Chapter 7, Section 6.2, Theorem 6.1]): every language `L : Language α` over a finite alphabet `α`
has a finite subset `F ≤ L` on which agreement of any two language homomorphisms
`g, h : Language.Hom α β` is equivalent to agreement on `L`. -/
theorem exists_finite_testSet_language {α : Type u} [Finite α] (L : _root_.Language α) :
    ∃ F : _root_.Language α, F ≤ L ∧ Set.Finite (F : Set (List α)) ∧
      ∀ {β : Type v} (g h : _root_.Language.Hom α β),
        (∀ w ∈ L, g w = h w) ↔ (∀ w ∈ F, g w = h w) := by
  obtain ⟨F, hFL, hFfin, hFeq⟩ :=
    exists_finite_testSet (FreeMonoid.ofList '' (L : Set (List α)))
  refine ⟨FreeMonoid.toList '' F, ?_, hFfin.image _, fun g h => ?_⟩
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := hw
    obtain ⟨v, hv, hvu⟩ := hFL hu
    have hEq : v = u.toList := by simpa using congrArg FreeMonoid.toList hvu
    exact hEq ▸ hv
  · have hiff := hFeq (homToFreeMonoidHom g) (homToFreeMonoidHom h)
    constructor
    · intro hL w hw
      obtain ⟨u, hu, rfl⟩ := hw
      obtain ⟨v, hv, hvu⟩ := hFL hu
      have hEq : v = u.toList := by simpa using congrArg FreeMonoid.toList hvu
      exact hL u.toList (hEq ▸ hv)
    · intro hF w hw
      have h1 : ∀ u ∈ F, homToFreeMonoidHom g u = homToFreeMonoidHom h u := fun u hu =>
        congrArg FreeMonoid.ofList (hF u.toList ⟨u, hu, rfl⟩)
      have h2 := hiff.mpr h1 (FreeMonoid.ofList w) ⟨w, hw, rfl⟩
      simpa [homToFreeMonoidHom] using congrArg FreeMonoid.toList h2

/-- Finiteness of the domain alphabet in `exists_finite_testSet` is necessary: over any infinite
alphabet `α` and any nonempty target alphabet `β`, the single-letter language
`Set.range FreeMonoid.of` has no finite test set. -/
theorem not_exists_finite_testSet_of_infinite {α : Type u} [Infinite α] {β : Type v}
    [Nonempty β] :
    ¬ ∃ F ⊆ Set.range (FreeMonoid.of : α → FreeMonoid α), F.Finite ∧
      ∀ (g h : FreeMonoid α →* FreeMonoid β),
        (∀ w ∈ Set.range (FreeMonoid.of : α → FreeMonoid α), g w = h w) ↔
          (∀ w ∈ F, g w = h w) := by
  classical
  rintro ⟨F, _, hFfin, hFeq⟩
  obtain ⟨b₀⟩ := ‹Nonempty β›
  have hpre_fin : (FreeMonoid.of ⁻¹' F).Finite :=
    hFfin.preimage FreeMonoid.of_injective.injOn
  obtain ⟨a₀, ha₀⟩ := (Set.infinite_univ.sdiff hpre_fin).nonempty
  have ha₀_not : FreeMonoid.of a₀ ∉ F := ha₀.2
  let g : FreeMonoid α →* FreeMonoid β := FreeMonoid.lift fun _ => 1
  let h : FreeMonoid α →* FreeMonoid β :=
    FreeMonoid.lift fun a => if a = a₀ then FreeMonoid.of b₀ else 1
  have hagree : ∀ w ∈ F, g w = h w := by
    intro w hw
    obtain ⟨a, rfl⟩ := ‹F ⊆ Set.range FreeMonoid.of› hw
    have ha : a ≠ a₀ := fun heq => ha₀_not (heq ▸ hw)
    simp [g, h, ha]
  have heq_a₀ := (hFeq g h).mpr hagree (FreeMonoid.of a₀) ⟨a₀, rfl⟩
  simp only [g, h, FreeMonoid.lift_eval_of, ↓reduceIte] at heq_a₀
  have hlen := congrArg (fun w => w.toList.length) heq_a₀
  simp at hlen

/-! ### Boundary checks -/

private example :
    ∃ F ⊆ (Set.univ : Set (FreeMonoid Bool)), F.Finite ∧
      ∀ (g h : FreeMonoid Bool →* FreeMonoid Bool),
        (∀ w ∈ (Set.univ : Set (FreeMonoid Bool)), g w = h w) ↔ (∀ w ∈ F, g w = h w) := by
  obtain ⟨F, hFL, hFfin, hFeq⟩ := exists_finite_testSet (Set.univ : Set (FreeMonoid Bool))
  exact ⟨F, hFL, hFfin, fun g h => hFeq g h⟩

private example :
    ¬ ∀ (g h : FreeMonoid Bool →* FreeMonoid Bool),
        (∀ w ∈ (Set.univ : Set (FreeMonoid Bool)), g w = h w) ↔
          (∀ w ∈ ({1} : Set (FreeMonoid Bool)), g w = h w) := by
  intro h
  have hbad := (h (FreeMonoid.lift fun _ => 1) (FreeMonoid.lift fun _ => FreeMonoid.of true)).mpr
    (by simp) (FreeMonoid.of false) trivial
  have hlen := congrArg (fun w => w.toList.length) hbad
  simp at hlen

end Cslib.Language
