/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Prod
import CslibFrontier.Foundations.Algebra.AperiodicMonoid
import CslibFrontier.Foundations.LinearAlgebra.FinrankMap
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Codimension, linear relations and their fixed spaces

For subspaces `X` and `Y` of a finite-dimensional space, `codim X Y` is the number of independent
linear equations that `Y` imposes on the vectors of `X`, that is the codimension of `X ⊓ Y` in `X`.
Equations behave additively: `k` families of at most `c` equations impose at most `k c`
(`codim_finsetInf_le`). This is the fact that fails for inequalities and that drives the
Sakoda–Sipser lower bound of [AnthropicCryptoNotes2026SakodaSipser].

A *linear relation* on `V` is a subspace of `V × V`. Linear relations form a monoid under
composition, read from left to right. The fixed space `fix x` of a relation consists of the
vectors `ξ` with `(ξ, ξ) ∈ x`, and `loss e x = codim (fix e) (fix x)`.

## Main definitions

* `Cslib.LinearAlgebra.codim`: the codimension of `X ⊓ Y` in `X`.
* `Cslib.LinearAlgebra.LinearRelation`: a subspace of `V × V`, with its composition monoid.
* `Cslib.LinearAlgebra.LinearRelation.fix`, `Cslib.LinearAlgebra.LinearRelation.loss`:
  the fixed space of a relation, and the equations needed to pass from one fixed space to another
  (Definition 4.1 of the note).

## Main results

* `Cslib.LinearAlgebra.codim_finsetInf_le`: the equations of `k` subspaces, each of codimension
  at most `c` in `X`, have codimension at most `k c` in `X`.
* `Cslib.LinearAlgebra.LinearRelation.mem_fix_of_between`: whatever can stand between two
  copies of an idempotent relation is fixed by it (Lemma 4.2 (b)).
* `Cslib.LinearAlgebra.LinearRelation.le_sandwich_of_loss_eq_zero`: a relation of loss zero at
  an idempotent `e` can be inserted between two copies of `e` unnoticed (Lemma 4.2 (e)).
* `Cslib.LinearAlgebra.LinearRelation.loss_conj_le`: conjugating does not increase the loss
  (the linear algebra of Lemma 4.3).

## References

* [Anthropic, *crypto-notes*, note 000166][AnthropicCryptoNotes2026SakodaSipser], Section 4.1,
  Definition 4.1 and Lemmas 4.2 and 4.3. Ported from the note's files `Codimension.lean` and
  `LinearRelation.lean`.
-/

public section

namespace Cslib.LinearAlgebra

open Module Submodule

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-! ## Codimension -/

section Codim

/-- The number of independent equations that `Y` imposes on the vectors of `X`: the codimension of
`X ⊓ Y` in `X`. -/
noncomputable def codim (X Y : Submodule F V) : ℕ :=
  finrank F X - finrank F (X ⊓ Y : Submodule F V)

variable [FiniteDimensional F V] {X X' Y Y' : Submodule F V}

theorem codim_add_finrank_inf (X Y : Submodule F V) :
    codim X Y + finrank F (X ⊓ Y : Submodule F V) = finrank F X :=
  Nat.sub_add_cancel (finrank_mono inf_le_left)

theorem codim_le_finrank (X Y : Submodule F V) : codim X Y ≤ finrank F V :=
  (Nat.sub_le _ _).trans X.finrank_le

theorem codim_eq_zero : codim X Y = 0 ↔ X ≤ Y := by
  rw [codim, Nat.sub_eq_zero_iff_le]
  exact ⟨fun h => inf_eq_left.1 (eq_of_le_of_finrank_le inf_le_left h),
    fun h => finrank_mono (le_inf le_rfl h)⟩

private theorem codim_ker (X : Submodule F V) (f : V →ₗ[F] W) :
    codim X (LinearMap.ker f) = finrank F (X.map f) :=
  Nat.sub_eq_of_eq_add (Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker f X).symm

/-- The codimension is the dimension of the image of `X` in `V ⧸ Y`. -/
private theorem codim_eq_finrank_map (X Y : Submodule F V) :
    codim X Y = finrank F (X.map Y.mkQ) := by
  rw [← codim_ker, ker_mkQ]

theorem codim_mono_left (h : X ≤ X') : codim X Y ≤ codim X' Y := by
  rw [codim_eq_finrank_map, codim_eq_finrank_map]
  exact finrank_mono (map_mono h)

/-- Equations cannot imply more independent equations than their own number: if the equations of
`Y` imply those of `Y'` on `X`, then `Y'` imposes at most as many as `Y`. -/
theorem codim_anti_right (h : X ⊓ Y ≤ Y') : codim X Y' ≤ codim X Y :=
  Nat.sub_le_sub_left (finrank_mono (le_inf inf_le_left h)) _

/-- Imposing the equations of `Y`, and then those of `Y'`. -/
private theorem codim_inf (X Y Y' : Submodule F V) :
    codim X (Y ⊓ Y') = codim X Y + codim (X ⊓ Y) Y' := by
  have h₁ := codim_add_finrank_inf X Y
  have h₂ := codim_add_finrank_inf (X ⊓ Y) Y'
  have h₃ := codim_add_finrank_inf X (Y ⊓ Y')
  rw [inf_assoc] at h₂
  omega

/-- Codimensions add up along a chain. -/
theorem codim_add_codim (h : Y ≤ X) (h' : Y' ≤ Y) : codim X Y + codim Y Y' = codim X Y' := by
  simpa only [inf_eq_right.2 h, inf_eq_right.2 h'] using (codim_inf X Y Y').symm

theorem codim_inf_le (X Y Y' : Submodule F V) : codim X (Y ⊓ Y') ≤ codim X Y + codim X Y' :=
  (codim_inf X Y Y').trans_le (Nat.add_le_add_left (codim_mono_left inf_le_left) _)

/-- The equations of `#s` subspaces, each imposing at most `c` equations on `X`, impose at most
`#s * c` equations on `X`. -/
theorem codim_finsetInf_le {ι : Type*} {s : Finset ι} {Y : ι → Submodule F V} {c : ℕ}
    (h : ∀ i ∈ s, codim X (Y i) ≤ c) : codim X (s.inf Y) ≤ s.card * c := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.inf_empty, Finset.card_empty, Nat.zero_mul, Nat.le_zero,
      codim_eq_zero, le_top]
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.inf_cons, Finset.card_cons, Nat.succ_mul, Nat.add_comm]
    exact (codim_inf_le ..).trans (Nat.add_le_add h.1 (ih h.2))

theorem codim_map [FiniteDimensional F W] (f : V →ₗ[F] W) (X : Submodule F V)
    (Y : Submodule F W) : codim (X.map f) Y = codim X (Y.comap f) := by
  rw [codim_eq_finrank_map, ← map_comp, ← codim_ker, LinearMap.ker_comp, ker_mkQ]

end Codim

/-! ## The monoid of linear relations -/

variable (F V) in
/-- A linear relation on `V`: a subspace of `V × V`. The pair `(ξ, η)` belongs to the relation
when the vector `ξ` at its left end can go with the vector `η` at its right end. -/
structure LinearRelation where
  /-- The pairs of the relation. -/
  pairs : Submodule F (V × V)

namespace LinearRelation

variable {e x y : LinearRelation F V} {ξ η ζ : V}

instance : SetLike (LinearRelation F V) (V × V) where
  coe x := x.pairs
  coe_injective _ _ h := congrArg mk (SetLike.coe_injective h)

@[ext] theorem ext (h : ∀ ξ η, (ξ, η) ∈ x ↔ (ξ, η) ∈ y) : x = y :=
  SetLike.ext fun p => h p.1 p.2

instance : PartialOrder (LinearRelation F V) := .ofSetLike _

theorem le_iff : x ≤ y ↔ ∀ ξ η, (ξ, η) ∈ x → (ξ, η) ∈ y :=
  ⟨fun h _ _ hx => h hx, fun h (p : V × V) hx => h p.1 p.2 hx⟩

/-- The composition of two relations, read from left to right. -/
protected def comp (x y : LinearRelation F V) : LinearRelation F V := ⟨{
  carrier := {p | ∃ η, (p.1, η) ∈ x ∧ (η, p.2) ∈ y}
  zero_mem' := ⟨0, x.pairs.zero_mem, y.pairs.zero_mem⟩
  add_mem' := fun ⟨η, hx, hy⟩ ⟨η', hx', hy'⟩ =>
    ⟨η + η', x.pairs.add_mem hx hx', y.pairs.add_mem hy hy'⟩
  smul_mem' := fun c _ ⟨η, hx, hy⟩ => ⟨c • η, x.pairs.smul_mem c hx, y.pairs.smul_mem c hy⟩ }⟩

/-- The identity relation: the diagonal. -/
protected def diag : LinearRelation F V := ⟨{
  carrier := {p | p.1 = p.2}
  zero_mem' := rfl
  add_mem' := fun h h' => congrArg₂ (· + ·) h h'
  smul_mem' := fun c _ h => congrArg (c • ·) h }⟩

private theorem mem_comp : (ξ, ζ) ∈ x.comp y ↔ ∃ η, (ξ, η) ∈ x ∧ (η, ζ) ∈ y := .rfl

private theorem mem_diag : (ξ, η) ∈ (LinearRelation.diag : LinearRelation F V) ↔ ξ = η := .rfl

protected theorem diag_comp (x : LinearRelation F V) : LinearRelation.diag.comp x = x :=
  ext fun _ _ => by simp only [mem_comp, mem_diag, exists_eq_left']

protected theorem comp_diag (x : LinearRelation F V) : x.comp LinearRelation.diag = x :=
  ext fun _ _ => by simp only [mem_comp, mem_diag, exists_eq_right]

protected theorem comp_assoc (x y z : LinearRelation F V) :
    (x.comp y).comp z = x.comp (y.comp z) :=
  ext fun _ _ => by simp only [mem_comp]; grind

/-- Relations compose from left to right; the identity is the diagonal. -/
instance : Monoid (LinearRelation F V) where
  mul := LinearRelation.comp
  one := LinearRelation.diag
  one_mul := LinearRelation.diag_comp
  mul_one := LinearRelation.comp_diag
  mul_assoc := LinearRelation.comp_assoc

theorem mem_mul : (ξ, ζ) ∈ x * y ↔ ∃ η, (ξ, η) ∈ x ∧ (η, ζ) ∈ y := .rfl

theorem mem_one : (ξ, η) ∈ (1 : LinearRelation F V) ↔ ξ = η := .rfl

/-- Over a finite space there are finitely many linear relations. -/
instance [Finite V] : Finite (LinearRelation F V) :=
  Finite.of_injective (fun x : LinearRelation F V => (x : Set (V × V))) SetLike.coe_injective

/-! ## Fixed spaces -/

/-- The fixed space of a relation: the vectors that can stand at both of its ends (Definition 4.1
of the note). -/
def fix (x : LinearRelation F V) : Submodule F V where
  carrier := {ξ | (ξ, ξ) ∈ x}
  zero_mem' := x.pairs.zero_mem
  add_mem' := x.pairs.add_mem
  smul_mem' c _ := x.pairs.smul_mem c

theorem mem_fix : ξ ∈ fix x ↔ (ξ, ξ) ∈ x := .rfl

/-- The number of independent equations that a vector fixed by `e` must satisfy to be fixed by `x`
(Definition 4.1 of the note). -/
noncomputable abbrev loss (e x : LinearRelation F V) : ℕ := codim (fix e) (fix x)

/-- A vector fixed by `x` and by `y` is fixed by `x * y` (Lemma 4.2 (a)). -/
theorem mem_fix_mul (hx : ξ ∈ fix x) (hy : ξ ∈ fix y) : ξ ∈ fix (x * y) := ⟨ξ, hx, hy⟩

/-- By linearity, whatever can stand between two copies of an idempotent relation is fixed by it
(Lemma 4.2 (b)). -/
theorem mem_fix_of_between (he : IsIdempotentElem e) (h₁ : (ξ, η) ∈ e) (h₂ : (η, ζ) ∈ e) :
    η ∈ fix e := by
  have h₃ : (ξ, ζ) ∈ e := he.eq ▸ ⟨η, h₁, h₂⟩
  have sum : (ξ, η) + (η, ζ) - (ξ, ζ) = (η, η) := by
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_right]
  exact show (η, η) ∈ e.pairs from sum ▸ e.pairs.sub_mem (e.pairs.add_mem h₁ h₂) h₃

/-- Inserting anything between two copies of an idempotent can only shrink the fixed space
(Lemma 4.2 (c)). -/
theorem fix_sandwich_le (he : IsIdempotentElem e) (x : LinearRelation F V) :
    fix (e * x * e) ≤ fix e :=
  fun _ ⟨_, ⟨_, first, _⟩, last⟩ => mem_fix_of_between he last first

/-- Every positive power of a sandwich `e x e` has a fixed space inside that of `e` (the second
inclusion of Lemma 4.2 (d)). -/
theorem fix_sandwich_pow_le (he : IsIdempotentElem e) (x : LinearRelation F V) :
    ∀ m, fix ((e * x * e) ^ (m + 1)) ≤ fix e
  | 0 => by simpa only [zero_add, pow_one] using fix_sandwich_le he x
  | m + 1 => by
    rw [pow_succ, pow_succ']
    simpa only [mul_assoc] using fix_sandwich_le he (x * e * (e * x * e) ^ m * e * x)

/-- A vector fixed by `x` is fixed by every power of `x`. -/
theorem mem_fix_pow (h : ξ ∈ fix x) : ∀ m : ℕ, ξ ∈ fix (x ^ m)
  | 0 => (rfl : ξ = ξ)
  | m + 1 => by rw [pow_succ]; exact mem_fix_mul (mem_fix_pow h m) h

/-- A relation of loss zero can be inserted between two copies of an idempotent unnoticed
(Lemma 4.2 (e)). -/
theorem le_sandwich_of_loss_eq_zero [FiniteDimensional F V] (he : IsIdempotentElem e)
    (h : loss e x = 0) : e ≤ e * x * e := by
  change (e : Set (V × V)) ⊆ (e * x * e : Set (V × V))
  rintro ⟨ξ, ζ⟩ hξζ
  obtain ⟨η, h₁, h₂⟩ : (ξ, ζ) ∈ e * e := he.eq.symm ▸ hξζ
  exact ⟨η, ⟨η, h₁, codim_eq_zero.1 h (mem_fix_of_between he h₁ h₂)⟩, h₂⟩

/-- The linear algebra of Lemma 4.3. A vector `ξ` fixed by `x y` goes out to a vector `η` fixed by
`y x`, and comes back. If `a` fixes `η`, then `x a y` fixes `ξ`. The note counts equations in a
basis; here they are counted on the space of all such round trips `(ξ, η)`. -/
theorem loss_conj_le [FiniteDimensional F V] (x a y : LinearRelation F V) :
    loss (x * y) (x * a * y) ≤ loss (y * x) a := by
  let trips : Submodule F (V × V) :=
    x.pairs ⊓ y.pairs.comap (LinearEquiv.prodComm F V V).toLinearMap
  have out : fix (x * y) = trips.map (LinearMap.fst F V V) :=
    Submodule.ext fun ξ => ⟨fun ⟨η, h⟩ => ⟨(ξ, η), h, rfl⟩, fun ⟨p, h, hp⟩ => hp ▸ ⟨p.2, h⟩⟩
  have back : fix (y * x) = trips.map (LinearMap.snd F V V) :=
    Submodule.ext fun η =>
      ⟨fun ⟨ξ, h⟩ => ⟨(ξ, η), h.symm, rfl⟩, fun ⟨p, h, hp⟩ => hp ▸ ⟨p.1, And.symm h⟩⟩
  rw [loss, loss, out, back, codim_map, codim_map]
  exact codim_anti_right fun p ⟨⟨hx, hy⟩, ha⟩ => ⟨p.2, ⟨p.2, hx, ha⟩, hy⟩

end LinearRelation

end Cslib.LinearAlgebra
