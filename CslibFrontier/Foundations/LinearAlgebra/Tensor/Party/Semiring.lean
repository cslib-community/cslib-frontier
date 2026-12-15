/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.DirectSum
public import Mathlib.Algebra.Order.Ring.Defs
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Unit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The restriction semiring of party tensors

Up to mutual restriction, the tensors over a nonempty finite set `I` of parties form a
commutative semiring, with the block direct sum (`Cslib.PartyTensor.directSum`) as addition and
the tensor product as multiplication [OpenAI2026EuclideanSpectrum, §2.1, p. 7]. The semiring is
Mathlib's `Antisymmetrization (PartyTensor K I) (· ≤ ·)`, ordered by restriction, extending the
commutative monoid of classes of `CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Equivalent`.
Its zero is the class of the tensor with zero-dimensional legs (`Cslib.PartyTensor.instZero`),
which is a restriction of every tensor, and its integer `n` is the class of the unit tensor of
size `n` (`Cslib.PartyTensor.toAntisymmetrization_unit`).

Addition and multiplication are monotone, so the semiring is ordered (`IsOrderedRing`). Over a
field, every element is nonnegative, every nonzero element is at least `1`, and every element is
below a natural number, its rank. These are the hypotheses of the extension theorem
`Cslib.SemiringSpectrum.exists_extension` and of strict comparison
`Cslib.SemiringSpectrum.exists_pow_le_mul_pow_of_lt`.

A party is needed: over no parties a tensor is a scalar, and a scalar is a restriction only of
itself.

## Main definitions

* `Cslib.PartyTensor.instZero`: the zero tensor, with zero-dimensional legs.
* `Cslib.PartyTensor.instCommSemiringAntisymmetrization`: the restriction semiring.

## Main results

* `Cslib.PartyTensor.le_directSum_iff_exists_add`: restrictions of a block direct sum.
* `Cslib.PartyTensor.antisymmRel_mul_directSum`: the product distributes over direct sums.
* `Cslib.PartyTensor.instIsOrderedRingAntisymmetrization`: the semiring is ordered.
* `Cslib.PartyTensor.toAntisymmetrization_le_sum`: a covered tensor is at most the sum of the
  members of its cover.
* `Cslib.PartyTensor.toAntisymmetrization_unit`: the integers are the unit tensors.
* `Cslib.PartyTensor.zero_le_antisymmetrization`,
  `Cslib.PartyTensor.one_le_antisymmetrization`,
  `Cslib.PartyTensor.exists_antisymmetrization_le_natCast`: the hypotheses of the spectral theory.

## References

* [OpenAI2026EuclideanSpectrum], §2.1, p. 7
* [OpenAI2026MatrixExponentNineFourths], §3.2
* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, module
  `OAI.LinearAlgebra.MatrixExponent.Spectral.Semiring` (the semiring `Tensor K S`, with another
  representation of tensors)
-/

public section

namespace Cslib.PartyTensor

open Finset

variable {K : Type*} [CommSemiring K] {I : Type}

/-- The zero tensor: every leg is zero-dimensional. -/
instance instZero : Zero (PartyTensor K I) := ⟨{ Index := fun _ => Empty, entry := fun _ => 0 }⟩

@[simp] theorem zero_entry (x : ∀ p, (0 : PartyTensor K I).Index p) :
    (0 : PartyTensor K I).entry x = 0 := rfl

variable [Fintype I] [DecidableEq I]

/-! ### Direct sums -/

/-- A restriction of a block direct sum is a tensor whose array is a sum of two arrays, the first
a restriction of the first summand and the second one of the second. -/
theorem le_directSum_iff_exists_add {u s t : PartyTensor K I} :
    u ≤ s.directSum t ↔ ∃ v w : (∀ p, u.Index p) → K, (∀ x, u.entry x = v x + w x) ∧
      u.withEntry v ≤ s ∧ u.withEntry w ≤ t := by
  rw [le_directSum_iff, coveredBy_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨v 0, v 1, fun x => by simpa [Fin.sum_univ_two] using hv x, h 0, h 1⟩
  · rintro ⟨v, w, h, hv, hw⟩
    exact ⟨![v, w], fun x => by simpa [Fin.sum_univ_two] using h x,
      Fin.forall_fin_two.2 ⟨hv, hw⟩⟩

/-- Direct sums of restrictions are restrictions. -/
theorem directSum_le_directSum {s s' t t' : PartyTensor K I} (hs : s ≤ s') (ht : t ≤ t') :
    s.directSum t ≤ s'.directSum t' :=
  le_directSum_iff.2 ((le_directSum_iff.1 le_rfl).mono (Fin.forall_fin_two.2 ⟨hs, ht⟩))

/-- Direct sums of equivalent tensors are equivalent. -/
theorem antisymmRel_directSum {s s' t t' : PartyTensor K I} (hs : AntisymmRel (· ≤ ·) s s')
    (ht : AntisymmRel (· ≤ ·) t t') : AntisymmRel (· ≤ ·) (s.directSum t) (s'.directSum t') :=
  ⟨directSum_le_directSum hs.1 ht.1, directSum_le_directSum hs.2 ht.2⟩

private theorem directSum_comm_le (s t : PartyTensor K I) : s.directSum t ≤ t.directSum s := by
  obtain ⟨v, w, h, hv, hw⟩ := le_directSum_iff_exists_add.1 (le_refl (s.directSum t))
  exact le_directSum_iff_exists_add.2 ⟨w, v, fun x => (h x).trans (add_comm _ _), hw, hv⟩

/-- The direct sum is commutative. -/
theorem antisymmRel_directSum_comm (s t : PartyTensor K I) :
    AntisymmRel (· ≤ ·) (s.directSum t) (t.directSum s) :=
  ⟨directSum_comm_le s t, directSum_comm_le t s⟩

/-- The direct sum is associative. -/
theorem antisymmRel_directSum_assoc (s t u : PartyTensor K I) :
    AntisymmRel (· ≤ ·) ((s.directSum t).directSum u) (s.directSum (t.directSum u)) := by
  constructor
  · obtain ⟨v, w, h, hv, hw⟩ :=
      le_directSum_iff_exists_add.1 (le_refl ((s.directSum t).directSum u))
    obtain ⟨v₁, v₂, h', h₁, h₂⟩ := le_directSum_iff_exists_add.1 hv
    refine le_directSum_iff_exists_add.2 ⟨v₁, fun x => v₂ x + w x, fun x => ?_, h₁,
      le_directSum_iff_exists_add.2 ⟨v₂, w, fun _ => rfl, h₂, hw⟩⟩
    rw [h x, show v x = v₁ x + v₂ x from h' x, add_assoc]
  · obtain ⟨v, w, h, hv, hw⟩ :=
      le_directSum_iff_exists_add.1 (le_refl (s.directSum (t.directSum u)))
    obtain ⟨w₁, w₂, h', h₁, h₂⟩ := le_directSum_iff_exists_add.1 hw
    refine le_directSum_iff_exists_add.2 ⟨fun x => v x + w₁ x, w₂, fun x => ?_,
      le_directSum_iff_exists_add.2 ⟨v, w₁, fun _ => rfl, hv, h₁⟩, h₂⟩
    rw [h x, show w x = w₁ x + w₂ x from h' x, add_assoc]

variable [Nonempty I]

/-! ### Zero arrays -/

/-- A tensor whose array is zero is a restriction of every tensor. -/
theorem le_of_entry_eq_zero {s : PartyTensor K I} (h : ∀ x, s.entry x = 0) (t : PartyTensor K I) :
    s ≤ t :=
  ⟨⟨fun _ => 0⟩, funext fun x => by
    rw [h, LocalMap.eval, Finset.sum_eq_zero fun y _ => by
      rw [Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary I)) rfl, zero_mul]]⟩

/-- The zero tensor is a restriction of every tensor. -/
theorem zero_le' (t : PartyTensor K I) : 0 ≤ t := le_of_entry_eq_zero (fun _ => rfl) t

/-- A restriction of the zero tensor has a zero array. -/
theorem entry_eq_zero_of_le_zero {s : PartyTensor K I} (h : s ≤ 0) (x : ∀ p, s.Index p) :
    s.entry x = 0 := by
  obtain ⟨L, hL⟩ := h
  have : IsEmpty (∀ p, (0 : PartyTensor K I).Index p) :=
    ⟨fun y => (y (Classical.arbitrary I)).elim⟩
  rw [← hL, LocalMap.eval, Finset.univ_eq_empty, Finset.sum_empty]

/-- A tensor whose array is zero is equivalent to the zero tensor. -/
theorem antisymmRel_zero_of_entry_eq_zero {s : PartyTensor K I} (h : ∀ x, s.entry x = 0) :
    AntisymmRel (· ≤ ·) s 0 :=
  ⟨le_of_entry_eq_zero h 0, zero_le' s⟩

/-! ### The direct sum as an addition -/

/-- The zero tensor is neutral for the direct sum. -/
theorem antisymmRel_zero_directSum (t : PartyTensor K I) :
    AntisymmRel (· ≤ ·) ((0 : PartyTensor K I).directSum t) t := by
  constructor
  · obtain ⟨v, w, h, hv, hw⟩ :=
      le_directSum_iff_exists_add.1 (le_refl ((0 : PartyTensor K I).directSum t))
    refine (le_of_entry_eq (s := (0 : PartyTensor K I).directSum t)
      (t := ((0 : PartyTensor K I).directSum t).withEntry w)
      (fun _ a => a) fun x => ?_).trans hw
    rw [h x, show v x = 0 from entry_eq_zero_of_le_zero hv x, zero_add]
    rfl
  · exact le_directSum_iff_exists_add.2 ⟨fun _ => 0, t.entry, fun _ => (zero_add _).symm,
      le_of_entry_eq_zero (fun _ => rfl) _, le_of_entry_eq (fun _ a => a) fun _ => rfl⟩

omit [Fintype I] [DecidableEq I] [Nonempty I] in
/-- An index tuple of a block direct sum lies in the all-left block, in the all-right block, or
outside both. -/
private theorem sum_trichotomy {α β : I → Type} (x : ∀ i, α i ⊕ β i) :
    (∃ y : ∀ i, α i, x = fun i => .inl (y i)) ∨ (∃ y : ∀ i, β i, x = fun i => .inr (y i)) ∨
      ∃ a b, (x a).isLeft ∧ (x b).isRight := by
  by_cases hl : ∀ i, (x i).isLeft
  · exact .inl ⟨fun i => (x i).getLeft (hl i), funext fun i => (Sum.inl_getLeft _ _).symm⟩
  by_cases hr : ∀ i, (x i).isRight
  · exact .inr (.inl ⟨fun i => (x i).getRight (hr i), funext fun i => (Sum.inr_getRight _ _).symm⟩)
  push Not at hl hr
  obtain ⟨b, hb⟩ := hl
  obtain ⟨a, ha⟩ := hr
  exact .inr (.inr ⟨a, b, by simpa using ha, by simpa using hb⟩)

private theorem isLeft_prodSumDistrib_symm {α β γ : Type} (z : (α × β) ⊕ (α × γ)) :
    ((Equiv.prodSumDistrib α β γ).symm z).2.isLeft = z.isLeft := by
  rcases z with _ | _ <;> rfl

private theorem isRight_prodSumDistrib_symm {α β γ : Type} (z : (α × β) ⊕ (α × γ)) :
    ((Equiv.prodSumDistrib α β γ).symm z).2.isRight = z.isRight := by
  rcases z with _ | _ <;> rfl

/-- The product distributes over direct sums. -/
theorem antisymmRel_mul_directSum (s t u : PartyTensor K I) :
    AntisymmRel (· ≤ ·) (s * t.directSum u) ((s * t).directSum (s * u)) := by
  constructor
  · have h := (CoveredBy.single (le_refl s)).mul (le_directSum_iff.1 (le_refl (t.directSum u)))
    refine le_directSum_iff.2 ((h.reindex (Equiv.punitProd (Fin 2)).symm).mono ?_)
    exact Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩
  · refine le_of_entry_eq (fun _ => (Equiv.prodSumDistrib _ _ _).symm) fun x => ?_
    rcases sum_trichotomy x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨a, b, ha, hb⟩
    · change _ = s.entry (fun p => (y p).1) * (t.directSum u).entry fun p => .inl (y p).2
      rw [directSum_entry_inl, directSum_entry_inl, mul_entry]
    · change _ = s.entry (fun p => (y p).1) * (t.directSum u).entry fun p => .inr (y p).2
      rw [directSum_entry_inr, directSum_entry_inr, mul_entry]
    · rw [directSum_entry_mixed _ _ x ha hb]
      refine Eq.symm ((congrArg (s.entry _ * ·)
        (directSum_entry_mixed t u _ (a := a) (b := b) ?_ ?_)).trans (mul_zero _))
      · exact (isLeft_prodSumDistrib_symm _).trans ha
      · exact (isRight_prodSumDistrib_symm _).trans hb

/-! ### The semiring -/

instance : Zero (Antisymmetrization (PartyTensor K I) (· ≤ ·)) :=
  ⟨toAntisymmetrization (· ≤ ·) 0⟩

instance : Add (Antisymmetrization (PartyTensor K I) (· ≤ ·)) :=
  ⟨Quotient.map₂ directSum fun _ _ h _ _ h' => antisymmRel_directSum h h'⟩

/-- The classes of tensors under mutual restriction form a commutative semiring, with the direct
sum as addition and the product as multiplication [OpenAI2026EuclideanSpectrum, §2.1, p. 7]. -/
instance instCommSemiringAntisymmetrization :
    CommSemiring (Antisymmetrization (PartyTensor K I) (· ≤ ·)) where
  __ := (inferInstance : CommMonoid (Antisymmetrization (PartyTensor K I) (· ≤ ·)))
  __ := (inferInstance : Zero (Antisymmetrization (PartyTensor K I) (· ≤ ·)))
  __ := (inferInstance : Add (Antisymmetrization (PartyTensor K I) (· ≤ ·)))
  add_assoc x y z := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    induction z using Antisymmetrization.ind
    exact (toAntisymmetrization_eq _ _ _).2 (antisymmRel_directSum_assoc _ _ _)
  zero_add x := by
    induction x using Antisymmetrization.ind
    exact (toAntisymmetrization_eq _ _ _).2 (antisymmRel_zero_directSum _)
  add_zero x := by
    induction x using Antisymmetrization.ind
    exact (toAntisymmetrization_eq _ _ _).2
      ((antisymmRel_directSum_comm _ _).trans (antisymmRel_zero_directSum _))
  add_comm x y := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    exact (toAntisymmetrization_eq _ _ _).2 (antisymmRel_directSum_comm _ _)
  nsmul := nsmulRec
  left_distrib x y z := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    induction z using Antisymmetrization.ind
    exact (toAntisymmetrization_eq _ _ _).2 (antisymmRel_mul_directSum _ _ _)
  right_distrib x y z := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    induction z using Antisymmetrization.ind
    exact (toAntisymmetrization_eq _ _ _).2 <| (antisymmRel_mul_comm _ _).trans <|
      (antisymmRel_mul_directSum _ _ _).trans <|
        antisymmRel_directSum (antisymmRel_mul_comm _ _) (antisymmRel_mul_comm _ _)
  zero_mul x := by
    induction x using Antisymmetrization.ind
    exact (toAntisymmetrization_eq _ _ _).2
      (antisymmRel_zero_of_entry_eq_zero fun _ => zero_mul _)
  mul_zero x := by
    induction x using Antisymmetrization.ind
    exact (toAntisymmetrization_eq _ _ _).2
      (antisymmRel_zero_of_entry_eq_zero fun _ => mul_zero _)

omit [Nonempty I] in
theorem toAntisymmetrization_zero :
    toAntisymmetrization (· ≤ ·) (0 : PartyTensor K I) = 0 := rfl

omit [Nonempty I] in
theorem toAntisymmetrization_directSum (s t : PartyTensor K I) :
    toAntisymmetrization (· ≤ ·) (s.directSum t) =
      toAntisymmetrization (· ≤ ·) s + toAntisymmetrization (· ≤ ·) t :=
  rfl

/-- Restriction makes the semiring of classes an ordered semiring. -/
instance instIsOrderedRingAntisymmetrization :
    IsOrderedRing (Antisymmetrization (PartyTensor K I) (· ≤ ·)) where
  add_le_add_left x y h z := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    induction z using Antisymmetrization.ind
    exact toAntisymmetrization_le_toAntisymmetrization_iff.2
      (directSum_le_directSum (toAntisymmetrization_le_toAntisymmetrization_iff.1 h) le_rfl)
  zero_le_one := toAntisymmetrization_le_toAntisymmetrization_iff.2 (zero_le' _)
  mul_le_mul_of_nonneg_left x _ y z h := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    induction z using Antisymmetrization.ind
    exact toAntisymmetrization_le_toAntisymmetrization_iff.2
      (mul_le_mul' le_rfl (toAntisymmetrization_le_toAntisymmetrization_iff.1 h))
  mul_le_mul_of_nonneg_right x _ y z h := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    induction z using Antisymmetrization.ind
    exact toAntisymmetrization_le_toAntisymmetrization_iff.2
      (mul_le_mul' (toAntisymmetrization_le_toAntisymmetrization_iff.1 h) le_rfl)

/-- Every class is nonnegative. -/
theorem zero_le_antisymmetrization (x : Antisymmetrization (PartyTensor K I) (· ≤ ·)) : 0 ≤ x := by
  induction x using Antisymmetrization.ind
  exact toAntisymmetrization_le_toAntisymmetrization_iff.2 (zero_le' _)

/-- The class of a tensor is zero exactly when its array is zero. -/
theorem toAntisymmetrization_eq_zero {t : PartyTensor K I} :
    toAntisymmetrization (· ≤ ·) t = 0 ↔ ∀ x, t.entry x = 0 :=
  ⟨fun h => entry_eq_zero_of_le_zero ((toAntisymmetrization_eq _ _ _).1 h).1,
    fun h => (toAntisymmetrization_eq _ _ _).2 (antisymmRel_zero_of_entry_eq_zero h)⟩

/-- A covered tensor is at most the sum of the members of its cover. -/
theorem toAntisymmetrization_le_sum {κ : Type} [Fintype κ] {s : PartyTensor K I}
    {b : κ → PartyTensor K I} (h : s.CoveredBy b) :
    toAntisymmetrization (· ≤ ·) s ≤ ∑ k, toAntisymmetrization (· ≤ ·) (b k) := by
  have key : ∀ (n : ℕ) (s : PartyTensor K I) (b : Fin n → PartyTensor K I), s.CoveredBy b →
      toAntisymmetrization (· ≤ ·) s ≤ ∑ k, toAntisymmetrization (· ≤ ·) (b k) := by
    intro n
    induction n with
    | zero =>
      intro s b h
      obtain ⟨L, hL⟩ := h
      rw [Fin.sum_univ_zero, ← toAntisymmetrization_zero]
      exact toAntisymmetrization_le_toAntisymmetrization_iff.2
        (le_of_entry_eq_zero (fun x => by simpa using hL x) 0)
    | succ n ih =>
      intro s b h
      obtain ⟨v, hv, hle⟩ := coveredBy_iff.1 h
      let r := s.withEntry fun x => ∑ k : Fin n, v k.succ x
      have hr : r.CoveredBy fun k : Fin n => b k.succ :=
        (CoveredBy.withEntry r (fun k : Fin n => v k.succ) fun _ => rfl).mono fun k => hle k.succ
      have hs : s ≤ (b 0).directSum r := le_directSum_iff_exists_add.2
        ⟨v 0, fun x => ∑ k : Fin n, v k.succ x, fun x => (hv x).trans (Fin.sum_univ_succ _),
          hle 0, le_rfl⟩
      rw [Fin.sum_univ_succ]
      exact (toAntisymmetrization_le_toAntisymmetrization_iff.2 hs).trans
        (add_le_add le_rfl (ih r _ hr))
  let e := Fintype.equivFin κ
  rw [← e.symm.sum_comp]
  exact key _ s _ (h.reindex e.symm)

/-- The unit tensor of size `n + 1` contains the unit tensor of size `n` and a further diagonal
entry. -/
private theorem unit_directSum_one_le (n : ℕ) :
    (unit K I n).directSum 1 ≤ unit K I (n + 1) := by
  refine le_of_entry_eq (fun _ => Sum.elim Fin.castSucc fun _ => Fin.last n) fun x => ?_
  rcases sum_trichotomy x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨a, b, ha, hb⟩
  · rw [directSum_entry_inl]
    exact unit_entry_congr (y := fun p => Fin.castSucc (y p))
      ⟨fun hx i j => congrArg _ (hx i j), fun hx i j => Fin.castSucc_injective _ (hx i j)⟩
  · rw [directSum_entry_inr]
    exact (unit_entry_of fun _ _ => rfl).symm
  · rw [directSum_entry_mixed _ _ x ha hb]
    refine (unit_entry_of_not (K := K)
      (x := fun p => Sum.elim Fin.castSucc (fun _ => Fin.last n) (x p)) fun h => ?_).symm
    have := h a b
    rcases hxa : x a with va | va
    · rcases hxb : x b with vb | vb
      · rw [hxb] at hb
        exact absurd hb (by simp)
      · rw [hxa, hxb] at this
        exact Fin.castSucc_ne_last va this
    · rw [hxa] at ha
      exact absurd ha (by simp)

/-- The integer `n` of the semiring is the class of the unit tensor of size `n`
[OpenAI2026EuclideanSpectrum, §2.1, p. 7]. -/
theorem toAntisymmetrization_unit (n : ℕ) :
    toAntisymmetrization (· ≤ ·) (unit K I n) = n := by
  refine le_antisymm ?_ ?_
  · simpa [toAntisymmetrization_one] using
      toAntisymmetrization_le_sum (coveredBy_one_iff_le_unit.mpr (le_refl (unit K I n)))
  · induction n with
    | zero => exact Nat.cast_zero.trans_le (zero_le_antisymmetrization _)
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (add_le_add ih le_rfl).trans
        (toAntisymmetrization_le_toAntisymmetrization_iff.2 (unit_directSum_one_le n))

/-- Every class is below a natural number: a tensor is at most its rank, which is at most the
number of its entries. -/
theorem exists_antisymmetrization_le_natCast (x : Antisymmetrization (PartyTensor K I) (· ≤ ·)) :
    ∃ n : ℕ, x ≤ n := by
  induction x using Antisymmetrization.ind with | _ t
  exact ⟨_, toAntisymmetrization_unit (K := K) (I := I) _ ▸
    toAntisymmetrization_le_toAntisymmetrization_iff.2 (le_unit_card t)⟩

/-- Over a field, every nonzero class is at least `1`: a tensor with a nonzero entry restricts
to `1`. -/
theorem one_le_antisymmetrization {K : Type*} [Field K]
    {x : Antisymmetrization (PartyTensor K I) (· ≤ ·)} (hx : x ≠ 0) : 1 ≤ x := by
  induction x using Antisymmetrization.ind with | _ t
  obtain ⟨y, hy⟩ := not_forall.1 (mt toAntisymmetrization_eq_zero.2 hx)
  exact toAntisymmetrization_le_toAntisymmetrization_iff.2 (one_le_of_entry_ne_zero hy)

end Cslib.PartyTensor
