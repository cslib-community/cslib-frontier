/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.CNF
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Basic.Real.Basic

/-!
# Succinct polynomials in dual variables

A succinct polynomial in the dual variables `x_v` and `x̄_v` of a finite set of Boolean variables is
a multilinear polynomial none of whose monomials contains both `x_v` and `x̄_v`. Each monomial of
such a polynomial is determined by the partial assignment that makes it equal to `1`, so this module
represents a succinct polynomial over `R` by a function on partial assignments (*cubes*), namely
its table of coefficients. In the twin variables `Literal V` of
`Cslib.Logic.PL.Clause.toPoly`, the variable `x_v` is `X (v, true)` and `x̄_v` is `X (v, false)`;
a variable `X (v, b)` is `1` exactly when `v` has the value `b`.

The module provides the operations used to split a polynomial along one variable (the parts
`P_{v,*}`, `P_{v,0}`, `P_{v,1}` of [Braulov, Filmus, Smal, §3][BraulovFilmusSmal2026]), their
effect on sparsity, and the two evaluations: the polynomial in `MvPolynomial (Literal V) R`, and its
value at the valid assignments, those with `x̄_v = 1 - x_v`.

## Main definitions

* `Cslib.Logic.PL.Hitting.Cube`: a partial assignment of the variables.
* `Cslib.Logic.PL.Hitting.Cube.poly`: the monomial of a cube.
* `Cslib.Logic.PL.Hitting.toPoly`: the polynomial of a table of coefficients.
* `Cslib.Logic.PL.Hitting.val`: its value at a valid assignment.
* `Cslib.Logic.PL.Hitting.sparsity`: the number of nonzero coefficients.
* `Cslib.Logic.PL.Hitting.part`, `Cslib.Logic.PL.Hitting.ext`: the parts of a polynomial along a
  variable, and the multiplication of a polynomial free of the variable by `x_v` or `x̄_v`.

## Main results

* `Cslib.Logic.PL.Hitting.eq_part_add_ext`: a polynomial is the sum of its three parts along a
  variable.
* `Cslib.Logic.PL.Hitting.val_update`: the value at a valid assignment with `v` set to `b` is the
  value of two parts.
* `Cslib.Logic.PL.Hitting.eval_toPoly`: the polynomial of a table evaluates to its value.
* `Cslib.Logic.PL.Hitting.sparsity_part_sum`: the sparsities of the three parts add up to the
  sparsity.

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*, arXiv:2612.37676,
  Section 3][BraulovFilmusSmal2026]
-/

@[expose] public section

namespace Cslib.Logic.PL.Hitting

open MvPolynomial Function

/-- A cube: a partial assignment of the variables. `c v = none` leaves `v` free and
`c v = some b` fixes it to `b`. -/
abbrev Cube (V : Type*) := V → Option Bool

/-- An assignment `σ` extends a cube when it agrees with every fixed variable. -/
def Cube.Holds {V : Type*} (c : Cube V) (σ : V → Bool) : Prop :=
  ∀ v, c v = none ∨ c v = some (σ v)

section Plain

variable {V : Type*}

/-- A table is free of `k` when no cube with a nonzero coefficient fixes `k`. -/
def Free {R : Type*} [Zero R] (k : V) (Q : Cube V → R) : Prop := ∀ c, Q c ≠ 0 → c k = none

/-- A table is supported on `S` when every cube with a nonzero coefficient fixes only
variables of `S`. -/
def Supp {R : Type*} [Zero R] (S : Finset V) (P : Cube V → R) : Prop :=
  ∀ c, P c ≠ 0 → ∀ v, v ∉ S → c v = none

end Plain

section Decidable

variable {V : Type*} [DecidableEq V]

/-- The part of a table along the variable `k`: the cubes that leave `k` free, with the cubes
fixing `k` to `o` read through the substitution `k ↦ o`. For `o = none` this is the part of the
polynomial not involving `k`, and for `o = some b` it is the coefficient of the variable `X (k, b)`
(the parts `P_{k,*}`, `P_{k,0}`, `P_{k,1}` of the source). -/
def part {R : Type*} [Zero R] (P : Cube V → R) (k : V) (o : Option Bool) : Cube V → R :=
  fun c => if c k = none then P (update c k o) else 0

/-- Multiplication of a table by `X (k, b)`, for a table free of `k`. -/
def ext {R : Type*} [Zero R] (k : V) (b : Bool) (Q : Cube V → R) : Cube V → R :=
  fun c => if c k = some b then Q (update c k none) else 0

variable {R : Type*}

theorem update_self_of_eq {c : Cube V} {k : V} {o : Option Bool} (h : c k = o) :
    update c k o = c := by
  subst h
  exact update_eq_self _ _

theorem part_none [Zero R] (P : Cube V → R) (k : V) (c : Cube V) (h : c k = none) :
    part P k none c = P c := by
  simp [part, h, update_self_of_eq h]

theorem free_part [Zero R] (P : Cube V → R) (k : V) (o : Option Bool) :
    Free k (part P k o) := by
  intro c hc
  by_contra h
  exact hc (by simp [part, h])

/-- A table is the sum of its three parts along a variable. -/
theorem eq_part_add_ext [AddCommMonoid R] (P : Cube V → R) (k : V) :
    P = part P k none + ext k false (part P k (some false)) +
      ext k true (part P k (some true)) := by
  funext c
  simp only [Pi.add_apply, part, ext]
  rcases h : c k with _ | b
  · simp [update_self_of_eq h]
  · cases b
    · simp [update_idem, update_self_of_eq h]
    · simp [update_idem, update_self_of_eq h]

theorem holds_update_of_none {c : Cube V} {σ : V → Bool} {k : V} (h : c k = none) (b : Bool) :
    Cube.Holds c (update σ k b) ↔ Cube.Holds c σ := by
  unfold Cube.Holds
  refine forall_congr' fun v => ?_
  by_cases hv : v = k
  · subst hv; simp [h]
  · simp [update_of_ne hv]

theorem holds_update_some {c : Cube V} {σ : V → Bool} {k : V} (h : c k = none) (b b' : Bool) :
    Cube.Holds (update c k (some b')) (update σ k b) ↔ b' = b ∧ Cube.Holds c σ := by
  unfold Cube.Holds
  constructor
  · intro H
    have hk := H k
    simp only [update_self, reduceCtorEq, Option.some.injEq, false_or] at hk
    refine ⟨hk, fun v => ?_⟩
    by_cases hv : v = k
    · subst hv; simp [h]
    · simpa [update_of_ne hv] using H v
  · rintro ⟨rfl, H⟩ v
    by_cases hv : v = k
    · subst hv; simp
    · simpa [update_of_ne hv] using H v

theorem ext_add [AddZeroClass R] (k : V) (b : Bool) (P Q : Cube V → R) :
    ext k b (P + Q) = ext k b P + ext k b Q := by
  funext c; simp only [ext, Pi.add_apply]; split_ifs <;> simp

theorem ext_neg [SubtractionMonoid R] (k : V) (b : Bool) (P : Cube V → R) :
    ext k b (-P) = -ext k b P := by
  funext c; simp only [ext, Pi.neg_apply]; split_ifs <;> simp

theorem ext_sub [AddGroup R] (k : V) (b : Bool) (P Q : Cube V → R) :
    ext k b (P - Q) = ext k b P - ext k b Q := by
  funext c; simp only [ext, Pi.sub_apply]; split_ifs <;> simp

theorem ext_zero [Zero R] (k : V) (b : Bool) : ext k b (0 : Cube V → R) = 0 := by
  funext c; simp [ext]

theorem ext_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι) (k : V) (b : Bool)
    (Q : ι → Cube V → R) : ext k b (∑ i ∈ s, Q i) = ∑ i ∈ s, ext k b (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ext_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, ext_add, ih]

end Decidable

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Cube

/-- The number of variables a cube fixes: the degree of its monomial. -/
def card (c : Cube V) : ℕ := (Finset.univ.filter fun v => c v ≠ none).card

instance (c : Cube V) (σ : V → Bool) : Decidable (Holds c σ) :=
  inferInstanceAs (Decidable (∀ v, c v = none ∨ c v = some (σ v)))

/-- The monomial of a cube: the product of `x_v` for `v` fixed to `true` and `x̄_v` for `v` fixed
to `false`, as the variable `X (v, b)` of `Literal V`. -/
noncomputable def poly (R : Type*) [CommSemiring R] (c : Cube V) : MvPolynomial (Literal V) R :=
  ∏ v, (c v).elim 1 fun b => X (v, b)

theorem card_update_none (c : Cube V) (k : V) (h : c k = none) (b : Bool) :
    card (update c k (some b)) = card c + 1 := by
  unfold card
  have hk : k ∉ Finset.univ.filter fun v => c v ≠ none := by simp [h]
  rw [← Finset.card_insert_of_notMem hk]
  congr 1
  ext v
  by_cases hv : v = k
  · subst hv; simp
  · simp [hv]

theorem card_update_none_le (c : Cube V) (k : V) :
    card (update c k none) ≤ card c := by
  unfold card
  refine Finset.card_le_card fun v hv => ?_
  by_cases hvk : v = k
  · subst hvk; simp at hv
  · simpa [update_of_ne hvk] using hv

theorem card_eq_of_get (c : Cube V) (k : V) (b : Bool) (h : c k = some b) :
    card (update c k none) + 1 = card c := by
  have h1 : update (update c k none) k (some b) = c := by
    rw [update_idem, ← h, update_eq_self]
  have := card_update_none (update c k none) k (by simp) b
  rw [h1] at this
  omega

theorem poly_update_none (R : Type*) [CommSemiring R] (c : Cube V) (k : V) (h : c k = none)
    (b : Bool) : poly R (update c k (some b)) = X (k, b) * poly R c := by
  unfold poly
  have key : ∀ d : Cube V, (∏ v, (d v).elim (1 : MvPolynomial (Literal V) R) fun b => X (v, b)) =
      (d k).elim 1 (fun b => X (k, b)) *
        ∏ v ∈ Finset.univ.erase k, (d v).elim 1 fun b => X (v, b) :=
    fun d => (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
  rw [key, key c, update_self, h]
  simp only [Option.elim_some, Option.elim_none, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hv)]

omit [DecidableEq V] in
theorem eval_poly (R : Type*) [CommSemiring R] (c : Cube V) (σ : V → Bool) :
    MvPolynomial.eval (Literal.toPolyAssignment R σ) (poly R c) =
      if Holds c σ then 1 else 0 := by
  unfold poly
  rw [map_prod (MvPolynomial.eval (Literal.toPolyAssignment R σ))]
  by_cases h : Holds c σ
  · simp only [h, ↓reduceIte]
    refine Finset.prod_eq_one fun v _ => ?_
    rcases hv : c v with _ | b
    · simp
    · have hb : b = σ v := by
        rcases h v with h' | h'
        · rw [hv] at h'; exact absurd h' (by simp)
        · rw [hv] at h'; exact Option.some.inj h'
      simp [Literal.toPolyAssignment, Literal.eval, hb]
  · simp only [h, ↓reduceIte]
    obtain ⟨v, hv⟩ : ∃ v, ¬ (c v = none ∨ c v = some (σ v)) := by
      simpa [Holds] using h
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rcases hcv : c v with _ | b
    · exact absurd (Or.inl hcv) hv
    · have hb : b ≠ σ v := fun hb => hv (Or.inr (by rw [hcv, hb]))
      simp only [Literal.toPolyAssignment, Literal.eval, Option.elim_some, eval_X]
      simp [hb.symm]

end Cube

variable {R : Type*}

open scoped Classical in
/-- The sparsity of a table of coefficients: the number of nonzero coefficients. -/
noncomputable def sparsity [Zero R] (P : Cube V → R) : ℕ :=
  (Finset.univ.filter fun c => P c ≠ 0).card

/-- The polynomial in the twin variables `Literal V` with the given coefficients. -/
noncomputable def toPoly [CommSemiring R] (P : Cube V → R) : MvPolynomial (Literal V) R :=
  ∑ c, C (P c) * Cube.poly R c

/-- The value of a table of coefficients at the valid assignment of `σ`, where `x_v = σ v` and
`x̄_v = 1 - σ v`. -/
def val [AddCommMonoid R] (P : Cube V → R) (σ : V → Bool) : R :=
  ∑ c, if Cube.Holds c σ then P c else 0

/-- A table vanishes when its value is `0` at every valid assignment. -/
def Vanishes [AddCommMonoid R] (P : Cube V → R) : Prop := ∀ σ, val P σ = 0

section Sums

variable {M : Type*} [AddCommMonoid M]

/-- The cubes fixing `k` to `b` are in bijection with the cubes leaving `k` free. -/
theorem sum_ite_some (g : Cube V → M) (k : V) (b : Bool) :
    ∑ c, (if c k = some b then g c else 0) =
      ∑ c, if c k = none then g (update c k (some b)) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun c => update c k none) (fun c => update c k (some b))
    ?_ ?_ ?_ ?_ ?_
  · intro c hc; simp
  · intro c hc; simp
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [update_idem, ← hc, update_eq_self]
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [update_idem, ← hc, update_eq_self]
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [update_idem, ← hc, update_eq_self]

/-- A sum over all cubes is the sum over the cubes leaving `k` free of the values at the cube and
at its two extensions fixing `k`. -/
theorem sum_split (g : Cube V → M) (k : V) :
    ∑ c, g c = (∑ c, if c k = none then g c else 0) +
      (∑ c, if c k = none then g (update c k (some false)) else 0) +
      ∑ c, if c k = none then g (update c k (some true)) else 0 := by
  rw [← sum_ite_some g k false, ← sum_ite_some g k true, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases h : c k with _ | b
  · simp
  · cases b <;> simp

theorem sum_comp_part [Zero R] (G : R → M) (hG : G 0 = 0) (P : Cube V → R) (k : V) :
    ∑ c, G (P c) = ∑ c, G (part P k none c) + ∑ c, G (part P k (some false) c) +
      ∑ c, G (part P k (some true) c) := by
  have e : ∀ o, ∑ c, G (part P k o c) = ∑ c, if c k = none then G (P (update c k o)) else 0 :=
    fun o => Finset.sum_congr rfl fun c _ => by unfold part; split_ifs <;> simp [hG]
  rw [e, e, e, sum_split (fun c => G (P c)) k]
  congr 2
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rw [update_self_of_eq h]
  · rfl

end Sums

open scoped Classical in
theorem sparsity_part_sum [Zero R] (P : Cube V → R) (k : V) :
    sparsity (part P k none) + sparsity (part P k (some false)) +
      sparsity (part P k (some true)) = sparsity P := by
  unfold sparsity
  simp only [Finset.card_filter]
  exact (sum_comp_part (fun x : R => if x ≠ 0 then 1 else 0) (by simp) P k).symm

open scoped Classical in
theorem sparsity_part_none [Zero R] (P : Cube V → R) (k : V) :
    sparsity (part P k none) = (Finset.univ.filter fun c => P c ≠ 0 ∧ c k = none).card := by
  unfold sparsity
  congr 1
  ext c
  by_cases h : c k = none
  · simp [part_none P k c h, h]
  · simp [part, h]

open scoped Classical in
theorem sparsity_add_le [AddCommMonoid R] (P Q : Cube V → R) :
    sparsity (P + Q) ≤ sparsity P + sparsity Q := by
  unfold sparsity
  refine le_trans (Finset.card_le_card fun c hc => ?_) (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hc ⊢
  by_contra h
  push Not at h
  exact hc (by rw [h.1, h.2, add_zero])

open scoped Classical in
theorem sparsity_neg [AddGroup R] (P : Cube V → R) : sparsity (-P) = sparsity P := by
  simp [sparsity]

open scoped Classical in
theorem sparsity_sub_le [AddCommGroup R] (P Q : Cube V → R) :
    sparsity (P - Q) ≤ sparsity P + sparsity Q := by
  rw [sub_eq_add_neg]
  exact (sparsity_add_le _ _).trans (by rw [sparsity_neg])

open scoped Classical in
theorem sparsity_ext_le [Zero R] (k : V) (b : Bool) (Q : Cube V → R) :
    sparsity (ext k b Q) ≤ sparsity Q := by
  unfold sparsity
  refine Finset.card_le_card_of_injOn (fun c => update c k none) (fun c hc => ?_) ?_
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
    by_contra h
    exact hc (by simp [ext, h])
  · intro c hc c' hc' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
    have e1 : c k = some b := by by_contra h'; exact hc (by simp [ext, h'])
    have e2 : c' k = some b := by by_contra h'; exact hc' (by simp [ext, h'])
    have := congrArg (fun x => update x k (some b)) h
    simpa [update_idem, update_self_of_eq e1, update_self_of_eq e2] using this

/-- The sum of the norms, in a seminorm `ν`, of the coefficients. -/
def l1 [AddCommGroup R] (ν : AddGroupSeminorm R) (P : Cube V → R) : ℝ := ∑ c, ν (P c)

theorem l1_part_sum [AddCommGroup R] (ν : AddGroupSeminorm R) (P : Cube V → R) (k : V) :
    l1 ν (part P k none) + l1 ν (part P k (some false)) + l1 ν (part P k (some true)) =
      l1 ν P :=
  (sum_comp_part (fun x : R => ν x) (map_zero ν) P k).symm

theorem l1_nonneg [AddCommGroup R] (ν : AddGroupSeminorm R) (P : Cube V → R) : 0 ≤ l1 ν P :=
  Finset.sum_nonneg fun _ _ => apply_nonneg ν _

theorem le_l1 [AddCommGroup R] (ν : AddGroupSeminorm R) (P : Cube V → R) (c : Cube V) :
    ν (P c) ≤ l1 ν P :=
  Finset.single_le_sum (f := fun c => ν (P c)) (fun _ _ => apply_nonneg ν _) (Finset.mem_univ c)

theorem l1_add_le [AddCommGroup R] (ν : AddGroupSeminorm R) (P Q : Cube V → R) :
    l1 ν (P + Q) ≤ l1 ν P + l1 ν Q := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => map_add_le_add ν _ _

theorem l1_sub_le [AddCommGroup R] (ν : AddGroupSeminorm R) (P Q : Cube V → R) :
    l1 ν (P - Q) ≤ l1 ν P + l1 ν Q := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => map_sub_le_add ν _ _

theorem toPoly_add [CommSemiring R] (P Q : Cube V → R) :
    toPoly (P + Q) = toPoly P + toPoly Q := by
  simp [toPoly, add_mul, Finset.sum_add_distrib]

theorem toPoly_zero [CommSemiring R] : toPoly (0 : Cube V → R) = 0 := by simp [toPoly]

theorem toPoly_neg [CommRing R] (P : Cube V → R) : toPoly (-P) = -toPoly P := by
  simp [toPoly, Finset.sum_neg_distrib]

theorem toPoly_sub [CommRing R] (P Q : Cube V → R) : toPoly (P - Q) = toPoly P - toPoly Q := by
  rw [sub_eq_add_neg, toPoly_add, toPoly_neg, ← sub_eq_add_neg]

theorem toPoly_sum [CommSemiring R] {ι : Type*} (s : Finset ι) (Q : ι → Cube V → R) :
    toPoly (∑ i ∈ s, Q i) = ∑ i ∈ s, toPoly (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toPoly_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, toPoly_add, ih]

theorem val_add [AddCommMonoid R] (P Q : Cube V → R) (σ : V → Bool) :
    val (P + Q) σ = val P σ + val Q σ := by
  simp only [val, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp

theorem val_neg [AddCommGroup R] (P : Cube V → R) (σ : V → Bool) : val (-P) σ = -val P σ := by
  simp only [val, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp

theorem val_sub [AddCommGroup R] (P Q : Cube V → R) (σ : V → Bool) :
    val (P - Q) σ = val P σ - val Q σ := by
  rw [sub_eq_add_neg, val_add, val_neg, ← sub_eq_add_neg]

theorem val_zero [AddCommMonoid R] (σ : V → Bool) : val (0 : Cube V → R) σ = 0 := by
  simp [val]

/-- The polynomial of a table evaluates at the valid assignment of `σ` to its value. -/
theorem eval_toPoly [CommSemiring R] (P : Cube V → R) (σ : V → Bool) :
    MvPolynomial.eval (Literal.toPolyAssignment R σ) (toPoly P) = val P σ := by
  simp only [toPoly, map_sum, map_mul, eval_C, Cube.eval_poly, val]
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp

/-- Setting the variable `k` to `b` in the valid assignment: the value is that of the part not
involving `k`, plus that of the coefficient of `X (k, b)`. -/
theorem val_update [AddCommMonoid R] (P : Cube V → R) (σ : V → Bool) (k : V) (b : Bool) :
    val P (update σ k b) = val (part P k none) σ + val (part P k (some b)) σ := by
  unfold val
  rw [sum_split (fun c => if Cube.Holds c (update σ k b) then P c else 0) k]
  have h1 : ∀ c : Cube V, c k = none →
      (if Cube.Holds c (update σ k b) then P c else 0) =
        if Cube.Holds c σ then part P k none c else 0 := by
    intro c hc
    simp [holds_update_of_none hc, part_none P k c hc]
  have h2 : ∀ (c : Cube V) (b' : Bool), c k = none →
      (if Cube.Holds (update c k (some b')) (update σ k b) then P (update c k (some b')) else 0) =
        if b' = b then (if Cube.Holds c σ then part P k (some b') c else 0) else 0 := by
    intro c b' hc
    by_cases hb : b' = b
    · subst hb; simp [holds_update_some hc, part, hc]
    · simp [holds_update_some hc, hb]
  have e1 : ∑ c : Cube V, (if c k = none then
      (if Cube.Holds c (update σ k b) then P c else 0) else 0) =
        ∑ c : Cube V, if Cube.Holds c σ then part P k none c else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c k = none
    · simp only [hc, ite_true, h1 c hc]
    · simp [hc, part]
  have e2 : ∀ b' : Bool, ∑ c : Cube V, (if c k = none then
      (if Cube.Holds (update c k (some b')) (update σ k b) then P (update c k (some b')) else 0)
        else 0) = if b' = b then
          ∑ c : Cube V, (if Cube.Holds c σ then part P k (some b') c else 0) else 0 := by
    intro b'
    by_cases hb : b' = b
    · simp only [hb, ite_true]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c k = none
      · simp [hc, h2 c b hc]
      · simp [hc, part]
    · simp only [hb, ite_false]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : c k = none
      · simp [hc, h2 c b' hc, hb]
      · simp [hc]
  rw [e1, e2 false, e2 true]
  cases b <;> simp

end Finite

end Cslib.Logic.PL.Hitting
