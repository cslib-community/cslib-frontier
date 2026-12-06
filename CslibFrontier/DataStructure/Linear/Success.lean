/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.QueriesWith
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Finiteness

/-!
# Success bounds for adaptive queries into linear memory

A static data structure stores linear forms of an input. After reading a set of cells, the image
under the requested linear map of their common kernel describes the answers still undetermined
by those observations. If every set of at most `t` cells leaves at least `R` residual values,
with `R > 0`, an arbitrary adaptive decoder succeeds on at most a `1 / R` fraction of all inputs.

The proof injects successful inputs paired with hidden target values into the full input space.
It translates a successful input by a vector invisible to every cell on its execution. Locality
of oracle execution preserves both its answer and its probes. Equal translated inputs therefore
recover equal hidden values and then equal original inputs. This also handles repeated probes,
dependent stored forms, vector-valued answers, and arbitrary nonlinear decoding.

A finite alphabet of arbitrary input-dependent advice multiplies the bound by its size: freeze
each advice value, apply the bound to that decoder on all inputs, and count their union. The
query budget is required for each fixed advice value on every input. All input vectors are
counted uniformly; a promise distribution need not satisfy these bounds.

The affine-fiber principle also underlies [Ko2022, Lemma 3.3 and Appendix A]; its deterministic
exact result is in `CslibFrontier.DataStructure.Linear.Adaptive`. The advice argument is related
to the query-with-sketch min-entropy method of [GargHeLiPapakonstantinouYang2026, Section 2.2].
Here the target and stored observations are linear, the full input space is uniform, and the
probe budget is a worst-case bound. These quantitative statements and proofs are developed for
this library without a publication-priority claim. The model charges only reads of field
elements, not local computation.

## Main definitions

* `Cslib.DataStructure.Linear.residualSpace`: target changes invisible to a given set of cells.

## Main results

* `Cslib.DataStructure.Linear.card_success_mul_le`: hidden target cardinality bounds adaptive
  decoding success.
* `Cslib.DataStructure.Linear.card_success_advice_mul_le`: arbitrary finite advice incurs at
  most its alphabet size.
* `Cslib.DataStructure.Linear.card_success_mul_pow_le`: the finite-field rank version.

## References

* [Y. K. Ko, *Efficient Linearization Implies the Multiphase Conjecture*][Ko2022],
  ECCC TR22-122, August 29, 2022, Lemma 3.3 and Appendix A.
* [S. Garg, S. He, Y. Li, P. A. Papakonstantinou, X. Yang,
  *Systematic Data Structure Lower Bounds via the Query-With-Sketch Model*]
  [GargHeLiPapakonstantinouYang2026], Section 2.2, Lemma 8 and its proof (related method).
-/

public section

namespace Cslib.DataStructure.Linear

open OracleComp

variable {K Cell W : Type} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The target changes invisible to every stored linear form in `cells`. -/
def residualSpace (stored : Cell → Module.Dual K V) (target : V →ₗ[K] W)
    (cells : Finset Cell) : Submodule K W :=
  (⨅ i : cells, LinearMap.ker (stored i)).map target

/-- Membership is witnessed by an input change vanishing in all observed cells. -/
theorem mem_residualSpace (stored : Cell → Module.Dual K V) (target : V →ₗ[K] W)
    (cells : Finset Cell) (y : W) :
    y ∈ residualSpace stored target cells ↔
      ∃ v, (∀ i ∈ cells, stored i v = 0) ∧ target v = y := by
  simp [residualSpace, Submodule.mem_map, Submodule.mem_iInf, LinearMap.mem_ker]

variable [Finite V]

private instance (stored : Cell → Module.Dual K V) (target : V →ₗ[K] W)
    (cells : Finset Cell) : Finite (residualSpace stored target cells) := by
  change Finite (target '' (↑(⨅ i : cells, LinearMap.ker (stored i)) : Set V))
  infer_instance

/-- Hidden target cardinality bounds uniform-input success, even with adaptive probes and
arbitrary nonlinear decoding. The budget counts actual requests, including repeated reads. -/
theorem card_success_mul_le (stored : Cell → Module.Dual K V) (target : V →ₗ[K] W)
    (program : OracleComp (fun _ : Cell => K) W) {t R : ℕ}
    (hquery : ∀ x, (queriesWith (fun i => stored i x) program).length ≤ t)
    (hres : ∀ S : Finset Cell, S.card ≤ t → R ≤ Nat.card (residualSpace stored target S)) :
    R * Nat.card {x : V // interpret (m := Id) (fun i => stored i x) program = target x} ≤
      Nat.card V := by
  classical
  have hshift : ∀ S : Finset Cell, ∃ v : Fin R → V, S.card ≤ t →
      (∀ a i, i ∈ S → stored i (v a) = 0) ∧
        Function.Injective (fun a => target (v a)) := by
    intro S
    by_cases hS : S.card ≤ t
    · let : Fintype (residualSpace stored target S) := Fintype.ofFinite _
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin R) ≤ Fintype.card (residualSpace stored target S) by
          simpa only [Fintype.card_fin, Nat.card_eq_fintype_card] using hres S hS)
      have hv : ∀ a : Fin R, ∃ v : V,
          (∀ i ∈ S, stored i v = 0) ∧ target v = (e a : W) :=
        fun a => (mem_residualSpace stored target S _).mp (e a).property
      choose v hv ht using hv
      refine ⟨v, fun _ => ⟨fun a i hi => hv a i hi, ?_⟩⟩
      intro a b hab
      apply e.injective
      apply Subtype.ext
      simpa only [ht] using hab
    · exact ⟨fun _ => 0, fun h => (hS h).elim⟩
  choose shift hshift using hshift
  let run := fun x : V => interpret (m := Id) (fun i => stored i x) program
  let cells := fun x : V => (queriesWith (fun i => stored i x) program).toFinset
  have hcells (x : V) : (cells x).card ≤ t :=
    (List.toFinset_card_le _).trans (hquery x)
  have hlocal (x : V) (a : Fin R) :
      run (x + shift (cells x) a) = run x ∧
        cells (x + shift (cells x) a) = cells x := by
    have h := interpret_id_congr (fun i => stored i x)
      (fun i => stored i (x + shift (cells x) a)) program fun i hi => by
        rw [map_add, (hshift (cells x) (hcells x)).1 a i (List.mem_toFinset.mpr hi), add_zero]
    exact ⟨h.1, congrArg List.toFinset h.2⟩
  let encode : {x : V // run x = target x} × Fin R → V :=
    fun p => p.1.val + shift (cells p.1.val) p.2
  have hencode : Function.Injective encode := by
    rintro ⟨⟨x, hx⟩, a⟩ ⟨⟨y, hy⟩, b⟩ h
    change x + shift (cells x) a = y + shift (cells y) b at h
    have hc : cells x = cells y :=
      (hlocal x a).2.symm.trans ((congrArg cells h).trans (hlocal y b).2)
    have hr : run x = run y :=
      (hlocal x a).1.symm.trans ((congrArg run h).trans (hlocal y b).1)
    have ht := congrArg target h
    rw [map_add, map_add, ← hx, ← hy, hr] at ht
    have hab : a = b := (hshift (cells y) (hcells y)).2 (by
      simpa only [hc] using add_left_cancel ht)
    subst b
    rw [hc] at h
    have hxy : x = y := add_right_cancel h
    subst y
    rfl
  simpa only [Nat.card_prod, Nat.card_fin, mul_comm] using
    Nat.card_le_card_of_injective encode hencode

/-- Arbitrary data-dependent advice costs at most its alphabet size in the uniform-input
success bound. Each fixed advice value selects a decoder bounded on every input. -/
theorem card_success_advice_mul_le {H : Type} [Finite H]
    (stored : Cell → Module.Dual K V) (target : V →ₗ[K] W)
    (program : H → OracleComp (fun _ : Cell => K) W) (advice : V → H) {t R : ℕ}
    (hquery : ∀ h x, (queriesWith (fun i => stored i x) (program h)).length ≤ t)
    (hres : ∀ S : Finset Cell, S.card ≤ t → R ≤ Nat.card (residualSpace stored target S)) :
    R * Nat.card {x : V //
      interpret (m := Id) (fun i => stored i x) (program (advice x)) = target x} ≤
        Nat.card H * Nat.card V := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let good := fun h => {x : V //
    interpret (m := Id) (fun i => stored i x) (program h) = target x}
  let embed : {x : V //
      interpret (m := Id) (fun i => stored i x) (program (advice x)) = target x} →
        Sigma good := fun x => ⟨advice x.val, ⟨x.val, x.property⟩⟩
  have hinj : Function.Injective embed := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun p : Sigma good => p.2.val) h
  calc
    _ ≤ R * Nat.card (Sigma good) := Nat.mul_le_mul_left R
      (Nat.card_le_card_of_injective embed hinj)
    _ = ∑ h : H, R * Nat.card (good h) := by rw [Nat.card_sigma, Finset.mul_sum]
    _ ≤ ∑ _ : H, Nat.card V := Finset.sum_le_sum fun h _ =>
      card_success_mul_le stored target (program h) (hquery h) hres
    _ = Nat.card H * Nat.card V := by simp [Nat.card_eq_fintype_card]

/-- Over a finite field, at least `r` residual dimensions force success at most `|K|⁻ʳ`.
The multiplication form also covers zero-dimensional targets without division conventions. -/
theorem card_success_mul_pow_le [Fintype K] (stored : Cell → Module.Dual K V)
    (target : V →ₗ[K] W) (program : OracleComp (fun _ : Cell => K) W) {t r : ℕ}
    (hquery : ∀ x, (queriesWith (fun i => stored i x) program).length ≤ t)
    (hrank : ∀ S : Finset Cell, S.card ≤ t →
      r ≤ Module.finrank K (residualSpace stored target S)) :
    Fintype.card K ^ r *
      Nat.card {x : V // interpret (m := Id) (fun i => stored i x) program = target x} ≤
        Nat.card V := by
  apply card_success_mul_le stored target program hquery
  intro S hS
  let : Fintype (residualSpace stored target S) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := K) (V := residualSpace stored target S)]
  exact Nat.pow_le_pow_right (Fintype.card_pos (α := K)) (hrank S hS)

end Cslib.DataStructure.Linear

