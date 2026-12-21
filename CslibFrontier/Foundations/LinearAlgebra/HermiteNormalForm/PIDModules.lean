/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain

import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.HermiteAndSmith
import Mathlib.Algebra.Module.PID

/-!
# Structure Theorem for Finitely Generated Modules over Principal Ideal Domains

Complete existence and strict uniqueness theorems for finitely generated modules over arbitrary
(not necessarily Euclidean) principal ideal domains, in both invariant-factor and primary
elementary-divisor forms, with strictly zero `Real` or `Complex` dependencies.

## Main results

- `IsPIDInvariantFactorSeq`, `IsPIDElementaryDivisorSeq`: `Prop`-valued structures certifying
  valid invariant-factor chains and primary elementary-divisor families.
- `pid_fg_module_invariant_factors_exists`: every finitely generated `R`-module over a PID
  decomposes as `(Fin β → R) × (∀ i : Fin s, R ⧸ Ideal.span {d i})` with `d_0 ∣ ⋯ ∣ d_{s-1}`.
- `pid_fg_module_invariant_factors_unique`: strict uniqueness of the Betti rank `β`, invariant
  factor count `s`, and invariant-factor ideals (up to `Associated`).
- `pid_fg_module_primary_decomposition_exists`: primary elementary-divisor decomposition
  `(Fin β → R) × (∀ i : Fin t, R ⧸ Ideal.span {p_i ^ e_i})` with irreducible `p_i` and `1 ≤ e_i`.
- `pid_fg_module_primary_decomposition_unique`: strict uniqueness of the Betti rank `β` and
  elementary-divisor family up to permutation and associates.

## Implementation notes

- `IsPIDInvariantFactorSeq` and `IsPIDElementaryDivisorSeq` are `Prop`-valued structures with
  named fields (`ne_zero`, `not_isUnit`, `dvd_of_le`, `irreducible`, `pos`) to avoid nested
  conjunction projections.
- Existence in invariant-factor form applies `smith_normal_form_pid` to a finite free presentation
  from `Submodule.nonempty_basis_of_pid`; primary existence filters positive-exponent factors from
  Mathlib's `Module.equiv_free_prod_directSum`.
- Both uniqueness theorems separate the free and torsion parts (`pid_betti_and_torsion_equiv`) and
  count prime-power divisibility via the `κ_p`-vector-space slices `(p^e T) / (p^(e+1) T)`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.HermitePIDAndJordanChevalley

universe u v

/-- Valid PID invariant-factor chain: nonzero nonunits `d : Fin s → R` with
`d_0 ∣ ⋯ ∣ d_{s-1}`. -/
structure IsPIDInvariantFactorSeq {R : Type u} [CommRing R] {s : ℕ} (d : Fin s → R) : Prop where
  /-- Every invariant factor is nonzero. -/
  ne_zero : ∀ i : Fin s, d i ≠ 0
  /-- Every invariant factor is a nonunit. -/
  not_isUnit : ∀ i : Fin s, ¬ IsUnit (d i)
  /-- Each invariant factor divides all subsequent factors. -/
  dvd_of_le : ∀ i j : Fin s, i ≤ j → d i ∣ d j

/-- Valid PID elementary-divisor family: `(p i, e i)` with `Irreducible (p i)` and `1 ≤ e i`. -/
structure IsPIDElementaryDivisorSeq {R : Type u} [CommRing R] {t : ℕ}
    (pe : Fin t → R × ℕ) : Prop where
  /-- Every base element is irreducible. -/
  irreducible : ∀ i : Fin t, Irreducible (pe i).fst
  /-- Every exponent is at least `1`. -/
  pos : ∀ i : Fin t, 1 ≤ (pe i).snd

/-! ### Torsion separation and Betti-rank invariance -/

section TorsionSeparation

variable {R : Type u} [CommRing R] [IsDomain R]

private theorem pid_torsion_prod_free_quot {β k : ℕ} {c : Fin k → R} (hc : ∀ i : Fin k, c i ≠ 0) :
    Submodule.torsion R ((Fin β → R) × (∀ i : Fin k, R ⧸ Ideal.span {c i})) =
      Submodule.prod ⊥ ⊤ := by
  ext ⟨v, w⟩
  simp only [Submodule.mem_torsion_iff, Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top,
    and_true]
  constructor
  · rintro ⟨⟨a, ha⟩, haw⟩
    have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
    have hv0 : a • v = 0 := congrArg Prod.fst haw
    funext i
    have hvi : a * v i = 0 := congrFun hv0 i
    exact (mul_eq_zero.mp hvi).resolve_left ha0
  · intro hv
    subst hv
    let P : R := ∏ i : Fin k, c i
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc i
    refine ⟨⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩, ?_⟩
    apply Prod.ext
    · simp
    · funext i
      simp only [Prod.smul_snd, Pi.smul_apply, Prod.snd_zero, Pi.zero_apply]
      induction w i using Quotient.inductionOn with
      | _ r =>
        change Ideal.Quotient.mk (Ideal.span {c i}) (P * r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem c (Finset.mem_univ i)) r

private theorem pid_torsion_equiv_fst_eq_zero {b₁ b₂ l₁ l₂ : ℕ}
    {d₁ : Fin l₁ → R} {d₂ : Fin l₂ → R} (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ i, d₂ i ≠ 0)
    (f : ((Fin b₁ → R) × (∀ i : Fin l₁, R ⧸ Ideal.span {d₁ i})) ≃ₗ[R]
      ((Fin b₂ → R) × (∀ i : Fin l₂, R ⧸ Ideal.span {d₂ i})))
    (w : ∀ i : Fin l₁, R ⧸ Ideal.span {d₁ i}) :
    (f (0, w)).fst = 0 := by
  have hw : ((0 : Fin b₁ → R), w) ∈
      Submodule.torsion R ((Fin b₁ → R) × (∀ i : Fin l₁, R ⧸ Ideal.span {d₁ i})) := by
    rw [pid_torsion_prod_free_quot hd₁]
    exact ⟨rfl, trivial⟩
  rw [Submodule.mem_torsion_iff] at hw
  rcases hw with ⟨a, haw⟩
  have hew : f (0, w) ∈
      Submodule.torsion R ((Fin b₂ → R) × (∀ i : Fin l₂, R ⧸ Ideal.span {d₂ i})) := by
    rw [Submodule.mem_torsion_iff]
    refine ⟨a, ?_⟩
    change (a : R) • f (0, w) = 0
    rw [← f.map_smul]
    change f (a • (0, w)) = 0
    rw [haw, f.map_zero]
  rw [pid_torsion_prod_free_quot hd₂] at hew
  exact hew.left

private theorem pid_betti_and_torsion_equiv {M : Type v} [AddCommGroup M] [Module R M]
    {β₁ β₂ k₁ k₂ : ℕ} {c₁ : Fin k₁ → R} {c₂ : Fin k₂ → R}
    (hc₁ : ∀ i, c₁ i ≠ 0) (hc₂ : ∀ i, c₂ i ≠ 0)
    (e₁ : M ≃ₗ[R] (Fin β₁ → R) × (∀ i : Fin k₁, R ⧸ Ideal.span {c₁ i}))
    (e₂ : M ≃ₗ[R] (Fin β₂ → R) × (∀ i : Fin k₂, R ⧸ Ideal.span {c₂ i})) :
    β₁ = β₂ ∧
      Nonempty ((∀ i : Fin k₁, R ⧸ Ideal.span {c₁ i}) ≃ₗ[R]
        (∀ i : Fin k₂, R ⧸ Ideal.span {c₂ i})) := by
  let e := e₁.symm.trans e₂
  have htor_fst : ∀ w, (e (0, w)).fst = 0 := pid_torsion_equiv_fst_eq_zero hc₁ hc₂ e
  have htor_symm_fst : ∀ w, (e.symm (0, w)).fst = 0 := pid_torsion_equiv_fst_eq_zero hc₂ hc₁ e.symm
  -- Restrict `e` to the free quotient `(M / T) ≃ₗ[R] (Fin β → R)` and the torsion submodule `T`.
  have hfree : (Fin β₁ → R) ≃ₗ[R] (Fin β₂ → R) :=
    { toFun := fun v => (e (v, 0)).fst
      invFun := fun v => (e.symm (v, 0)).fst
      map_add' := fun u v => by
        have h : (u + v, (0 : ∀ i : Fin k₁, R ⧸ Ideal.span {c₁ i})) = (u, 0) + (v, 0) :=
          Prod.ext rfl (add_zero 0).symm
        rw [h, e.map_add, Prod.fst_add]
      map_smul' := fun r v => by
        have h : (r • v, (0 : ∀ i : Fin k₁, R ⧸ Ideal.span {c₁ i})) = r • (v, 0) :=
          Prod.ext rfl (smul_zero r).symm
        rw [h, e.map_smul, Prod.smul_fst, RingHom.id_apply]
      left_inv := fun v => by
        have hdecomp : e (v, 0) = ((e (v, 0)).fst, 0) + (0, (e (v, 0)).snd) :=
          Prod.ext (add_zero _).symm (zero_add _).symm
        have hback := congrArg (fun x => (e.symm x).fst) hdecomp
        rw [e.symm_apply_apply, e.symm.map_add, Prod.fst_add, htor_symm_fst, add_zero] at hback
        exact hback.symm
      right_inv := fun v => by
        have hdecomp : e.symm (v, 0) = ((e.symm (v, 0)).fst, 0) + (0, (e.symm (v, 0)).snd) :=
          Prod.ext (add_zero _).symm (zero_add _).symm
        have hfwd := congrArg (fun x => (e x).fst) hdecomp
        rw [e.apply_symm_apply, e.map_add, Prod.fst_add, htor_fst, add_zero] at hfwd
        exact hfwd.symm }
  have htor : (∀ i : Fin k₁, R ⧸ Ideal.span {c₁ i}) ≃ₗ[R]
      (∀ i : Fin k₂, R ⧸ Ideal.span {c₂ i}) :=
    { toFun := fun w => (e (0, w)).snd
      invFun := fun w => (e.symm (0, w)).snd
      map_add' := fun u v => by
        have h : ((0 : Fin β₁ → R), u + v) = (0, u) + (0, v) :=
          Prod.ext (add_zero 0).symm rfl
        rw [h, e.map_add, Prod.snd_add]
      map_smul' := fun r w => by
        have h : ((0 : Fin β₁ → R), r • w) = r • (0, w) :=
          Prod.ext (smul_zero r).symm rfl
        rw [h, e.map_smul, Prod.smul_snd, RingHom.id_apply]
      left_inv := fun w => by
        have hzero : e (0, w) = (0, (e (0, w)).snd) := Prod.ext (htor_fst w) rfl
        have hback := congrArg (fun x => (e.symm x).snd) hzero
        rw [e.symm_apply_apply] at hback
        exact hback.symm
      right_inv := fun w => by
        have hzero : e.symm (0, w) = (0, (e.symm (0, w)).snd) := Prod.ext (htor_symm_fst w) rfl
        have hfwd := congrArg (fun x => (e x).snd) hzero
        rw [e.apply_symm_apply] at hfwd
        exact hfwd.symm }
  have hβ : β₁ = β₂ := by
    have hfr := LinearEquiv.finrank_eq hfree
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hfr
    exact hfr
  exact ⟨hβ, ⟨htor⟩⟩

end TorsionSeparation

/-! ### `κ_p`-slice vector space `(p^e T) / (p^(e+1) T)` for PID torsion uniqueness -/

section PSlice

variable {R : Type u} [CommRing R]

section Basic

variable {T : Type v} [AddCommGroup T] [Module R T]

private def pPowSub (p : R) (e : ℕ) : Submodule R T :=
  LinearMap.range (LinearMap.lsmul R T (p ^ e))

private def pSlice (T : Type v) [AddCommGroup T] [Module R T] (p : R) (e : ℕ) : Type v :=
  (pPowSub (R := R) (T := T) p e) ⧸
    ((pPowSub (R := R) (T := T) p (e + 1)).comap (pPowSub (R := R) (T := T) p e).subtype)

private instance instAddCommGroupPSlice (p : R) (e : ℕ) :
    AddCommGroup (pSlice (R := R) T p e) :=
  inferInstanceAs (AddCommGroup ((pPowSub (R := R) (T := T) p e) ⧸ _))

private instance instModuleR_PSlice (p : R) (e : ℕ) :
    Module R (pSlice (R := R) T p e) :=
  inferInstanceAs (Module R ((pPowSub (R := R) (T := T) p e) ⧸ _))

private theorem pSlice_p_smul_eq_zero (p : R) (e : ℕ) (x : pSlice (R := R) T p e) :
    p • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    rcases y with ⟨v, t, rfl⟩
    change Submodule.Quotient.mk (⟨p • (p ^ e • t), p • t, by
        change p ^ e • (p • t) = p • (p ^ e • t)
        rw [smul_comm]⟩ :
      pPowSub (R := R) (T := T) p e) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨t, ?_⟩
    simp only [LinearMap.lsmul_apply, pow_succ', mul_smul]
    rfl

private instance instModuleResiduePSlice (p : R) (e : ℕ) :
    Module (R ⧸ Ideal.span {p}) (pSlice (R := R) T p e) where
  smul q x := Quotient.liftOn' q (fun r => r • x) (by
    intro a b hab
    have hmem : a - b ∈ Ideal.span {p} := Ideal.Quotient.eq.mp (Quotient.sound hab)
    rcases Ideal.mem_span_singleton.mp hmem with ⟨k, hk⟩
    have hab' : a = b + p * k := by linear_combination hk
    rw [hab', add_smul, mul_smul, smul_comm, pSlice_p_smul_eq_zero, smul_zero, add_zero])
  one_smul x := one_smul R x
  mul_smul q₁ q₂ x := by
    induction q₁ using Quotient.inductionOn with
    | _ r₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ r₂ => exact mul_smul r₁ r₂ x
  smul_zero q := by
    induction q using Quotient.inductionOn with
    | _ r => exact smul_zero r
  smul_add q x y := by
    induction q using Quotient.inductionOn with
    | _ r => exact smul_add r x y
  add_smul q₁ q₂ x := by
    induction q₁ using Quotient.inductionOn with
    | _ r₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ r₂ => exact add_smul r₁ r₂ x
  zero_smul x := zero_smul R x

end Basic

private theorem pSlice_equiv_of_linearEquiv {T₁ T₂ : Type v}
    [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₂] [Module R T₂]
    (p : R) (e : ℕ) (f : T₁ ≃ₗ[R] T₂) :
    Nonempty (pSlice (R := R) T₁ p e ≃ₗ[R ⧸ Ideal.span {p}] pSlice (R := R) T₂ p e) := by
  have hmap : ∀ {A B : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      (g : A ≃ₗ[R] B) (k : ℕ) (v : A), v ∈ pPowSub (R := R) p k → g v ∈ pPowSub (R := R) p k := by
    rintro A B _ _ _ _ g k v ⟨t, rfl⟩
    refine ⟨g t, ?_⟩
    change p ^ k • g t = g (p ^ k • t)
    exact (g.map_smul (p ^ k) t).symm
  let fwd_sub : pPowSub (R := R) (T := T₁) p e →ₗ[R] pPowSub (R := R) (T := T₂) p e :=
    { toFun := fun x => ⟨f x.val, hmap f e x.val x.property⟩
      map_add' := fun x y => Subtype.ext (f.map_add x.val y.val)
      map_smul' := fun r x => Subtype.ext (f.map_smul r x.val) }
  let bwd_sub : pPowSub (R := R) (T := T₂) p e →ₗ[R] pPowSub (R := R) (T := T₁) p e :=
    { toFun := fun x => ⟨f.symm x.val, hmap f.symm e x.val x.property⟩
      map_add' := fun x y => Subtype.ext (f.symm.map_add x.val y.val)
      map_smul' := fun r x => Subtype.ext (f.symm.map_smul r x.val) }
  let fwd : pSlice (R := R) T₁ p e →ₗ[R] pSlice (R := R) T₂ p e :=
    Submodule.mapQ _ _ fwd_sub (fun x hx => hmap f (e + 1) x.val hx)
  let bwd : pSlice (R := R) T₂ p e →ₗ[R] pSlice (R := R) T₁ p e :=
    Submodule.mapQ _ _ bwd_sub (fun x hx => hmap f.symm (e + 1) x.val hx)
  refine ⟨{
    toFun := fwd
    invFun := bwd
    map_add' := fwd.map_add
    map_smul' := fun q x => by
      induction q using Quotient.inductionOn with
      | _ r => exact fwd.map_smul r x
    left_inv := fun x => by
      induction x using Submodule.Quotient.induction_on with
      | _ y =>
        change Submodule.Quotient.mk ⟨f.symm (f y.val), _⟩ = Submodule.Quotient.mk y
        congr 1
        exact Subtype.ext (f.symm_apply_apply y.val)
    right_inv := fun x => by
      induction x using Submodule.Quotient.induction_on with
      | _ y =>
        change Submodule.Quotient.mk ⟨f (f.symm y.val), _⟩ = Submodule.Quotient.mk y
        congr 1
        exact Subtype.ext (f.apply_symm_apply y.val) }⟩

section PIDSlice

variable [IsDomain R] [IsPrincipalIdealRing R]

private theorem pSlice_finrank_pi {p : R} (hp : Irreducible p) (e : ℕ) {k : ℕ}
    (T : Fin k → Type u) [∀ i, AddCommGroup (T i)] [∀ i, Module R (T i)]
    (hfin : ∀ i, Module.Finite (R ⧸ Ideal.span {p}) (pSlice (R := R) (T i) p e)) :
    Module.finrank (R ⧸ Ideal.span {p}) (pSlice (R := R) (∀ i, T i) p e) =
      ∑ i : Fin k, Module.finrank (R ⧸ Ideal.span {p}) (pSlice (R := R) (T i) p e) := by
  let _ : Ideal.IsMaximal (Ideal.span {p}) :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hp.ne_zero).mp hp
  let _ : Field (R ⧸ Ideal.span {p}) := Ideal.Quotient.field (Ideal.span {p})
  let _ := hfin
  have hproj : ∀ (m : ℕ) (f : ∀ i, T i),
      f ∈ pPowSub (R := R) p m ↔ ∀ i, f i ∈ pPowSub (R := R) p m := by
    intro m f
    constructor
    · rintro ⟨g, rfl⟩ i
      exact ⟨g i, rfl⟩
    · intro hall
      choose g hg using hall
      exact ⟨g, funext hg⟩
  let toPi_sub : pPowSub (R := R) (T := ∀ i, T i) p e →ₗ[R]
      ∀ i, pSlice (R := R) (T i) p e :=
    { toFun := fun x i => Submodule.Quotient.mk ⟨x.val i, (hproj e x.val).mp x.property i⟩
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  let toPi : pSlice (R := R) (∀ i, T i) p e →ₗ[R] ∀ i, pSlice (R := R) (T i) p e :=
    Submodule.liftQ _ toPi_sub (fun x hx => funext fun i => by
      change Submodule.Quotient.mk
        (⟨x.val i, (hproj e x.val).mp x.property i⟩ : pPowSub (R := R) (T := T i) p e) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact (hproj (e + 1) x.val).mp hx i)
  have hbij : Function.Bijective toPi := by
    constructor
    · intro x y hxy
      induction x using Submodule.Quotient.induction_on with
      | _ a =>
        induction y using Submodule.Quotient.induction_on with
        | _ b =>
          change Submodule.Quotient.mk a = Submodule.Quotient.mk b
          rw [Submodule.Quotient.eq]
          change a.val - b.val ∈ pPowSub (R := R) p (e + 1)
          rw [hproj]
          intro i
          have hi := congrFun hxy i
          change Submodule.Quotient.mk
            (⟨a.val i, (hproj e a.val).mp a.property i⟩ : pPowSub (R := R) (T := T i) p e) =
            Submodule.Quotient.mk
            (⟨b.val i, (hproj e b.val).mp b.property i⟩ : pPowSub (R := R) (T := T i) p e) at hi
          rw [Submodule.Quotient.eq] at hi
          exact hi
    · intro f
      have hrep : ∀ i, ∃ v : pPowSub (R := R) (T := T i) p e, Submodule.Quotient.mk v = f i :=
        fun i => Submodule.Quotient.mk_surjective _ (f i)
      choose v hv using hrep
      refine ⟨Submodule.Quotient.mk ⟨fun i => (v i).val, (hproj e _).mpr fun i => (v i).property⟩,
        funext fun i => hv i⟩
  let eqv : pSlice (R := R) (∀ i, T i) p e ≃ₗ[R ⧸ Ideal.span {p}]
      ∀ i, pSlice (R := R) (T i) p e :=
    { toFun := toPi
      invFun := (Equiv.ofBijective toPi hbij).symm
      map_add' := toPi.map_add
      map_smul' := fun q x => by
        induction q using Quotient.inductionOn with
        | _ r => exact toPi.map_smul r x
      left_inv := (Equiv.ofBijective toPi hbij).left_inv
      right_inv := (Equiv.ofBijective toPi hbij).right_inv }
  rw [LinearEquiv.finrank_eq eqv]
  exact Module.finrank_pi_fintype (R ⧸ Ideal.span {p})

omit [IsDomain R] in
/-- When `p ^ (e + 1) ∤ c`, Bezout coprimality expresses `p ^ e` as a linear combination of
`p ^ (e + 1)` and `c`. -/
private theorem pow_mem_span_pow_succ_add_of_not_dvd {p c : R} (hp : Irreducible p) (e : ℕ)
    (hndvd : ¬ (p ^ (e + 1) ∣ c)) :
    ∃ u w : R, p ^ e = p ^ (e + 1) * u + c * w := by
  classical
  have hex : ∃ k : ℕ, ¬ (p ^ (k + 1) ∣ c) := ⟨e, hndvd⟩
  let a := Nat.find hex
  have ha_le : a ≤ e := Nat.find_min' hex hndvd
  have ha_dvd : p ^ a ∣ c := by
    cases h : a with
    | zero => simp
    | succ a' =>
      by_contra hnot
      exact Nat.find_min hex (by omega : a' < a) hnot
  rcases ha_dvd with ⟨b, hcb⟩
  have hp_ndvd_b : ¬ (p ∣ b) := by
    intro hpb
    rcases hpb with ⟨d, rfl⟩
    apply Nat.find_spec hex
    refine ⟨d, ?_⟩
    calc c = p ^ a * (p * d) := hcb
      _ = p ^ (a + 1) * d := by
        rw [pow_succ]
        ring
  rcases hp.coprime_iff_not_dvd.mpr hp_ndvd_b with ⟨u, v, huv⟩
  refine ⟨u, p ^ (e - a) * v, ?_⟩
  have hpa : p ^ a * p ^ (e - a) = p ^ e := by
    rw [← pow_add, Nat.add_sub_cancel' ha_le]
  calc p ^ e = p ^ e * 1 := (mul_one _).symm
    _ = p ^ e * (u * p + v * b) := by rw [huv]
    _ = p ^ (e + 1) * u + (p ^ a * p ^ (e - a)) * b * v := by
        rw [hpa, pow_succ]
        ring
    _ = p ^ (e + 1) * u + (p ^ a * b) * (p ^ (e - a) * v) := by ring
    _ = p ^ (e + 1) * u + c * (p ^ (e - a) * v) := by rw [← hcb]

private theorem pSlice_finrank_quot {p c : R} (hp : Irreducible p) (e : ℕ)
    [Decidable (p ^ (e + 1) ∣ c)] :
    Module.Finite (R ⧸ Ideal.span {p}) (pSlice (R := R) (R ⧸ Ideal.span {c}) p e) ∧
    Module.finrank (R ⧸ Ideal.span {p}) (pSlice (R := R) (R ⧸ Ideal.span {c}) p e) =
      if p ^ (e + 1) ∣ c then 1 else 0 := by
  let _ : Ideal.IsMaximal (Ideal.span {p}) :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hp.ne_zero).mp hp
  let _ : Field (R ⧸ Ideal.span {p}) := Ideal.Quotient.field (Ideal.span {p})
  have hp0 : p ≠ 0 := hp.ne_zero
  let mkC := Ideal.Quotient.mk (Ideal.span {c})
  let gen : pPowSub (R := R) (T := R ⧸ Ideal.span {c}) p e :=
    ⟨mkC (p ^ e), mkC 1, by
      change mkC (p ^ e) * mkC 1 = mkC (p ^ e)
      rw [map_one, mul_one]⟩
  let genQ : pSlice (R := R) (R ⧸ Ideal.span {c}) p e := Submodule.Quotient.mk gen
  let toSpan : (R ⧸ Ideal.span {p}) →ₗ[R ⧸ Ideal.span {p}]
      pSlice (R := R) (R ⧸ Ideal.span {c}) p e :=
    LinearMap.toSpanSingleton (R ⧸ Ideal.span {p}) _ genQ
  have hsurj : Function.Surjective toSpan := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ y =>
      rcases y with ⟨v, t, rfl⟩
      induction t using Quotient.inductionOn with
      | _ r =>
        refine ⟨Ideal.Quotient.mk (Ideal.span {p}) r, ?_⟩
        change Submodule.Quotient.mk (r • gen) =
          Submodule.Quotient.mk (⟨p ^ e • mkC r, mkC r, rfl⟩ :
            pPowSub (R := R) (T := R ⧸ Ideal.span {c}) p e)
        congr 1
        apply Subtype.ext
        change mkC (r * p ^ e) = mkC (p ^ e * r)
        rw [mul_comm]
  refine ⟨Module.Finite.of_surjective toSpan hsurj, ?_⟩
  by_cases hdvd : p ^ (e + 1) ∣ c
  · -- When `p ^ (e + 1) ∣ c`, the generator `genQ` is nonzero so `toSpan` is a 1D isomorphism.
    simp only [hdvd, ↓reduceIte]
    have hgen_ne : genQ ≠ 0 := by
      intro h0
      change Submodule.Quotient.mk gen =
        (0 : (pPowSub (R := R) (T := R ⧸ Ideal.span {c}) p e) ⧸ _) at h0
      rw [Submodule.Quotient.mk_eq_zero] at h0
      rcases h0 with ⟨q, hq⟩
      induction q using Quotient.inductionOn with
      | _ s =>
        change mkC (p ^ (e + 1) * s) = mkC (p ^ e) at hq
        rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq.symm) with ⟨t, ht⟩
        rcases hdvd with ⟨u, hcu⟩
        have hfac : (1 - p * (s + u * t)) * p ^ e = 0 := by
          have h1 : p ^ e - p ^ (e + 1) * s = p ^ (e + 1) * u * t := by
            rw [← hcu]
            exact ht
          rw [pow_succ'] at h1
          linear_combination h1
        have h1 : 1 - p * (s + u * t) = 0 :=
          (mul_eq_zero.mp hfac).resolve_right (pow_ne_zero e hp0)
        exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨s + u * t, by linear_combination -h1⟩)
    have hinj : Function.Injective toSpan := by
      intro a b hab
      have h0 : (a - b) • genQ = 0 := by
        simpa only [toSpan, LinearMap.toSpanSingleton_apply, sub_smul, sub_eq_zero] using hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hgen_ne)
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective toSpan ⟨hinj, hsurj⟩),
      Module.finrank_self]
  · -- When `p ^ (e + 1) ∤ c`, `genQ = 0` so the slice is subsingleton (dimension `0`).
    simp only [hdvd, ↓reduceIte]
    rcases pow_mem_span_pow_succ_add_of_not_dvd hp e hdvd with ⟨u, w, hpe⟩
    have hgen0 : genQ = 0 := by
      change Submodule.Quotient.mk gen =
        (0 : (pPowSub (R := R) (T := R ⧸ Ideal.span {c}) p e) ⧸ _)
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨mkC u, ?_⟩
      change mkC (p ^ (e + 1) * u) = mkC (p ^ e)
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-w, by linear_combination -hpe⟩
    have hsub : Subsingleton (pSlice (R := R) (R ⧸ Ideal.span {c}) p e) := by
      refine ⟨fun x y => ?_⟩
      rcases hsurj x with ⟨qx, rfl⟩
      rcases hsurj y with ⟨qy, rfl⟩
      simp [toSpan, hgen0]
    exact Module.finrank_zero_of_subsingleton

private theorem pid_associated_of_prime_pow_dvd_iff {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hiff : ∀ (p : R), Irreducible p → ∀ e : ℕ, p ^ (e + 1) ∣ a ↔ p ^ (e + 1) ∣ b) :
    Associated a b := by
  induction a using WfDvdMonoid.induction_on_irreducible generalizing b with
  | zero => exact (ha rfl).elim
  | unit u hu =>
    have hub : IsUnit b := by
      by_contra hnu
      rcases WfDvdMonoid.exists_irreducible_factor hnu hb with ⟨p, hp, hpb⟩
      have hpa : p ∣ u := by
        have h1 := (hiff p hp 0).mpr (by simpa only [zero_add, pow_one] using hpb)
        simpa only [zero_add, pow_one] using h1
      exact hp.not_isUnit (isUnit_of_dvd_unit hpa hu)
    exact associated_of_dvd_dvd hu.dvd hub.dvd
  | mul x p hx hp ih =>
    have hpb : p ∣ b := by
      have h1 := (hiff p hp 0).mp (by simpa only [zero_add, pow_one] using dvd_mul_right p x)
      simpa only [zero_add, pow_one] using h1
    rcases hpb with ⟨y, rfl⟩
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hb
    have hxy : Associated x y := by
      apply ih hx hy0
      intro q hq e
      by_cases hass : Associated q p
      · rcases hass with ⟨u, rfl⟩
        have hqp_irr : Irreducible (q * (u : R)) := (Associated.irreducible ⟨u, rfl⟩) hq
        have hpow_ass : Associated ((q * (u : R)) ^ (e + 1)) (q ^ (e + 1)) :=
          ⟨u⁻¹ ^ (e + 1), by
            rw [mul_pow, Units.val_pow_eq_pow_val, mul_assoc, ← mul_pow, Units.mul_inv, one_pow,
              mul_one]⟩
        have h1 : (q * (u : R)) ^ (e + 2) ∣ q * (u : R) * x ↔ q ^ (e + 1) ∣ x := by
          rw [pow_succ', mul_dvd_mul_iff_left (mul_ne_zero hq.ne_zero u.ne_zero)]
          exact hpow_ass.dvd_iff_dvd_left
        have h2 : (q * (u : R)) ^ (e + 2) ∣ q * (u : R) * y ↔ q ^ (e + 1) ∣ y := by
          rw [pow_succ', mul_dvd_mul_iff_left (mul_ne_zero hq.ne_zero u.ne_zero)]
          exact hpow_ass.dvd_iff_dvd_left
        rw [← h1, ← h2]
        exact hiff (q * (u : R)) hqp_irr (e + 1)
      · have hqndvd : ¬ (q ∣ p) := fun hdvd =>
          hass (hq.associated_of_dvd hp hdvd)
        have hcop : IsCoprime (q ^ (e + 1)) p :=
          (hq.coprime_iff_not_dvd.mpr hqndvd).pow_left
        have h1 : q ^ (e + 1) ∣ p * x ↔ q ^ (e + 1) ∣ x :=
          ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h p⟩
        have h2 : q ^ (e + 1) ∣ p * y ↔ q ^ (e + 1) ∣ y :=
          ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h p⟩
        rw [← h1, ← h2]
        exact hiff q hq e
    exact hxy.mul_left p

private theorem pid_quot_count_eq_of_equiv {k₁ k₂ : ℕ} {c₁ : Fin k₁ → R} {c₂ : Fin k₂ → R}
    (e : (∀ i : Fin k₁, R ⧸ Ideal.span {c₁ i}) ≃ₗ[R] (∀ i : Fin k₂, R ⧸ Ideal.span {c₂ i}))
    {p : R} (hp : Irreducible p) (m : ℕ)
    [DecidablePred fun i : Fin k₁ => p ^ (m + 1) ∣ c₁ i]
    [DecidablePred fun i : Fin k₂ => p ^ (m + 1) ∣ c₂ i] :
    (Finset.univ.filter (fun i : Fin k₁ => p ^ (m + 1) ∣ c₁ i)).card =
      (Finset.univ.filter (fun i : Fin k₂ => p ^ (m + 1) ∣ c₂ i)).card := by
  let _ : Ideal.IsMaximal (Ideal.span {p}) :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hp.ne_zero).mp hp
  let _ : Field (R ⧸ Ideal.span {p}) := Ideal.Quotient.field (Ideal.span {p})
  rcases pSlice_equiv_of_linearEquiv p m e with ⟨eqv⟩
  have hfr := LinearEquiv.finrank_eq eqv
  rw [pSlice_finrank_pi (T := fun i => R ⧸ Ideal.span {c₁ i}) hp m
      (fun i => (pSlice_finrank_quot (c := c₁ i) hp m).left),
    pSlice_finrank_pi (T := fun i => R ⧸ Ideal.span {c₂ i}) hp m
      (fun i => (pSlice_finrank_quot (c := c₂ i) hp m).left)]
    at hfr
  have hsum : ∀ {k : ℕ} (c : Fin k → R) [DecidablePred fun i : Fin k => p ^ (m + 1) ∣ c i],
      ∑ i : Fin k, Module.finrank (R ⧸ Ideal.span {p})
          (pSlice (R := R) (R ⧸ Ideal.span {c i}) p m) =
        (Finset.univ.filter (fun i : Fin k => p ^ (m + 1) ∣ c i)).card := by
    intro k c _
    calc ∑ i : Fin k, _ = ∑ i : Fin k, (if p ^ (m + 1) ∣ c i then 1 else 0) :=
          Finset.sum_congr rfl fun i _ => (pSlice_finrank_quot hp m).right
      _ = (Finset.univ.filter (fun i : Fin k => p ^ (m + 1) ∣ c i)).card := by
          rw [Finset.sum_boole, Nat.cast_id]
  rw [hsum c₁, hsum c₂] at hfr
  exact hfr

end PIDSlice

end PSlice

/-! ### Invariant-factor and primary elementary-divisor structure theorems -/

section StructureTheorems

variable {R : Type u} [CommRing R]

private theorem smithDiag_mulVec_apply {m n r : ℕ} (d : Fin r → R) (hr_le : r ≤ min m n)
    (x : Fin n → R) (i : Fin m) :
    (smithDiagMatrix m n r d).mulVec x i =
      if h : i.val < r then
        d ⟨i.val, h⟩ * x ⟨i.val, lt_of_lt_of_le h (le_trans hr_le (min_le_right _ _))⟩
      else 0 := by
  simp only [Matrix.mulVec, dotProduct, smithDiagMatrix]
  by_cases hi : i.val < r
  · have hin : i.val < n := lt_of_lt_of_le hi (le_trans hr_le (min_le_right _ _))
    rw [Finset.sum_eq_single ⟨i.val, hin⟩]
    · simp [hi]
    · intro j _ hne
      have hneq : ¬ (i.val = j.val ∧ i.val < r) := fun h => hne (Fin.ext h.left.symm)
      simp [hneq]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · simp only [hi, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro j _
    simp

/-- Splits the cokernel `(Fin m → R) ⧸ range (smithDiagMatrix m n r d).mulVecLin` into a free
module `Fin (m - r) → R` and a product of cyclic torsion modules indexed by the nonunit Smith
factors. -/
private theorem smithDiag_quot_equiv_free_prod_torsion {m n r : ℕ} {d : Fin r → R}
    (hd : IsSmithFactorSeq m n r d) :
    ∃ (β s : ℕ) (d' : Fin s → R),
      IsPIDInvariantFactorSeq d' ∧
      Nonempty (((Fin m → R) ⧸ LinearMap.range (smithDiagMatrix m n r d).mulVecLin) ≃ₗ[R]
        (Fin β → R) × (∀ j : Fin s, R ⧸ Ideal.span {d' j})) := by
  classical
  let D := smithDiagMatrix m n r d
  let diag : Fin m → R := fun i => if h : i.val < r then d ⟨i.val, h⟩ else 0
  have hrange_D : ∀ v : Fin m → R,
      v ∈ LinearMap.range D.mulVecLin ↔ ∀ i : Fin m, v i ∈ Ideal.span {diag i} := by
    intro v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨x, rfl⟩ i
      rw [smithDiag_mulVec_apply d hd.rank_le x i]
      by_cases hi : i.val < r
      · simp only [diag, hi, ↓reduceDIte]
        exact dvd_mul_right _ _
      · simp [diag, hi]
    · intro hall
      choose c hc using hall
      refine ⟨fun j => if hj : j.val < r then
          c ⟨j.val, lt_of_lt_of_le hj (le_trans hd.rank_le (min_le_left _ _))⟩ else 0, ?_⟩
      funext i
      rw [smithDiag_mulVec_apply d hd.rank_le]
      by_cases hi : i.val < r
      · simp only [hi, ↓reduceDIte]
        have hci := hc i
        simp only [diag, hi, ↓reduceDIte] at hci
        exact hci.symm
      · simp only [hi, ↓reduceDIte]
        have hci := hc i
        simp only [diag, hi, ↓reduceDIte, zero_mul] at hci
        exact hci.symm
  -- Partition `Fin m` into unit prefix `< u0`, nonunit torsion `[u0, r)`, and free tail `[r, m)`.
  let P (t : ℕ) : Prop := ∃ ht : t < r, ¬ IsUnit (d ⟨t, ht⟩)
  let u0 : ℕ := if hex : ∃ t, P t then Nat.find hex else r
  have hu0_le : u0 ≤ r := by
    by_cases hex : ∃ t, P t
    · simp only [u0, hex, ↓reduceDIte]
      exact le_of_lt (Nat.find_spec hex).1
    · simp [u0, hex]
  have hunit_lt : ∀ i : Fin r, i.val < u0 → IsUnit (d i) := by
    intro i hi
    by_cases hex : ∃ t, P t
    · simp only [u0, hex, ↓reduceDIte] at hi
      by_contra hnu
      exact Nat.find_min hex hi ⟨i.isLt, hnu⟩
    · by_contra hnu
      exact hex ⟨i.val, i.isLt, hnu⟩
  have hnonunit_ge : ∀ i : Fin r, u0 ≤ i.val → ¬ IsUnit (d i) := by
    intro i hi
    by_cases hex : ∃ t, P t
    · simp only [u0, hex, ↓reduceDIte] at hi
      rcases Nat.find_spec hex with ⟨ht, hnu⟩
      exact fun hu => hnu (isUnit_of_dvd_unit (hd.dvd_of_le ⟨Nat.find hex, ht⟩ i hi) hu)
    · simp only [u0, hex, ↓reduceDIte] at hi
      exact absurd i.isLt (not_lt.mpr hi)
  let β : ℕ := m - r
  let s : ℕ := r - u0
  have hr_le_m : r ≤ m := le_trans hd.rank_le (min_le_left _ _)
  let d' : Fin s → R := fun j => d ⟨u0 + j.val, by omega⟩
  let toOut : (Fin m → R) →ₗ[R] (Fin β → R) × (∀ j : Fin s, R ⧸ Ideal.span {d' j}) :=
    { toFun := fun v =>
        (fun j => v ⟨r + j.val, by omega⟩,
         fun j => Ideal.Quotient.mk (Ideal.span {d' j}) (v ⟨u0 + j.val, by omega⟩))
      map_add' := fun _ _ => Prod.ext rfl (funext fun _ => RingHom.map_add _ _ _)
      map_smul' := fun _ _ => Prod.ext rfl (funext fun _ => rfl) }
  have hker_out : LinearMap.range D.mulVecLin = LinearMap.ker toOut := by
    ext v
    rw [hrange_D, LinearMap.mem_ker]
    constructor
    · intro hv
      apply Prod.ext
      · funext j
        have h := hv ⟨r + j.val, by omega⟩
        simp only [diag, show ¬ (r + j.val < r) by omega, ↓reduceDIte, Ideal.span_singleton_zero,
          Submodule.mem_bot] at h
        exact h
      · funext j
        have h := hv ⟨u0 + j.val, by omega⟩
        simp only [diag, show u0 + j.val < r by omega, ↓reduceDIte] at h
        exact Ideal.Quotient.eq_zero_iff_mem.mpr h
    · intro hv i
      by_cases h1 : i.val < u0
      · have hir : i.val < r := lt_of_lt_of_le h1 hu0_le
        have hu : IsUnit (diag i) := by
          simp only [diag, hir, ↓reduceDIte]
          exact hunit_lt ⟨i.val, hir⟩ h1
        rw [Ideal.span_singleton_eq_top.mpr hu]
        trivial
      · by_cases h2 : i.val < r
        · have hsnd := congrFun (congrArg Prod.snd hv) ⟨i.val - u0, by omega⟩
          have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hsnd
          have hi_eq : (⟨u0 + (i.val - u0), by omega⟩ : Fin m) = i :=
            Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp h1))
          have hd_eq : d' ⟨i.val - u0, by omega⟩ = diag i := by
            simp only [d', diag, h2, ↓reduceDIte]
            congr 1
            exact Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp h1))
          rw [hi_eq, hd_eq] at hmem
          exact hmem
        · have hfst : v ⟨r + (i.val - r), by omega⟩ = 0 :=
            congrFun (congrArg Prod.fst hv) ⟨i.val - r, by omega⟩
          have hi_eq : (⟨r + (i.val - r), by omega⟩ : Fin m) = i :=
            Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp h2))
          rw [hi_eq] at hfst
          rw [hfst]
          exact Submodule.zero_mem _
  have hsurj_out : Function.Surjective toOut := by
    rintro ⟨vf, vt⟩
    choose rv hrv using fun j : Fin s => Ideal.Quotient.mk_surjective (vt j)
    refine ⟨fun i =>
      if h1 : i.val < u0 then 0
      else if h2 : i.val < r then rv ⟨i.val - u0, by omega⟩
      else vf ⟨i.val - r, by omega⟩, ?_⟩
    apply Prod.ext
    · funext j
      change (if h1 : r + j.val < u0 then 0
        else if h2 : r + j.val < r then _
        else vf ⟨r + j.val - r, by omega⟩) = vf j
      simp only [show ¬ (r + j.val < u0) by omega, show ¬ (r + j.val < r) by omega, ↓reduceDIte]
      exact congrArg vf (Fin.ext (Nat.add_sub_cancel_left r j.val))
    · funext j
      change Ideal.Quotient.mk (Ideal.span {d' j}) (if h1 : u0 + j.val < u0 then 0
        else if h2 : u0 + j.val < r then rv ⟨u0 + j.val - u0, by omega⟩ else _) = vt j
      simp only [show ¬ (u0 + j.val < u0) by omega, show u0 + j.val < r by omega, ↓reduceDIte]
      have hj : (⟨u0 + j.val - u0, by omega⟩ : Fin s) = j :=
        Fin.ext (Nat.add_sub_cancel_left u0 j.val)
      rw [hj]
      exact hrv j
  let eOut : ((Fin m → R) ⧸ LinearMap.range D.mulVecLin) ≃ₗ[R]
      (Fin β → R) × (∀ j : Fin s, R ⧸ Ideal.span {d' j}) :=
    (Submodule.quotEquivOfEq _ _ hker_out).trans
      (LinearMap.quotKerEquivOfSurjective toOut hsurj_out)
  refine ⟨β, s, d', ⟨fun j => hd.ne_zero _,
    fun j => hnonunit_ge _ (Nat.le_add_right u0 j.val),
    fun i j hij => hd.dvd_of_le _ _ (Fin.mk_le_mk.mpr (Nat.add_le_add_left hij u0))⟩,
    ⟨eOut⟩⟩

/-- In an invariant-factor chain `d_0 ∣ ⋯ ∣ d_{s-1}`, prime-power divisibility of `d i` is
characterized by the tail count `s - i ≤ #{j | p^(m+1) ∣ d j}`. -/
private theorem invariantFactor_prime_pow_dvd_iff_card_le {s : ℕ} {d : Fin s → R}
    (hd : IsPIDInvariantFactorSeq d) (p : R) (m : ℕ) (i : Fin s)
    [DecidablePred fun j : Fin s => p ^ (m + 1) ∣ d j] :
    p ^ (m + 1) ∣ d i ↔
      s - i.val ≤ (Finset.univ.filter (fun j : Fin s => p ^ (m + 1) ∣ d j)).card := by
  have hcard_ge : ∀ a : ℕ, (Finset.univ.filter (fun j : Fin s => a ≤ j.val)).card = s - a := by
    intro a
    rw [← Nat.card_Ico a s]
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact Finset.mem_Ico.mpr ⟨hj.right, j.isLt⟩
    · intro x _ y _ hxy
      exact Fin.ext hxy
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨⟨k, hk.right⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.left⟩, rfl⟩
  constructor
  · intro hdi
    have hsub : Finset.univ.filter (fun j : Fin s => i.val ≤ j.val) ⊆
        Finset.univ.filter (fun j : Fin s => p ^ (m + 1) ∣ d j) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, dvd_trans hdi (hd.dvd_of_le i j hj.right)⟩
    rw [← hcard_ge i.val]
    exact Finset.card_le_card hsub
  · intro hcard
    by_contra hnot
    have hsub : Finset.univ.filter (fun j : Fin s => p ^ (m + 1) ∣ d j) ⊆
        Finset.univ.filter (fun j : Fin s => i.val + 1 ≤ j.val) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hle
      have hji : j ≤ i := Fin.le_def.mpr (by omega)
      exact hnot (dvd_trans hj.right (hd.dvd_of_le j i hji))
    have hle2 := Finset.card_le_card hsub
    rw [hcard_ge (i.val + 1)] at hle2
    have := i.isLt
    omega

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- In a PID, for irreducibles `p, q` and `1 ≤ m`, `p ^ m ∣ q ^ k ↔ Associated p q ∧ m ≤ k`. -/
private theorem irreducible_pow_dvd_pow_iff {p q : R} {m k : ℕ}
    (hp : Irreducible p) (hq : Irreducible q) (hm : 1 ≤ m) :
    p ^ m ∣ q ^ k ↔ Associated p q ∧ m ≤ k := by
  constructor
  · intro hdvd
    have hp_dvd_qk : p ∣ q ^ k := dvd_trans (dvd_pow_self p (by omega)) hdvd
    have hp_dvd_q : p ∣ q := hp.prime.dvd_of_dvd_pow hp_dvd_qk
    have hass : Associated p q := hp.associated_of_dvd hq hp_dvd_q
    refine ⟨hass, ?_⟩
    by_contra hlt
    have hkm : k < m := Nat.lt_of_not_ge hlt
    rcases hass with ⟨u, rfl⟩
    have hdvd' : p ^ m ∣ p ^ k * (u : R) ^ k := by rwa [mul_pow] at hdvd
    have hdvd'' : p ^ m ∣ p ^ k := (Units.isUnit u |>.pow k |>.dvd_mul_right).mp hdvd'
    rcases hdvd'' with ⟨w, hw⟩
    have h1 : p ^ k * 1 = p ^ k * (p ^ (m - k) * w) := by
      rw [mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hkm)]
      exact hw
    have hunit : IsUnit (p ^ (m - k)) := by
      have hmul : p ^ (m - k) * w = 1 :=
        (mul_left_cancel₀ (pow_ne_zero k hp.ne_zero) h1).symm
      exact ⟨⟨p ^ (m - k), w, hmul, mul_comm w _ ▸ hmul⟩, rfl⟩
    exact hp.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self p (by omega)) hunit)
  · rintro ⟨⟨u, rfl⟩, hle⟩
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p hle) _

variable {M : Type v} [AddCommGroup M] [Module R M]

/-- Invariant-factor existence for finitely generated modules over every PID. -/
theorem pid_fg_module_invariant_factors_exists [Module.Finite R M] :
    ∃ (β s : ℕ) (d : Fin s → R),
      IsPIDInvariantFactorSeq d ∧
      Nonempty (M ≃ₗ[R] (Fin β → R) × (∀ i : Fin s, R ⧸ Ideal.span {d i})) := by
  classical
  -- Step 1: Build a finite free presentation `(Fin n → R) →ₗ (Fin m → R) ↠ M`.
  rcases Module.Finite.exists_fin (R := R) (M := M) with ⟨m, f, hf⟩
  let π : (Fin m → R) →ₗ[R] M := Fintype.linearCombination R f
  have hπ_surj : Function.Surjective π := by
    intro x
    have hx : x ∈ Submodule.span R (Set.range f) := by
      rw [hf]
      trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  let bM : Module.Basis (Fin m) R (Fin m → R) := Pi.basisFun R (Fin m)
  rcases Submodule.nonempty_basis_of_pid bM (LinearMap.ker π) with ⟨n, ⟨bK⟩⟩
  let inc : (Fin n → R) →ₗ[R] (Fin m → R) :=
    (LinearMap.ker π).subtype.comp bK.equivFun.symm.toLinearMap
  have hrange_inc : LinearMap.range inc = LinearMap.ker π := by
    ext x
    simp only [LinearMap.mem_range, inc, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · rintro ⟨c, rfl⟩
      exact (bK.equivFun.symm c).property
    · intro hx
      refine ⟨bK.equivFun ⟨x, hx⟩, ?_⟩
      simp
  -- Step 2: Diagonalize the presentation matrix via `smith_normal_form_pid`.
  let A : Matrix (Fin m) (Fin n) R := LinearMap.toMatrix' inc
  have hA_mulVec : A.mulVecLin = inc := LinearMap.mulVecLin_toMatrix' inc
  rcases smith_normal_form_pid A with ⟨r, d, hd, ⟨U, V, hUV⟩⟩
  let D := smithDiagMatrix m n r d
  have hM_quot : M ≃ₗ[R] (Fin m → R) ⧸ LinearMap.range D.mulVecLin := by
    have e1 : ((Fin m → R) ⧸ LinearMap.ker π) ≃ₗ[R] M :=
      LinearMap.quotKerEquivOfSurjective π hπ_surj
    let hUequiv : (Fin m → R) ≃ₗ[R] (Fin m → R) :=
      { toFun := U.val.mulVecLin
        invFun := U⁻¹.val.mulVecLin
        map_add' := U.val.mulVecLin.map_add
        map_smul' := U.val.mulVecLin.map_smul
        left_inv := fun v => by simp
        right_inv := fun v => by simp }
    have hmap_range : Submodule.map hUequiv.toLinearMap (LinearMap.ker π) =
        LinearMap.range D.mulVecLin := by
      rw [← hrange_inc, ← hA_mulVec]
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_range, hUequiv, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨V⁻¹.val.mulVec x, ?_⟩
        change D.mulVec (V⁻¹.val.mulVec x) = U.val.mulVec (A.mulVec x)
        dsimp only [D]
        rw [← hUV, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      · rintro ⟨z, rfl⟩
        refine ⟨A.mulVec (V.val.mulVec z), ⟨V.val.mulVec z, rfl⟩, ?_⟩
        change U.val.mulVec (A.mulVec (V.val.mulVec z)) = D.mulVec z
        dsimp only [D]
        rw [← hUV, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    exact e1.symm.trans (Submodule.Quotient.equiv (LinearMap.ker π) (LinearMap.range D.mulVecLin)
      hUequiv hmap_range)
  -- Step 3: Split the Smith diagonal cokernel into free and nonunit invariant-factor parts.
  rcases smithDiag_quot_equiv_free_prod_torsion hd with ⟨β, s, d', hd', ⟨eOut⟩⟩
  exact ⟨β, s, d', hd', ⟨hM_quot.trans eOut⟩⟩

/-- Strict Betti-rank and invariant-factor ideal uniqueness for PID modules. -/
theorem pid_fg_module_invariant_factors_unique
    {β₁ β₂ s₁ s₂ : ℕ} {d₁ : Fin s₁ → R} {d₂ : Fin s₂ → R}
    (hd₁ : IsPIDInvariantFactorSeq d₁) (hd₂ : IsPIDInvariantFactorSeq d₂)
    (e₁ : M ≃ₗ[R] (Fin β₁ → R) × (∀ i : Fin s₁, R ⧸ Ideal.span {d₁ i}))
    (e₂ : M ≃ₗ[R] (Fin β₂ → R) × (∀ i : Fin s₂, R ⧸ Ideal.span {d₂ i})) :
    β₁ = β₂ ∧ ∃ hs : s₁ = s₂, ∀ i : Fin s₁,
      Ideal.span {d₁ i} = Ideal.span {d₂ (i.cast hs)} ∧ Associated (d₁ i) (d₂ (i.cast hs)) := by
  classical
  rcases pid_betti_and_torsion_equiv hd₁.ne_zero hd₂.ne_zero e₁ e₂ with ⟨hβ, ⟨htor⟩⟩
  refine ⟨hβ, ?_⟩
  have hcnt : ∀ (p : R), Irreducible p → ∀ m : ℕ,
      (Finset.univ.filter (fun i : Fin s₁ => p ^ (m + 1) ∣ d₁ i)).card =
        (Finset.univ.filter (fun i : Fin s₂ => p ^ (m + 1) ∣ d₂ i)).card :=
    fun p hp m => pid_quot_count_eq_of_equiv htor hp m
  -- Match the number of invariant factors `s₁ = s₂` using an irreducible divisor of `d 0`.
  have hs : s₁ = s₂ := by
    have hle : ∀ {a b : ℕ} {f : Fin a → R} {g : Fin b → R},
        IsPIDInvariantFactorSeq f →
        (∀ p, Irreducible p → (Finset.univ.filter (fun i : Fin a => p ^ 1 ∣ f i)).card =
          (Finset.univ.filter (fun i : Fin b => p ^ 1 ∣ g i)).card) → a ≤ b := by
      intro a b f g hf hfeq
      cases a with
      | zero => exact Nat.zero_le b
      | succ a' =>
        rcases WfDvdMonoid.exists_irreducible_factor (hf.not_isUnit 0) (hf.ne_zero 0) with
          ⟨p, hp, hpf0⟩
        have hall : ∀ i : Fin (a' + 1), p ^ 1 ∣ f i := fun i => by
          rw [pow_one]
          exact dvd_trans hpf0 (hf.dvd_of_le 0 i (Fin.zero_le i))
        have hcard_a : (Finset.univ.filter (fun i : Fin (a' + 1) => p ^ 1 ∣ f i)).card =
            a' + 1 := by
          rw [Finset.filter_true_of_mem fun i _ => hall i, Finset.card_fin]
        rw [hfeq p hp] at hcard_a
        calc a' + 1 = (Finset.univ.filter (fun i : Fin b => p ^ 1 ∣ g i)).card := hcard_a.symm
          _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_filter_le _ _
          _ = b := Finset.card_fin b
    exact le_antisymm (hle hd₁ fun p hp => hcnt p hp 0)
      (hle hd₂ fun p hp => (hcnt p hp 0).symm)
  subst hs
  refine ⟨rfl, fun i => ?_⟩
  have hass : Associated (d₁ i) (d₂ i) := by
    refine pid_associated_of_prime_pow_dvd_iff (hd₁.ne_zero i) (hd₂.ne_zero i)
      fun p hp m => ?_
    rw [invariantFactor_prime_pow_dvd_iff_card_le hd₁ p m i,
      invariantFactor_prime_pow_dvd_iff_card_le hd₂ p m i, hcnt p hp m]
  exact ⟨Ideal.span_singleton_eq_span_singleton.mpr hass, hass⟩

/-- Primary (elementary-divisor) CRT existence for finitely generated modules over every PID
(filtering nonzero exponents from Mathlib's `Module.equiv_free_prod_directSum`). -/
theorem pid_fg_module_primary_decomposition_exists [Module.Finite R M] :
    ∃ (β t : ℕ) (pe : Fin t → R × ℕ),
      IsPIDElementaryDivisorSeq pe ∧
      Nonempty (M ≃ₗ[R]
        (Fin β → R) × (∀ i : Fin t, R ⧸ Ideal.span {(pe i).fst ^ (pe i).snd})) := by
  classical
  rcases Module.equiv_free_prod_directSum R M with ⟨β, ι, hfin, p, hp, e, ⟨eM⟩⟩
  let _ : Fintype ι := hfin
  let ePi : M ≃ₗ[R] (Fin β → R) × (∀ i : ι, R ⧸ Ideal.span {p i ^ e i}) :=
    eM.trans (LinearEquiv.prodCongr (Finsupp.linearEquivFunOnFinite R R (Fin β))
      (DirectSum.linearEquivFunOnFintype R ι (fun i => R ⧸ Ideal.span {p i ^ e i})))
  -- Drop indices with `e i = 0` since `R ⧸ Ideal.span {1}` is subsingleton.
  let posIdx := {i : ι // 1 ≤ e i}
  let idxEquiv : posIdx ≃ Fin (Fintype.card posIdx) := Fintype.equivFin posIdx
  let t := Fintype.card posIdx
  let pe : Fin t → R × ℕ := fun k => (p (idxEquiv.symm k).val, e (idxEquiv.symm k).val)
  have hzero_sub : ∀ i : ι, ¬ (1 ≤ e i) → Subsingleton (R ⧸ Ideal.span {p i ^ e i}) := by
    intro i hi
    have he0 : e i = 0 := by omega
    rw [he0, pow_zero, Ideal.span_singleton_one]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  let toDrop : (∀ i : ι, R ⧸ Ideal.span {p i ^ e i}) →ₗ[R]
      (∀ k : Fin t, R ⧸ Ideal.span {(pe k).fst ^ (pe k).snd}) :=
    { toFun := fun f k => f (idxEquiv.symm k).val
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  have htoDrop_bij : Function.Bijective toDrop := by
    constructor
    · intro f g hfg
      funext i
      by_cases hi : 1 ≤ e i
      · have hk := congrFun hfg (idxEquiv ⟨i, hi⟩)
        have heq : (idxEquiv.symm (idxEquiv ⟨i, hi⟩)).val = i :=
          congrArg Subtype.val (idxEquiv.symm_apply_apply ⟨i, hi⟩)
        change f (idxEquiv.symm (idxEquiv ⟨i, hi⟩)).val =
          g (idxEquiv.symm (idxEquiv ⟨i, hi⟩)).val at hk
        generalize hidx : (idxEquiv.symm (idxEquiv ⟨i, hi⟩)).val = j at hk heq
        subst heq
        exact hk
      · exact (hzero_sub i hi).elim _ _
    · intro g
      have hrep : ∀ k : Fin t, ∃ r₀ : R,
          Ideal.Quotient.mk (Ideal.span {(pe k).fst ^ (pe k).snd}) r₀ = g k :=
        fun k => Ideal.Quotient.mk_surjective (g k)
      choose rv hrv using hrep
      refine ⟨fun i => if hi : 1 ≤ e i then
          Ideal.Quotient.mk (Ideal.span {p i ^ e i}) (rv (idxEquiv ⟨i, hi⟩)) else 0, ?_⟩
      funext k
      have hk : 1 ≤ e (idxEquiv.symm k).val := (idxEquiv.symm k).property
      change (if hi : 1 ≤ e (idxEquiv.symm k).val then
        Ideal.Quotient.mk (Ideal.span {p (idxEquiv.symm k).val ^ e (idxEquiv.symm k).val})
          (rv (idxEquiv ⟨(idxEquiv.symm k).val, hi⟩)) else 0) = g k
      simp only [hk, ↓reduceDIte]
      have heq : idxEquiv ⟨(idxEquiv.symm k).val, hk⟩ = k := by simp
      rw [heq]
      exact hrv k
  refine ⟨β, t, pe, ⟨fun k => hp (idxEquiv.symm k).val, fun k => (idxEquiv.symm k).property⟩,
    ⟨ePi.trans (LinearEquiv.prodCongr (LinearEquiv.refl R (Fin β → R))
      (LinearEquiv.ofBijective toDrop htoDrop_bij))⟩⟩

/-- Primary elementary-divisor uniqueness up to permutation and associates for PID modules. -/
theorem pid_fg_module_primary_decomposition_unique
    {β₁ β₂ t₁ t₂ : ℕ} {pe₁ : Fin t₁ → R × ℕ} {pe₂ : Fin t₂ → R × ℕ}
    (hpe₁ : IsPIDElementaryDivisorSeq pe₁) (hpe₂ : IsPIDElementaryDivisorSeq pe₂)
    (e₁ : M ≃ₗ[R] (Fin β₁ → R) × (∀ i : Fin t₁, R ⧸ Ideal.span {(pe₁ i).fst ^ (pe₁ i).snd}))
    (e₂ : M ≃ₗ[R] (Fin β₂ → R) × (∀ i : Fin t₂, R ⧸ Ideal.span {(pe₂ i).fst ^ (pe₂ i).snd})) :
    β₁ = β₂ ∧ ∃ σ : Fin t₁ ≃ Fin t₂, ∀ i : Fin t₁,
      Associated (pe₁ i).fst (pe₂ (σ i)).fst ∧ (pe₁ i).snd = (pe₂ (σ i)).snd := by
  classical
  have hc₁ : ∀ i : Fin t₁, (pe₁ i).fst ^ (pe₁ i).snd ≠ 0 :=
    fun i => pow_ne_zero _ (hpe₁.irreducible i).ne_zero
  have hc₂ : ∀ i : Fin t₂, (pe₂ i).fst ^ (pe₂ i).snd ≠ 0 :=
    fun i => pow_ne_zero _ (hpe₂.irreducible i).ne_zero
  rcases pid_betti_and_torsion_equiv hc₁ hc₂ e₁ e₂ with ⟨hβ, ⟨htor⟩⟩
  refine ⟨hβ, ?_⟩
  -- Step 1: Match cumulative counts `#{i | Associated p p_i ∧ m ≤ e_i}` from `κ_p`-slices.
  have hge_cnt : ∀ {p : R} (hp : Irreducible p) (m : ℕ), 1 ≤ m →
      (Finset.univ.filter (fun i : Fin t₁ =>
          Associated p (pe₁ i).fst ∧ m ≤ (pe₁ i).snd)).card =
        (Finset.univ.filter (fun j : Fin t₂ =>
          Associated p (pe₂ j).fst ∧ m ≤ (pe₂ j).snd)).card := by
    intro p hp m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hcnt := pid_quot_count_eq_of_equiv htor hp m'
    have hflt : ∀ {t : ℕ} {pe : Fin t → R × ℕ}, IsPIDElementaryDivisorSeq pe →
        Finset.univ.filter (fun i : Fin t => p ^ (m' + 1) ∣ (pe i).fst ^ (pe i).snd) =
          Finset.univ.filter (fun i : Fin t =>
            Associated p (pe i).fst ∧ m' + 1 ≤ (pe i).snd) := by
      intro t pe hpe
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact irreducible_pow_dvd_pow_iff hp (hpe.irreducible i) (Nat.succ_pos m')
    rw [← hflt hpe₁, ← hflt hpe₂]
    exact hcnt
  -- Step 2: Recover exact multiplicity counts `e_i = m` by taking first differences.
  have heq_cnt : ∀ {p : R} (hp : Irreducible p) (m : ℕ), 1 ≤ m →
      (Finset.univ.filter (fun i : Fin t₁ =>
          Associated p (pe₁ i).fst ∧ (pe₁ i).snd = m)).card =
        (Finset.univ.filter (fun j : Fin t₂ =>
          Associated p (pe₂ j).fst ∧ (pe₂ j).snd = m)).card := by
    intro p hp m hm
    have hsplit : ∀ {t : ℕ} (pe : Fin t → R × ℕ),
        (Finset.univ.filter (fun i : Fin t => Associated p (pe i).fst ∧ m ≤ (pe i).snd)).card =
        (Finset.univ.filter (fun i : Fin t => Associated p (pe i).fst ∧ (pe i).snd = m)).card +
        (Finset.univ.filter (fun i : Fin t =>
          Associated p (pe i).fst ∧ m + 1 ≤ (pe i).snd)).card := by
      intro t pe
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨ha, hle⟩
          by_cases heq : (pe i).snd = m
          · exact Or.inl ⟨ha, heq⟩
          · exact Or.inr ⟨ha, by omega⟩
        · rintro (⟨ha, rfl⟩ | ⟨ha, hle⟩)
          · exact ⟨ha, le_refl _⟩
          · exact ⟨ha, by omega⟩
      · rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
    have h1 := hsplit pe₁
    have h2 := hsplit pe₂
    have hm0 := hge_cnt hp m hm
    have hm1 := hge_cnt hp (m + 1) (by omega)
    omega
  -- Step 3: Glue fiberwise bijections over `Associates R × ℕ` into a global permutation `σ`.
  let key₁ : Fin t₁ → Associates R × ℕ := fun i => (Associates.mk (pe₁ i).fst, (pe₁ i).snd)
  let key₂ : Fin t₂ → Associates R × ℕ := fun j => (Associates.mk (pe₂ j).fst, (pe₂ j).snd)
  have hfiber_card : ∀ a : Associates R × ℕ,
      Fintype.card {i : Fin t₁ // key₁ i = a} = Fintype.card {j : Fin t₂ // key₂ j = a} := by
    intro a
    by_cases h1 : Nonempty {i : Fin t₁ // key₁ i = a}
    · rcases h1 with ⟨⟨i₀, hi₀⟩⟩
      have hcard_key : ∀ {t : ℕ} (pe : Fin t → R × ℕ),
          Fintype.card {i : Fin t // (Associates.mk (pe i).fst, (pe i).snd) = a} =
            (Finset.univ.filter (fun i : Fin t =>
              Associated (pe₁ i₀).fst (pe i).fst ∧ (pe i).snd = (pe₁ i₀).snd)).card := by
        intro t pe
        rw [Fintype.card_subtype]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hi₀, key₁, Prod.mk.injEq,
          Associates.mk_eq_mk_iff_associated]
        exact ⟨fun h => ⟨h.left.symm, h.right⟩, fun h => ⟨h.left.symm, h.right⟩⟩
      rw [hcard_key pe₁, hcard_key pe₂]
      exact heq_cnt (hpe₁.irreducible i₀) (pe₁ i₀).snd (hpe₁.pos i₀)
    · rw [not_nonempty_iff] at h1
      have h2 : IsEmpty {j : Fin t₂ // key₂ j = a} := by
        refine ⟨fun ⟨j₀, hj₀⟩ => ?_⟩
        have hpos : 0 < (Finset.univ.filter (fun j : Fin t₂ =>
            Associated (pe₂ j₀).fst (pe₂ j).fst ∧ (pe₂ j).snd = (pe₂ j₀).snd)).card :=
          Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Associated.refl _,
            rfl⟩⟩
        rw [← heq_cnt (hpe₂.irreducible j₀) (pe₂ j₀).snd (hpe₂.pos j₀)] at hpos
        rcases Finset.card_pos.mp hpos with ⟨i₀, hi₀⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
        apply h1.false ⟨i₀, ?_⟩
        rw [← hj₀]
        exact Prod.ext (Associates.mk_eq_mk_iff_associated.mpr hi₀.left.symm) hi₀.right
      rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
  let fiberEquiv : ∀ a : Associates R × ℕ,
      {i : Fin t₁ // key₁ i = a} ≃ {j : Fin t₂ // key₂ j = a} :=
    fun a => Fintype.equivOfCardEq (hfiber_card a)
  let σ : Fin t₁ ≃ Fin t₂ :=
    (Equiv.sigmaFiberEquiv key₁).symm.trans
      ((Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaFiberEquiv key₂))
  refine ⟨σ, fun i => ?_⟩
  have hkey : key₂ (σ i) = key₁ i := by
    change key₂ (fiberEquiv (key₁ i) ⟨i, rfl⟩).val = key₁ i
    exact (fiberEquiv (key₁ i) ⟨i, rfl⟩).property
  have hfst := congrArg Prod.fst hkey
  have hsnd := congrArg Prod.snd hkey
  exact ⟨(Associates.mk_eq_mk_iff_associated.mp hfst).symm, hsnd.symm⟩

end StructureTheorems

end Cslib.LinearAlgebra.HermitePIDAndJordanChevalley
