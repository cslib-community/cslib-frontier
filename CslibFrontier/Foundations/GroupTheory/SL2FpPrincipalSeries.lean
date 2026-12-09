/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quadratic Principal Series Splitting for `SL₂(𝔽_p)` (`p ≡ 3 (mod 4)`)

Constructs the `(p + 1)`-dimensional quadratic principal series representation `Ind_B^G(χ)` of
`SL₂(𝔽_p)` for primes `p ≡ 3 (mod 4)` and splits it via the equivariant symplectic intertwiner
`(T f)(x) = ∑ y, χ (x₀ y₁ - x₁ y₀) f(y)` into two disjoint nonzero invariant eigenspaces
`Wp, Wm`, proving that the action on `Wp` is faithful.
-/

public section

namespace Cslib.GroupTheory

/-- Special linear group `SL₂(𝔽_p)` over `ZMod p`. -/
abbrev SL2ZMod (p : ℕ) : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)

/-- `-I` is a single commutator `[A, B]` in `SL₂(𝔽_p)` for every prime `p`. -/
theorem sl2_exists_commutator_eq_neg_one (p : ℕ) [Fact p.Prime] :
    ∃ A B : SL2ZMod p, A * B * A⁻¹ * B⁻¹ = -1 := by
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  let A : SL2ZMod p := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  let B : SL2ZMod p := ⟨!![a, b; b, -a], by simp [Matrix.det_fin_two]; linear_combination -hab⟩
  refine ⟨A, B, ?_⟩
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, neg_mul, one_mul]
  apply Subtype.ext; ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_neg]
  fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]

/-- For an odd prime `p`, `-I ≠ I` in `SL₂(𝔽_p)`. -/
theorem sl2_neg_one_ne_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (-1 : SL2ZMod p) ≠ 1 :=
  fun h => Ring.neg_one_ne_one_of_char_ne_two (by rw [ZMod.ringChar_zmod_n]; exact hp)
    (by simpa using congrArg (fun m : SL2ZMod p => m.val 0 0) h)

/-- Transport a representation along a linear equivalence. -/
@[expose] def transportRep {G V W : Type} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (e : V ≃ₗ[ℂ] W) :
    Representation ℂ G W where
  toFun g := e.toLinearMap.comp ((ρ g).comp e.symm.toLinearMap)
  map_one' := LinearMap.ext fun v => by
    change e (ρ 1 (e.symm v)) = v
    rw [map_one, one_apply_eq_self, LinearEquiv.apply_symm_apply]
  map_mul' g₁ g₂ := LinearMap.ext fun v => by
    change e (ρ (g₁ * g₂) (e.symm v)) = e (ρ g₁ (e.symm (e (ρ g₂ (e.symm v)))))
    rw [LinearEquiv.symm_apply_apply, map_mul]; rfl

/-- Transporting along a linear equivalence preserves injectivity. -/
theorem transportRep_injective {G V W : Type} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} (e : V ≃ₗ[ℂ] W)
    (hρ : Function.Injective ρ) : Function.Injective (transportRep ρ e) := fun g₁ g₂ h =>
  hρ <| LinearMap.ext fun f => e.injective <| by
    have h1 := congrArg (fun φ : W →ₗ[ℂ] W => φ (e f)) h
    change e (ρ g₁ (e.symm (e f))) = e (ρ g₂ (e.symm (e f))) at h1
    rwa [LinearEquiv.symm_apply_apply] at h1

/-- The quadratic character of `ZMod p` viewed as a complex multiplicative character. -/
@[expose] noncomputable def quadCharComplex (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- `quadCharComplex p` takes values in `{0, 1, -1}`. -/
theorem quadCharComplex_isQuadratic (p : ℕ) [Fact p.Prime] :
    (quadCharComplex p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)

/-- On nonzero elements of `ZMod p`, `quadCharComplex p` squares to `1`. -/
theorem quadCharComplex_sq (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    quadCharComplex p a * quadCharComplex p a = 1 := by
  rcases quadraticChar_isQuadratic (ZMod p) a with h | h | h
  · exact absurd (quadraticChar_eq_zero_iff.mp h) ha
  · simp [quadCharComplex, h]
  · simp [quadCharComplex, h]

/-- For an odd prime `p`, `quadCharComplex p` is nontrivial. -/
theorem quadCharComplex_ne_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    quadCharComplex p ≠ 1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hchar
  intro h
  have h1 := congrArg (fun χ : MulChar (ZMod p) ℂ => χ (a : ZMod p)) h
  simp only [quadCharComplex, MulChar.ringHomComp_apply, ha, eq_intCast, Int.cast_neg,
    Int.cast_one, MulChar.one_apply a.isUnit] at h1
  norm_num at h1

private lemma quadCharComplex_neg_one_three_mod_four {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    quadCharComplex p (-1) = -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  simp [quadCharComplex, quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_nat_three_mod_four hp4]

private lemma quadCharComplex_sum_zero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∑ a : ZMod p, quadCharComplex p a = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  simpa [quadCharComplex, ← Int.cast_sum] using
    congrArg (Int.cast (R := ℂ)) (quadraticChar_sum_zero hchar)

private lemma quadCharComplex_sum_sq {p : ℕ} [hp : Fact p.Prime] :
    ∑ c : ZMod p, quadCharComplex p c * quadCharComplex p c = (p : ℂ) - 1 := by
  have hs : ∀ c : ZMod p,
      quadCharComplex p c * quadCharComplex p c = if c = 0 then (0 : ℂ) else 1 := fun c => by
    by_cases hc : c = 0
    · subst hc; simp [MulChar.map_zero]
    · simp [hc, quadCharComplex_sq p hc]
  simp_rw [hs]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
    Nat.cast_sub hp.out.pos, Nat.cast_one]

private def sympForm {p : ℕ} (x y : Fin 2 → ZMod p) : ZMod p := x 0 * y 1 - x 1 * y 0

private noncomputable def quadPrincipalSpace (p : ℕ) [Fact p.Prime] :
    Submodule ℂ ((Fin 2 → ZMod p) → ℂ) where
  carrier := {f | ∀ c x, f (c • x) = quadCharComplex p c * f x}
  add_mem' {f g} hf hg c x := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hf hg ⊢; rw [hf, hg, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' r {f} hf c x := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hf ⊢; rw [hf]; ring

private lemma finrank_quadPrincipalSpace_le (p : ℕ) [Fact p.Prime] :
    Module.finrank ℂ (quadPrincipalSpace p) ≤ p + 1 := by
  let ev : quadPrincipalSpace p →ₗ[ℂ] (Option (ZMod p) → ℂ) :=
    { toFun f := Option.elim' (f.val ![0, 1]) (fun y => f.val ![1, y])
      map_add' _ _ := by ext o; cases o <;> rfl
      map_smul' _ _ := by ext o; cases o <;> rfl }
  have hev : Function.Injective ev := fun f g h => Subtype.ext <| funext fun x => by
    have h0 : f.val ![0, 1] = g.val ![0, 1] := congrFun h none
    have h1 : ∀ y, f.val ![1, y] = g.val ![1, y] := fun y => congrFun h (some y)
    by_cases hx : x 0 = 0
    · have hx' : x = x 1 • ![0, 1] := by ext i; fin_cases i <;> simp [hx]
      rw [hx', f.prop, g.prop, h0]
    · have hx' : x = x 0 • ![1, (x 0)⁻¹ * x 1] := by ext i; fin_cases i <;> simp [hx]
      rw [hx', f.prop, g.prop, h1]
  simpa [ZMod.card] using LinearMap.finrank_le_finrank_of_injective hev

private noncomputable def quadPrincipalRep (p : ℕ) [Fact p.Prime] :
    Representation ℂ (SL2ZMod p) (quadPrincipalSpace p) where
  toFun g :=
    { toFun f := ⟨fun x => f.val (g⁻¹.val.mulVec x), fun c x => by
        dsimp only; rw [Matrix.mulVec_smul]; exact f.prop c _⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by ext f x; simp [Matrix.mulVec_mulVec]

private lemma quadPrincipalRep_neg_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (f : quadPrincipalSpace p) : quadPrincipalRep p (-1) f = -f :=
  Subtype.ext <| funext fun x => by
    have hmv : ((-1 : SL2ZMod p)⁻¹.val).mulVec x = (-1 : ZMod p) • x := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    change f.val _ = -f.val x
    rw [hmv, f.prop, quadCharComplex_neg_one_three_mod_four hp4]; ring

private noncomputable def sympIntertwiner (p : ℕ) [Fact p.Prime] :
    quadPrincipalSpace p →ₗ[ℂ] quadPrincipalSpace p where
  toFun f := ⟨fun x => ∑ y, quadCharComplex p (sympForm x y) * f.val y, fun c x => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [show sympForm (c • x) y = c * sympForm x y by simp [sympForm]; ring, map_mul, mul_assoc]⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := Subtype.ext <| funext fun _ => by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private lemma sympIntertwiner_comm {p : ℕ} [Fact p.Prime] (g : SL2ZMod p)
    (f : quadPrincipalSpace p) :
    sympIntertwiner p (quadPrincipalRep p g f) = quadPrincipalRep p g (sympIntertwiner p f) :=
  Subtype.ext <| funext fun x => by
    let eg : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) :=
      { toFun := g.val.mulVec, invFun := g⁻¹.val.mulVec
        left_inv y := by
          rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; simp
        right_inv y := by
          rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; simp }
    refine (Fintype.sum_equiv eg _ _ fun y => ?_).symm
    have hω : sympForm (g⁻¹.val.mulVec x) y = sympForm x (g.val.mulVec y) := by
      simp [sympForm, Matrix.mulVec, dotProduct, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two]; ring
    dsimp only [eg, quadPrincipalRep, sympIntertwiner, Equiv.coe_fn_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hω, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; simp

private noncomputable def e0Vec (p : ℕ) [Fact p.Prime] : quadPrincipalSpace p :=
  ⟨fun y => if y 0 = 0 then quadCharComplex p (y 1) else 0, fun c y => by
    by_cases hc : c = 0
    · subst hc; simp [MulChar.map_zero]
    · by_cases hy : y 0 = 0 <;> simp [hc, hy, map_mul]⟩

private lemma sympIntertwiner_e0 {p : ℕ} [Fact p.Prime] (x : Fin 2 → ZMod p) :
    (sympIntertwiner p (e0Vec p)).val x = ((p : ℂ) - 1) * quadCharComplex p (x 0) := by
  calc (sympIntertwiner p (e0Vec p)).val x
      = ∑ q : ZMod p × ZMod p, quadCharComplex p (x 0 * q.snd - x 1 * q.fst) *
          (if q.fst = 0 then quadCharComplex p q.snd else 0) :=
        Fintype.sum_equiv (finTwoArrowEquiv _) _ _ (fun _ => rfl)
    _ = ∑ c : ZMod p, quadCharComplex p (x 0 * c) * quadCharComplex p c := by
        rw [Fintype.sum_prod_type]; simp
    _ = (∑ c : ZMod p, quadCharComplex p c * quadCharComplex p c) * quadCharComplex p (x 0) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by rw [map_mul]; ring
    _ = ((p : ℂ) - 1) * quadCharComplex p (x 0) := by rw [quadCharComplex_sum_sq]

private lemma sympIntertwiner_sq_e0 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    sympIntertwiner p (sympIntertwiner p (e0Vec p)) =
      (-(p : ℂ) * ((p : ℂ) - 1) ^ 2) • e0Vec p := Subtype.ext <| funext fun x => by
  have heq : (sympIntertwiner p (sympIntertwiner p (e0Vec p))).val x =
      ((p : ℂ) - 1) * ∑ y₀, quadCharComplex p y₀ *
        ∑ y₁, quadCharComplex p (x 0 * y₁ - x 1 * y₀) := by
    calc (sympIntertwiner p (sympIntertwiner p (e0Vec p))).val x
        = ∑ q : ZMod p × ZMod p, quadCharComplex p (x 0 * q.snd - x 1 * q.fst) *
            (((p : ℂ) - 1) * quadCharComplex p q.fst) :=
          Fintype.sum_equiv (finTwoArrowEquiv _) _ _ (fun y => by rw [sympIntertwiner_e0]; rfl)
      _ = ((p : ℂ) - 1) * ∑ y₀, quadCharComplex p y₀ *
            ∑ y₁, quadCharComplex p (x 0 * y₁ - x 1 * y₀) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [heq]; by_cases hx0 : x 0 = 0
  · simp only [hx0, zero_mul, zero_sub, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, e0Vec, ↓reduceIte]
    have h1 : ∀ y₀ : ZMod p, quadCharComplex p y₀ * ((p : ℂ) * quadCharComplex p (-(x 1 * y₀))) =
        (quadCharComplex p y₀ * quadCharComplex p y₀) *
          ((p : ℂ) * quadCharComplex p (-1) * quadCharComplex p (x 1)) := fun y₀ => by
      rw [show -(x 1 * y₀) = (-1) * x 1 * y₀ by ring, map_mul, map_mul]; ring
    simp_rw [h1, ← Finset.sum_mul, quadCharComplex_sum_sq,
      quadCharComplex_neg_one_three_mod_four hp4]; ring
  · have h0 : ∀ y₀, ∑ y₁, quadCharComplex p (x 0 * y₁ - x 1 * y₀) = 0 := fun y₀ => by
      let e : ZMod p ≃ ZMod p := (Equiv.mulLeft₀ (x 0) hx0).trans (Equiv.subRight (x 1 * y₀))
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans (quadCharComplex_sum_zero hp4)
    simp [h0, e0Vec, hx0]

private noncomputable def eigenspaceSubrep {p : ℕ} [Fact p.Prime] (c : ℂ) :
    Subrepresentation (quadPrincipalRep p) where
  toSubmodule := LinearMap.ker (sympIntertwiner p + c • LinearMap.id)
  apply_mem_toSubmodule g _ hf := by
    simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hf ⊢
    rw [sympIntertwiner_comm, ← map_smul, ← map_add, hf, map_zero]

private lemma sl2_eq_one_of_mulVec_zero {p : ℕ} [Fact p.Prime] {g : SL2ZMod p}
    (hzero : ∀ h : SL2ZMod p, ((h⁻¹ * g⁻¹ * h).val.mulVec ![0, 1]) 0 = 0)
    (hdiag1 : g.val 0 1 = 0 → g.val 0 0 = g.val 1 1 → g.val 1 1 ≠ -1) : g = 1 := by
  have h01 : g.val 0 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two] using hzero 1
  have h10 : g.val 1 0 = 0 := by
    let S : SL2ZMod p := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    have hS := hzero S
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv] at hS
    simpa [S, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.adjugate_fin_two] using hS
  have hdiag : g.val 0 0 = g.val 1 1 := by
    let U : SL2ZMod p := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    have hU := hzero U
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv] at hU
    have hU' : g.val 1 1 + -g.val 0 0 = 0 := by
      simpa [U, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.adjugate_fin_two, h01, h10] using hU
    linear_combination -hU'
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.prop
  rw [h01, h10, hdiag] at hdet
  have hd1 : g.val 1 1 = 1 := (sq_eq_one_iff.mp (by linear_combination hdet)).resolve_right
    (hdiag1 h01 hdiag)
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, hdiag, hd1]

private lemma add_smul_e0_mem_eigenspace {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {α : ℂ} (hαsq : α ^ 2 = -(p : ℂ) * ((p : ℂ) - 1) ^ 2) :
    sympIntertwiner p (e0Vec p) + α • e0Vec p ∈ (eigenspaceSubrep (p := p) (-α)).toSubmodule := by
  change sympIntertwiner p (sympIntertwiner p (e0Vec p) + α • e0Vec p) +
    (-α) • (sympIntertwiner p (e0Vec p) + α • e0Vec p) = 0
  rw [map_add, map_smul, sympIntertwiner_sq_e0 hp4, ← hαsq, sq, mul_smul, smul_add,
    neg_smul, neg_smul]
  abel

private lemma eigenspace_injective {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {α : ℂ} (hαsq : α ^ 2 = -(p : ℂ) * ((p : ℂ) - 1) ^ 2) (hαne : α ≠ 0) :
    Function.Injective (eigenspaceSubrep (p := p) (-α)).toRepresentation := by
  let vp : quadPrincipalSpace p := sympIntertwiner p (e0Vec p) + α • e0Vec p
  have hvp_mem : vp ∈ eigenspaceSubrep (p := p) (-α) := add_smul_e0_mem_eigenspace hp4 hαsq
  have hvp01 : vp.val ![0, 1] = α := by
    change (sympIntertwiner p (e0Vec p)).val ![0, 1] + α * (e0Vec p).val ![0, 1] = α
    rw [sympIntertwiner_e0]; simp [e0Vec, MulChar.map_zero]
  refine (injective_iff_map_eq_one _).mpr fun g hg => ?_
  have hfix : ∀ h : SL2ZMod p, vp.val ((h⁻¹ * g⁻¹ * h).val.mulVec ![0, 1]) = α := fun h => by
    have h1 := congrArg (fun φ : (eigenspaceSubrep (-α)).toSubmodule →ₗ[ℂ] _ =>
      (φ ⟨quadPrincipalRep p h vp, (eigenspaceSubrep (-α)).apply_mem_toSubmodule h hvp_mem⟩).val.val
        (h.val.mulVec ![0, 1])) hg
    rw [one_apply_eq_self] at h1
    dsimp only [Subrepresentation.toRepresentation, quadPrincipalRep, MonoidHom.coe_mk,
      OneHom.coe_mk, LinearMap.restrict_apply, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel] at h1
    simpa [hvp01] using h1
  refine sl2_eq_one_of_mulVec_zero (fun h => by
    by_contra hx0
    have hv := congrArg (· ^ 2) (hfix h)
    have hval : vp.val ((h⁻¹ * g⁻¹ * h).val.mulVec ![0, 1]) =
        ((p : ℂ) - 1) * quadCharComplex p (((h⁻¹ * g⁻¹ * h).val.mulVec ![0, 1]) 0) := by
      change (sympIntertwiner p (e0Vec p)).val _ + α * (e0Vec p).val _ = _
      rw [sympIntertwiner_e0]; simp only [e0Vec, hx0, ↓reduceIte, mul_zero, add_zero]
    rw [hval, mul_pow, sq (quadCharComplex p _), quadCharComplex_sq p hx0, mul_one, hαsq] at hv
    have hp1 : ((p : ℂ) - 1) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (sub_ne_zero.mpr (by exact_mod_cast (by omega : p ≠ 1)))
    have hp1' : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : p + 1 ≠ 0)
    exact mul_ne_zero hp1 hp1' (by linear_combination hv)) (fun h01 hdiag h => by
    have h1 := hfix 1
    have hgv : ((1⁻¹ * g⁻¹ * 1 : SL2ZMod p).val.mulVec ![0, 1]) = ![0, -1] := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.adjugate_fin_two, h01, hdiag, h]
    rw [hgv] at h1
    have hval : vp.val ![0, -1] = -α := by
      change (sympIntertwiner p (e0Vec p)).val ![0, -1] + α * (e0Vec p).val ![0, -1] = -α
      rw [sympIntertwiner_e0]
      simp [e0Vec, MulChar.map_zero, quadCharComplex_neg_one_three_mod_four hp4]
    rw [hval] at h1
    exact absurd ((mul_eq_zero.mp (show (2 : ℂ) * α = 0 by linear_combination -h1)).resolve_left
      two_ne_zero) hαne)

/-- For every prime `p ≡ 3 (mod 4)`, the quadratic principal series representation of `SL₂(𝔽_p)`
has dimension at most `p + 1`, satisfies `ρ (-1) = -id`, and splits into two disjoint nonzero
subrepresentations `Wp, Wm` such that `Wp` is faithful. -/
theorem exists_quadPrincipal_eigenspace_split (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
      (ρ : Representation ℂ (SL2ZMod p) V) (Wp Wm : Subrepresentation ρ),
      Module.finrank ℂ V ≤ p + 1 ∧
      (∀ v, ρ (-1) v = -v) ∧
      Wp.toSubmodule ≠ ⊥ ∧ Wm.toSubmodule ≠ ⊥ ∧
      Wp.toSubmodule ⊓ Wm.toSubmodule = ⊥ ∧
      Function.Injective Wp.toRepresentation := by
  obtain ⟨α, hαsq⟩ := IsAlgClosed.isSquare (-(p : ℂ) * ((p : ℂ) - 1) ^ 2)
  have hαsq' : α ^ 2 = -(p : ℂ) * ((p : ℂ) - 1) ^ 2 := by rw [sq, ← hαsq]
  have hαne : α ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hαsq'
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp1 : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : p ≠ 1))
    exact mul_ne_zero (neg_ne_zero.mpr hp0) (pow_ne_zero 2 hp1) hαsq'.symm
  let Wp := eigenspaceSubrep (p := p) (-α)
  let Wm := eigenspaceSubrep (p := p) α
  let vp : quadPrincipalSpace p := sympIntertwiner p (e0Vec p) + α • e0Vec p
  let vm : quadPrincipalSpace p := sympIntertwiner p (e0Vec p) - α • e0Vec p
  have hvp_mem : vp ∈ Wp.toSubmodule := add_smul_e0_mem_eigenspace hp4 hαsq'
  have hvm_mem : vm ∈ Wm.toSubmodule := by
    have hneg : (-α) ^ 2 = -(p : ℂ) * ((p : ℂ) - 1) ^ 2 := by rw [neg_sq, hαsq']
    have h := add_smul_e0_mem_eigenspace hp4 hneg
    have heq : sympIntertwiner p (e0Vec p) + (-α) • e0Vec p = vm :=
      Subtype.ext <| funext fun _ => by simp [vm]; ring
    rw [neg_neg, heq] at h; exact h
  refine ⟨quadPrincipalSpace p, inferInstance, inferInstance, inferInstance,
    quadPrincipalRep p, Wp, Wm, finrank_quadPrincipalSpace_le p,
    quadPrincipalRep_neg_one hp4, ?_, ?_, ?_, eigenspace_injective hp4 hαsq' hαne⟩
  · intro hbot; apply hαne
    have hvp0 : vp = 0 := by simpa [hbot] using hvp_mem
    have hvp01 : vp.val ![0, 1] = α := by
      change (sympIntertwiner p (e0Vec p)).val ![0, 1] + α * (e0Vec p).val ![0, 1] = α
      rw [sympIntertwiner_e0]; simp [e0Vec, MulChar.map_zero]
    rw [← hvp01, hvp0]; rfl
  · intro hbot; apply hαne; refine neg_eq_zero.mp ?_
    have hvm0 : vm = 0 := by simpa [hbot] using hvm_mem
    have hvm01 : vm.val ![0, 1] = -α := by
      change (sympIntertwiner p (e0Vec p)).val ![0, 1] - α * (e0Vec p).val ![0, 1] = -α
      rw [sympIntertwiner_e0]; simp [e0Vec, MulChar.map_zero]
    rw [← hvm01, hvm0]; rfl
  · refine eq_bot_iff.mpr fun f ⟨hp', hm'⟩ => ?_
    have hp2 : sympIntertwiner p f = α • f := by
      have hsub : sympIntertwiner p f + -(α • f) = 0 := by
        simpa [Wp, eigenspaceSubrep, neg_smul] using hp'
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hsub)
    have hm2 : sympIntertwiner p f = -(α • f) := eq_neg_of_add_eq_zero_left hm'
    have h2 : (2 * α) • f = 0 := by
      rw [mul_smul, two_smul, ← neg_add_cancel (α • f), ← hm2, hp2]
    exact (smul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hαne)

end Cslib.GroupTheory
