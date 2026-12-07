/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Symmetric subspace of a tensor power

This module develops the symmetric subspace `Sym^k(ℂ^ι) ⊆ (ℂ^ι)^{⊗ k}` on basis tuples
`Fin k → ι` ([Watrous2018]), providing the permutation unitaries `permMatrix π`, the orthogonal
symmetric projector `symProj k ι`, permutation-invariance and Bose-symmetry predicates, the
canonical orthonormal isometry `symIsometry k ι` indexed by `Sym ι k` (whose cardinality
`Nat.choose (Fintype.card ι + k - 1) k` is `Sym.card_sym_eq_choose`), and the `k`-copy
tensor-power pure state `tensorPowerState k ψ` with its isometric compression into `Sym ι k`.

## Main definitions

* `Cslib.Quantum.permMatrix`: unitary permutation matrix `(permMatrix π) u v = δ_{u ∘ π, v}`.
* `Cslib.Quantum.symProj`: orthogonal projector `(k!)⁻¹ ∑_{π ∈ S_k} permMatrix π` onto `Sym^k`.
* `Cslib.Quantum.IsPermInvariant`: `S_k`-conjugation invariance `P_π ρ P_πᴴ = ρ`.
* `Cslib.Quantum.IsBoseSymmetric`: left-invariance `P_π ρ = ρ` (support inside `Sym^k`).
* `Cslib.Quantum.tupleToSym`, `Cslib.Quantum.symFiber`: canonical quotient `(Fin k → ι) → Sym ι k`
  and its fibers.
* `Cslib.Quantum.symIsometry`: orthonormal isometry `Sym ι k → (Fin k → ι)` with range `Sym^k`.
* `Cslib.Quantum.tensorPowerState`: the `k`-fold tensor-power pure state `ψ^{⊗ k}`.

## Main results

* `Cslib.Quantum.permMatrix_mul`, `Cslib.Quantum.permMatrix_mem_unitaryGroup`: `permMatrix` is a
  unitary representation of `Equiv.Perm (Fin k)`.
* `Cslib.Quantum.symProj_idem`, `Cslib.Quantum.symProj_posSemidef`: `symProj` is an orthogonal
  projector.
* `Cslib.Quantum.isBoseSymmetric_iff_symProj_mul`: equivalence of Bose symmetry and
  `symProj * ρ = ρ`.
* `Cslib.Quantum.symIsometry_conjTranspose_mul`, `Cslib.Quantum.symIsometry_mul_conjTranspose`:
  `symIsometry` is an isometry onto `Sym^k` (`Vᴴ V = 1`, `V Vᴴ = symProj`).
* `Cslib.Quantum.isBoseSymmetric_pureState_tensorPowerState`: `|ψ^{⊗ k}⟩⟨ψ^{⊗ k}|` is Bose-symmetric
  and compresses isometrically onto `Sym ι k`.

## References

* [Watrous2018]
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped BigOperators ComplexOrder

variable {ι : Type*}

/-! ### Permutation unitaries on `(Fin k → ι)` -/

section PermMatrix

variable {k : ℕ}

private def tuplePerm (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k → ι) :=
  Equiv.arrowCongr π⁻¹ (Equiv.refl ι)

private theorem tuplePerm_apply (π : Equiv.Perm (Fin k)) (u : Fin k → ι) :
    tuplePerm π u = u ∘ π :=
  rfl

private theorem tuplePerm_one : tuplePerm (ι := ι) (1 : Equiv.Perm (Fin k)) = 1 := by
  ext u j
  rfl

private theorem tuplePerm_mul (π₁ π₂ : Equiv.Perm (Fin k)) :
    tuplePerm (ι := ι) (π₁ * π₂) = tuplePerm π₂ * tuplePerm π₁ := by
  ext u j
  rfl

private theorem tuplePerm_inv (π : Equiv.Perm (Fin k)) :
    (tuplePerm (ι := ι) π)⁻¹ = tuplePerm π⁻¹ := by
  ext u j
  rfl

variable [DecidableEq ι]

/-- Unitary permutation matrix acting on `(Fin k → ι)` by `(permMatrix π *ᵥ ψ) u = ψ (u ∘ π)`. -/
def permMatrix (π : Equiv.Perm (Fin k)) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  fun u v => if u ∘ π = v then 1 else 0

@[simp] theorem permMatrix_apply (π : Equiv.Perm (Fin k)) (u v : Fin k → ι) :
    permMatrix π u v = if u ∘ π = v then 1 else 0 := by
  rfl

private theorem permMatrix_eq_tuplePerm (π : Equiv.Perm (Fin k)) :
    (permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ) = (tuplePerm π).permMatrix ℂ := by
  ext u v
  simp only [permMatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, tuplePerm_apply, eq_comm]

@[simp] theorem permMatrix_one :
    (permMatrix (1 : Equiv.Perm (Fin k)) : Matrix (Fin k → ι) (Fin k → ι) ℂ) = 1 := by
  rw [permMatrix_eq_tuplePerm, tuplePerm_one, Matrix.permMatrix_one]

theorem permMatrix_mul [Fintype ι] (π₁ π₂ : Equiv.Perm (Fin k)) :
    (permMatrix (π₁ * π₂) : Matrix (Fin k → ι) (Fin k → ι) ℂ) =
      permMatrix π₁ * permMatrix π₂ := by
  rw [permMatrix_eq_tuplePerm, permMatrix_eq_tuplePerm, permMatrix_eq_tuplePerm, tuplePerm_mul,
    Matrix.permMatrix_mul]

theorem permMatrix_conjTranspose (π : Equiv.Perm (Fin k)) :
    (permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ)ᴴ = permMatrix π⁻¹ := by
  rw [permMatrix_eq_tuplePerm, permMatrix_eq_tuplePerm, Matrix.conjTranspose_permMatrix,
    tuplePerm_inv]

theorem permMatrix_mul_conjTranspose [Fintype ι] (π : Equiv.Perm (Fin k)) :
    (permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ) * (permMatrix π)ᴴ = 1 := by
  rw [permMatrix_conjTranspose, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem permMatrix_conjTranspose_mul [Fintype ι] (π : Equiv.Perm (Fin k)) :
    (permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ)ᴴ * permMatrix π = 1 := by
  rw [permMatrix_conjTranspose, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

theorem permMatrix_mem_unitaryGroup [Fintype ι] (π : Equiv.Perm (Fin k)) :
    (permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ) ∈ Matrix.unitaryGroup (Fin k → ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  exact permMatrix_mul_conjTranspose π

/-- Left multiplication by `permMatrix π` permutes rows by `u ↦ u ∘ π`. -/
theorem permMatrix_mul_apply [Fintype ι] {α : Type*} (π : Equiv.Perm (Fin k))
    (M : Matrix (Fin k → ι) α ℂ) (u : Fin k → ι) (a : α) :
    ((permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ) * M) u a = M (u ∘ π) a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (u ∘ π)
    (fun v _ hv => by simp only [permMatrix_apply, Ne.symm hv, ↓reduceIte, zero_mul])
    (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [permMatrix_apply, ↓reduceIte, one_mul]

theorem permMatrix_mulVec [Fintype ι] (π : Equiv.Perm (Fin k)) (ψ : (Fin k → ι) → ℂ)
    (u : Fin k → ι) :
    (permMatrix π *ᵥ ψ) u = ψ (u ∘ π) := by
  rw [permMatrix_eq_tuplePerm, Matrix.permMatrix_mulVec]
  rfl

end PermMatrix

/-! ### Orthogonal symmetric projector and Bose symmetry -/

section SymProj

variable [DecidableEq ι]

/-- The orthogonal projector `Π_sym^{(k)} = (k!)⁻¹ ∑_{π ∈ S_k} P_π` onto `Sym^k(ℂ^ι)`. -/
noncomputable def symProj (k : ℕ) (ι : Type*) [DecidableEq ι] :
    Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  ((Nat.factorial k : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin k), permMatrix π

theorem symProj_apply (k : ℕ) (u v : Fin k → ι) :
    symProj k ι u v =
      ((Nat.factorial k : ℂ)⁻¹) *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin k) => u ∘ π = v)).card : ℂ) := by
  simp only [symProj, Matrix.smul_apply, Matrix.sum_apply, permMatrix_apply, smul_eq_mul,
    Finset.sum_boole]

theorem symProj_conjTranspose (k : ℕ) : (symProj k ι)ᴴ = symProj k ι := by
  simp only [symProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, permMatrix_conjTranspose]
  congr 1
  · simp only [star_inv₀, Complex.star_def, Complex.conj_natCast]
  · exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ (fun _ => rfl)

theorem permMatrix_mul_symProj [Fintype ι] (k : ℕ) (π : Equiv.Perm (Fin k)) :
    (permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ) * symProj k ι = symProj k ι := by
  simp only [symProj, Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  simp_rw [← permMatrix_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ (fun _ => rfl)

theorem symProj_mul_permMatrix [Fintype ι] (k : ℕ) (π : Equiv.Perm (Fin k)) :
    symProj k ι * (permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ) = symProj k ι := by
  simp only [symProj, Matrix.smul_mul, Matrix.sum_mul]
  congr 1
  simp_rw [← permMatrix_mul]
  exact Fintype.sum_equiv (Equiv.mulRight π) _ _ (fun _ => rfl)

theorem symProj_idem [Fintype ι] (k : ℕ) : symProj k ι * symProj k ι = symProj k ι := by
  have hfact : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc symProj k ι * symProj k ι
      = ((Nat.factorial k : ℂ)⁻¹) •
          ∑ π : Equiv.Perm (Fin k), permMatrix π * symProj k ι := by
          simp only [symProj, Matrix.smul_mul, Matrix.sum_mul]
    _ = ((Nat.factorial k : ℂ)⁻¹) •
          ∑ _π : Equiv.Perm (Fin k), symProj k ι := by
          congr 1
          exact Finset.sum_congr rfl fun π _ => permMatrix_mul_symProj k π
    _ = ((Nat.factorial k : ℂ)⁻¹) • ((Nat.factorial k : ℂ) • symProj k ι) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            Nat.cast_smul_eq_nsmul]
    _ = symProj k ι := by
          rw [smul_smul, inv_mul_cancel₀ hfact, one_smul]

theorem symProj_posSemidef [Finite ι] (k : ℕ) : (symProj k ι).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have h := Matrix.posSemidef_conjTranspose_mul_self (symProj k ι)
  rwa [symProj_conjTranspose, symProj_idem] at h

/-- Permutation invariance `P_π ρ P_πᴴ = ρ` for all `π ∈ S_k`. -/
@[expose] def IsPermInvariant [Fintype ι] (k : ℕ) (ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ) : Prop :=
  ∀ π : Equiv.Perm (Fin k), permMatrix π * ρ * (permMatrix π)ᴴ = ρ

/-- Bose symmetry `P_π ρ = ρ` for all `π ∈ S_k` (left-invariance; for Hermitian matrices this
means `ρ` is supported on the symmetric subspace `Sym^k(ℂ^ι)`). -/
@[expose] def IsBoseSymmetric [Fintype ι] (k : ℕ) (ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ) : Prop :=
  ∀ π : Equiv.Perm (Fin k), permMatrix π * ρ = ρ

theorem isBoseSymmetric_iff_symProj_mul [Fintype ι] {k : ℕ}
    {ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ} :
    IsBoseSymmetric k ρ ↔ symProj k ι * ρ = ρ := by
  constructor
  · intro h
    have hfact : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [symProj, Matrix.smul_mul, Matrix.sum_mul]
    rw [Finset.sum_congr rfl fun π _ => h π, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hfact, one_smul]
  · intro h π
    rw [← h, ← Matrix.mul_assoc, permMatrix_mul_symProj]

theorem IsBoseSymmetric.mul_permMatrix [Fintype ι] {k : ℕ}
    {ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ}
    (hH : ρ.IsHermitian) (h : IsBoseSymmetric k ρ) (π : Equiv.Perm (Fin k)) :
    ρ * permMatrix π = ρ := by
  have h1 := congrArg Matrix.conjTranspose (h π⁻¹)
  rw [Matrix.conjTranspose_mul, permMatrix_conjTranspose, inv_inv, hH.eq] at h1
  exact h1

theorem IsBoseSymmetric.mul_symProj [Fintype ι] {k : ℕ}
    {ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ}
    (hH : ρ.IsHermitian) (h : IsBoseSymmetric k ρ) :
    ρ * symProj k ι = ρ := by
  have h1 := congrArg Matrix.conjTranspose (isBoseSymmetric_iff_symProj_mul.mp h)
  rw [Matrix.conjTranspose_mul, symProj_conjTranspose, hH.eq] at h1
  exact h1

theorem IsBoseSymmetric.isPermInvariant [Fintype ι] {k : ℕ}
    {ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ}
    (hH : ρ.IsHermitian) (h : IsBoseSymmetric k ρ) :
    IsPermInvariant k ρ := by
  intro π
  rw [h π, permMatrix_conjTranspose, h.mul_permMatrix hH π⁻¹]

end SymProj

/-! ### Orthonormal basis and isometry for `Sym^k(ℂ^ι)` -/

section SymIsometry

/-- Map a `k`-tuple `u : Fin k → ι` to its unordered `k`-multiset in `Sym ι k`. -/
@[expose] def tupleToSym {k : ℕ} (u : Fin k → ι) : Sym ι k :=
  ⟨Finset.univ.val.map u, by simp only [Multiset.card_map, Finset.card_val, Finset.card_fin]⟩

private theorem count_tupleToSym [DecidableEq ι] {k : ℕ} (u : Fin k → ι) (a : ι) :
    Multiset.count a (tupleToSym u : Multiset ι) = (Finset.univ.filter fun j => u j = a).card := by
  change Multiset.count a (Finset.univ.val.map u) = _
  rw [Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val]
  congr 1
  ext j
  simp only [eq_comm]

theorem tupleToSym_comp_perm {k : ℕ} (u : Fin k → ι) (π : Equiv.Perm (Fin k)) :
    tupleToSym (u ∘ π) = tupleToSym u := by
  classical
  apply Sym.coe_injective
  apply Multiset.ext.mpr
  intro a
  rw [count_tupleToSym, count_tupleToSym]
  refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact π.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨π.symm j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply, Equiv.apply_symm_apply, hj], Equiv.apply_symm_apply π j⟩

private theorem exists_perm_of_tupleToSym_eq {k : ℕ} {u v : Fin k → ι}
    (h : tupleToSym u = tupleToSym v) :
    ∃ π : Equiv.Perm (Fin k), u ∘ π = v := by
  classical
  have hcard : ∀ a : ι,
      Fintype.card {j : Fin k // v j = a} = Fintype.card {j : Fin k // u j = a} := by
    intro a
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 := count_tupleToSym v a
    have h2 := count_tupleToSym u a
    rw [← h1, ← h2, h]
  let eFiber (a : ι) : {j : Fin k // v j = a} ≃ {j : Fin k // u j = a} :=
    Fintype.equivOfCardEq (hcard a)
  let π : Equiv.Perm (Fin k) :=
    (Equiv.sigmaFiberEquiv v).symm.trans ((Equiv.sigmaCongrRight eFiber).trans
      (Equiv.sigmaFiberEquiv u))
  refine ⟨π, ?_⟩
  funext j
  change u (eFiber (v j) ⟨j, rfl⟩).val = v j
  exact (eFiber (v j) ⟨j, rfl⟩).property

theorem tupleToSym_eq_iff_exists_perm {k : ℕ} (u v : Fin k → ι) :
    tupleToSym u = tupleToSym v ↔ ∃ π : Equiv.Perm (Fin k), u ∘ π = v :=
  ⟨exists_perm_of_tupleToSym_eq, fun ⟨π, hπ⟩ => by rw [← hπ, tupleToSym_comp_perm]⟩

variable [Fintype ι] [DecidableEq ι]

/-- The fiber of `k`-tuples with underlying unordered multiset `s : Sym ι k`. -/
def symFiber {k : ℕ} (s : Sym ι k) : Finset (Fin k → ι) :=
  Finset.univ.filter (fun u => tupleToSym u = s)

theorem mem_symFiber {k : ℕ} {s : Sym ι k} {u : Fin k → ι} :
    u ∈ symFiber s ↔ tupleToSym u = s := by
  simp only [symFiber, Finset.mem_filter, Finset.mem_univ, true_and]

theorem symFiber_nonempty {k : ℕ} (s : Sym ι k) : (symFiber s).Nonempty := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep (s : Multiset ι)
  have hl' : Multiset.ofList l = (s : Multiset ι) := hl
  have hlen : l.length = k := by
    rw [← Multiset.coe_card, hl']
    exact s.prop
  refine ⟨fun i => l.get (i.cast hlen.symm), mem_symFiber.mpr ?_⟩
  apply Subtype.ext
  change Finset.univ.val.map (fun i : Fin k => l.get (i.cast hlen.symm)) = (s : Multiset ι)
  rw [← hl']
  have hfin : (Finset.univ : Finset (Fin k)).val = Multiset.ofList (List.finRange k) := rfl
  rw [hfin, Multiset.map_coe]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, hlen]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, List.get_eq_getElem, Fin.val_cast]

private theorem symFiber_card_pos {k : ℕ} (s : Sym ι k) : 0 < (symFiber s).card :=
  Finset.card_pos.mpr (symFiber_nonempty s)

private theorem inv_sqrt_symFiber_card_mul_self {k : ℕ} (s : Sym ι k) :
    ((Real.sqrt ((symFiber s).card : ℝ) : ℂ))⁻¹ *
      ((Real.sqrt ((symFiber s).card : ℝ) : ℂ))⁻¹ = (((symFiber s).card : ℂ))⁻¹ := by
  have hpos : (0 : ℝ) < ((symFiber s).card : ℝ) := Nat.cast_pos.mpr (symFiber_card_pos s)
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, Complex.ofReal_natCast]

/-- Orbit–stabilizer identity on a fiber `symFiber (tupleToSym u)`:
`|{π ∈ S_k | u ∘ π = v}| * |symFiber (tupleToSym u)| = k!` when `tupleToSym u = tupleToSym v`. -/
private theorem card_perm_comp_eq_mul_symFiber {k : ℕ} {u v : Fin k → ι}
    (h : tupleToSym u = tupleToSym v) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => u ∘ π = v)).card *
        (symFiber (tupleToSym u)).card = Nat.factorial k := by
  have hfiber_eq : ∀ w ∈ symFiber (tupleToSym u),
      (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => u ∘ π = w)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => u ∘ π = v)).card := by
    intro w hw
    have hwv : tupleToSym w = tupleToSym v := (mem_symFiber.mp hw).trans h
    obtain ⟨σ, hσ⟩ := exists_perm_of_tupleToSym_eq hwv
    refine Finset.card_bij (fun π _ => π * σ) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      funext j
      change u (π (σ j)) = v j
      exact (congrFun hπ (σ j)).trans (congrFun hσ j)
    · intro π₁ _ π₂ _ heq
      exact mul_right_cancel heq
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨τ * σ⁻¹, ?_, by simp only [mul_assoc, inv_mul_cancel, mul_one]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext j
      change u (τ (σ⁻¹ j)) = w j
      have h1 : u (τ (σ⁻¹ j)) = v (σ⁻¹ j) := congrFun hτ (σ⁻¹ j)
      have h2 : w (σ (σ⁻¹ j)) = v (σ⁻¹ j) := congrFun hσ (σ⁻¹ j)
      have h3 : σ (σ⁻¹ j) = j := Equiv.apply_symm_apply σ j
      rw [h3] at h2
      exact h1.trans h2.symm
  have hpart : ∑ w ∈ symFiber (tupleToSym u),
      (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => u ∘ π = w)).card =
      Fintype.card (Equiv.Perm (Fin k)) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_symFiber]
      exact ⟨fun _ => trivial, fun _ => ⟨u ∘ π, tupleToSym_comp_perm u π, rfl⟩⟩
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [Finset.sum_congr rfl hfiber_eq, Finset.sum_const, smul_eq_mul, mul_comm,
    Fintype.card_perm, Fintype.card_fin] at hpart
  exact hpart

/-- Canonical orthonormal isometry `V : ℂ^{Sym ι k} → ℂ^{Fin k → ι}` onto `Sym^k(ℂ^ι)`,
mapping each multiset `s` to the normalized Dicke state
`|symFiber s|^{-1/2} ∑_{u ∈ symFiber s} |u⟩`. -/
noncomputable def symIsometry (k : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (Fin k → ι) (Sym ι k) ℂ :=
  fun u s => if tupleToSym u = s then ((Real.sqrt ((symFiber s).card : ℝ) : ℂ))⁻¹ else 0

@[simp] theorem symIsometry_apply (k : ℕ) (u : Fin k → ι) (s : Sym ι k) :
    symIsometry k ι u s =
      if tupleToSym u = s then ((Real.sqrt ((symFiber s).card : ℝ) : ℂ))⁻¹ else 0 := by
  rfl

/-- `symIsometry` is an isometry: `Vᴴ V = 1`. -/
theorem symIsometry_conjTranspose_mul (k : ℕ) :
    (symIsometry k ι)ᴴ * symIsometry k ι = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, symIsometry_apply, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    have hsum : ∑ u : Fin k → ι,
        star (if tupleToSym u = s then ((Real.sqrt ((symFiber s).card : ℝ) : ℂ))⁻¹ else 0) *
          (if tupleToSym u = s then ((Real.sqrt ((symFiber s).card : ℝ) : ℂ))⁻¹ else 0) =
        ∑ _u ∈ symFiber s, (((symFiber s).card : ℂ))⁻¹ := by
      conv_rhs => rw [symFiber, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : tupleToSym u = s
      · simp only [hu, ↓reduceIte, star_inv₀, Complex.star_def, Complex.conj_ofReal,
          inv_sqrt_symFiber_card_mul_self]
        rfl
      · simp only [hu, ↓reduceIte, star_zero, zero_mul]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    simp only [↓reduceIte]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (symFiber_card_pos s).ne')
  · simp only [hst, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : tupleToSym u = s
    · simp only [hu, hst, ↓reduceIte, mul_zero]
    · simp only [hu, ↓reduceIte, star_zero, zero_mul]

/-- The range projector of `symIsometry` is `symProj`: `V Vᴴ = Π_sym^{(k)}`. -/
theorem symIsometry_mul_conjTranspose (k : ℕ) :
    symIsometry k ι * (symIsometry k ι)ᴴ = symProj k ι := by
  ext u v
  rw [Matrix.mul_apply, symProj_apply]
  simp only [Matrix.conjTranspose_apply, symIsometry_apply]
  rw [Finset.sum_eq_single (tupleToSym u)]
  · by_cases huv : tupleToSym u = tupleToSym v
    · simp only [↓reduceIte, huv.symm, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [inv_sqrt_symFiber_card_mul_self]
      have horbC : ((Finset.univ.filter (fun π : Equiv.Perm (Fin k) => u ∘ π = v)).card : ℂ) *
          ((symFiber (tupleToSym u)).card : ℂ) = (Nat.factorial k : ℂ) := by
        exact_mod_cast card_perm_comp_eq_mul_symFiber huv
      have hfact : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [inv_eq_iff_eq_inv, mul_inv, inv_inv]
      have hcnt : ((Finset.univ.filter
          (fun π : Equiv.Perm (Fin k) => u ∘ π = v)).card : ℂ) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at horbC
        exact hfact horbC.symm
      rw [← horbC, mul_comm (_ * _), ← mul_assoc, inv_mul_cancel₀ hcnt, one_mul]
    · have hne : ¬ tupleToSym v = tupleToSym u := fun h => huv h.symm
      simp only [↓reduceIte, hne, star_zero, mul_zero]
      have hfilt : Finset.univ.filter (fun π : Equiv.Perm (Fin k) => u ∘ π = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro π _ hπ
        exact huv ((tupleToSym_eq_iff_exists_perm u v).mpr ⟨π, hπ⟩)
      rw [hfilt, Finset.card_empty, Nat.cast_zero, mul_zero]
  · intro s _ hs
    simp only [Ne.symm hs, ↓reduceIte, zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem permMatrix_mul_symIsometry (k : ℕ) (π : Equiv.Perm (Fin k)) :
    permMatrix π * symIsometry k ι = symIsometry k ι := by
  ext u s
  rw [permMatrix_mul_apply]
  simp only [symIsometry_apply, tupleToSym_comp_perm]

end SymIsometry

/-! ### `k`-copy tensor-power pure states and symmetric compression -/

section TensorPowerState

/-- The `k`-fold tensor-power pure state `ψ^{⊗ k} ∈ ℂ^{Fin k → ι}` with amplitudes
`(ψ^{⊗ k}) u = ∏ j, ψ (u j)`. -/
noncomputable def tensorPowerState (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin k → ι) :=
  WithLp.toLp 2 fun u => ∏ j : Fin k, ψ.ofLp (u j)

@[simp] theorem tensorPowerState_apply (k : ℕ) (ψ : EuclideanSpace ℂ ι) (u : Fin k → ι) :
    (tensorPowerState k ψ).ofLp u = ∏ j : Fin k, ψ.ofLp (u j) := by
  rfl

theorem norm_tensorPowerState [Fintype ι] (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    ‖tensorPowerState k ψ‖ = ‖ψ‖ ^ k := by
  have hsq : ‖tensorPowerState k ψ‖ ^ 2 = (‖ψ‖ ^ k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← pow_mul, mul_comm k 2, pow_mul, EuclideanSpace.norm_sq_eq]
    simp only [tensorPowerState_apply, norm_prod]
    rw [Fintype.sum_pow (fun i : ι => ‖ψ.ofLp i‖ ^ 2) k]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.prod_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) k)).mp hsq

theorem isDensityMatrix_pureState_tensorPowerState [Fintype ι] {k : ℕ} {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix (pureState (tensorPowerState k ψ)) :=
  isDensityMatrix_pureState (by rw [norm_tensorPowerState, hψ, one_pow])

theorem permMatrix_mulVec_tensorPowerState [Fintype ι] [DecidableEq ι] (k : ℕ)
    (π : Equiv.Perm (Fin k)) (ψ : EuclideanSpace ℂ ι) :
    permMatrix π *ᵥ (tensorPowerState k ψ).ofLp = (tensorPowerState k ψ).ofLp := by
  funext u
  rw [permMatrix_mulVec]
  simp only [tensorPowerState_apply, Function.comp_apply]
  exact Fintype.prod_equiv π _ _ (fun _ => rfl)

theorem isBoseSymmetric_pureState_tensorPowerState [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ψ : EuclideanSpace ℂ ι) :
    IsBoseSymmetric k (pureState (tensorPowerState k ψ)) := by
  intro π
  ext u v
  rw [permMatrix_mul_apply, pureState_apply, pureState_apply,
    ← permMatrix_mulVec π (tensorPowerState k ψ).ofLp u,
    permMatrix_mulVec_tensorPowerState]

/-- Compressing `|ψ^{⊗ k}⟩⟨ψ^{⊗ k}|` via `symIsometry` produces a density matrix on `Sym ι k`. -/
theorem isDensityMatrix_symCompress_tensorPowerState [Fintype ι] [DecidableEq ι] {k : ℕ}
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix
      ((symIsometry k ι)ᴴ * pureState (tensorPowerState k ψ) * symIsometry k ι) := by
  have hdm := isDensityMatrix_pureState_tensorPowerState (k := k) hψ
  have hbose := isBoseSymmetric_pureState_tensorPowerState k ψ
  refine ⟨?_, ?_⟩
  · have hpsd := hdm.posSemidef.mul_mul_conjTranspose_same (symIsometry k ι)ᴴ
    simpa only [Matrix.conjTranspose_conjTranspose] using hpsd
  · rw [Matrix.trace_mul_cycle, symIsometry_mul_conjTranspose,
      isBoseSymmetric_iff_symProj_mul.mp hbose, hdm.trace_eq_one]

/-- Lifting the `Sym ι k`-compressed density matrix back by `symIsometry` recovers
`|ψ^{⊗ k}⟩⟨ψ^{⊗ k}|` identically. -/
theorem symIsometry_conj_symCompress_tensorPowerState [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ψ : EuclideanSpace ℂ ι) :
    symIsometry k ι *
      ((symIsometry k ι)ᴴ * pureState (tensorPowerState k ψ) * symIsometry k ι) *
      (symIsometry k ι)ᴴ =
      pureState (tensorPowerState k ψ) := by
  have hbose := isBoseSymmetric_pureState_tensorPowerState k ψ
  have hH : (pureState (tensorPowerState k ψ)).IsHermitian :=
    (posSemidef_pureState _).isHermitian
  calc symIsometry k ι *
        ((symIsometry k ι)ᴴ * pureState (tensorPowerState k ψ) * symIsometry k ι) *
        (symIsometry k ι)ᴴ
      = (symIsometry k ι * (symIsometry k ι)ᴴ) * pureState (tensorPowerState k ψ) *
          (symIsometry k ι * (symIsometry k ι)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = symProj k ι * pureState (tensorPowerState k ψ) * symProj k ι := by
          rw [symIsometry_mul_conjTranspose]
    _ = pureState (tensorPowerState k ψ) := by
          rw [isBoseSymmetric_iff_symProj_mul.mp hbose, hbose.mul_symProj hH]

end TensorPowerState

end Cslib.Quantum
