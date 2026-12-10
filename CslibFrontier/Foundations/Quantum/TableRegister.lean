/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# A device next to a table of registers

The space `ℂ^{D × Table W}` of a device `D` next to one register `W x` per address `x : X`: its
basis states are pairs `(d, T)` of a device basis state and a *table* `T : (x : X) → W x`, which
holds the basis state of every register. The register types are arbitrary, so the same space serves
a purified random oracle (`W x` the values at `x`) and a compressed one (`W x = Option (V x)`).

Four kinds of operators act on it, all matrices:

* `onDevice G = G ⊗ 1`, an operator on the device alone;
* `onRegister x M`, an operator `M` on the register `x` alone, the identity elsewhere;
* `ctrl K = ∑ T, K T ⊗ |T⟩⟨T|`, a device operator controlled by the whole table, which is Mathlib's
  `Matrix.blockDiagonal K`; on the slice `φ(·, T)` of a vector at the table `T` it acts as `K T`
  (`slice_ctrl`);
* `valueProj x v`, the projector onto the tables with `T x = v`.

The facts proved are their products and adjoints, and when they commute: operators on different
registers commute (`onRegister_commute`), an operator on a register commutes with the device
(`onRegister_commute_onDevice`), and a controlled operator commutes with an operator on the register
`y` when it does not look at `y` (`ctrl_commute_onRegister`).

Matrices act on vectors through `Matrix.toEuclideanLin`. The two facts about that action which the
purified and the compressed oracle both use, for products and for commuting matrices, are stated
here once, in the namespace `Cslib.Quantum`.

## Main definitions

* `Cslib.Quantum.TableRegister.Table`: the tables `(x : X) → W x`.
* `Cslib.Quantum.TableRegister.tableOp`: an operator on one register, on the tables alone.
* `Cslib.Quantum.TableRegister.onDevice`, `Cslib.Quantum.TableRegister.onRegister`,
  `Cslib.Quantum.TableRegister.ctrl`, `Cslib.Quantum.TableRegister.valueProj`: the operators above.
* `Cslib.Quantum.TableRegister.slice`: the slice `φ(·, T)` of a vector at a table.

## Main results

* `Cslib.Quantum.toEuclideanLin_mul_apply`, `Cslib.Quantum.toEuclideanLin_comm_apply`: apply
  a product of square matrices to a vector and exchange the factors when they commute.
* `Cslib.Quantum.TableRegister.onDevice_eq_ctrl`: an operator on the device is controlled by the
  table in the trivial way (Mathlib's `Matrix.kronecker_one`).
* `Cslib.Quantum.TableRegister.onRegister_mulVec`: `(onRegister x M φ)(d, T) =
  ∑ v, M (T x) v · φ(d, T[x ↦ v])`.
* `Cslib.Quantum.TableRegister.slice_ctrl`: the slice formula `(ctrl K φ)(·, T) = K T φ(·, T)`.
* `Cslib.Quantum.TableRegister.onRegister_commute`,
  `Cslib.Quantum.TableRegister.onRegister_commute_onDevice`,
  `Cslib.Quantum.TableRegister.ctrl_commute_onRegister`: the commutation relations.
* `Cslib.Quantum.TableRegister.sum_valueProj`, `Cslib.Quantum.TableRegister.valueProj_mul_self`,
  `Cslib.Quantum.TableRegister.valueProj_mul_of_ne`: the value projectors of one register form a
  projective measurement.
* `Cslib.Quantum.TableRegister.norm_sq_eq_sum_slice`: the squared norm is the sum over the slices.
-/

@[expose] public section

namespace Cslib.Quantum

/-! ### Matrices applied to vectors -/

section Apply

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A product of matrices acts on a vector factor by factor. -/
theorem toEuclideanLin_mul_apply (A B : Matrix ι ι ℂ) (φ : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin φ = A.toEuclideanLin (B.toEuclideanLin φ) := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Commuting matrices can be applied to a vector in either order. -/
theorem toEuclideanLin_comm_apply {A B : Matrix ι ι ℂ} (h : Commute A B)
    (φ : EuclideanSpace ℂ ι) :
    A.toEuclideanLin (B.toEuclideanLin φ) = B.toEuclideanLin (A.toEuclideanLin φ) := by
  rw [← toEuclideanLin_mul_apply, h.eq, toEuclideanLin_mul_apply]

end Apply

namespace TableRegister

open Matrix Finset Function
open scoped Kronecker

variable {X : Type*} {W : X → Type*} {D : Type*}

/-- The **tables**: one basis state `T x` of the register `W x` for every address `x`. -/
abbrev Table (W : X → Type*) : Type _ := (x : X) → W x

/-! ### Operators on one register -/

section Tables

variable [Fintype X] [DecidableEq X] [∀ x, DecidableEq (W x)]

omit [Fintype X] [∀ x, DecidableEq (W x)] in
/-- `T[x ↦ T' x] = T'` says that `T` and `T'` agree off `x`; it is symmetric. -/
private theorem update_eq_comm {x : X} {T T' : Table W} :
    update T x (T' x) = T' ↔ update T' x (T x) = T := by
  simp only [update_eq_iff, true_and]
  exact ⟨fun h z hz => (h z hz).symm, fun h z hz => (h z hz).symm⟩

/-- An operator `M` on the register `x`, on the tables alone: its entry at `(T, T')` is
`M (T x) (T' x)` if `T` and `T'` agree off `x`, and `0` otherwise. -/
def tableOp (x : X) (M : Matrix (W x) (W x) ℂ) : Matrix (Table W) (Table W) ℂ :=
  Matrix.of fun T T' => if update T x (T' x) = T' then M (T x) (T' x) else 0

theorem tableOp_apply (x : X) (M : Matrix (W x) (W x) ℂ) (T T' : Table W) :
    tableOp x M T T' = if update T x (T' x) = T' then M (T x) (T' x) else 0 :=
  rfl

@[simp] theorem tableOp_one (x : X) : tableOp x (1 : Matrix (W x) (W x) ℂ) = 1 := by
  ext T T'
  rw [tableOp_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : T = T'
  · subst h
    simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact absurd (by rw [← h1, ← h2, update_eq_self]) h
    · rfl
    · rfl

theorem conjTranspose_tableOp (x : X) (M : Matrix (W x) (W x) ℂ) :
    (tableOp x M)ᴴ = tableOp x Mᴴ := by
  ext T T'
  rw [conjTranspose_apply, tableOp_apply, tableOp_apply, conjTranspose_apply]
  by_cases h : update T x (T' x) = T'
  · rw [ite_eq_left (update_eq_comm.mp h), ite_eq_left h]
  · rw [ite_eq_right (mt update_eq_comm.mpr h), ite_eq_right h, star_zero]

theorem tableOp_add (x : X) (M N : Matrix (W x) (W x) ℂ) :
    tableOp x (M + N) = tableOp x M + tableOp x N := by
  ext T T'
  simp only [tableOp_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- An operator on one register is additive in its matrix: the difference. -/
theorem tableOp_sub (x : X) (M N : Matrix (W x) (W x) ℂ) :
    tableOp x (M - N) = tableOp x M - tableOp x N := by
  ext T T'
  simp only [tableOp_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem tableOp_smul (x : X) (c : ℂ) (M : Matrix (W x) (W x) ℂ) :
    tableOp x (c • M) = c • tableOp x M := by
  ext T T'
  simp only [tableOp_apply, Matrix.smul_apply]
  split_ifs <;> simp

variable [∀ x, Fintype (W x)]

/-- An operator on the register `x` replaces the value at `x`:
`(M_x φ)(T) = ∑ v, M (T x) v · φ(T[x ↦ v])`. -/
theorem tableOp_mulVec (x : X) (M : Matrix (W x) (W x) ℂ) (φ : Table W → ℂ) (T : Table W) :
    (tableOp x M *ᵥ φ) T = ∑ v, M (T x) v * φ (update T x v) := by
  have h : ∀ T' : Table W, tableOp x M T T' * φ T' =
      ∑ v, if T' = update T x v then M (T x) v * φ (update T x v) else 0 := by
    intro T'
    rw [Finset.sum_eq_single (T' x), tableOp_apply]
    · by_cases hT : update T x (T' x) = T'
      · rw [ite_eq_left hT, ite_eq_left hT.symm, hT]
      · rw [ite_eq_right hT, ite_eq_right (Ne.symm hT), zero_mul]
    · intro v _ hv
      rw [ite_eq_right]
      rintro rfl
      exact hv (update_self x v T).symm
    · simp
  simp only [mulVec, dotProduct, h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem tableOp_mul (x : X) (M N : Matrix (W x) (W x) ℂ) :
    tableOp x M * tableOp x N = tableOp x (M * N) := by
  refine Matrix.ext_iff_mulVec.mpr fun φ => funext fun T => ?_
  rw [← mulVec_mulVec, tableOp_mulVec, tableOp_mulVec]
  simp only [tableOp_mulVec, update_self, update_idem, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- **Operators on different registers commute.** -/
theorem tableOp_commute {x y : X} (hxy : x ≠ y) (M : Matrix (W x) (W x) ℂ)
    (N : Matrix (W y) (W y) ℂ) : Commute (tableOp x M) (tableOp y N) := by
  refine Matrix.ext_iff_mulVec.mpr fun φ => funext fun T => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, tableOp_mulVec, tableOp_mulVec]
  simp only [tableOp_mulVec, update_of_ne hxy.symm, update_of_ne hxy, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [update_comm hxy]
  ring

end Tables

/-! ### Slices -/

/-- The **slice** `φ(·, T)` of a vector at the table `T`: a vector of the device. -/
def slice (φ : EuclideanSpace ℂ (D × Table W)) (T : Table W) : EuclideanSpace ℂ D :=
  WithLp.toLp 2 fun d => φ.ofLp (d, T)

@[simp] theorem slice_apply (φ : EuclideanSpace ℂ (D × Table W)) (T : Table W) (d : D) :
    (slice φ T).ofLp d = φ.ofLp (d, T) :=
  rfl

theorem slice_add (φ ψ : EuclideanSpace ℂ (D × Table W)) (T : Table W) :
    slice (φ + ψ) T = slice φ T + slice ψ T :=
  rfl

theorem slice_sub (φ ψ : EuclideanSpace ℂ (D × Table W)) (T : Table W) :
    slice (φ - ψ) T = slice φ T - slice ψ T :=
  rfl

theorem slice_smul (c : ℂ) (φ : EuclideanSpace ℂ (D × Table W)) (T : Table W) :
    slice (c • φ) T = c • slice φ T :=
  rfl

@[simp] theorem slice_zero (T : Table W) : slice (0 : EuclideanSpace ℂ (D × Table W)) T = 0 :=
  rfl

/-- The squared norm of a vector is the sum of the squared norms of its slices. -/
theorem norm_sq_eq_sum_slice [Fintype D] [Fintype X] [DecidableEq X] [∀ x, Fintype (W x)]
    (φ : EuclideanSpace ℂ (D × Table W)) :
    ‖φ‖ ^ 2 = ∑ T, ‖slice φ T‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, slice_apply]
  exact Finset.sum_comm

/-! ### Controlled operators -/

section Ctrl

variable [Fintype X] [∀ x, DecidableEq (W x)]

/-- A device operator **controlled by the table**: `∑ T, K T ⊗ |T⟩⟨T|`, Mathlib's
`Matrix.blockDiagonal` with the table as the control. -/
def ctrl (K : Table W → Matrix D D ℂ) : Matrix (D × Table W) (D × Table W) ℂ :=
  blockDiagonal K

theorem ctrl_apply (K : Table W → Matrix D D ℂ) (p q : D × Table W) :
    ctrl K p q = if p.2 = q.2 then K p.2 p.1 q.1 else 0 :=
  rfl

@[simp] theorem ctrl_one [DecidableEq D] :
    ctrl (fun _ => (1 : Matrix D D ℂ)) = (1 : Matrix (D × Table W) _ ℂ) :=
  blockDiagonal_one

theorem ctrl_zero : ctrl (fun _ => (0 : Matrix D D ℂ)) = (0 : Matrix (D × Table W) _ ℂ) :=
  blockDiagonal_zero

theorem ctrl_add (K K' : Table W → Matrix D D ℂ) :
    ctrl (fun T => K T + K' T) = ctrl K + ctrl K' :=
  blockDiagonal_add K K'

theorem ctrl_sub (K K' : Table W → Matrix D D ℂ) :
    ctrl (fun T => K T - K' T) = ctrl K - ctrl K' :=
  blockDiagonal_sub K K'

theorem ctrl_sum {ι : Type*} (s : Finset ι) (K : ι → Table W → Matrix D D ℂ) :
    ctrl (fun T => ∑ i ∈ s, K i T) = ∑ i ∈ s, ctrl (K i) := by
  have h := map_sum (blockDiagonalAddMonoidHom D D (Table W) ℂ) K s
  simp only [blockDiagonalAddMonoidHom_apply] at h
  unfold ctrl
  rw [← h]
  congr 1
  funext T
  rw [Finset.sum_apply]

theorem conjTranspose_ctrl (K : Table W → Matrix D D ℂ) :
    (ctrl K)ᴴ = ctrl fun T => (K T)ᴴ :=
  blockDiagonal_conjTranspose K

variable [DecidableEq X] [∀ x, Fintype (W x)] [Fintype D]

theorem ctrl_mulVec (K : Table W → Matrix D D ℂ) (φ : D × Table W → ℂ) (d : D) (T : Table W) :
    (ctrl K *ᵥ φ) (d, T) = ∑ d', K T d d' * φ (d', T) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, ctrl_apply, ite_mul, zero_mul]
  exact Finset.sum_congr rfl fun d' _ => by simp

theorem ctrl_mul (K K' : Table W → Matrix D D ℂ) :
    ctrl K * ctrl K' = ctrl fun T => K T * K' T :=
  (blockDiagonal_mul K K').symm

/-- Controlled operators commute when they commute at every table. -/
theorem ctrl_commute {K K' : Table W → Matrix D D ℂ} (h : ∀ T, Commute (K T) (K' T)) :
    Commute (ctrl K) (ctrl K') := by
  rw [Commute, SemiconjBy, ctrl_mul, ctrl_mul]
  exact congrArg ctrl (funext fun T => h T)

variable [DecidableEq D]

/-- **The slice formula**: a controlled operator acts on the slice at `T` as `K T`. -/
theorem slice_ctrl (K : Table W → Matrix D D ℂ) (φ : EuclideanSpace ℂ (D × Table W))
    (T : Table W) :
    slice ((ctrl K).toEuclideanLin φ) T = (K T).toEuclideanLin (slice φ T) := by
  ext d
  rw [slice_apply, Matrix.ofLp_toLpLin, ctrl_mulVec, Matrix.ofLp_toLpLin]
  rfl

theorem ctrl_toEuclideanLin_apply (K : Table W → Matrix D D ℂ)
    (φ : EuclideanSpace ℂ (D × Table W)) (d : D) (T : Table W) :
    ((ctrl K).toEuclideanLin φ).ofLp (d, T) = ((K T).toEuclideanLin (slice φ T)).ofLp d := by
  rw [← slice_ctrl, slice_apply]

end Ctrl

/-! ### Operators on the device -/

section Device

variable [Fintype X] [∀ x, DecidableEq (W x)]

/-- An operator `G` on the device alone: `G ⊗ 1`. -/
def onDevice (G : Matrix D D ℂ) : Matrix (D × Table W) (D × Table W) ℂ :=
  G ⊗ₖ (1 : Matrix (Table W) (Table W) ℂ)

/-- An operator on the device is controlled by the table in the trivial way. -/
theorem onDevice_eq_ctrl (G : Matrix D D ℂ) : onDevice (W := W) G = ctrl fun _ => G :=
  kronecker_one G

@[simp] theorem onDevice_one [DecidableEq D] : onDevice (W := W) (1 : Matrix D D ℂ) = 1 :=
  one_kronecker_one

theorem onDevice_sum {ι : Type*} (s : Finset ι) (G : ι → Matrix D D ℂ) :
    onDevice (W := W) (∑ i ∈ s, G i) = ∑ i ∈ s, onDevice (G i) := by
  simp only [onDevice_eq_ctrl]
  exact ctrl_sum s fun i _ => G i

theorem conjTranspose_onDevice (G : Matrix D D ℂ) :
    (onDevice (W := W) G)ᴴ = onDevice Gᴴ := by
  rw [onDevice, onDevice, conjTranspose_kronecker, conjTranspose_one]

variable [DecidableEq X] [∀ x, Fintype (W x)] [Fintype D]

theorem onDevice_mulVec (G : Matrix D D ℂ) (φ : D × Table W → ℂ) (d : D) (T : Table W) :
    (onDevice G *ᵥ φ) (d, T) = ∑ d', G d d' * φ (d', T) := by
  rw [onDevice_eq_ctrl, ctrl_mulVec]

theorem onDevice_mul (G G' : Matrix D D ℂ) :
    onDevice (W := W) G * onDevice G' = onDevice (G * G') := by
  rw [onDevice, onDevice, onDevice, ← mul_kronecker_mul, Matrix.mul_one]

/-- An operator on the device commutes with a controlled operator that commutes with it at every
table. -/
theorem onDevice_commute_ctrl {G : Matrix D D ℂ} {K : Table W → Matrix D D ℂ}
    (h : ∀ T, Commute G (K T)) : Commute (onDevice G) (ctrl K) := by
  rw [onDevice_eq_ctrl]
  exact ctrl_commute h

variable [DecidableEq D]

theorem slice_onDevice (G : Matrix D D ℂ) (φ : EuclideanSpace ℂ (D × Table W)) (T : Table W) :
    slice ((onDevice G).toEuclideanLin φ) T = G.toEuclideanLin (slice φ T) := by
  rw [onDevice_eq_ctrl, slice_ctrl]

end Device

/-! ### Operators on one register, on the whole space -/

section Register

variable [Fintype X] [DecidableEq X] [∀ x, DecidableEq (W x)] [DecidableEq D]

/-- An operator `M` on the register `x` alone: `1 ⊗ M_x`. -/
def onRegister (x : X) (M : Matrix (W x) (W x) ℂ) : Matrix (D × Table W) (D × Table W) ℂ :=
  (1 : Matrix D D ℂ) ⊗ₖ tableOp x M

@[simp] theorem onRegister_one (x : X) :
    onRegister (D := D) x (1 : Matrix (W x) (W x) ℂ) = 1 := by
  rw [onRegister, tableOp_one, one_kronecker_one]

theorem conjTranspose_onRegister (x : X) (M : Matrix (W x) (W x) ℂ) :
    (onRegister (D := D) x M)ᴴ = onRegister x Mᴴ := by
  rw [onRegister, onRegister, conjTranspose_kronecker, conjTranspose_one, conjTranspose_tableOp]

theorem onRegister_add (x : X) (M N : Matrix (W x) (W x) ℂ) :
    onRegister (D := D) x (M + N) = onRegister x M + onRegister x N := by
  rw [onRegister, onRegister, onRegister, tableOp_add, kronecker_add]

theorem onRegister_sub (x : X) (M N : Matrix (W x) (W x) ℂ) :
    onRegister (D := D) x (M - N) = onRegister x M - onRegister x N := by
  ext p q
  simp only [onRegister, kroneckerMap_apply, Matrix.sub_apply, tableOp_apply]
  split_ifs <;> ring

variable [∀ x, Fintype (W x)] [Fintype D]

theorem onRegister_mulVec (x : X) (M : Matrix (W x) (W x) ℂ) (φ : D × Table W → ℂ) (d : D)
    (T : Table W) :
    (onRegister x M *ᵥ φ) (d, T) = ∑ v, M (T x) v * φ (d, update T x v) := by
  have h : (onRegister x M *ᵥ φ) (d, T) = (tableOp x M *ᵥ fun T' => φ (d, T')) T := by
    simp only [onRegister, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single d
      (fun b _ hb => Finset.sum_eq_zero fun T' _ => ite_eq_right (Ne.symm hb))
      (fun h => absurd (Finset.mem_univ d) h)]
    exact Finset.sum_congr rfl fun T' _ => ite_eq_left rfl
  rw [h, tableOp_mulVec]

theorem onRegister_toEuclideanLin_apply (x : X) (M : Matrix (W x) (W x) ℂ)
    (φ : EuclideanSpace ℂ (D × Table W)) (d : D) (T : Table W) :
    ((onRegister x M).toEuclideanLin φ).ofLp (d, T) =
      ∑ v, M (T x) v * φ.ofLp (d, update T x v) := by
  rw [Matrix.ofLp_toLpLin, onRegister_mulVec]

theorem onRegister_mul (x : X) (M N : Matrix (W x) (W x) ℂ) :
    onRegister (D := D) x M * onRegister x N = onRegister x (M * N) := by
  rw [onRegister, onRegister, onRegister, ← mul_kronecker_mul, Matrix.mul_one, tableOp_mul]

/-- **Operators on different registers commute.** -/
theorem onRegister_commute {x y : X} (hxy : x ≠ y) (M : Matrix (W x) (W x) ℂ)
    (N : Matrix (W y) (W y) ℂ) : Commute (onRegister (D := D) x M) (onRegister y N) := by
  rw [Commute, SemiconjBy, onRegister, onRegister, ← mul_kronecker_mul, ← mul_kronecker_mul,
    (tableOp_commute hxy M N).eq]

/-- **An operator on a register commutes with an operator on the device.** -/
theorem onRegister_commute_onDevice (x : X) (M : Matrix (W x) (W x) ℂ) (G : Matrix D D ℂ) :
    Commute (onRegister x M) (onDevice G) := by
  rw [Commute, SemiconjBy, onRegister, onDevice, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- **A controlled operator that does not look at the register `y` commutes with every operator on
`y`.** -/
theorem ctrl_commute_onRegister {K : Table W → Matrix D D ℂ} (y : X)
    (hK : ∀ T T' : Table W, (∀ z, z ≠ y → T z = T' z) → K T = K T')
    (M : Matrix (W y) (W y) ℂ) : Commute (ctrl K) (onRegister y M) := by
  refine Matrix.ext_iff_mulVec.mpr fun φ => funext fun ⟨d, T⟩ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ctrl_mulVec, onRegister_mulVec]
  simp only [onRegister_mulVec, ctrl_mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun d' _ => ?_
  rw [hK (update T y v) T fun z hz => update_of_ne hz v T]
  ring

end Register

/-! ### Value projectors -/

section ValueProj

variable [Fintype X] [∀ x, DecidableEq (W x)] [DecidableEq D]

/-- The **value projector** onto the tables with `T x = v`. -/
def valueProj (x : X) (v : W x) : Matrix (D × Table W) (D × Table W) ℂ :=
  ctrl fun T => if T x = v then 1 else 0

theorem conjTranspose_valueProj (x : X) (v : W x) :
    (valueProj (D := D) x v)ᴴ = valueProj x v := by
  rw [valueProj, conjTranspose_ctrl]
  congr 1
  funext T
  split_ifs <;> simp

/-- The value projectors of one register add up to the identity. -/
theorem sum_valueProj [∀ x, Fintype (W x)] (x : X) :
    ∑ v, valueProj (D := D) (W := W) x v = 1 := by
  simp only [valueProj]
  rw [← ctrl_sum, ← ctrl_one]
  congr 1
  funext T
  simp

variable [DecidableEq X] [∀ x, Fintype (W x)] [Fintype D]

theorem valueProj_mulVec (x : X) (v : W x) (φ : D × Table W → ℂ) (d : D) (T : Table W) :
    (valueProj x v *ᵥ φ) (d, T) = if T x = v then φ (d, T) else 0 := by
  rw [valueProj, ctrl_mulVec]
  split_ifs <;> simp [Matrix.one_apply]

theorem valueProj_toEuclideanLin_apply (x : X) (v : W x) (φ : EuclideanSpace ℂ (D × Table W))
    (d : D) (T : Table W) :
    ((valueProj x v).toEuclideanLin φ).ofLp (d, T) = if T x = v then φ.ofLp (d, T) else 0 := by
  rw [Matrix.ofLp_toLpLin, valueProj_mulVec]

theorem slice_valueProj (x : X) (v : W x) (φ : EuclideanSpace ℂ (D × Table W)) (T : Table W) :
    slice ((valueProj x v).toEuclideanLin φ) T = if T x = v then slice φ T else 0 := by
  ext d
  rw [slice_apply, valueProj_toEuclideanLin_apply]
  split_ifs <;> rfl

theorem valueProj_mul_self (x : X) (v : W x) :
    valueProj (D := D) x v * valueProj x v = valueProj x v := by
  rw [valueProj, ctrl_mul]
  congr 1
  funext T
  split_ifs <;> simp

theorem valueProj_mul_of_ne (x : X) {v v' : W x} (h : v ≠ v') :
    valueProj (D := D) x v * valueProj x v' = 0 := by
  simp only [valueProj]
  rw [ctrl_mul, ← ctrl_zero]
  congr 1
  funext T
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) h
  all_goals simp

/-- A value projector commutes with every operator on another register. -/
theorem valueProj_commute_onRegister {x y : X} (hxy : x ≠ y) (v : W x)
    (M : Matrix (W y) (W y) ℂ) : Commute (valueProj (D := D) x v) (onRegister y M) :=
  ctrl_commute_onRegister y (fun T T' h => by rw [h x hxy]) M

/-- A value projector commutes with every operator on the device. -/
theorem valueProj_commute_onDevice (x : X) (v : W x) (G : Matrix D D ℂ) :
    Commute (valueProj x v) (onDevice G) := by
  refine (onDevice_commute_ctrl fun T => ?_).symm
  split_ifs
  · exact Commute.one_right G
  · exact Commute.zero_right G

/-- Value projectors commute with each other. -/
theorem valueProj_commute_valueProj (x y : X) (v : W x) (w : W y) :
    Commute (valueProj (D := D) x v) (valueProj y w) :=
  ctrl_commute fun T => by split_ifs <;> simp

/-- A value projector commutes with every controlled operator. -/
theorem valueProj_commute_ctrl (x : X) (v : W x) (K : Table W → Matrix D D ℂ) :
    Commute (valueProj x v) (ctrl K) :=
  ctrl_commute fun T => by split_ifs <;> simp

end ValueProj

end TableRegister

end Cslib.Quantum
