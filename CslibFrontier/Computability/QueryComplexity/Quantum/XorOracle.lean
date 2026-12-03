/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import CslibFrontier.Foundations.Quantum.Measurement.Restrict

/-!
# The XOR oracle gate and the energy of changing it

A coherent query to a function `f : {0,1}^a → {0,1}^b` is the classical reversible gate
`|x, y⟩ ↦ |x, y ⊕ f x⟩` on `a + b` wires (`Cslib.Quantum.xorGate`): the first `a` wires hold the
query `x`, the last `b` wires the response `y`, and `⊕` is the bitwise XOR (the addition of
`Fin b → Bool`). Placed on the wires `A` of a register it is the gate of
`Cslib.Quantum.xorQuery` (`Cslib.Quantum.xorQuery_matrix`).

The query-magnitude argument of [Bennett et al., Theorem 3.3][BBBV1997] rests on three facts about
this gate, proved here.

* Changing `f` on a set `D` of inputs changes the gate only on the *query slice* of `D`, the basis
  states whose query part lies in `D` (`Cslib.Quantum.inSlice`). The difference of the two gates
  factors through that slice (`Cslib.Quantum.xorGate_sub_eq_mul_inSlice`) and has norm at most
  twice the slice's (`Cslib.Quantum.norm_xorGate_sub_apply_le`).
* For a family of changes on pairwise disjoint sets `D n`, the slices are orthogonal, so the
  squared differences sum to at most `4 ‖v‖²` (`Cslib.Quantum.sum_norm_sq_xorGate_sub_le`).
* A bound `∑ n, ‖(A n) v‖² ≤ c² ‖v‖²` on a family of operators (`Cslib.Quantum.SumSqBound`)
  survives tensoring with an identity (`Cslib.Quantum.SumSqBound.kronecker_one`) and reindexing
  along an equivalence (`Cslib.Quantum.SumSqBound.submatrix`). Hence it survives placing gates on
  some wires of a larger register next to an untouched reference system
  (`Cslib.Quantum.sum_norm_sq_place_sub_kronecker_le`).

## Main definitions

* `Cslib.Quantum.xorGate`: the gate `|x, y⟩ ↦ |x, y ⊕ f x⟩` on `a + b` wires.
* `Cslib.Quantum.inSlice`: the projection onto the basis states whose query part lies in a set.
* `Cslib.Quantum.SumSqBound`: a family of operators with total squared output at most `c² ‖v‖²`.

## Main results

* `Cslib.Quantum.xorGate_apply`, `Cslib.Quantum.unitaryEquiv_xorGate_ket`: the entries of the gate
  and its action on basis states.
* `Cslib.Quantum.xorQuery_matrix`: placing `xorGate f` on the wires `A` gives `xorQuery f A`.
* `Cslib.Quantum.xorGate_sub_eq_mul_inSlice`, `Cslib.Quantum.norm_xorGate_sub_apply_le`: changing
  the function on `D` acts only on the query slice of `D`.
* `Cslib.Quantum.sum_norm_sq_xorGate_sub_le`: changes on pairwise disjoint sets have total energy
  at most `4 ‖v‖²`; `Cslib.Quantum.sum_norm_sq_xorGate_update_sub_le` is the case of single-point
  changes.
* `Cslib.Quantum.sum_norm_sq_place_sub_kronecker_le`: a gate-level bound survives placement and a
  reference system; `Cslib.Quantum.sum_norm_sq_place_xorGate_sub_kronecker_le` is the XOR gate
  case, with constant `2`.

## References

* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing*][BBBV1997]
-/

@[expose] public section

namespace Cslib.Quantum

open Matrix Finset Function
open scoped Kronecker

variable {a b : ℕ}

/-- The matrices of operators on `n` qubits. -/
local notation "Op " n:max => Matrix (Fin n → Bool) (Fin n → Bool) ℂ

/-! ### The gate -/

/-- The query part `x` of a basis string `|x, y⟩` on `a + b` wires: its first `a` bits. -/
def xorInput (z : Fin (a + b) → Bool) : Fin a → Bool := fun i => z (Fin.castAdd b i)

/-- The response part `y` of a basis string `|x, y⟩` on `a + b` wires: its last `b` bits. -/
def xorOutput (z : Fin (a + b) → Bool) : Fin b → Bool := fun j => z (Fin.natAdd a j)

/-- The permutation `|x, y⟩ ↦ |x, y ⊕ f x⟩` of basis strings. -/
def xorMap (f : (Fin a → Bool) → Fin b → Bool) (z : Fin (a + b) → Bool) : Fin (a + b) → Bool :=
  Fin.append (xorInput z) (xorOutput z + f (xorInput z))

@[simp] theorem xorInput_append (x : Fin a → Bool) (y : Fin b → Bool) :
    xorInput (Fin.append x y) = x :=
  funext fun i => Fin.append_left x y i

@[simp] theorem xorOutput_append (x : Fin a → Bool) (y : Fin b → Bool) :
    xorOutput (Fin.append x y) = y :=
  funext fun j => Fin.append_right x y j

theorem append_xorInput_xorOutput (z : Fin (a + b) → Bool) :
    Fin.append (xorInput z) (xorOutput z) = z :=
  Fin.append_castAdd_natAdd

/-- The query `x` passes through the gate unchanged. -/
@[simp] theorem xorInput_xorMap (f : (Fin a → Bool) → Fin b → Bool) (z : Fin (a + b) → Bool) :
    xorInput (xorMap f z) = xorInput z :=
  xorInput_append _ _

/-- The response `y` becomes `y ⊕ f x`. -/
@[simp] theorem xorOutput_xorMap (f : (Fin a → Bool) → Fin b → Bool) (z : Fin (a + b) → Bool) :
    xorOutput (xorMap f z) = xorOutput z + f (xorInput z) :=
  xorOutput_append _ _

theorem xorMap_involutive (f : (Fin a → Bool) → Fin b → Bool) : Function.Involutive (xorMap f) :=
  fun z => by
    conv_rhs => rw [← append_xorInput_xorOutput z]
    rw [xorMap, xorInput_xorMap, xorOutput_xorMap]
    congr 1
    funext j
    simp only [Pi.add_apply]
    cases xorOutput z j <;> cases f (xorInput z) j <;> rfl

/-- Two functions give the same permutation on every basis string whose query they agree on. -/
theorem xorMap_eq_of_eq {f g : (Fin a → Bool) → Fin b → Bool} {z : Fin (a + b) → Bool}
    (h : f (xorInput z) = g (xorInput z)) : xorMap f z = xorMap g z := by
  rw [xorMap, xorMap, h]

/-- The **XOR oracle gate** `|x, y⟩ ↦ |x, y ⊕ f x⟩` of `f : {0,1}^a → {0,1}^b`: the first `a`
wires hold the query `x`, the last `b` wires the response `y`. -/
noncomputable def xorGate (f : (Fin a → Bool) → Fin b → Bool) : Gate (a + b) :=
  Gate.ofInvolutive (xorMap f) (xorMap_involutive f)

/-- The entries of the XOR oracle gate: it is the permutation matrix of `xorMap f`. -/
theorem xorGate_apply (f : (Fin a → Bool) → Fin b → Bool) (y z : Fin (a + b) → Bool) :
    (xorGate f : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ) y z =
      if y = xorMap f z then 1 else 0 :=
  Gate.ofPerm_apply _ y z

/-- The XOR oracle gate maps the basis state `|z⟩` to `|xorMap f z⟩`. -/
theorem unitaryEquiv_xorGate_ket (f : (Fin a → Bool) → Fin b → Bool) (z : Fin (a + b) → Bool) :
    unitaryEquiv (xorGate f) (ket z) = ket (xorMap f z) := by
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true, xorGate_apply]

/-- The XOR oracle gate on basis strings: `|x, y⟩ ↦ |x, y ⊕ f x⟩`. -/
theorem unitaryEquiv_xorGate_ket_append (f : (Fin a → Bool) → Fin b → Bool)
    (x : Fin a → Bool) (y : Fin b → Bool) :
    unitaryEquiv (xorGate f) (ket (Fin.append x y)) = ket (Fin.append x (y + f x)) := by
  rw [unitaryEquiv_xorGate_ket, xorMap, xorInput_append, xorOutput_append]

/-- The XOR oracle gate reads each amplitude at the permuted basis string. -/
theorem xorGate_toEuclideanLin_apply (f : (Fin a → Bool) → Fin b → Bool)
    (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) (z : Fin (a + b) → Bool) :
    ((xorGate f : Op (a + b)).toEuclideanLin v).ofLp z = v.ofLp (xorMap f z) := by
  have hrow (y : Fin (a + b) → Bool) :
      (xorGate f : Op (a + b)) z y = if y = xorMap f z then 1 else 0 := by
    rw [xorGate_apply]
    exact if_congr ((xorMap_involutive f).eq_iff.symm.trans eq_comm) rfl rfl
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, mulVec, dotProduct, hrow, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true]

/-- The XOR oracle gate preserves norms. -/
theorem norm_xorGate_toEuclideanLin (f : (Fin a → Bool) → Fin b → Bool)
    (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) :
    ‖(xorGate f : Op (a + b)).toEuclideanLin v‖ = ‖v‖ := by
  simp only [EuclideanSpace.norm_eq, xorGate_toEuclideanLin_apply]
  congr 1
  exact Equiv.sum_comp (Function.Involutive.toPerm _ (xorMap_involutive f))
    fun z => ‖v.ofLp z‖ ^ 2

/-- **Placing the XOR oracle gate** on the wires `A` gives the coherent query `xorQuery f A`. -/
theorem xorQuery_matrix {m : ℕ} (f : (Fin a → Bool) → Fin b → Bool) (A : Fin (a + b) ↪ Fin m) :
    (xorQuery f A).matrix = place A (xorGate f) := by
  apply Subtype.ext
  ext y z
  obtain ⟨⟨x, u, w⟩, rfl⟩ := (queryRegisters A).symm.surjective z
  rw [← PlacedGate.eval_ket_apply, xorQuery_eval_ket]
  change _ = ((PlacedGate.mk (a + b) (xorGate f) A).matrix :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ) _ _
  rw [← PlacedGate.eval_ket_apply, xorGate, Gate.ofInvolutive, PlacedGate.eval_ofPerm_ket]
  set q := (queryRegisters A).symm (x, u, w)
  refine congrArg (fun t => (ket t).ofLp y) ?_
  have hq : q ∘ A = Fin.append x u := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [q, Fin.append_left]
    · simp [q, Fin.append_right]
  apply (queryRegisters A).injective
  simp only [queryRegisters_apply, Equiv.apply_symm_apply, Function.Involutive.coe_toPerm, hq,
    splitEquiv_symm_apply_wire, splitEquiv_apply_snd]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp [xorMap, Fin.append_left]
  · funext i
    simp [xorMap, Fin.append_right]
  · funext j
    dsimp only
    rw [splitEquiv_symm_apply_of_not A _ _ j.val j.property]
    simp [q, queryRegisters_symm_workspace A x u w j.val j.property]

/-! ### Query slices -/

/-- The **query slice** of a set `D` of queries: the orthogonal projection onto the basis states
`|x, y⟩` with `x ∈ D`. -/
noncomputable def inSlice (D : Set (Fin a → Bool)) [DecidablePred (· ∈ D)] :
    EuclideanSpace ℂ (Fin (a + b) → Bool) →ₗ[ℂ] EuclideanSpace ℂ (Fin (a + b) → Bool) :=
  projOutcomes fun z => xorInput z ∈ D

@[simp] theorem inSlice_apply (D : Set (Fin a → Bool)) [DecidablePred (· ∈ D)]
    (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) (z : Fin (a + b) → Bool) :
    (inSlice D v).ofLp z = if xorInput z ∈ D then v.ofLp z else 0 :=
  rfl

/-- The squared norm of a query slice. -/
theorem norm_inSlice_sq (D : Set (Fin a → Bool)) [DecidablePred (· ∈ D)]
    (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) :
    ‖inSlice D v‖ ^ 2 = ∑ z, if xorInput z ∈ D then ‖v.ofLp z‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun z _ => ?_
  rw [inSlice_apply]
  split_ifs <;> simp

/-- Query slices of pairwise disjoint sets are orthogonal, so their squared norms sum to at most
`‖v‖²`. -/
theorem sum_norm_inSlice_sq_le {N : Type*} [Fintype N] (D : N → Set (Fin a → Bool))
    [∀ n, DecidablePred (· ∈ D n)] (hD : Pairwise (Disjoint on D))
    (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) :
    ∑ n, ‖inSlice (b := b) (D n) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  simp only [norm_inSlice_sq]
  rw [sum_comm, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun z _ => ?_
  by_cases h : ∃ n, xorInput z ∈ D n
  · obtain ⟨n, hn⟩ := h
    rw [sum_eq_single n]
    · simp [hn]
    · intro n' _ hn'
      have hn' : xorInput z ∉ D n' := fun h' => Set.disjoint_left.mp (hD hn') h' hn
      simp [hn']
    · simp
  · rw [sum_eq_zero fun n _ => by simp [not_exists.mp h n]]
    positivity

variable {f g : (Fin a → Bool) → Fin b → Bool}

/-- If `f` and `g` agree off `D`, the difference of their gates factors through the query slice of
`D`. -/
theorem xorGate_sub_apply_inSlice {D : Set (Fin a → Bool)} [DecidablePred (· ∈ D)]
    (hD : ∀ x ∉ D, f x = g x) (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) :
    ((xorGate f : Op (a + b)) - (xorGate g : Op (a + b))).toEuclideanLin (inSlice D v) =
      ((xorGate f : Op (a + b)) - (xorGate g : Op (a + b))).toEuclideanLin v := by
  ext z
  simp only [map_sub, LinearMap.sub_apply, WithLp.ofLp_sub, Pi.sub_apply,
    xorGate_toEuclideanLin_apply, inSlice_apply, xorInput_xorMap]
  split_ifs with h
  · rfl
  · rw [xorMap_eq_of_eq (hD _ h), sub_self, sub_self]

/-- **Changing the function changes the gate only on the query slice** of the inputs where it
changed: `(O_f - O_g) = (O_f - O_g) Π_{f ≠ g}`. -/
theorem xorGate_sub_eq_mul_inSlice (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) :
    ((xorGate f : Op (a + b)) - (xorGate g : Op (a + b))).toEuclideanLin v =
      ((xorGate f : Op (a + b)) - (xorGate g : Op (a + b))).toEuclideanLin
        (inSlice {x | f x ≠ g x} v) :=
  (xorGate_sub_apply_inSlice (fun _ hx => not_not.mp hx) v).symm

/-- If `f` and `g` agree off `D`, their gates differ on `v` by at most twice the query slice of
`D`. -/
theorem norm_xorGate_sub_apply_le {D : Set (Fin a → Bool)} [DecidablePred (· ∈ D)]
    (hD : ∀ x ∉ D, f x = g x) (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) :
    ‖((xorGate f : Op (a + b)) - (xorGate g : Op (a + b))).toEuclideanLin v‖ ≤
      2 * ‖inSlice D v‖ := by
  rw [← xorGate_sub_apply_inSlice hD, map_sub, LinearMap.sub_apply, two_mul]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_xorGate_toEuclideanLin, norm_xorGate_toEuclideanLin]

/-! ### Families of operators with bounded total energy -/

/-- A family of operators `A n` whose outputs on every vector `v` have total squared norm at most
`c² ‖v‖²`. -/
def SumSqBound {N ι : Type*} [Fintype N] [Fintype ι] [DecidableEq ι] (A : N → Matrix ι ι ℂ)
    (c : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℂ ι, ∑ n, ‖(A n).toEuclideanLin v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2

/-- **The energy of a disjoint family of changes**: if `g n` differs from `f` only on `D n`, and
the sets `D n` are pairwise disjoint, then `∑ n, ‖(O_{g n} - O_f) v‖² ≤ 4 ‖v‖²`. -/
theorem sum_norm_sq_xorGate_sub_le {N : Type*} [Fintype N] (f : (Fin a → Bool) → Fin b → Bool)
    (g : N → (Fin a → Bool) → Fin b → Bool) (D : N → Set (Fin a → Bool))
    (hD : Pairwise (Disjoint on D)) (hg : ∀ n, ∀ x ∉ D n, g n x = f x) :
    SumSqBound (fun n => (xorGate (g n) : Op (a + b)) - (xorGate f : Op (a + b))) 2 := by
  classical
  intro v
  calc
    _ ≤ ∑ n, (2 * ‖inSlice (b := b) (D n) v‖) ^ 2 :=
      sum_le_sum fun n _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_xorGate_sub_apply_le (hg n) v) 2
    _ = 2 ^ 2 * ∑ n, ‖inSlice (b := b) (D n) v‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun n _ => mul_pow _ _ _
    _ ≤ 2 ^ 2 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_norm_inSlice_sq_le D hD v) (by positivity)

/-- **Single-point changes**: changing `f` at one point `x` to `w x`, for each `x` in turn, gives
`∑ x, ‖(O_{f[x ↦ w x]} - O_f) v‖² ≤ 4 ‖v‖²`. -/
theorem sum_norm_sq_xorGate_update_sub_le (f w : (Fin a → Bool) → Fin b → Bool) :
    SumSqBound
      (fun x => (xorGate (update f x (w x)) : Op (a + b)) -
        (xorGate f : Op (a + b))) 2 :=
  sum_norm_sq_xorGate_sub_le f _ (fun x => {x})
    (fun _ _ h => Set.disjoint_singleton.mpr h)
    (fun _ _ hx => Function.update_of_ne hx _ _)

namespace SumSqBound

variable {N ι κ : Type*} [Fintype N] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The slice `φ(·, r)` of a vector on a product space. -/
private def slice {R : Type*} (φ : EuclideanSpace ℂ (ι × R)) (r : R) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => φ.ofLp (i, r)

omit [DecidableEq ι] in
private theorem norm_sq_eq_sum_slice {R : Type*} [Fintype R] (φ : EuclideanSpace ℂ (ι × R)) :
    ‖φ‖ ^ 2 = ∑ r, ‖slice φ r‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, slice]
  exact sum_comm

/-- **Tensoring with an identity preserves the bound**: decompose along the second factor. -/
theorem kronecker_one {A : N → Matrix ι ι ℂ} {c : ℝ} (h : SumSqBound A c) (R : Type*) [Fintype R]
    [DecidableEq R] : SumSqBound (fun n => A n ⊗ₖ (1 : Matrix R R ℂ)) c := by
  intro φ
  have hslice (n : N) : slice ((A n ⊗ₖ (1 : Matrix R R ℂ)).toEuclideanLin φ) =
      fun r => (A n).toEuclideanLin (slice φ r) := by
    funext r
    ext i
    simp only [slice, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, mulVec, dotProduct,
      Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp only [norm_sq_eq_sum_slice ((A _ ⊗ₖ (1 : Matrix R R ℂ)).toEuclideanLin φ), hslice,
    norm_sq_eq_sum_slice φ, mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun r _ => h (slice φ r)

/-- **Reindexing along an equivalence preserves the bound.** -/
theorem submatrix {A : N → Matrix ι ι ℂ} {c : ℝ} (h : SumSqBound A c) (e : κ ≃ ι) :
    SumSqBound (fun n => (A n).submatrix e e) c := by
  intro v
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 (v.ofLp ∘ e.symm)
  have hnorm (u : ι → ℂ) : ‖(WithLp.toLp 2 (u ∘ e) : EuclideanSpace ℂ κ)‖ =
      ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ := by
    simp only [EuclideanSpace.norm_eq, Function.comp_apply]
    congr 1
    exact e.sum_comp fun i => ‖u i‖ ^ 2
  have hv : ‖v‖ = ‖w‖ := by
    simpa [w, Function.comp_def] using hnorm (v.ofLp ∘ e.symm)
  have happ (n : N) :
      ‖((A n).submatrix e e).toEuclideanLin v‖ = ‖(A n).toEuclideanLin w‖ := by
    rw [Matrix.toLpLin_apply, submatrix_mulVec_equiv, hnorm, Matrix.toLpLin_apply]
  simp only [happ, hv]
  exact h w

end SumSqBound

/-- **A gate-level bound survives placement and a reference system.** If the gates `U n` differ
from `U₀` with `∑ n, ‖(U n - U₀) v‖² ≤ c² ‖v‖²`, the same holds after placing them on the wires
`e` of a larger register, tensored with the identity on a reference system `Ref`. -/
theorem sum_norm_sq_place_sub_kronecker_le {N : Type*} [Fintype N] {k m : ℕ} {U : N → Gate k}
    {U₀ : Gate k} {c : ℝ}
    (hU : SumSqBound (fun n => (U n : Op k) - (U₀ : Op k)) c)
    (e : Fin k ↪ Fin m) (Ref : Type*) [Fintype Ref] [DecidableEq Ref] :
    ∀ φ : EuclideanSpace ℂ ((Fin m → Bool) × Ref),
      ∑ n, ‖(((place e (U n) : Op m) - (place e U₀ : Op m)) ⊗ₖ
        (1 : Matrix Ref Ref ℂ)).toEuclideanLin φ‖ ^ 2 ≤ c ^ 2 * ‖φ‖ ^ 2 := by
  have hplace (n : N) : (place e (U n) : Op m) - (place e U₀ : Op m) =
      (((U n : Op k) - (U₀ : Op k)) ⊗ₖ
        (1 : Matrix ({j // ¬∃ i, e i = j} → Bool) _ ℂ)).submatrix
        (splitEquiv e) (splitEquiv e) := by
    ext y x
    simp only [place, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.sub_apply, submatrix_apply,
      kroneckerMap_apply, sub_mul]
  have h := ((hU.kronecker_one ({j // ¬∃ i, e i = j} → Bool)).submatrix
    (splitEquiv e)).kronecker_one Ref
  simp only [← hplace] at h
  exact h

/-- **The placed XOR oracle**: if `g n` differs from `f` only on `D n`, and the sets `D n` are
pairwise disjoint, then placing the gates on the wires `e`, next to a reference system, gives
`∑ n, ‖(O_{g n}[e] - O_f[e]) ⊗ 1) φ‖² ≤ 2² ‖φ‖²`. -/
theorem sum_norm_sq_place_xorGate_sub_kronecker_le {N : Type*} [Fintype N] {m : ℕ}
    (f : (Fin a → Bool) → Fin b → Bool) (g : N → (Fin a → Bool) → Fin b → Bool)
    (D : N → Set (Fin a → Bool)) (hD : Pairwise (Disjoint on D))
    (hg : ∀ n, ∀ x ∉ D n, g n x = f x) (e : Fin (a + b) ↪ Fin m) (Ref : Type*) [Fintype Ref]
    [DecidableEq Ref] :
    ∀ φ : EuclideanSpace ℂ ((Fin m → Bool) × Ref),
      ∑ n, ‖(((place e (xorGate (g n)) : Op m) -
        (place e (xorGate f) : Op m)) ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin φ‖ ^ 2 ≤
        2 ^ 2 * ‖φ‖ ^ 2 :=
  sum_norm_sq_place_sub_kronecker_le (sum_norm_sq_xorGate_sub_le f g D hD hg) e Ref

end Cslib.Quantum
