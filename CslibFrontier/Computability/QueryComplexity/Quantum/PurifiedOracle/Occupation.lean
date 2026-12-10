/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Occupation of the purified table register

In the purified random oracle a register `x` is *occupied* when it fails the test `E x`, that is,
when its state is orthogonal to `|+⟩`. This file counts occupied registers.

**Occupation projectors.** For a set `S` of addresses, `occ V D S` projects onto the states in
which exactly the registers of `S` are occupied; informally it is `Π_{x ∈ S} R x · Π_{x ∉ S} E x`.
It is built as the product operator `1 ⊗ (⊗_x P_x)` (`prodOp`), with `P_x = 1 - |+⟩⟨+|` on `S`
and `P_x = |+⟩⟨+|` off `S`. The occupation projectors are self-adjoint, pairwise orthogonal and add
up to `1`, and `R x * occ S` is `occ S` if `x ∈ S` and `0` otherwise (`R_mul_occ`), dually for
`E x` (`E_mul_occ`). So the number operator `N = ∑_x R x` acts on
the range of `occ S` as `|S|`, and `∑_x ‖R x φ‖² = ∑_S |S| ‖occ S φ‖²` (`sum_norm_sq_R_eq`).

**Sparse vectors.** A vector is `S`-supported (`Supported`) if it passes the test `E y` at every
address `y ∉ S`, and `k`-sparse (`Sparse`) if it is a sum of vectors supported on at most `k`
addresses. A vector supported on `S` has no weight on `occ S'` unless `S' ⊆ S`, so a `k`-sparse
vector has no weight on more than `k` occupied registers (`sparse_iff`). Hence
`∑_x ‖R x φ‖² ≤ k ‖φ‖²` for a `k`-sparse `φ` (`sum_norm_sq_R_le`): this is the sparsity bound of
[Zhandry][Zhandry2019], in the uncompressed picture.

**Closure.** Operators on the device, the tests `E x` and `R x` preserve `k`-sparsity, and a local
Kraus element (`IsLocalKraus`), such as a coherent query to the table or a classical read of it,
maps `k`-sparse vectors to `(k + 1)`-sparse ones (`Sparse.ctrl_apply`). These are the facts the
fresh-pair bound needs, collected in `SparsityModel`, which `Sparse` satisfies
(`sparsityModel_sparse`).

## Main definitions

* `Cslib.Quantum.PurifiedOracle.IsLocalKraus`: a Kraus family controlled by the table that looks at
  one register, selected by orthogonal projectors on the device.
* `Cslib.Quantum.PurifiedOracle.prodOp`: the product operator `⊗_x M x` on the tables.
* `Cslib.Quantum.PurifiedOracle.occ`: the occupation projector of a set of addresses.
* `Cslib.Quantum.PurifiedOracle.Supported`, `Cslib.Quantum.PurifiedOracle.Sparse`: supported and
  sparse vectors.
* `Cslib.Quantum.PurifiedOracle.SparsityModel`: the sparsity facts used by the fresh-pair bound,
  abstracted over the sparsity predicate.

## Main results

* `Cslib.Quantum.PurifiedOracle.sum_norm_sq_of_kraus`: a Kraus family that adds up to `1` keeps
  the squared norm, `∑ i, ‖K i φ‖² = ‖φ‖²`.
* `Cslib.Quantum.PurifiedOracle.isHermitian_occ`, `Cslib.Quantum.PurifiedOracle.occ_mul_self`,
  `Cslib.Quantum.PurifiedOracle.occ_mul_occ`, `Cslib.Quantum.PurifiedOracle.sum_occ`: the
  occupation projectors form a projective measurement.
* `Cslib.Quantum.PurifiedOracle.R_mul_occ`, `Cslib.Quantum.PurifiedOracle.E_mul_occ`: how the tests
  act on them.
* `Cslib.Quantum.PurifiedOracle.occ_apply_eq_zero_of_supported`,
  `Cslib.Quantum.PurifiedOracle.sparse_iff`: the bridge between supports and occupation.
* `Cslib.Quantum.PurifiedOracle.sum_norm_sq_R_le`: the sparsity bound
  `∑_x ‖R x φ‖² ≤ k ‖φ‖²` for a `k`-sparse `φ`.
* `Cslib.Quantum.PurifiedOracle.Sparse.ctrl_apply`: a local Kraus element adds at most one
  occupied register.
* `Cslib.Quantum.PurifiedOracle.sparsityModel_sparse`: `Sparse` is a sparsity model.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
-/

@[expose] public section

namespace Cslib.Quantum.PurifiedOracle

open Matrix Finset Function TableRegister
open scoped Kronecker

/-! ### Kraus completeness -/

section Kraus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Kraus completeness, vector form**: if `∑ r, (M r)ᴴ M r = 1`, the squared norms of the images
add up to the squared norm. -/
theorem sum_norm_sq_of_kraus {Rep : Type*} [Fintype Rep] (M : Rep → Matrix ι ι ℂ)
    (hM : ∑ r, (M r)ᴴ * M r = 1) (u : EuclideanSpace ℂ ι) :
    ∑ r, ‖(M r).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
  have key : ∀ r, ‖(M r).toEuclideanLin u‖ ^ 2 =
      RCLike.re (inner ℂ u (((M r)ᴴ * M r).toEuclideanLin u)) := fun r => by
    rw [toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  rw [Finset.sum_congr rfl fun r _ => key r, ← map_sum, ← inner_sum, ← LinearMap.sum_apply,
    ← map_sum, hM, Matrix.toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq]

end Kraus

/-! ### Local Kraus families -/

section LocalKraus

variable {X : Type} [Fintype X] [DecidableEq X] {V : X → Type} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)]

/-- **A local Kraus family** `Q r T`, `r : Rep`, of operators on a device `D` controlled by the
table `T`: complete for every table, with orthogonal projectors `A a`, `a : Option X`, summing to
`1` and commuting with every `Q r T`, such that `Q r T * A (some x)` depends on `T` only through
`T x`, and `Q r T * A none` not at all. So `A` selects the one register the family looks at.

A coherent query is the case `Rep = Unit`, with `A` the address decoding on the input wires
(`Cslib.Quantum.PurifiedOracle.isLocalKraus_xorGate`); a classical read at `x` is
`isLocalKraus_read`. -/
structure IsLocalKraus {Rep D : Type} [Fintype Rep] [Fintype D] [DecidableEq D]
    (Q : Rep → Table V → Matrix D D ℂ) (A : Option X → Matrix D D ℂ) : Prop where
  complete : ∀ T, ∑ r, (Q r T)ᴴ * Q r T = 1
  isHermitian : ∀ a, (A a).IsHermitian
  mul_self : ∀ a, A a * A a = A a
  mul_of_ne : ∀ a b, a ≠ b → A a * A b = 0
  sum_eq_one : ∑ a, A a = 1
  commute : ∀ r T a, Commute (Q r T) (A a)
  local_some : ∀ r x (T T' : Table V), T x = T' x → Q r T * A (some x) = Q r T' * A (some x)
  local_none : ∀ r (T T' : Table V), Q r T * A none = Q r T' * A none

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **A classical read is a local Kraus family**: `Q_v(T) = [T x = v] · 1`, with
`A (some x) = 1`. Its controlled operators are the value projectors of register `x`. -/
theorem isLocalKraus_read (x : X) :
    IsLocalKraus (D := D) (fun (v : V x) (T : Table V) => if T x = v then 1 else 0)
      (fun a => if a = some x then 1 else 0) where
  complete T := by
    simp only [apply_ite conjTranspose, conjTranspose_one, conjTranspose_zero, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  isHermitian a := by split_ifs <;> simp [IsHermitian]
  mul_self a := by split_ifs <;> simp
  mul_of_ne a b hab := by
    split_ifs with ha hb <;> simp_all
  sum_eq_one := by
    rw [Finset.sum_ite_eq']
    simp
  commute r T a := by
    split_ifs <;> simp
  local_some r y T T' h := by
    by_cases hy : y = x
    · subst hy
      simp [h]
    · simp [hy]
  local_none r T T' := by simp

omit [DecidableEq X] [∀ x, Fintype (V x)] in
/-- A local Kraus element splits along the projectors `A a`:
`ctrl (Q r) = ∑ a, ctrl (fun T => Q r T * A a)`. -/
theorem IsLocalKraus.ctrl_eq_sum {Rep : Type} [Fintype Rep] {Q : Rep → Table V → Matrix D D ℂ}
    {A : Option X → Matrix D D ℂ} (hQ : IsLocalKraus Q A) (r : Rep) :
    ctrl (Q r) = ∑ a, ctrl fun T => Q r T * A a := by
  rw [← ctrl_sum univ fun a T => Q r T * A a]
  congr 1
  funext T
  rw [← Finset.mul_sum, hQ.sum_eq_one, Matrix.mul_one]

end LocalKraus

/-! ### Product operators on the tables -/

section ProdOp

variable {X : Type*} [Fintype X] {V : X → Type*}

/-- The **product operator** `⊗_x M x` on the tables: its entry at `(T, T')` is
`∏ x, M x (T x) (T' x)`. -/
def prodOp (M : (x : X) → Matrix (V x) (V x) ℂ) : Matrix (Table V) (Table V) ℂ :=
  Matrix.of fun T T' => ∏ x, M x (T x) (T' x)

theorem prodOp_apply (M : (x : X) → Matrix (V x) (V x) ℂ) (T T' : Table V) :
    prodOp M T T' = ∏ x, M x (T x) (T' x) :=
  rfl

theorem conjTranspose_prodOp (M : (x : X) → Matrix (V x) (V x) ℂ) :
    (prodOp M)ᴴ = prodOp fun x => (M x)ᴴ := by
  ext T T'
  simp only [conjTranspose_apply, prodOp_apply, star_prod]

/-- A product operator with a zero factor is zero. -/
theorem prodOp_eq_zero {M : (x : X) → Matrix (V x) (V x) ℂ} (x : X) (hx : M x = 0) :
    prodOp M = 0 := by
  ext T T'
  rw [prodOp_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ x) (by rw [hx, Matrix.zero_apply])

variable [DecidableEq X] [∀ x, Fintype (V x)]

theorem prodOp_mul (M N : (x : X) → Matrix (V x) (V x) ℂ) :
    prodOp M * prodOp N = prodOp fun x => M x * N x := by
  ext T T'
  simp only [Matrix.mul_apply, prodOp_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

variable [∀ x, DecidableEq (V x)]

omit [DecidableEq X] [∀ x, Fintype (V x)] in
@[simp] theorem prodOp_one : prodOp (fun x => (1 : Matrix (V x) (V x) ℂ)) = 1 := by
  ext T T'
  rw [prodOp_apply, Matrix.one_apply]
  by_cases h : T = T'
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (Matrix.one_apply_ne hx)

omit [∀ x, Fintype (V x)] in
/-- An operator on one register is the product operator with the identity elsewhere. -/
theorem tableOp_eq_prodOp (x : X) (M : Matrix (V x) (V x) ℂ) :
    tableOp x M = prodOp (update (fun y => (1 : Matrix (V y) (V y) ℂ)) x M) := by
  ext T T'
  rw [tableOp_apply, prodOp_apply, Fintype.prod_eq_mul_prod_compl x, update_self]
  by_cases h : update T x (T' x) = T'
  · rw [ite_eq_left h, Finset.prod_eq_one, mul_one]
    intro y hy
    have hyx : y ≠ x := by simpa using hy
    rw [update_of_ne hyx, ← congrFun h y, update_of_ne hyx, Matrix.one_apply_eq]
  · rw [ite_eq_right h]
    obtain ⟨y, hyx, hy⟩ : ∃ y, y ≠ x ∧ T y ≠ T' y := by
      by_contra hc
      refine h (funext fun y => ?_)
      by_cases hyx : y = x
      · subst hyx
        rw [update_self]
      · rw [update_of_ne hyx]
        by_contra hy
        exact hc ⟨y, hyx, hy⟩
    rw [Finset.prod_eq_zero (i := y) (by simpa using hyx), mul_zero]
    rw [update_of_ne hyx, Matrix.one_apply_ne hy]

/-- `∑_S ∏_x [x ∈ S ? f x : g x] = ∏_x (f x + g x)`. -/
private theorem sum_prod_ite_mem {R : Type*} [CommSemiring R] (f g : X → R) :
    ∑ S : Finset X, ∏ x, (if x ∈ S then f x else g x) = ∏ x, (f x + g x) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_ite]
  congr 1
  · congr 1
    ext x
    simp
  · congr 1
    ext x
    simp

omit [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] in
/-- The product operators of `fun x => if x ∈ S then M x else N x` add up over `S` to the product
operator of `M + N`. -/
theorem sum_prodOp_ite (M N : (x : X) → Matrix (V x) (V x) ℂ) :
    ∑ S : Finset X, prodOp (fun x => if x ∈ S then M x else N x) = prodOp fun x => M x + N x := by
  ext T T'
  rw [Matrix.sum_apply]
  simp only [prodOp_apply, Matrix.add_apply]
  refine (Finset.sum_congr rfl fun S _ => Finset.prod_congr rfl fun x _ => ?_).trans
    (sum_prod_ite_mem (fun x => M x (T x) (T' x)) (fun x => N x (T x) (T' x)))
  split_ifs <;> rfl

end ProdOp

/-! ### Supported and sparse vectors -/

section Sparse

variable {X : Type} [Fintype X] [DecidableEq X] {V : X → Type} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {D : Type} [Fintype D] [DecidableEq D]

/-- `φ` is **supported on `S`**: it passes the test `E y` at every address `y ∉ S`. -/
def Supported (S : Finset X) (φ : EuclideanSpace ℂ (D × Table V)) : Prop :=
  ∀ y ∉ S, (E V D y).toEuclideanLin φ = φ

/-- `φ` is **`k`-sparse**: a sum of vectors supported on at most `k` addresses. -/
def Sparse (k : ℕ) (φ : EuclideanSpace ℂ (D × Table V)) : Prop :=
  φ ∈ Submodule.span ℂ {ψ | ∃ S : Finset X, S.card ≤ k ∧ Supported S ψ}

/-- The purified state is `0`-sparse. -/
theorem sparse_allPlus [∀ x, Nonempty (V x)] (ψ : EuclideanSpace ℂ D) :
    Sparse 0 (allPlus (V := V) ψ) :=
  Submodule.subset_span ⟨∅, by simp, fun y _ => E_allPlus y ψ⟩

variable {S : Finset X} {k k' : ℕ} {φ ψ : EuclideanSpace ℂ (D × Table V)}

theorem Supported.sparse (h : Supported S φ) (hS : S.card ≤ k) : Sparse k φ :=
  Submodule.subset_span ⟨S, hS, h⟩

theorem Supported.mono {S' : Finset X} (hSS' : S ⊆ S') (h : Supported S φ) : Supported S' φ :=
  fun y hy => h y fun hyS => hy (hSS' hyS)

theorem Sparse.zero : Sparse k (0 : EuclideanSpace ℂ (D × Table V)) :=
  Submodule.zero_mem _

theorem Sparse.add (h : Sparse k φ) (h' : Sparse k ψ) : Sparse k (φ + ψ) :=
  Submodule.add_mem _ h h'

theorem Sparse.sub (h : Sparse k φ) (h' : Sparse k ψ) : Sparse k (φ - ψ) :=
  Submodule.sub_mem _ h h'

theorem Sparse.smul (c : ℂ) (h : Sparse k φ) : Sparse k (c • φ) :=
  Submodule.smul_mem _ c h

theorem Sparse.sum {ι : Type*} {s : Finset ι} {f : ι → EuclideanSpace ℂ (D × Table V)}
    (h : ∀ i ∈ s, Sparse k (f i)) : Sparse k (∑ i ∈ s, f i) :=
  Submodule.sum_mem _ h

theorem Sparse.mono (hk : k ≤ k') (h : Sparse k φ) : Sparse k' φ := by
  unfold Sparse at h ⊢
  refine Submodule.span_mono ?_ h
  rintro ψ ⟨S, hS, hψ⟩
  exact ⟨S, hS.trans hk, hψ⟩

/-- A linear map that sends every vector supported on at most `k` addresses to a `k'`-sparse vector
sends every `k`-sparse vector to a `k'`-sparse vector. -/
theorem Sparse.map_of_supported
    (f : EuclideanSpace ℂ (D × Table V) →ₗ[ℂ] EuclideanSpace ℂ (D × Table V))
    (hf : ∀ (S : Finset X) ψ, S.card ≤ k → Supported S ψ → Sparse k' (f ψ)) (h : Sparse k φ) :
    Sparse k' (f φ) := by
  unfold Sparse at h
  refine (Submodule.span_le (p := (Submodule.span ℂ
    {ψ | ∃ S : Finset X, S.card ≤ k' ∧ Supported S ψ}).comap f)).2 ?_ h
  rintro ψ ⟨S, hS, hψ⟩
  exact hf S ψ hS hψ

/-! #### Closure under the operators of the purified oracle -/

theorem Supported.onDevice_apply (G : Matrix D D ℂ) (h : Supported S φ) :
    Supported S ((onDevice G).toEuclideanLin φ) := fun y hy => by
  rw [toEuclideanLin_comm_apply (E_commute_onDevice y G), h y hy]

/-- A controlled operator that looks only at the registers of `S'` moves the support from `S` to
`S ∪ S'`. -/
theorem Supported.ctrl_apply {K : Table V → Matrix D D ℂ} (S' : Finset X)
    (hK : ∀ T T' : Table V, (∀ x ∈ S', T x = T' x) → K T = K T') (h : Supported S φ) :
    Supported (S ∪ S') ((ctrl K).toEuclideanLin φ) := fun y hy => by
  rw [Finset.mem_union, not_or] at hy
  have hc : Commute (E V D y) (ctrl K) := E_commute_ctrl y fun T T' hT =>
    hK T T' fun x hx => hT x fun hxy => hy.2 (hxy ▸ hx)
  rw [toEuclideanLin_comm_apply hc, h y hy.1]

theorem Sparse.onDevice_apply (G : Matrix D D ℂ) (h : Sparse k φ) :
    Sparse k ((onDevice G).toEuclideanLin φ) :=
  h.map_of_supported _ fun _ _ hS hψ => (hψ.onDevice_apply G).sparse hS

/-- **A local Kraus element adds at most one occupied register.** -/
theorem Sparse.ctrl_apply {Rep : Type} [Fintype Rep] {Q : Rep → Table V → Matrix D D ℂ}
    {A : Option X → Matrix D D ℂ} (hQ : IsLocalKraus Q A) (r : Rep) (h : Sparse k φ) :
    Sparse (k + 1) ((ctrl (Q r)).toEuclideanLin φ) := by
  rw [hQ.ctrl_eq_sum r, map_sum, LinearMap.sum_apply]
  refine Sparse.sum fun a _ => h.map_of_supported _ fun S ψ hS hψ => ?_
  rcases a with _ | x
  · refine (hψ.ctrl_apply ∅ fun T T' _ => hQ.local_none r T T').sparse ?_
    rw [Finset.union_empty]
    omega
  · refine (hψ.ctrl_apply {x} fun T T' hT =>
      hQ.local_some r x T T' (hT x (Finset.mem_singleton_self x))).sparse ?_
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_singleton]
    omega

variable [∀ x, Nonempty (V x)]

theorem Supported.E_apply (x : X) (h : Supported S φ) :
    Supported S ((E V D x).toEuclideanLin φ) := fun y hy => by
  by_cases hyx : y = x
  · subst hyx
    rw [← toEuclideanLin_mul_apply, E_mul_self]
  · rw [toEuclideanLin_comm_apply (E_commute_E hyx), h y hy]

theorem Sparse.E_apply (x : X) (h : Sparse k φ) : Sparse k ((E V D x).toEuclideanLin φ) :=
  h.map_of_supported _ fun _ _ hS hψ => (hψ.E_apply x).sparse hS

theorem Sparse.R_apply (x : X) (h : Sparse k φ) : Sparse k ((R V D x).toEuclideanLin φ) := by
  rw [R, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]
  exact h.sub (h.E_apply x)

end Sparse

/-! ### Occupation projectors -/

section PlusProj

variable {X : Type} {V : X → Type} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
  [∀ x, Nonempty (V x)]

private theorem plusProj_mul_compl (x : X) : plusProj V x * (1 - plusProj V x) = 0 := by
  rw [mul_sub, Matrix.mul_one, plusProj_mul_self, sub_self]

private theorem compl_mul_plusProj (x : X) : (1 - plusProj V x) * plusProj V x = 0 := by
  rw [sub_mul, Matrix.one_mul, plusProj_mul_self, sub_self]

private theorem compl_mul_compl (x : X) :
    (1 - plusProj V x) * (1 - plusProj V x) = 1 - plusProj V x := by
  rw [sub_mul, Matrix.one_mul, plusProj_mul_compl, sub_zero]

end PlusProj

section Occupation

variable {X : Type} [Fintype X] [DecidableEq X] {V : X → Type} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {D : Type} [Fintype D] [DecidableEq D]

variable (V) in
/-- The factor of `occ V D S` on the register `x`: the projector `1 - |+⟩⟨+|` onto the occupied
states if `x ∈ S`, and `|+⟩⟨+|` otherwise. -/
noncomputable def occFactor (S : Finset X) (x : X) : Matrix (V x) (V x) ℂ :=
  if x ∈ S then 1 - plusProj V x else plusProj V x

variable (V D) in
/-- The **occupation projector** of a set `S` of addresses: `1 - |+⟩⟨+|` on the registers of `S`
and `|+⟩⟨+|` on the others, informally `Π_{x ∈ S} R x · Π_{x ∉ S} E x` (see `R_mul_occ` and
`E_mul_occ`). The registers of `S`, and only those, are occupied. -/
noncomputable def occ (S : Finset X) : Matrix (D × Table V) (D × Table V) ℂ :=
  (1 : Matrix D D ℂ) ⊗ₖ prodOp (occFactor V S)

omit [∀ x, DecidableEq (V x)] in
/-- Operators on the tables alone multiply factor by factor. -/
private theorem one_kronecker_prodOp_mul (M N : (x : X) → Matrix (V x) (V x) ℂ) :
    ((1 : Matrix D D ℂ) ⊗ₖ prodOp M) * ((1 : Matrix D D ℂ) ⊗ₖ prodOp N) =
      (1 : Matrix D D ℂ) ⊗ₖ prodOp fun x => M x * N x := by
  rw [← mul_kronecker_mul, Matrix.one_mul, prodOp_mul]

omit [Fintype D] in
private theorem E_eq_one_kronecker_prodOp (x : X) :
    E V D x = (1 : Matrix D D ℂ) ⊗ₖ prodOp (update (fun y => (1 : Matrix (V y) (V y) ℂ)) x
      (plusProj V x)) := by
  rw [E, onRegister, tableOp_eq_prodOp]

omit [Fintype D] in
theorem isHermitian_occ (S : Finset X) : (occ V D S).IsHermitian := by
  rw [IsHermitian, occ, conjTranspose_kronecker, conjTranspose_one, conjTranspose_prodOp]
  congr 2
  funext x
  simp only [occFactor]
  split_ifs
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_plusProj]
  · rw [conjTranspose_plusProj]

/-- `occ V D S` commutes with every operator on the device. -/
theorem occ_commute_onDevice (S : Finset X) (G : Matrix D D ℂ) :
    Commute (occ V D S) (onDevice G) := by
  rw [Commute, SemiconjBy, occ, onDevice, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

variable [∀ x, Nonempty (V x)]

omit [Fintype X] in
private theorem occFactor_mul_self (S : Finset X) (x : X) :
    occFactor V S x * occFactor V S x = occFactor V S x := by
  simp only [occFactor]
  split_ifs
  · exact compl_mul_compl x
  · exact plusProj_mul_self x

theorem occ_mul_self (S : Finset X) : occ V D S * occ V D S = occ V D S := by
  rw [occ, one_kronecker_prodOp_mul]
  simp only [occFactor_mul_self]

/-- **The occupation projectors are pairwise orthogonal.** -/
theorem occ_mul_occ {S S' : Finset X} (h : S ≠ S') : occ V D S * occ V D S' = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, ¬(x ∈ S ↔ x ∈ S') := by
    by_contra hc
    exact h (Finset.ext fun x => not_not.1 (not_exists.1 hc x))
  rw [occ, occ, one_kronecker_prodOp_mul, prodOp_eq_zero x, kronecker_zero]
  simp only [occFactor]
  by_cases hS : x ∈ S
  · rw [ite_eq_left hS, ite_eq_right fun hS' => hx ⟨fun _ => hS', fun _ => hS⟩,
      compl_mul_plusProj]
  · rw [ite_eq_right hS, ite_eq_left (by tauto), plusProj_mul_compl]

omit [Fintype D] [∀ x, Nonempty (V x)] in
/-- **The occupation projectors add up to the identity.** -/
theorem sum_occ : ∑ S : Finset X, occ V D S = 1 := by
  have h : ∀ B : Finset X → Matrix (Table V) (Table V) ℂ,
      ∑ S, (1 : Matrix D D ℂ) ⊗ₖ B S = (1 : Matrix D D ℂ) ⊗ₖ ∑ S, B S := by
    intro B
    ext p q
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
  simp only [occ]
  rw [h, show (∑ S : Finset X, prodOp (occFactor V S)) = ∑ S : Finset X,
    prodOp (fun x => if x ∈ S then 1 - plusProj V x else plusProj V x) from rfl, sum_prodOp_ite]
  simp only [sub_add_cancel, prodOp_one, one_kronecker_one]

/-- **The test `E x` on an occupation projector**: it kills it if `x ∈ S` and fixes it otherwise. -/
theorem E_mul_occ (x : X) (S : Finset X) :
    E V D x * occ V D S = if x ∈ S then 0 else occ V D S := by
  rw [E_eq_one_kronecker_prodOp, occ, one_kronecker_prodOp_mul]
  split_ifs with hx
  · rw [prodOp_eq_zero x, kronecker_zero]
    rw [update_self, occFactor, ite_eq_left hx, plusProj_mul_compl]
  · congr 2
    funext y
    by_cases hyx : y = x
    · subst hyx
      rw [update_self, occFactor, ite_eq_right hx, plusProj_mul_self]
    · rw [update_of_ne hyx, Matrix.one_mul]

theorem occ_mul_E (x : X) (S : Finset X) :
    occ V D S * E V D x = if x ∈ S then 0 else occ V D S := by
  have h := congrArg conjTranspose (E_mul_occ (V := V) (D := D) x S)
  rw [conjTranspose_mul, (isHermitian_E x).eq, (isHermitian_occ S).eq] at h
  rw [h]
  split_ifs
  · exact conjTranspose_zero
  · exact (isHermitian_occ S).eq

/-- **The test `R x` on an occupation projector**: it fixes it if `x ∈ S` and kills it
otherwise. -/
theorem R_mul_occ (x : X) (S : Finset X) :
    R V D x * occ V D S = if x ∈ S then occ V D S else 0 := by
  rw [R, sub_mul, Matrix.one_mul, E_mul_occ]
  split_ifs <;> simp

theorem occ_mul_R (x : X) (S : Finset X) :
    occ V D S * R V D x = if x ∈ S then occ V D S else 0 := by
  rw [R, mul_sub, Matrix.mul_one, occ_mul_E]
  split_ifs <;> simp

theorem E_commute_occ (x : X) (S : Finset X) : Commute (E V D x) (occ V D S) := by
  rw [Commute, SemiconjBy, E_mul_occ, occ_mul_E]

theorem R_commute_occ (x : X) (S : Finset X) : Commute (R V D x) (occ V D S) := by
  rw [Commute, SemiconjBy, R_mul_occ, occ_mul_R]

/-! #### Occupation projectors on vectors -/

omit [∀ x, Nonempty (V x)] in
/-- A vector is the sum of its occupation components. -/
theorem sum_occ_apply (φ : EuclideanSpace ℂ (D × Table V)) :
    ∑ S : Finset X, (occ V D S).toEuclideanLin φ = φ := by
  rw [← LinearMap.sum_apply, ← map_sum, sum_occ, Matrix.toLpLin_one, LinearMap.id_apply]

theorem occ_occ_apply (S : Finset X) (φ : EuclideanSpace ℂ (D × Table V)) :
    (occ V D S).toEuclideanLin ((occ V D S).toEuclideanLin φ) = (occ V D S).toEuclideanLin φ := by
  rw [← toEuclideanLin_mul_apply, occ_mul_self]

/-- **The occupation components are orthogonal.** -/
theorem inner_occ_occ {S S' : Finset X} (h : S ≠ S') (φ ψ : EuclideanSpace ℂ (D × Table V)) :
    inner ℂ ((occ V D S).toEuclideanLin φ) ((occ V D S').toEuclideanLin ψ) = 0 := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    (isHermitian_occ S).eq, ← toEuclideanLin_mul_apply, occ_mul_occ h, map_zero,
    LinearMap.zero_apply, inner_zero_right]

/-- **Pythagoras for the occupation components**: `∑_S ‖occ S φ‖² = ‖φ‖²`. -/
theorem sum_norm_sq_occ (φ : EuclideanSpace ℂ (D × Table V)) :
    ∑ S : Finset X, ‖(occ V D S).toEuclideanLin φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  refine sum_norm_sq_of_kraus _ ?_ φ
  simp only [(isHermitian_occ _).eq, occ_mul_self]
  exact sum_occ

/-- The occupation component of `S` is supported on `S`. -/
theorem supported_occ (S : Finset X) (φ : EuclideanSpace ℂ (D × Table V)) :
    Supported S ((occ V D S).toEuclideanLin φ) := fun y hy => by
  rw [← toEuclideanLin_mul_apply, E_mul_occ, ite_eq_right hy]

/-- `‖R x φ‖²` is the weight of `φ` on the occupation components that occupy `x`. -/
theorem norm_sq_R_eq_sum_occ (x : X) (φ : EuclideanSpace ℂ (D × Table V)) :
    ‖(R V D x).toEuclideanLin φ‖ ^ 2 =
      ∑ S : Finset X, if x ∈ S then ‖(occ V D S).toEuclideanLin φ‖ ^ 2 else 0 := by
  rw [← sum_norm_sq_occ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← toEuclideanLin_mul_apply, occ_mul_R]
  split_ifs <;> simp

/-- **The number operator** `N = ∑_x R x` acts on the occupation component of `S` as `|S|`:
`∑_x ‖R x φ‖² = ∑_S |S| ‖occ S φ‖²`. -/
theorem sum_norm_sq_R_eq (φ : EuclideanSpace ℂ (D × Table V)) :
    ∑ x, ‖(R V D x).toEuclideanLin φ‖ ^ 2 =
      ∑ S : Finset X, (S.card : ℝ) * ‖(occ V D S).toEuclideanLin φ‖ ^ 2 := by
  simp only [norm_sq_R_eq_sum_occ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-! #### Supports and occupation -/

/-- **A vector supported on `S` has no weight on `occ S'` unless `S' ⊆ S`.** -/
theorem occ_apply_eq_zero_of_supported {S S' : Finset X} {φ : EuclideanSpace ℂ (D × Table V)}
    (hφ : Supported S φ) (h : ¬S' ⊆ S) : (occ V D S').toEuclideanLin φ = 0 := by
  obtain ⟨x, hxS', hxS⟩ := Finset.not_subset.1 h
  rw [← hφ x hxS, ← toEuclideanLin_mul_apply, occ_mul_E, ite_eq_left hxS', map_zero,
    LinearMap.zero_apply]

/-- **A `k`-sparse vector has no weight on more than `k` occupied registers.** -/
theorem occ_apply_eq_zero_of_sparse {k : ℕ} {S : Finset X} {φ : EuclideanSpace ℂ (D × Table V)}
    (hφ : Sparse k φ) (hS : k < S.card) : (occ V D S).toEuclideanLin φ = 0 := by
  unfold Sparse at hφ
  refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker (occ V D S).toEuclideanLin)).2
    ?_ hφ)
  rintro ψ ⟨S', hS', hψ⟩
  exact LinearMap.mem_ker.2 (occ_apply_eq_zero_of_supported hψ
    fun hsub => absurd ((Finset.card_le_card hsub).trans hS') (not_le.2 hS))

/-- **Sparsity is occupation**: `φ` is `k`-sparse iff it has no weight on more than `k` occupied
registers. -/
theorem sparse_iff {k : ℕ} {φ : EuclideanSpace ℂ (D × Table V)} :
    Sparse k φ ↔ ∀ S : Finset X, k < S.card → (occ V D S).toEuclideanLin φ = 0 := by
  refine ⟨fun h S hS => occ_apply_eq_zero_of_sparse h hS, fun h => ?_⟩
  rw [← sum_occ_apply (D := D) φ]
  refine Sparse.sum fun S _ => ?_
  by_cases hS : k < S.card
  · rw [h S hS]
    exact Sparse.zero
  · exact (supported_occ S φ).sparse (not_lt.1 hS)

/-- **The sparsity bound** (fact 2): for a `k`-sparse vector, `∑_x ‖R x φ‖² ≤ k ‖φ‖²`. -/
theorem sum_norm_sq_R_le {k : ℕ} {φ : EuclideanSpace ℂ (D × Table V)} (hφ : Sparse k φ) :
    ∑ x, ‖(R V D x).toEuclideanLin φ‖ ^ 2 ≤ k * ‖φ‖ ^ 2 := by
  rw [sum_norm_sq_R_eq, ← sum_norm_sq_occ (D := D) φ, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : k < S.card
  · rw [occ_apply_eq_zero_of_sparse hφ hS]
    simp
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.1 hS) (sq_nonneg _)

end Occupation

/-! ### Sparsity models -/

section SparsityModel

variable {X : Type} [Fintype X] [DecidableEq X] {V : X → Type} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)]

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The sparsity facts** used by the fresh-pair bound, abstracted over the sparsity predicate
`Sp k`: it is monotone in `k`, preserved by operators on the device and by the tests, raised by at
most one by a local Kraus element, and it bounds the number operator, `∑_x ‖R x φ‖² ≤ k ‖φ‖²`.
`sparsityModel_sparse` provides them for the `k`-sparse vectors. -/
structure SparsityModel (Sp : ℕ → EuclideanSpace ℂ (D × Table V) → Prop) : Prop where
  mono : ∀ {k k' : ℕ} {φ}, k ≤ k' → Sp k φ → Sp k' φ
  map_onDevice : ∀ {k : ℕ} {φ} (G : Matrix D D ℂ), Sp k φ → Sp k ((onDevice G).toEuclideanLin φ)
  map_E : ∀ {k : ℕ} {φ} (x : X), Sp k φ → Sp k ((E V D x).toEuclideanLin φ)
  map_R : ∀ {k : ℕ} {φ} (x : X), Sp k φ → Sp k ((R V D x).toEuclideanLin φ)
  map_ctrl : ∀ {Rep : Type} [Fintype Rep] {Q : Rep → Table V → Matrix D D ℂ}
    {A : Option X → Matrix D D ℂ}, IsLocalKraus Q A → ∀ {k : ℕ} {φ} (r : Rep), Sp k φ →
      Sp (k + 1) ((ctrl (Q r)).toEuclideanLin φ)
  sum_R : ∀ {k : ℕ} {φ}, Sp k φ → ∑ x, ‖(R V D x).toEuclideanLin φ‖ ^ 2 ≤ k * ‖φ‖ ^ 2

/-- A `0`-sparse vector passes every test. -/
theorem SparsityModel.R_apply_eq_zero
    {Sp : ℕ → EuclideanSpace ℂ (D × Table V) → Prop} (hSp : SparsityModel Sp)
    {φ : EuclideanSpace ℂ (D × Table V)} (h : Sp 0 φ) (x : X) :
    (R V D x).toEuclideanLin φ = 0 := by
  have h1 := hSp.sum_R h
  simp only [Nat.cast_zero, zero_mul] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1
    (le_antisymm h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)) x (Finset.mem_univ x)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- **The `k`-sparse vectors form a sparsity model.** -/
theorem sparsityModel_sparse [∀ x, Nonempty (V x)] : SparsityModel (V := V) (D := D) Sparse where
  mono hk h := h.mono hk
  map_onDevice G h := h.onDevice_apply G
  map_E x h := h.E_apply x
  map_R x h := h.R_apply x
  map_ctrl hQ := fun r h => h.ctrl_apply hQ r
  sum_R h := sum_norm_sq_R_le h

end SparsityModel

end Cslib.Quantum.PurifiedOracle
