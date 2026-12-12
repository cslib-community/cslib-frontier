/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Database
public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Occupation
public import CslibFrontier.Foundations.Quantum.Bipartite

/-!
# The compressed oracle is the purified oracle, conjugated by `F^{⊗X}`

[Don, Fehr, Majenz, Schaffner, Theorem 4.3.1][DonFehrMajenzSchaffner2022], in linear algebra: the
compressed oracle of [Zhandry][Zhandry2019] is the purified random oracle of
`Cslib.Quantum.PurifiedOracle`, read through an isometry.

**The embedding.** A table `T : (x : X) → V x` is a database whose every register holds a value,
`|T⟩ ↦ |some ∘ T⟩` (`embedSome`). Followed by `F` on every register, this is the isometry
`J : ℂ^{D × Table V} → ℂ^{D × Database V}` (`J`, with `Jᴴ J = 1`). It maps the purified state
`ψ ⊗ |+⟩^X` to `ψ ⊗ |⊥ … ⊥⟩` (`J_allPlus`). Conjugation by `F^{⊗X}` on the database (`FAllD`)
turns an operator `M` on one register into `F M F` (`FAllD_mul_onRegister_mul_FAllD`).

**The no-`plus` subspace.** `NoPlus φ` says that no register of `φ` has a component along `|plus⟩`.
After `F^{⊗X}` it says that no register holds `⊥`, so the range of `J` is exactly the no-`plus`
subspace (`range_J`). Every operator that commutes with the projectors onto `|plus⟩` preserves it
(`NoPlus.of_commute`): the operators on the device, and the query.

**The query.** On a database `b`, the classical query `dbQuery addr C C₀ b` applies `C c x (b x)`
on a control `c` with the address `x`, and the compressed query of `Database.lean` is
`F^{⊗X} · ctrl (dbQuery addr C C₀) · F^{⊗X}` (`tableQuery_eq`). The purified query is the classical
query of the table `some ∘ T` (`purifiedQuery`), so the compressed query intertwines with it through
`J` (`tableQuery_mul_J`, and `query_mul_J_submatrix` in the index order of `Database.lean`). The
compressed query is stated on `(Ctrl × Dev) × Database V`, the layout of
`Cslib.Quantum.TableRegister` with the device `Ctrl × Dev` (`tableQuery`).

**The classical read.** A read at `x` with the default `d` and the reply `h` is the Kraus operator
`readKraus x d h = F (|some h⟩⟨some h| + [h = d] |⊥⟩⟨⊥|) F` on register `x`: the reply of a
register is its value, and `⊥` replies `d`. The Kraus operators are complete, and they intertwine
with the value projectors of the purified oracle (`readKraus_mul_J`). On the no-`plus` subspace a
read is the *lock* `L x h = F |some h⟩⟨some h| F` on register `x` (`readKraus_apply_of_noPlus`),
which commutes with every query (`commute_L_tableQuery`), preserves the no-`plus` subspace, and
leaves register `x` in `|some h⟩` up to a squared norm `2 / |V x|`
(`norm_sq_onRegister_one_sub_single_L_apply_le`, the paper's eq. (8)).

## Main definitions

* `Cslib.Quantum.CompressedOracle.plusProj`: the projector `|plus⟩⟨plus|` on one register.
* `Cslib.Quantum.CompressedOracle.FAllD`: `F^{⊗X}` on the database, next to a device.
* `Cslib.Quantum.CompressedOracle.embedSome`, `Cslib.Quantum.CompressedOracle.J`: the embedding
  of the tables into the databases, and the isometry `J`;
  `Cslib.Quantum.CompressedOracle.JIsometry`, the same as a linear isometry.
* `Cslib.Quantum.CompressedOracle.NoPlus`: the no-`plus` subspace.
* `Cslib.Quantum.CompressedOracle.dbQuery`, `Cslib.Quantum.CompressedOracle.purifiedQuery`: the
  query to a classical database, and to a table.
* `Cslib.Quantum.CompressedOracle.tableQuery`: the compressed query of `Database.lean`, reindexed.
* `Cslib.Quantum.CompressedOracle.readKraus`, `Cslib.Quantum.CompressedOracle.L`: the classical
  read, and the read lock.

## Main results

* `Cslib.Quantum.CompressedOracle.conjTranspose_J_mul_J`,
  `Cslib.Quantum.CompressedOracle.J_allPlus`,
  `Cslib.Quantum.CompressedOracle.onDevice_mul_J`: `J` is an isometry, it maps the purified state
  to the empty database, and it commutes with the device.
* `Cslib.Quantum.CompressedOracle.range_J`: the range of `J` is the no-`plus` subspace.
* `Cslib.Quantum.CompressedOracle.NoPlus.of_commute`,
  `Cslib.Quantum.CompressedOracle.NoPlus.tableQuery_apply`,
  `Cslib.Quantum.CompressedOracle.NoPlus.onDevice_apply`: the subspace is preserved.
* `Cslib.Quantum.CompressedOracle.tableQuery_eq`: the compressed query is the classical query,
  conjugated by `F^{⊗X}`.
* `Cslib.Quantum.CompressedOracle.tableQuery_mul_J`,
  `Cslib.Quantum.CompressedOracle.query_mul_J_submatrix`: **DFMS Theorem 4.3.1**, the query
  intertwining.
* `Cslib.Quantum.CompressedOracle.sum_conjTranspose_readKraus_mul_readKraus`,
  `Cslib.Quantum.CompressedOracle.readKraus_mul_J`: the read is a complete measurement and
  intertwines with the value projectors.
* `Cslib.Quantum.CompressedOracle.readKraus_apply_of_noPlus`,
  `Cslib.Quantum.CompressedOracle.commute_L_tableQuery`,
  `Cslib.Quantum.CompressedOracle.NoPlus.L_apply`,
  `Cslib.Quantum.CompressedOracle.norm_sq_onRegister_one_sub_single_L_apply_le`: the read lock.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum Random-Oracle
  Model*][DonFehrMajenzSchaffner2022]
-/

@[expose] public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Function
open Cslib.Crypto.QROM (uniformSome uniformSome_apply_some uniformSome_apply_none)
open TableRegister hiding valueProj
open scoped Kronecker InnerProductSpace

/-! ### Matrices -/

private theorem single_self_eq_diagonal {ι : Type*} [DecidableEq ι] (w : ι) :
    Matrix.single w w (1 : ℂ) = diagonal fun w' => if w' = w then 1 else 0 := by
  ext i j
  rw [single_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = w
    · subst hi
      simp
    · simp [hi, Ne.symm hi]
  · rw [ite_eq_right hij, ite_eq_right fun h => hij (h.1.symm.trans h.2)]

/-- For self-adjoint projectors `P`, `Q` with `Q P Q = c Q`, `‖P Q φ‖² = c ‖Q φ‖²`. -/
theorem norm_sq_proj_apply_proj {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} {c : ℝ} (hP : Pᴴ = P) (hPP : P * P = P) (hQ : Qᴴ = Q)
    (hQQ : Q * Q = Q) (hQPQ : Q * P * Q = (c : ℂ) • Q) (φ : EuclideanSpace ℂ n) :
    ‖P.toEuclideanLin (Q.toEuclideanLin φ)‖ ^ 2 = c * ‖Q.toEuclideanLin φ‖ ^ 2 := by
  have e1 : ⟪P.toEuclideanLin (Q.toEuclideanLin φ), P.toEuclideanLin (Q.toEuclideanLin φ)⟫_ℂ =
      ⟪Q.toEuclideanLin φ, P.toEuclideanLin (Q.toEuclideanLin φ)⟫_ℂ := by
    rw [inner_toEuclideanLin_left, hP, ← toEuclideanLin_mul_apply P P, hPP]
  have e2 : ⟪Q.toEuclideanLin φ, P.toEuclideanLin (Q.toEuclideanLin φ)⟫_ℂ =
      (c : ℂ) * ⟪φ, Q.toEuclideanLin φ⟫_ℂ := by
    rw [inner_toEuclideanLin_left, hQ, ← toEuclideanLin_mul_apply P Q,
      ← toEuclideanLin_mul_apply Q (P * Q), ← Matrix.mul_assoc, hQPQ, map_smul,
      LinearMap.smul_apply, inner_smul_right]
  have e3 : ⟪Q.toEuclideanLin φ, Q.toEuclideanLin φ⟫_ℂ = ⟪φ, Q.toEuclideanLin φ⟫_ℂ := by
    rw [inner_toEuclideanLin_left, hQ, ← toEuclideanLin_mul_apply Q Q, hQQ]
  have key : ⟪P.toEuclideanLin (Q.toEuclideanLin φ), P.toEuclideanLin (Q.toEuclideanLin φ)⟫_ℂ =
      (c : ℂ) * ⟪Q.toEuclideanLin φ, Q.toEuclideanLin φ⟫_ℂ := by
    rw [e1, e2, e3]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), key,
    RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul]

/-! ### One register -/

section Register

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- The projector `|plus⟩⟨plus|` onto the uniform vector of one register. -/
noncomputable def plusProj : Matrix (Option V) (Option V) ℂ :=
  vecMulVec (uniformSome V).ofLp (star (uniformSome V).ofLp)

variable {V}

private theorem F_apply_none_right (i : Option V) : F V i none = (uniformSome V).ofLp i := by
  rw [F_apply]
  cases i <;> simp [amp]

private theorem F_apply_none_left (j : Option V) : F V none j = (uniformSome V).ofLp j := by
  rw [F_apply]
  cases j <;> simp [amp]

/-- `F |⊥⟩⟨⊥| F = |plus⟩⟨plus|`: `F` swaps `⊥` and `plus`. -/
theorem F_mul_single_none_mul_F : F V * Matrix.single none none 1 * F V = plusProj V := by
  have hFS (i k : Option V) :
      ((F V * Matrix.single none none (1 : ℂ) : Matrix (Option V) (Option V) ℂ)) i k =
      if k = none then (uniformSome V).ofLp i else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single none]
    · rw [single_apply, F_apply_none_right]
      by_cases hk : k = none
      · simp [hk]
      · simp [hk, Ne.symm hk]
    · intro l _ hl
      rw [single_apply, ite_eq_right fun h => hl h.1.symm, mul_zero]
    · simp
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single none]
  · rw [hFS, ite_eq_left rfl, F_apply_none_left, plusProj, vecMulVec_apply, Pi.star_apply]
    cases j <;> simp
  · intro k _ hk
    rw [hFS, ite_eq_right hk, zero_mul]
  · simp

private theorem single_mul_F_mul_single (h : V) :
    Matrix.single (some h) (some h) (1 : ℂ) * F V * Matrix.single (some h) (some h) 1 =
      F V (some h) (some h) • Matrix.single (some h) (some h) 1 := by
  simp only [single_mul_mul_single, smul_single, smul_eq_mul, one_mul, mul_one]

private theorem conjTranspose_F_mul_mul_F {M : Matrix (Option V) (Option V) ℂ} (hM : Mᴴ = M) :
    (F V * M * F V)ᴴ = F V * M * F V := by
  rw [conjTranspose_mul, conjTranspose_mul, F_conjTranspose, hM, Matrix.mul_assoc]

private theorem F_mul_mul_F_mul_self [Nonempty V] {M : Matrix (Option V) (Option V) ℂ}
    (hM : M * M = M) : F V * M * F V * (F V * M * F V) = F V * M * F V := by
  calc F V * M * F V * (F V * M * F V) = F V * M * (F V * F V) * M * F V := by
        simp only [Matrix.mul_assoc]
    _ = F V * M * F V := by
        rw [F_mul_self, Matrix.mul_one, Matrix.mul_assoc (F V) M M, hM]

/-- `B (1 - E) B = (1 - a²) B` for `B = F E F`, if `E` is a projector with `E F E = a E`. -/
private theorem FEF_mul_one_sub_mul_FEF_of [Nonempty V] {E : Matrix (Option V) (Option V) ℂ}
    {a : ℂ} (hEE : E * E = E) (hEFE : E * F V * E = a • E) :
    F V * E * F V * (1 - E) * (F V * E * F V) = (1 - a ^ 2) • (F V * E * F V) := by
  have hBEB : F V * E * F V * E * (F V * E * F V) = a ^ 2 • (F V * E * F V) := by
    calc F V * E * F V * E * (F V * E * F V) = F V * (E * F V * E) * F V * E * F V := by
          simp only [Matrix.mul_assoc]
      _ = a • (F V * (E * F V * E) * F V) := by
          conv_lhs => rw [hEFE]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = a ^ 2 • (F V * E * F V) := by
          rw [hEFE]
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq, Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, F_mul_mul_F_mul_self hEE, hBEB, sub_smul,
    one_smul]

/-- `B (1 - E) B = (2/|V| - 1/|V|²) B`, for `E = |some h⟩⟨some h|` and `B = F E F`. -/
private theorem FEF_mul_one_sub_mul_FEF [Nonempty V] (h : V) :
    F V * Matrix.single (some h) (some h) 1 * F V * (1 - Matrix.single (some h) (some h) 1) *
        (F V * Matrix.single (some h) (some h) 1 * F V) =
      ((2 * (Fintype.card V : ℝ)⁻¹ - (Fintype.card V : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) •
        (F V * Matrix.single (some h) (some h) 1 * F V) := by
  rw [FEF_mul_one_sub_mul_FEF_of (by rw [single_mul_single_same, mul_one])
    (single_mul_F_mul_single h), F_apply_some_self]
  congr 1
  push_cast
  ring

end Register

/-! ### Operators on the tables -/

section Tables

variable {X : Type*} [Fintype X] [DecidableEq X] {W : X → Type*} [∀ x, Fintype (W x)]
  [∀ x, DecidableEq (W x)]

/-- Conjugating an operator on one register by `⊗ₓ A x`, with every `A x` an involution. -/
private theorem prodOp_mul_tableOp_mul_prodOp (A : (x : X) → Matrix (W x) (W x) ℂ)
    (hA : ∀ x, A x * A x = 1) (x : X) (M : Matrix (W x) (W x) ℂ) :
    PurifiedOracle.prodOp A * tableOp x M * PurifiedOracle.prodOp A =
      tableOp x (A x * M * A x) := by
  rw [PurifiedOracle.tableOp_eq_prodOp, PurifiedOracle.tableOp_eq_prodOp,
    PurifiedOracle.prodOp_mul, PurifiedOracle.prodOp_mul]
  congr 1
  funext y
  by_cases hy : y = x
  · subst hy
    simp only [update_self]
  · simp only [update_of_ne hy, Matrix.mul_one, hA]

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [∀ x, Fintype (W x)] [Fintype D] in
theorem onRegister_diagonal (x : X) (f : W x → ℂ) :
    onRegister (D := D) x (diagonal f) = ctrl fun T => f (T x) • (1 : Matrix D D ℂ) := by
  ext ⟨d, T⟩ ⟨d', T'⟩
  simp only [onRegister, kronecker_apply, tableOp_apply, ctrl_apply, diagonal_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hT : T = T'
  · subst hT
    rw [ite_eq_left (update_eq_self x T), ite_eq_left rfl, ite_eq_left rfl, mul_comm]
  · rw [ite_eq_right hT]
    by_cases h1 : update T x (T' x) = T'
    · have h2 : T x ≠ T' x := fun h2 => hT (by rw [← h1, ← h2, update_eq_self])
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, mul_zero]

omit [∀ x, Fintype (W x)] [Fintype D] in
private theorem onRegister_single (x : X) (w : W x) :
    onRegister (D := D) x (Matrix.single w w 1) = TableRegister.valueProj x w := by
  rw [single_self_eq_diagonal, onRegister_diagonal, TableRegister.valueProj]
  congr 1
  funext T
  split_ifs <;> simp

omit [∀ x, Fintype (W x)] [Fintype D] in
private theorem onRegister_smul (x : X) (c : ℂ) (M : Matrix (W x) (W x) ℂ) :
    onRegister (D := D) x (c • M) = c • onRegister x M := by
  simp only [onRegister, tableOp_smul, kronecker_smul]

/-- A device operator controlled by register `x` alone, as a sum over its values. -/
private theorem ctrl_eval_eq_sum (x : X) (K : W x → Matrix D D ℂ) :
    ctrl (fun T : Table W => K (T x)) =
      ∑ w, onDevice (W := W) (K w) * TableRegister.valueProj x w := by
  simp only [TableRegister.valueProj, onDevice_eq_ctrl, ctrl_mul]
  rw [← ctrl_sum]
  congr 1
  funext T
  simp only [mul_ite, Matrix.mul_one, Matrix.mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

end Tables

/-! ### `F` on every register -/

section FAll

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)]

omit [DecidableEq X] in
private theorem FAll_eq_prodOp : FAll V = PurifiedOracle.prodOp fun x => F (V x) :=
  rfl

omit [DecidableEq X] in
theorem conjTranspose_FAll : (FAll V)ᴴ = FAll V := by
  rw [FAll_eq_prodOp, PurifiedOracle.conjTranspose_prodOp]
  simp only [F_conjTranspose]

variable [∀ x, Nonempty (V x)]

/-- `F^{⊗X}` is an involution. -/
theorem FAll_mul_self : FAll V * FAll V = 1 := by
  rw [FAll_eq_prodOp, PurifiedOracle.prodOp_mul]
  simp only [F_mul_self]
  exact PurifiedOracle.prodOp_one

/-- Conjugating an operator on register `x` by `F^{⊗X}` conjugates it by `F`. -/
theorem FAll_mul_tableOp_mul_FAll (x : X) (M : Matrix (Option (V x)) (Option (V x)) ℂ) :
    FAll V * tableOp x M * FAll V = tableOp x (F (V x) * M * F (V x)) :=
  prodOp_mul_tableOp_mul_prodOp _ (fun _ => F_mul_self) x M

end FAll

section FAllD

variable {D : Type*} [Fintype D] [DecidableEq D] {X : Type*} [Fintype X] [DecidableEq X]
  {V : X → Type*} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]

variable (D V) in
/-- `F^{⊗X}` on the database, next to a device `D`: `1 ⊗ F^{⊗X}`. -/
noncomputable def FAllD : Matrix (D × Database V) (D × Database V) ℂ :=
  (1 : Matrix D D ℂ) ⊗ₖ FAll V

omit [Fintype D] [DecidableEq X] in
theorem conjTranspose_FAllD : (FAllD D V)ᴴ = FAllD D V := by
  rw [FAllD, conjTranspose_kronecker, conjTranspose_one, conjTranspose_FAll]

theorem FAllD_commute_onDevice (G : Matrix D D ℂ) :
    Commute (FAllD D V) (onDevice (W := fun x => Option (V x)) G) := by
  rw [Commute, SemiconjBy, FAllD, onDevice, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

variable [∀ x, Nonempty (V x)]

theorem FAllD_mul_self : FAllD D V * FAllD D V = 1 := by
  rw [FAllD, ← mul_kronecker_mul, Matrix.one_mul, FAll_mul_self, one_kronecker_one]

/-- **Conjugation by `F^{⊗X}`**: an operator `M` on register `x` becomes `F M F`. -/
theorem FAllD_mul_onRegister_mul_FAllD (x : X) (M : Matrix (Option (V x)) (Option (V x)) ℂ) :
    FAllD D V * onRegister (D := D) (W := fun x => Option (V x)) x M * FAllD D V =
      onRegister x (F (V x) * M * F (V x)) := by
  rw [FAllD, onRegister, onRegister, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, FAll_mul_tableOp_mul_FAll]

private theorem conj_mul_conj (A B : Matrix (D × Database V) (D × Database V) ℂ) :
    FAllD D V * A * FAllD D V * (FAllD D V * B * FAllD D V) = FAllD D V * (A * B) * FAllD D V := by
  calc FAllD D V * A * FAllD D V * (FAllD D V * B * FAllD D V) =
        FAllD D V * A * (FAllD D V * FAllD D V) * B * FAllD D V := by
        simp only [Matrix.mul_assoc]
    _ = FAllD D V * (A * B) * FAllD D V := by
        rw [FAllD_mul_self, Matrix.mul_one, Matrix.mul_assoc (FAllD D V) A B]

omit [∀ x, Nonempty (V x)] in
private theorem conjTranspose_conj {A : Matrix (D × Database V) (D × Database V) ℂ}
    (hA : Aᴴ = A) : (FAllD D V * A * FAllD D V)ᴴ = FAllD D V * A * FAllD D V := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_FAllD, hA, Matrix.mul_assoc]

private theorem commute_conj {A B : Matrix (D × Database V) (D × Database V) ℂ}
    (h : Commute A B) : Commute (FAllD D V * A * FAllD D V) (FAllD D V * B * FAllD D V) := by
  rw [Commute, SemiconjBy, conj_mul_conj, conj_mul_conj, h.eq]

private theorem FAllD_toEuclideanLin_eq_zero_iff (w : EuclideanSpace ℂ (D × Database V)) :
    (FAllD D V).toEuclideanLin w = 0 ↔ w = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have h' := congrArg (FAllD D V).toEuclideanLin h
  rwa [← toEuclideanLin_mul_apply, FAllD_mul_self, Matrix.toLpLin_one, LinearMap.id_apply,
    map_zero] at h'

/-- A device operator controlled by register `x`, conjugated by `F^{⊗X}` or by `F` on register
`x` alone, is the same: `F` on the other registers cancels. -/
private theorem FAllD_mul_ctrl_eval_mul_FAllD (x : X) (K : Option (V x) → Matrix D D ℂ) :
    FAllD D V * ctrl (fun b : Database V => K (b x)) * FAllD D V =
      onRegister (D := D) (W := fun x => Option (V x)) x (F (V x)) *
        ctrl (fun b : Database V => K (b x)) * onRegister x (F (V x)) := by
  rw [ctrl_eval_eq_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← onRegister_single]
  have h1 : FAllD D V * (onDevice (W := fun x => Option (V x)) (K o) *
      onRegister x (Matrix.single o o 1)) * FAllD D V =
      onDevice (W := fun x => Option (V x)) (K o) *
        (FAllD D V * onRegister (W := fun x => Option (V x)) x (Matrix.single o o 1) *
          FAllD D V) := by
    rw [← Matrix.mul_assoc, (FAllD_commute_onDevice (K o)).eq]
    simp only [Matrix.mul_assoc]
  have h2 : onRegister (D := D) (W := fun x => Option (V x)) x (F (V x)) *
      (onDevice (W := fun x => Option (V x)) (K o) * onRegister x (Matrix.single o o 1)) *
        onRegister x (F (V x)) =
      onDevice (W := fun x => Option (V x)) (K o) * (onRegister x (F (V x)) *
        onRegister x (Matrix.single o o 1) * onRegister x (F (V x))) := by
    rw [← Matrix.mul_assoc,
      (onRegister_commute_onDevice (W := fun x => Option (V x)) x (F (V x)) (K o)).eq]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, FAllD_mul_onRegister_mul_FAllD, onRegister_mul, onRegister_mul]

end FAllD

/-! ### The embedding `J` -/

section Embedding

variable {D : Type*} [Fintype D] [DecidableEq D] {X : Type*} [Fintype X] [DecidableEq X]
  {V : X → Type*} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]

variable (V) in
/-- The embedding `|T⟩ ↦ |some ∘ T⟩` of the tables into the databases. -/
def embedSome : Matrix (Database V) (Table V) ℂ :=
  Matrix.of fun b T => if b = (fun x => some (T x)) then 1 else 0

omit [DecidableEq X] [∀ x, Fintype (V x)] in
theorem embedSome_apply (b : Database V) (T : Table V) :
    embedSome V b T = if b = (fun x => some (T x)) then 1 else 0 :=
  rfl

/-- The embedding is an isometry. -/
theorem conjTranspose_embedSome_mul_embedSome : (embedSome V)ᴴ * embedSome V = 1 := by
  ext T T'
  simp only [Matrix.mul_apply, conjTranspose_apply, embedSome_apply, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.one_apply]
  have h : ((fun x => some (T x)) = fun x => some (T' x)) ↔ T = T' := by
    simp [funext_iff]
  exact if_congr h rfl rfl

/-- **A device operator controlled by the database, on the tables**: it reads `some ∘ T`. -/
theorem ctrl_mul_embedSome (K : Database V → Matrix D D ℂ) :
    ctrl K * ((1 : Matrix D D ℂ) ⊗ₖ embedSome V) =
      ((1 : Matrix D D ℂ) ⊗ₖ embedSome V) * ctrl fun T : Table V => K fun x => some (T x) := by
  ext ⟨d, b⟩ ⟨d', T⟩
  have hL : (ctrl K * ((1 : Matrix D D ℂ) ⊗ₖ embedSome V)) (d, b) (d', T) =
      K b d d' * if b = (fun x => some (T x)) then 1 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single d']
    · rw [Finset.sum_eq_single b]
      · simp [ctrl_apply, embedSome_apply]
      · intro b'' _ hb''
        simp [ctrl_apply, Ne.symm hb'']
      · simp
    · intro d'' _ hd''
      simp [hd'']
    · simp
  have hR : (((1 : Matrix D D ℂ) ⊗ₖ embedSome V) *
      ctrl fun T : Table V => K fun x => some (T x)) (d, b) (d', T) =
      (if b = (fun x => some (T x)) then 1 else 0) * K (fun x => some (T x)) d d' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single T]
      · simp [ctrl_apply, embedSome_apply]
      · intro T'' _ hT''
        simp [ctrl_apply, hT'']
      · simp
    · intro d'' _ hd''
      simp [Ne.symm hd'']
    · simp
  rw [hL, hR]
  by_cases hb : b = fun x => some (T x)
  · subst hb
    simp
  · simp [hb]

variable (D V) in
/-- **The embedding `J`** of the purified oracle into the compressed one: a table `T` goes to the
database `some ∘ T`, followed by `F` on every register. -/
noncomputable def J : Matrix (D × Database V) (D × Table V) ℂ :=
  FAllD D V * ((1 : Matrix D D ℂ) ⊗ₖ embedSome V)

theorem J_eq_kronecker : J D V = (1 : Matrix D D ℂ) ⊗ₖ (FAll V * embedSome V) := by
  rw [J, FAllD, ← mul_kronecker_mul, Matrix.one_mul]

/-- `J` commutes with every operator on the device. -/
theorem onDevice_mul_J (G : Matrix D D ℂ) :
    onDevice (W := fun x => Option (V x)) G * J D V = J D V * onDevice G := by
  rw [J_eq_kronecker, onDevice, onDevice, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

variable [∀ x, Nonempty (V x)]

/-- **`J` is an isometry**: `Jᴴ J = 1`. -/
theorem conjTranspose_J_mul_J : (J D V)ᴴ * J D V = 1 := by
  rw [J_eq_kronecker, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, conjTranspose_mul, conjTranspose_FAll, Matrix.mul_assoc,
    ← Matrix.mul_assoc (FAll V), FAll_mul_self, Matrix.one_mul,
    conjTranspose_embedSome_mul_embedSome, one_kronecker_one]

theorem norm_J_apply (χ : EuclideanSpace ℂ (D × Table V)) :
    ‖(J D V).toEuclideanLin χ‖ = ‖χ‖ := by
  have hJ : (J D V)ᴴ.toEuclideanLin ((J D V).toEuclideanLin χ) = χ := by
    simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_one,
      LinearMap.id_apply] using congrArg (fun A : Matrix _ _ ℂ => A.toEuclideanLin χ)
        (conjTranspose_J_mul_J (D := D) (V := V))
  have h : ⟪(J D V).toEuclideanLin χ, (J D V).toEuclideanLin χ⟫_ℂ = ⟪χ, χ⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hJ]
  have h2 : ‖(J D V).toEuclideanLin χ‖ ^ 2 = ‖χ‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

variable (D V) in
/-- `J` as a linear isometry. -/
noncomputable def JIsometry :
    EuclideanSpace ℂ (D × Table V) →ₗᵢ[ℂ] EuclideanSpace ℂ (D × Database V) where
  toLinearMap := (J D V).toEuclideanLin
  norm_map' := norm_J_apply

theorem JIsometry_apply (χ : EuclideanSpace ℂ (D × Table V)) :
    JIsometry D V χ = (J D V).toEuclideanLin χ :=
  rfl

omit [∀ x, Nonempty (V x)] in
private theorem embedSome_mulVec_tablePlus :
    embedSome V *ᵥ (fun T : Table V => ∏ x, (PurifiedOracle.plus V x).ofLp (T x)) =
      (uniformTable V).ofLp := by
  funext b
  simp only [mulVec, dotProduct, embedSome_apply, ite_mul, one_mul, zero_mul, uniformTable,
    WithLp.ofLp_toLp]
  by_cases hb : ∃ T0 : Table V, b = fun x => some (T0 x)
  · obtain ⟨T0, rfl⟩ := hb
    rw [Finset.sum_eq_single T0 (fun T _ hT => ite_eq_right fun h => hT (funext fun x =>
      (Option.some_inj.mp (congrFun h x)).symm)) (by simp), ite_eq_left rfl]
    simp only [uniformSome_apply_some, PurifiedOracle.plus_apply]
  · rw [Finset.sum_eq_zero fun T _ => ite_eq_right fun h => hb ⟨T, h⟩]
    have hx : ∃ x, b x = none := by
      by_contra hne
      push Not at hne
      choose T hT using fun x => Option.ne_none_iff_exists'.mp (hne x)
      exact hb ⟨T, funext hT⟩
    obtain ⟨x, hx⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ x) (by rw [hx, uniformSome_apply_none])).symm

/-- **`J` maps the purified state to the empty database**: `J (ψ ⊗ |+⟩^X) = ψ ⊗ |⊥ … ⊥⟩`. -/
theorem J_allPlus (ψ : EuclideanSpace ℂ D) :
    (J D V).toEuclideanLin (PurifiedOracle.allPlus ψ) = prodState ψ (initDB V) := by
  have hF : FAll V *ᵥ (uniformTable V).ofLp = (initDB V).ofLp := by
    have h := congrArg WithLp.ofLp (FAll_uniformTable (V := V))
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using h
  ext ⟨d, b⟩
  rw [J_eq_kronecker, Matrix.ofLp_toLpLin, one_kronecker_mulVec_apply,
    prodState_apply]
  change ((FAll V * embedSome V) *ᵥ (ψ.ofLp d • fun T : Table V =>
      ∏ x, (PurifiedOracle.plus V x).ofLp (T x))) b = ψ.ofLp d * (initDB V).ofLp b
  rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, embedSome_mulVec_tablePlus, hF]
  rfl

/-- `F^{⊗X} · ctrl K · F^{⊗X}` intertwines through `J` with `ctrl (K ∘ some)`. -/
theorem conj_ctrl_mul_J (K : Database V → Matrix D D ℂ) :
    FAllD D V * ctrl K * FAllD D V * J D V =
      J D V * ctrl fun T : Table V => K fun x => some (T x) := by
  rw [J]
  calc FAllD D V * ctrl K * FAllD D V * (FAllD D V * ((1 : Matrix D D ℂ) ⊗ₖ embedSome V)) =
        FAllD D V * ctrl K * (FAllD D V * FAllD D V) * ((1 : Matrix D D ℂ) ⊗ₖ embedSome V) := by
        simp only [Matrix.mul_assoc]
    _ = FAllD D V * (ctrl K * ((1 : Matrix D D ℂ) ⊗ₖ embedSome V)) := by
        rw [FAllD_mul_self, Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by
        rw [ctrl_mul_embedSome, Matrix.mul_assoc]

end Embedding

/-! ### The no-`plus` subspace -/

section NoPlus

variable {D : Type*} [Fintype D] [DecidableEq D] {X : Type*} [Fintype X] [DecidableEq X]
  {V : X → Type*} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]

/-- **The no-`plus` subspace**: no register of `φ` has a component along `|plus⟩`. -/
def NoPlus (φ : EuclideanSpace ℂ (D × Database V)) : Prop :=
  ∀ x, (onRegister (D := D) (W := fun x => Option (V x)) x (plusProj (V x))).toEuclideanLin φ = 0

/-- Every operator that commutes with the projectors onto `|plus⟩` preserves the no-`plus`
subspace. -/
theorem NoPlus.of_commute {A : Matrix (D × Database V) (D × Database V) ℂ}
    (hA : ∀ x, Commute A (onRegister (W := fun x => Option (V x)) x (plusProj (V x))))
    {φ : EuclideanSpace ℂ (D × Database V)} (hφ : NoPlus φ) : NoPlus (A.toEuclideanLin φ) :=
  fun x => by rw [← toEuclideanLin_comm_apply (hA x), hφ x, map_zero]

/-- Operators on the device preserve the no-`plus` subspace. -/
theorem NoPlus.onDevice_apply {φ : EuclideanSpace ℂ (D × Database V)} (hφ : NoPlus φ)
    (G : Matrix D D ℂ) : NoPlus ((onDevice (W := fun x => Option (V x)) G).toEuclideanLin φ) :=
  hφ.of_commute fun x => (onRegister_commute_onDevice x _ G).symm

variable [∀ x, Nonempty (V x)]

/-- The projector onto `|plus⟩` at `x` is the projector onto `⊥` at `x`, conjugated by
`F^{⊗X}`. -/
theorem onRegister_plusProj_eq (x : X) :
    onRegister (D := D) (W := fun x => Option (V x)) x (plusProj (V x)) =
      FAllD D V * TableRegister.valueProj x none * FAllD D V := by
  rw [← onRegister_single, FAllD_mul_onRegister_mul_FAllD, F_mul_single_none_mul_F]

/-- After `F^{⊗X}`, a vector of the no-`plus` subspace has no register in `⊥`. -/
theorem noPlus_iff {φ : EuclideanSpace ℂ (D × Database V)} :
    NoPlus φ ↔ ∀ x, (TableRegister.valueProj (D := D) (W := fun x => Option (V x)) x
      none).toEuclideanLin ((FAllD D V).toEuclideanLin φ) = 0 := by
  refine forall_congr' fun x => ?_
  rw [onRegister_plusProj_eq, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    FAllD_toEuclideanLin_eq_zero_iff]

theorem onRegister_plusProj_mul_J (x : X) :
    onRegister (D := D) (W := fun x => Option (V x)) x (plusProj (V x)) * J D V = 0 := by
  rw [onRegister_plusProj_eq, TableRegister.valueProj, conj_ctrl_mul_J]
  simp [ctrl_zero]

/-- The range of `J` lies in the no-`plus` subspace. -/
theorem noPlus_J_apply (χ : EuclideanSpace ℂ (D × Table V)) :
    NoPlus ((J D V).toEuclideanLin χ) := fun x => by
  simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_zero, LinearMap.zero_apply] using
    congrArg (fun A : Matrix _ _ ℂ => A.toEuclideanLin χ)
      (onRegister_plusProj_mul_J (D := D) (V := V) x)

/-- Every vector of the no-`plus` subspace is in the range of `J`. -/
theorem NoPlus.exists_J_apply_eq {φ : EuclideanSpace ℂ (D × Database V)} (hφ : NoPlus φ) :
    ∃ χ, (J D V).toEuclideanLin χ = φ := by
  have hu0 (d : D) (b : Database V) (hb : ∃ x, b x = none) :
      ((FAllD D V).toEuclideanLin φ).ofLp (d, b) = 0 := by
    obtain ⟨x, hx⟩ := hb
    have h := congrArg (fun w : EuclideanSpace ℂ (D × Database V) => w.ofLp (d, b))
      (noPlus_iff.mp hφ x)
    simpa [TableRegister.valueProj_toEuclideanLin_apply, hx] using h
  refine ⟨WithLp.toLp 2 fun q : D × Table V =>
    ((FAllD D V).toEuclideanLin φ).ofLp (q.1, fun x => some (q.2 x)), ?_⟩
  have hS : ((1 : Matrix D D ℂ) ⊗ₖ embedSome V).toEuclideanLin (WithLp.toLp 2 fun q : D × Table V =>
      ((FAllD D V).toEuclideanLin φ).ofLp (q.1, fun x => some (q.2 x))) =
      (FAllD D V).toEuclideanLin φ := by
    ext ⟨d, b⟩
    rw [Matrix.ofLp_toLpLin, one_kronecker_mulVec_apply]
    simp only [mulVec, dotProduct, embedSome_apply, ite_mul, one_mul, zero_mul]
    by_cases hb : ∃ T0 : Table V, b = fun x => some (T0 x)
    · obtain ⟨T0, rfl⟩ := hb
      rw [Finset.sum_eq_single T0 (fun T _ hT => ite_eq_right fun h => hT (funext fun x =>
        (Option.some_inj.mp (congrFun h x)).symm)) (by simp), ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun T _ => ite_eq_right fun h => hb ⟨T, h⟩]
      refine (hu0 d b ?_).symm
      by_contra hne
      push Not at hne
      choose T hT using fun x => Option.ne_none_iff_exists'.mp (hne x)
      exact hb ⟨T, funext hT⟩
  rw [J, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hS, ← toEuclideanLin_mul_apply,
    FAllD_mul_self, Matrix.toLpLin_one, LinearMap.id_apply]

theorem noPlus_iff_exists_J_apply_eq {φ : EuclideanSpace ℂ (D × Database V)} :
    NoPlus φ ↔ ∃ χ, (J D V).toEuclideanLin χ = φ :=
  ⟨NoPlus.exists_J_apply_eq, fun ⟨χ, hχ⟩ => hχ ▸ noPlus_J_apply χ⟩

/-- **The range of `J` is the no-`plus` subspace.** -/
theorem range_J : Set.range (J D V).toEuclideanLin = {φ | NoPlus φ} := by
  ext φ
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact noPlus_iff_exists_J_apply_eq.symm

end NoPlus

/-! ### The query -/

section Query

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {Ctrl Dev : Type*} [Fintype Ctrl] [DecidableEq Ctrl] [Fintype Dev]
  [DecidableEq Dev]

/-- **The query to a classical database** `b`: on a control `c` with the address `x` it applies
`C c x (b x)` to the output wires, and on a control with no address `C₀ c`. -/
def dbQuery (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ)
    (b : Database V) : Matrix (Ctrl × Dev) (Ctrl × Dev) ℂ :=
  controlled fun c => match addr c with
    | some x => C c x (b x)
    | none => C₀ c

/-- **The purified query** at the table `T`: the classical query with the value `some (T x)` at
`x`. The operators `C c x none` do not appear. -/
def purifiedQuery (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ)
    (T : Table V) : Matrix (Ctrl × Dev) (Ctrl × Dev) ℂ :=
  controlled fun c => match addr c with
    | some x => C c x (some (T x))
    | none => C₀ c

omit [Fintype X] [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
  [Fintype Ctrl] [Fintype Dev] [DecidableEq Dev] in
theorem purifiedQuery_eq_dbQuery (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ)
    (T : Table V) : purifiedQuery addr C C₀ T = dbQuery addr C C₀ fun x => some (T x) :=
  rfl

/-- The compressed query `Cslib.Quantum.CompressedOracle.query` of `Database.lean`, on
`Ctrl × (Dev × Database V)`, reindexed to `(Ctrl × Dev) × Database V`: the layout of
`Cslib.Quantum.TableRegister` with the device `Ctrl × Dev`. -/
noncomputable def tableQuery (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    Matrix ((Ctrl × Dev) × Database V) ((Ctrl × Dev) × Database V) ℂ :=
  (query addr C C₀).submatrix (Equiv.prodAssoc Ctrl Dev (Database V))
    (Equiv.prodAssoc Ctrl Dev (Database V))

omit [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] in
private theorem atRegister_valueControlled (x : X) (K : Option (V x) → Matrix Dev Dev ℂ) :
    atRegister x (valueControlled (V x) K) = ctrl fun b : Database V => K (b x) := by
  ext ⟨d, b⟩ ⟨d', b'⟩
  simp only [atRegister_apply, ctrl_apply, valueControlled, blockDiagonal_apply]
  by_cases hb : b = b'
  · subst hb
    simp
  · rw [ite_eq_right hb]
    split_ifs with h1 h2
    · exact absurd (funext fun y => if hy : y = x then by subst hy; exact h2 else h1 y hy) hb
    · rfl
    · rfl

omit [DecidableEq X] [Fintype Ctrl] [Fintype Dev] in
private theorem FAllD_submatrix_prodAssoc :
    (FAllD (Ctrl × Dev) V).submatrix (Equiv.prodAssoc Ctrl Dev (Database V)).symm
        (Equiv.prodAssoc Ctrl Dev (Database V)).symm =
      controlled fun _ : Ctrl => FAllD Dev V := by
  ext ⟨c, d, b⟩ ⟨c', d', b'⟩
  simp only [submatrix_apply, Equiv.prodAssoc_symm_apply, FAllD, kronecker_apply,
    controlled_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c = c' <;> simp [hc]

omit [DecidableEq X] [∀ x, Fintype (V x)] [Fintype Ctrl] [Fintype Dev]
  [DecidableEq Dev] in
private theorem ctrl_controlled_submatrix_prodAssoc (A : Ctrl → Database V → Matrix Dev Dev ℂ) :
    (ctrl fun b : Database V => controlled fun c => A c b).submatrix
        (Equiv.prodAssoc Ctrl Dev (Database V)).symm (Equiv.prodAssoc Ctrl Dev (Database V)).symm =
      controlled fun c => ctrl (A c) := by
  ext ⟨c, d, b⟩ ⟨c', d', b'⟩
  simp only [submatrix_apply, Equiv.prodAssoc_symm_apply, ctrl_apply, controlled_apply]
  by_cases hc : c = c' <;> by_cases hb : b = b' <;> simp [hc, hb]

variable [∀ x, Nonempty (V x)]

/-- **The compressed query is the classical query, conjugated by `F^{⊗X}`**:
`O = F^{⊗X} · ∑ b, dbQuery b ⊗ |b⟩⟨b| · F^{⊗X}`. -/
theorem tableQuery_eq (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    tableQuery addr C C₀ =
      FAllD (Ctrl × Dev) V * ctrl (dbQuery addr C C₀) * FAllD (Ctrl × Dev) V := by
  have hq : query addr C C₀ =
      (FAllD (Ctrl × Dev) V * ctrl (dbQuery addr C C₀) * FAllD (Ctrl × Dev) V).submatrix
        (Equiv.prodAssoc Ctrl Dev (Database V)).symm
        (Equiv.prodAssoc Ctrl Dev (Database V)).symm := by
    rw [← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc Ctrl Dev (Database V)).symm,
      ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc Ctrl Dev (Database V)).symm,
      FAllD_submatrix_prodAssoc]
    rw [show ctrl (dbQuery addr C C₀) = ctrl fun b : Database V => controlled fun c =>
        (match addr c with
          | some x => C c x (b x)
          | none => C₀ c) from rfl, ctrl_controlled_submatrix_prodAssoc, controlled_mul_controlled,
      controlled_mul_controlled]
    unfold query
    congr 1
    funext c
    rcases h : addr c with _ | x
    · simp only
      rw [← onDevice_eq_ctrl, (FAllD_commute_onDevice (C₀ c)).eq, Matrix.mul_assoc,
        FAllD_mul_self, Matrix.mul_one]
      rfl
    · simp only
      rw [FAllD_mul_ctrl_eval_mul_FAllD x (C c x), compressedQuery, atRegister_mul, atRegister_mul,
        atRegister_one_kronecker, atRegister_valueControlled]
  rw [tableQuery, hq, submatrix_submatrix]
  simp

/-- **The query preserves the projectors onto `|plus⟩`.** -/
theorem commute_tableQuery_onRegister_plusProj (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ)
    (x : X) :
    Commute (tableQuery addr C C₀)
      (onRegister (D := Ctrl × Dev) (W := fun x => Option (V x)) x (plusProj (V x))) := by
  have hc : Commute (TableRegister.valueProj (D := Ctrl × Dev) (W := fun x => Option (V x)) x none)
      (ctrl (dbQuery addr C C₀)) :=
    TableRegister.valueProj_commute_ctrl _ _ _
  rw [tableQuery_eq, onRegister_plusProj_eq]
  exact commute_conj hc.symm

/-- **The query preserves the no-`plus` subspace.** -/
theorem NoPlus.tableQuery_apply {φ : EuclideanSpace ℂ ((Ctrl × Dev) × Database V)}
    (hφ : NoPlus φ) (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    NoPlus ((tableQuery addr C C₀).toEuclideanLin φ) :=
  hφ.of_commute fun x => commute_tableQuery_onRegister_plusProj addr C C₀ x

/-- **DFMS Theorem 4.3.1, the query**: the compressed query intertwines through `J` with the
purified query, `O J = J · ctrl (purifiedQuery)`. -/
theorem tableQuery_mul_J (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    tableQuery addr C C₀ * J (Ctrl × Dev) V =
      J (Ctrl × Dev) V * ctrl (purifiedQuery addr C C₀) := by
  rw [tableQuery_eq, conj_ctrl_mul_J]
  rfl

/-- **DFMS Theorem 4.3.1, the query**, with the query of `Database.lean` on
`Ctrl × (Dev × Database V)`. -/
theorem query_mul_J_submatrix (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    query addr C C₀ *
        (J (Ctrl × Dev) V).submatrix (Equiv.prodAssoc Ctrl Dev (Database V)).symm id =
      (J (Ctrl × Dev) V).submatrix (Equiv.prodAssoc Ctrl Dev (Database V)).symm id *
        ctrl (purifiedQuery addr C C₀) := by
  have hq : query addr C C₀ = (tableQuery addr C C₀).submatrix
      (Equiv.prodAssoc Ctrl Dev (Database V)).symm
      (Equiv.prodAssoc Ctrl Dev (Database V)).symm := by
    simp [tableQuery, submatrix_submatrix]
  rw [hq, submatrix_mul_equiv, tableQuery_mul_J,
    ← submatrix_mul_equiv _ _ _ (Equiv.refl ((Ctrl × Dev) × Table V)) id]
  rfl

end Query

/-! ### The classical read -/

section Read

variable {D : Type*} [Fintype D] [DecidableEq D] {X : Type*} [Fintype X] [DecidableEq X]
  {V : X → Type*} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]

/-- **The compressed classical read** at `x`, with the default `d`, for the reply `h`:
`F (|some h⟩⟨some h| + [h = d] |⊥⟩⟨⊥|) F` on register `x`. A query into a zeroed scratch register,
followed by a measurement of it, replies with the value of the register, and `⊥` writes nothing,
so it replies `d`. -/
noncomputable def readKraus (x : X) (d h : V x) : Matrix (D × Database V) (D × Database V) ℂ :=
  onRegister x (F (V x) *
    (Matrix.single (some h) (some h) 1 + if h = d then Matrix.single none none 1 else 0) * F (V x))

/-- **The read lock** `L x h = F |some h⟩⟨some h| F` on register `x`. -/
noncomputable def L (x : X) (h : V x) : Matrix (D × Database V) (D × Database V) ℂ :=
  onRegister x (F (V x) * Matrix.single (some h) (some h) 1 * F (V x))

/-- The projector of the reply `h`: a register replies its value, and `⊥` replies `d`. -/
private theorem readSel_eq {W : Type*} [DecidableEq W] (d h : W) :
    (Matrix.single (some h) (some h) (1 : ℂ) + if h = d then Matrix.single none none 1 else 0) =
      diagonal fun o : Option W => if o.getD d = h then 1 else 0 := by
  rw [single_self_eq_diagonal, single_self_eq_diagonal]
  by_cases hd : h = d
  · subst hd
    rw [ite_eq_left rfl, diagonal_add]
    congr 1
    funext o
    cases o <;> simp
  · rw [ite_eq_right hd, add_zero]
    congr 1
    funext o
    cases o with
    | none => simp [Ne.symm hd]
    | some v => simp

variable [∀ x, Nonempty (V x)]

/-- The read, conjugated back by `F^{⊗X}`, is the projector onto the databases whose register `x`
replies `h`. -/
theorem readKraus_eq (x : X) (d h : V x) :
    readKraus (D := D) x d h =
      FAllD D V * ctrl (fun b : Database V => if (b x).getD d = h then 1 else 0) * FAllD D V := by
  have hc : ctrl (fun b : Database V => if (b x).getD d = h then (1 : Matrix D D ℂ) else 0) =
      onRegister x (diagonal fun o : Option (V x) => if o.getD d = h then 1 else 0) := by
    rw [onRegister_diagonal]
    congr 1
    funext b
    split_ifs <;> simp
  rw [readKraus, hc, FAllD_mul_onRegister_mul_FAllD, readSel_eq]

/-- **The read is a complete measurement**: `∑ h, Kₕᴴ Kₕ = 1`. -/
theorem sum_conjTranspose_readKraus_mul_readKraus (x : X) (d : V x) :
    ∑ h, (readKraus (D := D) x d h)ᴴ * readKraus x d h = 1 := by
  have hP (h : V x) : (readKraus (D := D) x d h)ᴴ * readKraus x d h =
      FAllD D V * ctrl (fun b : Database V => if (b x).getD d = h then (1 : Matrix D D ℂ) else 0) *
        FAllD D V := by
    have hh : (ctrl fun b : Database V => if (b x).getD d = h then (1 : Matrix D D ℂ) else 0)ᴴ =
        ctrl fun b : Database V => if (b x).getD d = h then (1 : Matrix D D ℂ) else 0 := by
      rw [conjTranspose_ctrl]
      congr 1
      funext b
      split_ifs <;> simp
    have hpp : (ctrl fun b : Database V => if (b x).getD d = h then (1 : Matrix D D ℂ) else 0) *
        (ctrl fun b : Database V => if (b x).getD d = h then (1 : Matrix D D ℂ) else 0) =
        ctrl fun b : Database V => if (b x).getD d = h then (1 : Matrix D D ℂ) else 0 := by
      rw [ctrl_mul]
      congr 1
      funext b
      split_ifs <;> simp
    rw [readKraus_eq, conjTranspose_conj hh, conj_mul_conj, hpp]
  have hsum : ∑ h : V x,
      ctrl (fun b : Database V => if (b x).getD d = h then (1 : Matrix D D ℂ) else 0) = 1 := by
    rw [← ctrl_sum, ← ctrl_one]
    congr 1
    funext b
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_congr rfl fun h _ => hP h, ← Finset.sum_mul, ← Finset.mul_sum, hsum,
    Matrix.mul_one, FAllD_mul_self]

/-- **The read intertwines with the value projector** of the purified oracle:
`Kₕ J = J · |h⟩⟨h|ₓ`. The `⊥` term vanishes on the range of `J`. -/
theorem readKraus_mul_J (x : X) (d h : V x) :
    readKraus x d h * J D V = J D V * TableRegister.valueProj x h := by
  rw [readKraus_eq, conj_ctrl_mul_J]
  simp only [Option.getD_some, TableRegister.valueProj]

/-- The read lock is the value projector of `some h`, conjugated by `F^{⊗X}`. -/
theorem L_eq (x : X) (h : V x) :
    L (D := D) x h = FAllD D V * TableRegister.valueProj x (some h) * FAllD D V := by
  rw [← onRegister_single, FAllD_mul_onRegister_mul_FAllD]
  rfl

omit [∀ x, Nonempty (V x)] in
/-- **The read lock**: on the no-`plus` subspace, the read is `L x h`. -/
theorem readKraus_apply_of_noPlus {x : X} (d h : V x) {φ : EuclideanSpace ℂ (D × Database V)}
    (hφ : NoPlus φ) : (readKraus x d h).toEuclideanLin φ = (L x h).toEuclideanLin φ := by
  rw [readKraus, L]
  split_ifs with hd
  · rw [Matrix.mul_add, Matrix.add_mul, onRegister_add, map_add, LinearMap.add_apply,
      F_mul_single_none_mul_F, hφ x, add_zero]
  · rw [add_zero]

/-- **The read lock commutes with every query.** -/
theorem commute_L_tableQuery {Ctrl Dev : Type*} [Fintype Ctrl] [DecidableEq Ctrl] [Fintype Dev]
    [DecidableEq Dev] (x : X) (h : V x) (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    Commute (L x h) (tableQuery addr C C₀) := by
  have hc : Commute
      (TableRegister.valueProj (D := Ctrl × Dev) (W := fun x => Option (V x)) x (some h))
      (ctrl (dbQuery addr C C₀)) :=
    TableRegister.valueProj_commute_ctrl _ _ _
  rw [L_eq, tableQuery_eq]
  exact commute_conj hc

/-- **The read lock preserves the no-`plus` subspace.** -/
theorem NoPlus.L_apply {φ : EuclideanSpace ℂ (D × Database V)} (hφ : NoPlus φ) (x : X)
    (h : V x) : NoPlus ((L x h).toEuclideanLin φ) :=
  hφ.of_commute fun y => by
    have hc : Commute
        (TableRegister.valueProj (D := D) (W := fun x => Option (V x)) x (some h))
        (TableRegister.valueProj y none) :=
      TableRegister.valueProj_commute_valueProj _ _ _ _
    rw [L_eq, onRegister_plusProj_eq]
    exact commute_conj hc

/-- After the read lock, register `x` is off `|some h⟩` with squared norm exactly
`(2/|V x| - 1/|V x|²)` times the squared norm. -/
theorem norm_sq_onRegister_one_sub_single_L_apply (x : X) (h : V x)
    (φ : EuclideanSpace ℂ (D × Database V)) :
    ‖(onRegister (D := D) (W := fun x => Option (V x)) x
        (1 - Matrix.single (some h) (some h) 1)).toEuclideanLin ((L x h).toEuclideanLin φ)‖ ^ 2 =
      (2 * (Fintype.card (V x) : ℝ)⁻¹ - (Fintype.card (V x) : ℝ)⁻¹ ^ 2) *
        ‖(L x h).toEuclideanLin φ‖ ^ 2 := by
  have hE : (Matrix.single (some h) (some h) (1 : ℂ))ᴴ = Matrix.single (some h) (some h) 1 := by
    rw [conjTranspose_single, star_one]
  refine norm_sq_proj_apply_proj ?_ ?_ ?_ ?_ ?_ φ
  · rw [conjTranspose_onRegister, conjTranspose_sub, conjTranspose_one, hE]
  · rw [onRegister_mul]
    congr 1
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      single_mul_single_same, mul_one, sub_self, sub_zero]
  · rw [L, conjTranspose_onRegister, conjTranspose_F_mul_mul_F hE]
  · rw [L, onRegister_mul, F_mul_mul_F_mul_self (by rw [single_mul_single_same, mul_one])]
  · rw [L, onRegister_mul, onRegister_mul, FEF_mul_one_sub_mul_FEF, onRegister_smul]

/-- **The read lock, the paper's eq. (8)**: after the read lock `L x h`, register `x` is off
`|some h⟩` with squared norm at most `2 / |V x|` times the squared norm. -/
theorem norm_sq_onRegister_one_sub_single_L_apply_le (x : X) (h : V x)
    (φ : EuclideanSpace ℂ (D × Database V)) :
    ‖(onRegister (D := D) (W := fun x => Option (V x)) x
        (1 - Matrix.single (some h) (some h) 1)).toEuclideanLin ((L x h).toEuclideanLin φ)‖ ^ 2 ≤
      2 / Fintype.card (V x) * ‖(L x h).toEuclideanLin φ‖ ^ 2 := by
  rw [norm_sq_onRegister_one_sub_single_L_apply]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [div_eq_mul_inv]
  nlinarith [sq_nonneg ((Fintype.card (V x) : ℝ)⁻¹)]

end Read

end Cslib.Quantum.CompressedOracle
