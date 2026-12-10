/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.Layout

/-! # The extraction measured at the end

`Layout.lean` moves the first-hit measurement of a target `t` from the start of a program local to
the database (`DBLocal`) to its end. This file bounds what that measurement sees at the end, for a
program run from `|0⟩`: DFMS Prop 4.5 and Remark 4.6 of [DonFehrMajenzSchaffner2022], game `G1`,
on the wires of a closed program. The compressed database is the one of [Zhandry2019].

* **Operators on the database wires.** `L.dbOp Ref M` is `1 ⊗ₖ M` under the splitting at the
  database, and `L.regOp Ref x B` puts `B` on the `n + 1` wires of register `x`. The read lock
  `L.lock Ref x h` is `F |h⟩⟨h| F` on register `x` (the paper's eq. (8)), and `L.badOp Ref x` is the
  projector onto "register `x` is along `|plus⟩` or is junk".
* **The compressed subspace** (`L.Compressed Ref`): the common kernel of the `badOp`s. It holds
  `|0⟩`, and gates off the database, measurement outcomes, the query gate and a read keep it.
* **A read with outcome `v`** (`L.readOp Ref x v`, the Kraus operator of `readStep`) maps a
  compressed vector whose scratch is `0` to its lock `L x v` (`readOp_apply_of_compressed`). The
  lock commutes with the other steps, and after it register `x` decodes to `some v` up to
  `2 / 2ⁿ` (`norm_sq_one_sub_valueIs_lock_le`).
* **Collisions.** The placed query and read gates satisfy DFMS Lemma 3.3 on the wires,
  `‖P G (1 - P) S_k‖ ≤ 2 √(2 k / 2ⁿ)` with `P` the collision projector and `S_k` the projector onto
  `k`-sparse vectors (`normBound_colProj_query`, `normBound_colProj_read`). The read's bound is
  proved slice by slice over the registers other than `x`.
* **Logged programs** (`Logged L cutOf log c S q r Y`): a program local to the database with a ghost
  step `cut t` that fixes the target `t`. After the cut, a read at `x` with reply `t` adds `x` to
  the registers read, and an output `a` must have its log `log a` among them.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.dbOp`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.regOp`: operators on the database wires
  and on one register.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.lock`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.badOp`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.Compressed`: the read lock and the
  compressed subspace.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.readOp`: the Kraus operator of a read.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.noColProj`: the complement of the
  collision projector.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.Logged`: the logged programs.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.zeroVec`: the start `|0⟩`.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.Compressed.placedGate_apply`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.Compressed.placedOutcome_apply`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.Compressed.placedGate_query_apply`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.Compressed.readOp_apply`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.compressed_zeroVec`: DFMS Prop 4.5, item 1.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.readOp_apply_of_compressed`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.commute_placedGate_lock`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.commute_placedOutcome_lock`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.commute_placedGate_query_lock`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.commute_lock_lock`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.readOp_apply_of_lock`: item 2.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.Logged.sum_norm_sq_one_sub_valueIs_le`: item 3.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.normBound_colProj_query`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.normBound_colProj_read`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLocal.sqrt_sum_norm_sq_colProj_le`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLocal.sum_norm_sq_colProj_le`: item 4.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.Logged.sum_firstHit_le`: the headline, game `G1`.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum Random-Oracle
  Model*][DonFehrMajenzSchaffner2022]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Extraction

open Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.FreshPair
  Matrix Finset
open scoped Kronecker InnerProductSpace

/-! ### Generic facts -/

section Generic

/-- **Splitting a square-root bound over outcomes**: if `√(s r) ≤ a r + C b r` for each outcome
`r`, then `√(∑ s) ≤ √(∑ a²) + C √(∑ b²)`, by Minkowski's inequality. -/
private theorem sqrt_sum_le_of_le {R : Type} [Fintype R] {s a b : R → ℝ} {C : ℝ}
    (ha : ∀ r, 0 ≤ a r) (hb : ∀ r, 0 ≤ b r) (hC : 0 ≤ C)
    (h : ∀ r, √(s r) ≤ a r + C * b r) :
    √(∑ r, s r) ≤ √(∑ r, a r ^ 2) + C * √(∑ r, b r ^ 2) := by
  have h1 : ∀ r, s r ≤ (a r + C * b r) ^ 2 := fun r =>
    (Real.sqrt_le_left (add_nonneg (ha r) (mul_nonneg hC (hb r)))).1 (h r)
  calc √(∑ r, s r) ≤ √(∑ r, (a r + C * b r) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ => h1 r)
    _ ≤ √(∑ r, a r ^ 2) + √(∑ r, (C * b r) ^ 2) := sqrt_sum_add_sq_le _ _
    _ = √(∑ r, a r ^ 2) + C * √(∑ r, b r ^ 2) := by
        simp only [mul_pow]
        rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

private theorem commute_submatrix {ι κ : Type} [Fintype ι] [Fintype κ] {A B : Matrix ι ι ℂ}
    (h : Commute A B) (e : κ ≃ ι) : Commute (A.submatrix e e) (B.submatrix e e) := by
  change _ * _ = _ * _
  rw [submatrix_mul_equiv, submatrix_mul_equiv, h.eq]

private theorem commute_kronecker_one {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A B : Matrix ι ι ℂ} (h : Commute A B) :
    Commute (A ⊗ₖ (1 : Matrix κ κ ℂ)) (B ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  change _ * _ = _ * _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, h.eq]

/-- The squared norm of a diagonal operator applied to a vector. -/
theorem norm_sq_diagonal_apply {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (φ : EuclideanSpace ℂ ι) :
    ‖(diagonal d).toEuclideanLin φ‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 * ‖φ.ofLp i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, mulVec_diagonal,
    norm_mul, mul_pow]

end Generic

/-! ### One register of the compressed database -/

section Register

variable {n : ℕ}

/-- `F |some h⟩⟨some h| F`, the lock of one register. -/
private theorem FsF_mul_FsF (h h' : Fin n → Bool) :
    F (Fin n → Bool) * Matrix.single (some h) (some h) 1 * F (Fin n → Bool) *
        (F (Fin n → Bool) * Matrix.single (some h') (some h') 1 * F (Fin n → Bool)) =
      if h = h' then F (Fin n → Bool) * Matrix.single (some h) (some h) 1 * F (Fin n → Bool)
      else 0 := by
  have e : F (Fin n → Bool) * Matrix.single (some h) (some h) (1 : ℂ) * F (Fin n → Bool) *
      (F (Fin n → Bool) * Matrix.single (some h') (some h') 1 * F (Fin n → Bool)) =
      F (Fin n → Bool) * (Matrix.single (some h) (some h) (1 : ℂ) *
        Matrix.single (some h') (some h') 1) * F (Fin n → Bool) := by
    calc _ = F (Fin n → Bool) * Matrix.single (some h) (some h) (1 : ℂ) *
          (F (Fin n → Bool) * F (Fin n → Bool)) * Matrix.single (some h') (some h') 1 *
            F (Fin n → Bool) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [F_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e]
  split_ifs with hh
  · rw [hh, single_mul_single_same, mul_one]
  · rw [single_mul_single_of_ne (h := fun h2 => hh (Option.some_injective _ h2)),
      Matrix.mul_zero, Matrix.zero_mul]

private theorem FsF_mul_plusProj (h : Fin n → Bool) :
    F (Fin n → Bool) * Matrix.single (some h) (some h) 1 * F (Fin n → Bool) *
      plusProj (Fin n → Bool) = 0 := by
  rw [← F_mul_single_none_mul_F]
  calc _ = F (Fin n → Bool) * Matrix.single (some h) (some h) (1 : ℂ) *
        (F (Fin n → Bool) * F (Fin n → Bool)) * Matrix.single none none 1 *
          F (Fin n → Bool) := by simp only [Matrix.mul_assoc]
    _ = 0 := by
      rw [F_mul_self, Matrix.mul_one, Matrix.mul_assoc (F _),
        single_mul_single_of_ne (h := Option.some_ne_none h), Matrix.mul_zero, Matrix.zero_mul]

private theorem plusProj_mul_FsF (h : Fin n → Bool) :
    plusProj (Fin n → Bool) *
      (F (Fin n → Bool) * Matrix.single (some h) (some h) 1 * F (Fin n → Bool)) = 0 := by
  rw [← F_mul_single_none_mul_F]
  calc _ = F (Fin n → Bool) * Matrix.single none none (1 : ℂ) *
        (F (Fin n → Bool) * F (Fin n → Bool)) * Matrix.single (some h) (some h) 1 *
          F (Fin n → Bool) := by simp only [Matrix.mul_assoc]
    _ = 0 := by
      rw [F_mul_self, Matrix.mul_one, Matrix.mul_assoc (F _),
        single_mul_single_of_ne (h := (Option.some_ne_none h).symm), Matrix.mul_zero,
        Matrix.zero_mul]

private theorem conjTranspose_FsF (h : Fin n → Bool) :
    (F (Fin n → Bool) * Matrix.single (some h) (some h) 1 * F (Fin n → Bool))ᴴ =
      F (Fin n → Bool) * Matrix.single (some h) (some h) 1 * F (Fin n → Bool) := by
  rw [conjTranspose_mul, conjTranspose_mul, F_conjTranspose, conjTranspose_single, star_one,
    Matrix.mul_assoc]

/-- `B (1 - E) B = (2/N - 1/N²) B`, for `E = |some h⟩⟨some h|` and `B = F E F` (the computation of
`Compressed.lean`'s private `FEF_mul_one_sub_mul_FEF`). -/
private theorem FsF_mul_one_sub_mul_FsF (h : Fin n → Bool) :
    F (Fin n → Bool) * Matrix.single (some h) (some h) 1 * F (Fin n → Bool) *
        (1 - Matrix.single (some h) (some h) 1) *
        (F (Fin n → Bool) * Matrix.single (some h) (some h) 1 * F (Fin n → Bool)) =
      ((2 * (Fintype.card (Fin n → Bool) : ℝ)⁻¹ - (Fintype.card (Fin n → Bool) : ℝ)⁻¹ ^ 2 : ℝ) :
        ℂ) • (F (Fin n → Bool) * Matrix.single (some h) (some h) 1 * F (Fin n → Bool)) := by
  set E : Matrix (Option (Fin n → Bool)) (Option (Fin n → Bool)) ℂ :=
    Matrix.single (some h) (some h) 1
  set Fm := F (Fin n → Bool)
  have hEE : E * E = E := by rw [single_mul_single_same, mul_one]
  have hEFE : E * Fm * E = Fm (some h) (some h) • E := by
    simp only [E, single_mul_mul_single, smul_single, smul_eq_mul, one_mul, mul_one]
  have hBB : Fm * E * Fm * (Fm * E * Fm) = Fm * E * Fm := by
    calc _ = Fm * E * (Fm * Fm) * E * Fm := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [F_mul_self, Matrix.mul_one, Matrix.mul_assoc Fm E E, hEE]
  have hBEB : Fm * E * Fm * E * (Fm * E * Fm) = Fm (some h) (some h) ^ 2 • (Fm * E * Fm) := by
    calc Fm * E * Fm * E * (Fm * E * Fm) = Fm * (E * Fm * E) * Fm * E * Fm := by
          simp only [Matrix.mul_assoc]
      _ = Fm (some h) (some h) • (Fm * (E * Fm * E) * Fm) := by
          conv_lhs => rw [hEFE]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [hEFE]
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq, Matrix.mul_assoc]
  have hc : ((2 * (Fintype.card (Fin n → Bool) : ℝ)⁻¹ - (Fintype.card (Fin n → Bool) : ℝ)⁻¹ ^ 2 :
      ℝ) : ℂ) = 1 - Fm (some h) (some h) ^ 2 := by
    rw [show Fm (some h) (some h) = _ from F_apply_some_self h]
    push_cast
    ring
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hBB, hBEB, hc, sub_smul, one_smul]

end Register

/-! ### Operators on the database wires of a closed program -/

namespace DBLayout

variable {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X] {n : ℕ} (L : DBLayout V X n)
  (Ref : Type) [Fintype Ref] [DecidableEq Ref]

/-- **An operator on the database wires**: `1 ⊗ₖ M` under the splitting at the database. -/
noncomputable def dbOp (M : Matrix (DenseWires X n) (DenseWires X n) ℂ) :
    Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  ((1 : Matrix ((L.OffDB → Bool) × Ref) ((L.OffDB → Bool) × Ref) ℂ) ⊗ₖ M).submatrix
    (L.split Ref) (L.split Ref)

omit [LinearOrder X] [Fintype Ref] in
theorem dbOp_apply (M : Matrix (DenseWires X n) (DenseWires X n) ℂ) (z z' : ClosedDev V Ref) :
    L.dbOp Ref M z z' =
      if (L.split Ref z).1 = (L.split Ref z').1 then M (L.dbWires z.1) (L.dbWires z'.1) else 0 := by
  rw [dbOp, submatrix_apply, kronecker_apply, Matrix.one_apply]
  split_ifs <;> simp [split_apply]

theorem dbOp_mul (M N : Matrix (DenseWires X n) (DenseWires X n) ℂ) :
    L.dbOp Ref M * L.dbOp Ref N = L.dbOp Ref (M * N) := by
  rw [dbOp, dbOp, dbOp, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

omit [LinearOrder X] [Fintype Ref] in
@[simp] theorem dbOp_one : L.dbOp Ref 1 = 1 := by
  rw [dbOp, one_kronecker_one, submatrix_one_equiv]

omit [LinearOrder X] [Fintype Ref] in
theorem dbOp_add (M N : Matrix (DenseWires X n) (DenseWires X n) ℂ) :
    L.dbOp Ref (M + N) = L.dbOp Ref M + L.dbOp Ref N := by
  ext z z'
  simp only [dbOp_apply, Matrix.add_apply]
  split_ifs <;> simp

omit [LinearOrder X] [Fintype Ref] in
theorem dbOp_sub (M N : Matrix (DenseWires X n) (DenseWires X n) ℂ) :
    L.dbOp Ref (M - N) = L.dbOp Ref M - L.dbOp Ref N := by
  ext z z'
  simp only [dbOp_apply, Matrix.sub_apply]
  split_ifs <;> simp

omit [LinearOrder X] [Fintype Ref] in
theorem dbOp_smul (c : ℂ) (M : Matrix (DenseWires X n) (DenseWires X n) ℂ) :
    L.dbOp Ref (c • M) = c • L.dbOp Ref M := by
  ext z z'
  simp only [dbOp_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

omit [LinearOrder X] [Fintype Ref] in
theorem conjTranspose_dbOp (M : Matrix (DenseWires X n) (DenseWires X n) ℂ) :
    (L.dbOp Ref M)ᴴ = L.dbOp Ref Mᴴ := by
  rw [dbOp, dbOp, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

omit [LinearOrder X] [Fintype Ref] in
theorem diagOp_eq_dbOp (d : DenseWires X n → ℂ) : L.diagOp Ref d = L.dbOp Ref (diagonal d) :=
  L.diagOp_eq_submatrix Ref d

variable {L Ref} in
/-- An operator that is `G ⊗ₖ 1` under the splitting commutes with every operator on the database
wires. -/
theorem commute_dbOp_of_eq {A : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    {G : Matrix ((L.OffDB → Bool) × Ref) ((L.OffDB → Bool) × Ref) ℂ}
    (hA : A = (G ⊗ₖ (1 : Matrix (DenseWires X n) (DenseWires X n) ℂ)).submatrix (L.split Ref)
      (L.split Ref)) (M : Matrix (DenseWires X n) (DenseWires X n) ℂ) :
    Commute A (L.dbOp Ref M) := by
  subst hA
  change _ * _ = _ * _
  rw [dbOp, submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

/-- **A gate off the database commutes with every operator on the database wires.** -/
theorem commute_placedGate_dbOp {k : ℕ} {w : Fin k ↪ V} (hw : L.MissesDB w) (U : Gate k)
    (M : Matrix (DenseWires X n) (DenseWires X n) ℂ) :
    Commute (placedGate Ref w U) (L.dbOp Ref M) := by
  obtain ⟨G, hG⟩ := L.exists_placedGate_eq_kronecker_one Ref hw U
  exact commute_dbOp_of_eq hG M

/-- **A measurement outcome off the database commutes with every operator on the database
wires.** -/
theorem commute_placedOutcome_dbOp {k : ℕ} {w : Fin k ↪ V} (hw : L.MissesDB w)
    (v : Fin k → Bool) (M : Matrix (DenseWires X n) (DenseWires X n) ℂ) :
    Commute (placedOutcome Ref w v) (L.dbOp Ref M) := by
  obtain ⟨G, hG⟩ := L.exists_placedOutcome_eq_kronecker_one Ref hw v
  exact commute_dbOp_of_eq hG M

/-! #### Operators on one register -/

/-- **An operator on register `x`**: `B` on the `n + 1` wires of register `x`, the identity on the
other registers. -/
noncomputable def regOp (x : X) (B : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) :
    Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  L.dbOp Ref (TableRegister.tableOp (W := fun _ : X => Fin (n + 1) → Bool) x B)

theorem regOp_mul (x : X) (B B' : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) :
    L.regOp Ref x B * L.regOp Ref x B' = L.regOp Ref x (B * B') := by
  rw [regOp, regOp, regOp, dbOp_mul, TableRegister.tableOp_mul]

theorem commute_regOp_of_ne {x y : X} (hxy : x ≠ y)
    (B B' : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) :
    Commute (L.regOp Ref x B) (L.regOp Ref y B') := by
  change _ * _ = _ * _
  rw [regOp, regOp, dbOp_mul, dbOp_mul,
    (TableRegister.tableOp_commute (W := fun _ : X => Fin (n + 1) → Bool) hxy B B').eq]

omit [Fintype Ref] in
theorem conjTranspose_regOp (x : X) (B : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) :
    (L.regOp Ref x B)ᴴ = L.regOp Ref x Bᴴ := by
  rw [regOp, regOp, conjTranspose_dbOp, TableRegister.conjTranspose_tableOp]

omit [Fintype Ref] in
theorem regOp_add (x : X) (B B' : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) :
    L.regOp Ref x (B + B') = L.regOp Ref x B + L.regOp Ref x B' := by
  rw [regOp, regOp, regOp, TableRegister.tableOp_add, dbOp_add]

omit [Fintype Ref] in
theorem regOp_sub (x : X) (B B' : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) :
    L.regOp Ref x (B - B') = L.regOp Ref x B - L.regOp Ref x B' := by
  rw [regOp, regOp, regOp, TableRegister.tableOp_sub, dbOp_sub]

omit [Fintype Ref] in
theorem regOp_smul (x : X) (c : ℂ) (B : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) :
    L.regOp Ref x (c • B) = c • L.regOp Ref x B := by
  rw [regOp, regOp, TableRegister.tableOp_smul, dbOp_smul]

omit [Fintype Ref] in
@[simp] theorem regOp_one (x : X) : L.regOp Ref x 1 = 1 := by
  rw [regOp, TableRegister.tableOp_one, dbOp_one]

omit [Fintype Ref] in
@[simp] theorem regOp_zero (x : X) : L.regOp Ref x 0 = 0 := by
  have h := L.regOp_smul Ref x 0 1
  rwa [zero_smul, zero_smul] at h

/-! #### The lock and the compressed subspace -/

/-- **The read lock** `L x h = F |some h⟩⟨some h| F` on register `x`, transported to the wires:
`0` on the junk states of register `x`. -/
noncomputable def lock (x : X) (h : Fin n → Bool) : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  L.regOp Ref x (embedOpZero (regEmbed n)
    (F (Fin n → Bool) * Matrix.single (some h) (some h) 1 * F (Fin n → Bool)))

/-- The projector onto "register `x` is along `|plus⟩` or is junk": its kernel, for every `x`,
is the compressed subspace. -/
noncomputable def badOp (x : X) : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  L.regOp Ref x (blockEmbed (regEmbed n) (plusProj (Fin n → Bool)) 1)

/-- **The compressed subspace on the wires**: no register is junk, and no register has a
component along `|plus⟩`. This is the image under the splitting of `embedVec` of the `NoPlus`
vectors of `Compressed.lean`. -/
def Compressed (φ : EuclideanSpace ℂ (ClosedDev V Ref)) : Prop :=
  ∀ x, (L.badOp Ref x).toEuclideanLin φ = 0

theorem lock_mul_lock (x : X) (h h' : Fin n → Bool) :
    L.lock Ref x h * L.lock Ref x h' = if h = h' then L.lock Ref x h else 0 := by
  rw [lock, lock, regOp_mul, embedOpZero, embedOpZero, blockEmbed_mul, FsF_mul_FsF,
    Matrix.mul_zero]
  split_ifs
  · rfl
  · rw [blockEmbed_zero, regOp_zero]

theorem lock_mul_self (x : X) (h : Fin n → Bool) :
    L.lock Ref x h * L.lock Ref x h = L.lock Ref x h := by
  rw [lock_mul_lock, ite_eq_left rfl]

omit [Fintype Ref] in
theorem conjTranspose_lock (x : X) (h : Fin n → Bool) : (L.lock Ref x h)ᴴ = L.lock Ref x h := by
  rw [lock, conjTranspose_regOp, embedOpZero, conjTranspose_blockEmbed, conjTranspose_FsF,
    conjTranspose_zero]

/-- **The locks commute with each other.** -/
theorem commute_lock_lock (x y : X) (h h' : Fin n → Bool) :
    Commute (L.lock Ref x h) (L.lock Ref y h') := by
  by_cases hxy : x = y
  · subst hxy
    change _ * _ = _ * _
    rw [lock_mul_lock, lock_mul_lock]
    by_cases hh : h = h'
    · subst hh
      rfl
    · rw [ite_eq_right hh, ite_eq_right (Ne.symm hh)]
  · exact L.commute_regOp_of_ne Ref hxy _ _

theorem commute_lock_badOp (x y : X) (h : Fin n → Bool) :
    Commute (L.lock Ref x h) (L.badOp Ref y) := by
  by_cases hxy : x = y
  · subst hxy
    change _ * _ = _ * _
    rw [lock, badOp, regOp_mul, regOp_mul, embedOpZero, blockEmbed_mul, blockEmbed_mul,
      FsF_mul_plusProj, plusProj_mul_FsF, Matrix.zero_mul, Matrix.mul_zero]
  · exact L.commute_regOp_of_ne Ref hxy _ _

variable {L Ref} in
/-- Every operator that commutes with the projectors `badOp` keeps the compressed subspace. -/
theorem Compressed.of_commute {A : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    (hA : ∀ x, Commute A (L.badOp Ref x)) {φ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hφ : L.Compressed Ref φ) : L.Compressed Ref (A.toEuclideanLin φ) :=
  fun x => by rw [← toEuclideanLin_comm_apply (hA x), hφ x, map_zero]

variable {L Ref} in
/-- **The lock keeps the compressed subspace.** -/
theorem Compressed.lock_apply {φ : EuclideanSpace ℂ (ClosedDev V Ref)} (hφ : L.Compressed Ref φ)
    (x : X) (h : Fin n → Bool) : L.Compressed Ref ((L.lock Ref x h).toEuclideanLin φ) :=
  hφ.of_commute fun y => L.commute_lock_badOp Ref x y h

variable {L Ref} in
/-- **A gate off the database keeps the compressed subspace.** -/
theorem Compressed.placedGate_apply {φ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hφ : L.Compressed Ref φ) {k : ℕ} {w : Fin k ↪ V} (hw : L.MissesDB w) (U : Gate k) :
    L.Compressed Ref ((placedGate Ref w U).toEuclideanLin φ) :=
  hφ.of_commute fun _ => L.commute_placedGate_dbOp Ref hw U _

variable {L Ref} in
/-- **A measurement outcome off the database keeps the compressed subspace.** -/
theorem Compressed.placedOutcome_apply {φ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hφ : L.Compressed Ref φ) {k : ℕ} {w : Fin k ↪ V} (hw : L.MissesDB w) (v : Fin k → Bool) :
    L.Compressed Ref ((placedOutcome Ref w v).toEuclideanLin φ) :=
  hφ.of_commute fun _ => L.commute_placedOutcome_dbOp Ref hw v _

/-- **The lock commutes with every gate off the database.** -/
theorem commute_placedGate_lock {k : ℕ} {w : Fin k ↪ V} (hw : L.MissesDB w) (U : Gate k) (x : X)
    (h : Fin n → Bool) : Commute (placedGate Ref w U) (L.lock Ref x h) :=
  L.commute_placedGate_dbOp Ref hw U _

/-- **The lock commutes with every measurement outcome off the database.** -/
theorem commute_placedOutcome_lock {k : ℕ} {w : Fin k ↪ V} (hw : L.MissesDB w) (v : Fin k → Bool)
    (x : X) (h : Fin n → Bool) : Commute (placedOutcome Ref w v) (L.lock Ref x h) :=
  L.commute_placedOutcome_dbOp Ref hw v _

/-! #### The value projector and the lock -/

private theorem tableOp_diagonal (x : X) (g : (Fin (n + 1) → Bool) → ℂ) :
    TableRegister.tableOp (W := fun _ : X => Fin (n + 1) → Bool) x (diagonal g) =
      diagonal fun y : DenseWires X n => g (y x) := by
  ext T T'
  rw [TableRegister.tableOp_apply, diagonal_apply, diagonal_apply]
  by_cases hT : T = T'
  · subst hT
    simp
  · rw [ite_eq_right hT]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans (by rw [← h2, Function.update_eq_self])) (Ne.symm hT)
    · rfl
    · rfl

private theorem diagonal_regDec_eq (t : Fin n → Bool) :
    (diagonal fun w : Fin (n + 1) → Bool => if regDec w = some t then (1 : ℂ) else 0) =
      embedOpZero (regEmbed n) (Matrix.single (some t) (some t) 1) := by
  rw [diagonal_eq_blockEmbed (regEmbed n), embedOpZero]
  congr 1
  · ext o o'
    simp only [diagonal_apply, Function.comp_apply, regDec_regEmbed, single_apply]
    by_cases ho : o = o'
    · subst ho
      by_cases ht : o = some t
      · subst ht
        simp
      · rw [ite_eq_left rfl, ite_eq_right ht, ite_eq_right fun h => ht h.1.symm]
    · rw [ite_eq_right ho, ite_eq_right fun h => ho (h.1.symm.trans h.2)]
  · ext c c'
    simp [diagonal_apply, regDec_of_not_exists c.property]

omit [Fintype Ref] in
/-- **The value projector is an operator on register `x`.** -/
theorem valueIs_eq_regOp (x : X) (t : Fin n → Bool) :
    L.valueIs Ref x t =
      L.regOp Ref x (embedOpZero (regEmbed n) (Matrix.single (some t) (some t) 1)) := by
  rw [valueIs, diagOp_eq_dbOp, regOp, ← diagonal_regDec_eq, tableOp_diagonal]

/-- **The read lock, the paper's eq. (8), on wires**: after the lock `L x t`, register `x` is off
"decodes to `some t`" with squared norm at most `2 / 2ⁿ` times the squared norm. -/
theorem norm_sq_one_sub_valueIs_lock_le (x : X) (t : Fin n → Bool)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ‖(1 - L.valueIs Ref x t).toEuclideanLin ((L.lock Ref x t).toEuclideanLin φ)‖ ^ 2 ≤
      2 / 2 ^ n * ‖(L.lock Ref x t).toEuclideanLin φ‖ ^ 2 := by
  have hE : (Matrix.single (some t) (some t) (1 : ℂ))ᴴ = Matrix.single (some t) (some t) 1 := by
    rw [conjTranspose_single, star_one]
  have hP : 1 - L.valueIs Ref x t =
      L.regOp Ref x (blockEmbed (regEmbed n) (1 - Matrix.single (some t) (some t) 1) 1) := by
    rw [valueIs_eq_regOp, ← regOp_one L Ref x, ← regOp_sub, ← blockEmbed_one (e := regEmbed n),
      embedOpZero, blockEmbed_sub, sub_zero]
  rw [hP, norm_sq_proj_apply_proj (c := 2 * (Fintype.card (Fin n → Bool) : ℝ)⁻¹ -
    (Fintype.card (Fin n → Bool) : ℝ)⁻¹ ^ 2)]
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [natCast_card_bits, div_eq_mul_inv]
    nlinarith [sq_nonneg ((2 : ℝ) ^ n)⁻¹]
  · rw [conjTranspose_regOp, conjTranspose_blockEmbed, conjTranspose_sub, conjTranspose_one, hE,
      conjTranspose_one]
  · rw [regOp_mul, blockEmbed_mul, Matrix.mul_one]
    congr 2
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      single_mul_single_same, mul_one, sub_self, sub_zero]
  · exact L.conjTranspose_lock Ref x t
  · exact L.lock_mul_self Ref x t
  · rw [lock, regOp_mul, regOp_mul, embedOpZero, blockEmbed_mul, blockEmbed_mul,
      FsF_mul_one_sub_mul_FsF, Matrix.zero_mul, Matrix.zero_mul, ← regOp_smul, blockEmbed_smul,
      smul_zero]

/-! #### The read step under the read splitting -/

omit [Fintype X] [LinearOrder X] in
/-- Off the database, two basis states agree iff their scratch wires agree and their wires off the
scratch and the database agree. -/
theorem offDB_eq_iff (z z' : Fin (Wires.card V) → Bool) :
    (fun j : L.OffDB => z j.val) = (fun j => z' j.val) ↔
      L.scrBits z = L.scrBits z' ∧ (fun j : L.OffSD => z j.val) = fun j => z' j.val := by
  constructor
  · intro h
    refine ⟨funext fun i => congrFun h ⟨L.scrPos i, fun ⟨p, hp⟩ =>
      L.db_ne_scr p i ((Wires.equiv (W := V)).injective hp)⟩, funext fun j =>
        congrFun h ⟨j.val, fun ⟨p, hp⟩ => j.property ⟨Sum.inr p, hp⟩⟩⟩
  · rintro ⟨h1, h2⟩
    funext j
    by_cases hs : ∃ i, L.scrPos i = j.val
    · obtain ⟨i, hi⟩ := hs
      rw [← hi]
      exact congrFun h1 i
    · have hj : ¬∃ s, L.sdPos s = j.val := by
        rintro ⟨i | p, hp⟩
        · exact hs ⟨i, hp⟩
        · exact j.property ⟨p, hp⟩
      exact congrFun h2 ⟨j.val, hj⟩

omit [LinearOrder X] [Fintype Ref] in
/-- **An operator on the database wires under the read splitting.** -/
theorem dbOp_eq_readSplit (M : Matrix (DenseWires X n) (DenseWires X n) ℂ) :
    L.dbOp Ref M = (((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ M) ⊗ₖ
      (1 : Matrix ((L.OffSD → Bool) × Ref) ((L.OffSD → Bool) × Ref) ℂ)).submatrix
        (L.readSplit Ref) (L.readSplit Ref) := by
  ext ⟨z, r⟩ ⟨z', r'⟩
  rw [dbOp_apply, submatrix_apply, readSplit_apply, readSplit_apply, kronecker_apply,
    kronecker_apply, split_apply, split_apply]
  simp only [Matrix.one_apply, Prod.mk.injEq, L.offDB_eq_iff]
  by_cases h1 : L.scrBits z = L.scrBits z' <;>
    by_cases h2 : (fun j : L.OffSD => z j.val) = fun j => z' j.val <;>
    by_cases h3 : r = r' <;> simp [h1, h2, h3]

omit [LinearOrder X] [Fintype Ref] in
/-- The scratch measurement under the read splitting. -/
theorem placedOutcome_scr_eq (v : Fin n → Bool) :
    placedOutcome Ref L.scr v =
      (diagonal (fun p : (Fin n → Bool) × DenseWires X n => if p.1 = v then (1 : ℂ) else 0) ⊗ₖ
        (1 : Matrix ((L.OffSD → Bool) × Ref) ((L.OffSD → Bool) × Ref) ℂ)).submatrix
        (L.readSplit Ref) (L.readSplit Ref) := by
  rw [diagonal_kronecker_one_submatrix, placedOutcome, outcomeProjection_eq_diagonal,
    ← diagonal_one, diagonal_kronecker_diagonal]
  simp only [mul_one]
  rfl

omit [LinearOrder X] [Fintype Ref] in
/-- The reset of the scratch under the read splitting. -/
theorem placedGate_scr_xorConstGate (v : Fin n → Bool) :
    placedGate Ref L.scr (xorConstGate v) =
      ((xorMat v ⊗ₖ (1 : Matrix (DenseWires X n) (DenseWires X n) ℂ)) ⊗ₖ
        (1 : Matrix ((L.OffSD → Bool) × Ref) ((L.OffSD → Bool) × Ref) ℂ)).submatrix
        (L.readSplit Ref) (L.readSplit Ref) := by
  ext ⟨z, r⟩ ⟨z', r'⟩
  rw [placedGate, kronecker_apply, place_apply, submatrix_apply, readSplit_apply, readSplit_apply,
    kronecker_apply, kronecker_apply]
  dsimp only
  have hx : ((xorConstGate v : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      (z ∘ (L.scr.trans (Wires.equiv (W := V)).toEmbedding))
      (z' ∘ (L.scr.trans (Wires.equiv (W := V)).toEmbedding)) =
      xorMat v (L.scrBits z) (L.scrBits z') := rfl
  rw [hx]
  by_cases hdb : L.dbWires z = L.dbWires z'
  · by_cases hoff : (fun j : L.OffSD => z j.val) = fun j => z' j.val
    · rw [ite_eq_left ((L.agree_off_scr_iff z z').2 ⟨hdb, hoff⟩)]
      simp [Matrix.one_apply, hdb, hoff]
    · rw [ite_eq_right fun h => hoff ((L.agree_off_scr_iff z z').1 h).2]
      simp [Matrix.one_apply, hoff]
  · rw [ite_eq_right fun h => hdb ((L.agree_off_scr_iff z z').1 h).1]
    simp [Matrix.one_apply, hdb]

/-- **The Kraus operator of a read at `x` with outcome `v`**, before the continuation: the read
gate, the outcome `v` of the scratch measurement, then the reset `xorConstGate v`. -/
noncomputable def readOp (x : X) (v : Fin n → Bool) :
    Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  placedGate Ref L.scr (xorConstGate v) * placedOutcome Ref L.scr v *
    placedGate Ref (L.readEmb x) (readGate n)

private theorem xor_eq_self_iff (s v : Fin n → Bool) :
    (fun i => Bool.xor (s i) (v i)) = v ↔ s = fun _ => false := by
  simp only [funext_iff]
  exact forall_congr' fun i => by cases s i <;> cases v i <;> decide

private theorem readPrefix_block (x : X) (v : Fin n → Bool) :
    (xorMat v ⊗ₖ (1 : Matrix (DenseWires X n) (DenseWires X n) ℂ)) *
        diagonal (fun p : (Fin n → Bool) × DenseWires X n => if p.1 = v then (1 : ℂ) else 0) *
        denseRead n x *
        diagonal (fun p : (Fin n → Bool) × DenseWires X n =>
          if p.1 = (fun _ => false) then (1 : ℂ) else 0) =
      ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
        scratchBlock (denseRead n x) v (fun _ => false)) *
        diagonal (fun p : (Fin n → Bool) × DenseWires X n =>
          if p.1 = (fun _ => false) then (1 : ℂ) else 0) := by
  ext ⟨s, w⟩ ⟨s', w'⟩
  rw [mul_diagonal, mul_diagonal]
  by_cases hs' : s' = fun _ => false
  · rw [ite_eq_left hs', mul_one, mul_one, hs', Matrix.mul_apply,
      Finset.sum_eq_single ((v, w) : (Fin n → Bool) × DenseWires X n)]
    · rw [mul_diagonal, kronecker_apply, kronecker_apply, Matrix.one_apply_eq, mul_one,
        ite_eq_left rfl,
        mul_one, xorMat_apply, scratchBlock_apply, Matrix.one_apply]
      by_cases hs : s = fun _ => false
      · rw [ite_eq_left ((xor_eq_self_iff s v).2 hs), ite_eq_left hs]
      · rw [ite_eq_right fun h => hs ((xor_eq_self_iff s v).1 h), ite_eq_right hs]
    · rintro ⟨m1, m2⟩ _ hm
      rw [mul_diagonal, kronecker_apply]
      by_cases h1 : m1 = v
      · have h2 : w ≠ m2 := fun h => hm (by rw [h1, h])
        rw [Matrix.one_apply_ne h2, mul_zero, zero_mul, zero_mul]
      · rw [ite_eq_right h1, mul_zero, zero_mul]
    · simp
  · rw [ite_eq_right hs', mul_zero, mul_zero]

/-- **The read on a vector with the scratch `0`**: the read's Kraus operator is the scratch block of
the read on wires, an operator on the database wires. -/
theorem readOp_mul_placedOutcome_zero (x : X) (v : Fin n → Bool) :
    L.readOp Ref x v * placedOutcome Ref L.scr (fun _ => false) =
      L.dbOp Ref (scratchBlock (denseRead n x) v (fun _ => false)) *
        placedOutcome Ref L.scr (fun _ => false) := by
  rw [readOp, placedGate_scr_xorConstGate, placedOutcome_scr_eq, placedOutcome_scr_eq,
    placedGate_readEmb, dbOp_eq_readSplit]
  simp only [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]
  rw [readPrefix_block]

variable {L Ref} in
omit [Fintype X] [LinearOrder X] in
theorem placedOutcome_zero_apply_of_scrZero {φ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hφ : L.ScrZero Ref φ) :
    (placedOutcome Ref L.scr (fun _ => false)).toEuclideanLin φ = φ := by
  ext z
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, placedOutcome_eq, outcomeProjection_eq_diagonal,
    mulVec_diagonal]
  split_ifs with h
  · rw [one_mul]
  · rw [zero_mul]
    exact (hφ z h).symm

variable {L Ref} in
/-- **A read of a compressed vector with the scratch `0` is the lock**: the history of a read
step at `x` with outcome `v` maps `φ` to `L x v φ` (DFMS Prop 4.5, `readKraus_apply_of_noPlus`
on wires). -/
theorem readOp_apply_of_compressed {φ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hc : L.Compressed Ref φ) (hs : L.ScrZero Ref φ) (x : X) (v : Fin n → Bool) :
    (L.readOp Ref x v).toEuclideanLin φ = (L.lock Ref x v).toEuclideanLin φ := by
  have h0 := placedOutcome_zero_apply_of_scrZero hs
  calc (L.readOp Ref x v).toEuclideanLin φ
      = (L.readOp Ref x v * placedOutcome Ref L.scr (fun _ => false)).toEuclideanLin φ := by
        rw [toEuclideanLin_mul_apply, h0]
    _ = (L.dbOp Ref (scratchBlock (denseRead n x) v (fun _ => false))).toEuclideanLin φ := by
        rw [readOp_mul_placedOutcome_zero, toEuclideanLin_mul_apply, h0]
    _ = _ := by
        rw [scratchBlock_denseRead, regReadKraus]
        by_cases hv : v = fun _ => false
        · rw [ite_eq_left hv, ite_eq_left hv, Matrix.mul_add, Matrix.add_mul,
            F_mul_single_none_mul_F,
            ← zero_add (1 : Matrix (EmbCompl (regEmbed n)) (EmbCompl (regEmbed n)) ℂ),
            ← blockEmbed_add, TableRegister.tableOp_add, dbOp_add, map_add, LinearMap.add_apply]
          have hb := hc x
          rw [badOp, regOp] at hb
          rw [hb, add_zero]
          rfl
        · rw [ite_eq_right hv, ite_eq_right hv, add_zero]
          rfl

variable {L Ref} in
/-- **A read keeps the compressed subspace.** -/
theorem Compressed.readOp_apply {φ : EuclideanSpace ℂ (ClosedDev V Ref)} (hc : L.Compressed Ref φ)
    (hs : L.ScrZero Ref φ) (x : X) (v : Fin n → Bool) :
    L.Compressed Ref ((L.readOp Ref x v).toEuclideanLin φ) := by
  rw [readOp_apply_of_compressed hc hs]
  exact hc.lock_apply x v

omit [Fintype X] [LinearOrder X] in
theorem scrZero_readOp (x : X) (v : Fin n → Bool) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    L.ScrZero Ref ((L.readOp Ref x v).toEuclideanLin φ) := by
  rw [readOp, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  exact L.scrZero_reset Ref v _

omit [Fintype X] [LinearOrder X] in
/-- **The read is a complete measurement**: `∑ v, ‖K_v φ‖² = ‖φ‖²`. -/
theorem sum_norm_sq_readOp (x : X) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ v, ‖(L.readOp Ref x v).toEuclideanLin φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  simp only [readOp, toEuclideanLin_mul_apply, norm_sq_placedGate]
  rw [sum_norm_sq_placedOutcome, norm_sq_placedGate]

variable {L Ref} in
/-- **A locked register replies its lock**: if `φ` is compressed, has the scratch `0` and is
locked at `(x, h)`, the read at `x` replies `h` with certainty, and the vector is unchanged. -/
theorem readOp_apply_of_lock {φ : EuclideanSpace ℂ (ClosedDev V Ref)} (hc : L.Compressed Ref φ)
    (hs : L.ScrZero Ref φ) {x : X} {h : Fin n → Bool}
    (hl : (L.lock Ref x h).toEuclideanLin φ = φ) (v : Fin n → Bool) :
    (L.readOp Ref x v).toEuclideanLin φ = if v = h then φ else 0 := by
  rw [readOp_apply_of_compressed hc hs, ← hl, ← toEuclideanLin_mul_apply, lock_mul_lock]
  split_ifs with hv
  · rw [hv]
  · simp

end DBLayout

/-! ### The query gate on the compressed database -/

section DenseQuery

variable {X : Type} [Fintype X] [LinearOrder X] {n : ℕ}


private theorem one_kronecker_one_kronecker {C D B : Type} [DecidableEq C] [DecidableEq D]
    (T : Matrix B B ℂ) :
    (1 : Matrix C C ℂ) ⊗ₖ ((1 : Matrix D D ℂ) ⊗ₖ T) =
      ((1 : Matrix (C × D) (C × D) ℂ) ⊗ₖ T).submatrix (Equiv.prodAssoc C D B).symm
        (Equiv.prodAssoc C D B).symm := by
  ext ⟨c, d, b⟩ ⟨c', d', b'⟩
  simp only [kronecker_apply, submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hc : c = c' <;> by_cases hd : d = d' <;> simp [hc, hd]

private theorem tableOp_blockEmbed_dbEmbed_junk (x : X)
    (M : Matrix (Option (Fin n → Bool)) (Option (Fin n → Bool)) ℂ)
    (N : Matrix (EmbCompl (regEmbed n)) (EmbCompl (regEmbed n)) ℂ) (b : DenseDB X n)
    {w : DenseWires X n} (hw : ¬∃ b', dbEmbed X n b' = w) :
    TableRegister.tableOp (W := fun _ : X => Fin (n + 1) → Bool) x (blockEmbed (regEmbed n) M N)
        (dbEmbed X n b) w = 0 ∧
      TableRegister.tableOp (W := fun _ : X => Fin (n + 1) → Bool) x
        (blockEmbed (regEmbed n) M N) w (dbEmbed X n b) = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, ¬∃ o, regEmbed n o = w y := by
    rw [exists_dbEmbed_eq_iff, not_forall] at hw
    exact hw
  constructor
  · rw [TableRegister.tableOp_apply]
    split_ifs with hu
    · rw [Function.update_eq_iff] at hu
      by_cases hyx : y = x
      · rw [hyx] at hy
        exact blockEmbed_apply_embed_compl (e := regEmbed n) M N (b x) ⟨w x, hy⟩
      · exact absurd ⟨b y, hu.2 y hyx⟩ hy
    · rfl
  · rw [TableRegister.tableOp_apply]
    split_ifs with hu
    · rw [Function.update_eq_iff] at hu
      by_cases hyx : y = x
      · rw [hyx] at hy
        exact blockEmbed_apply_compl_embed (e := regEmbed n) M N ⟨w x, hy⟩ (b x)
      · exact absurd ⟨b y, (hu.2 y hyx).symm⟩ hy
    · rfl

omit [Fintype X] [LinearOrder X] in
private theorem not_exists_dbEmbed_of_ctrl {C D : Type}
    (c : EmbCompl (ctrlDbEmbed X n D C)) : ¬∃ b', dbEmbed X n b' = c.val.2.2 := by
  rintro ⟨b', hb'⟩
  exact c.property ⟨(c.val.1, c.val.2.1, b'), by simp [hb']⟩

/-- An operator `B` on register `x` of the wires, next to a control and a device. -/
private noncomputable def wireRegOp (C D : Type) [DecidableEq C] [DecidableEq D] (x : X)
    (B : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) :
    Matrix (C × (D × DenseWires X n)) (C × (D × DenseWires X n)) ℂ :=
  (1 : Matrix C C ℂ) ⊗ₖ ((1 : Matrix D D ℂ) ⊗ₖ
    TableRegister.tableOp (W := fun _ : X => Fin (n + 1) → Bool) x B)

/-- An operator on register `x` of the wires, next to a control and a device, keeps the valid
wires. -/
private theorem wireRegOp_blockEmbed {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] (x : X)
    (M : Matrix (Option (Fin n → Bool)) (Option (Fin n → Bool)) ℂ)
    (N : Matrix (EmbCompl (regEmbed n)) (EmbCompl (regEmbed n)) ℂ) :
    wireRegOp C D x (blockEmbed (regEmbed n) M N) =
      blockEmbed (ctrlDbEmbed X n D C) ((1 : Matrix C C ℂ) ⊗ₖ ((1 : Matrix D D ℂ) ⊗ₖ
        TableRegister.tableOp (W := fun _ : X => Option (Fin n → Bool)) x M))
        ((wireRegOp C D x (blockEmbed (regEmbed n) M N)).submatrix Subtype.val Subtype.val) := by
  rw [eq_blockEmbed_iff]
  ext (b | c) (b' | c')
  · simp only [wireRegOp, submatrix_apply, embedEquiv_inl, fromBlocks_apply₁₁, ctrlDbEmbed_apply,
      kroneckerMap_apply]
    congr 2
    rw [TableRegister.tableOp_apply, TableRegister.tableOp_apply]
    refine if_congr ?_ (blockEmbed_apply_embed (e := regEmbed n) _ _ _ _) rfl
    simp only [Function.update_eq_iff, true_and, dbEmbed_apply, EmbeddingLike.apply_eq_iff_eq]
  · simp only [wireRegOp, submatrix_apply, embedEquiv_inl, embedEquiv_inr, fromBlocks_apply₁₂,
      Matrix.zero_apply, ctrlDbEmbed_apply, kroneckerMap_apply]
    rw [(tableOp_blockEmbed_dbEmbed_junk x M N b.2.2 (not_exists_dbEmbed_of_ctrl c')).1,
      mul_zero, mul_zero]
  · simp only [wireRegOp, submatrix_apply, embedEquiv_inl, embedEquiv_inr, fromBlocks_apply₂₁,
      Matrix.zero_apply, ctrlDbEmbed_apply, kroneckerMap_apply]
    rw [(tableOp_blockEmbed_dbEmbed_junk x M N b'.2.2 (not_exists_dbEmbed_of_ctrl c)).2,
      mul_zero, mul_zero]
  · rfl

/-- **The query commutes with an operator on register `x`** of the wires that is `M` on the valid
states, if the abstract query commutes with `M` on register `x`. -/
private theorem commute_denseQuery {a : ℕ} (addr : (Fin a → Bool) → Option X) (x : X)
    (M : Matrix (Option (Fin n → Bool)) (Option (Fin n → Bool)) ℂ)
    (N : Matrix (EmbCompl (regEmbed n)) (EmbCompl (regEmbed n)) ℂ)
    (hM : Commute (tableQuery (V := fun _ : X => Fin n → Bool) addr
        (fun _ _ => xorCtrl Unit n) fun _ => 1)
      (TableRegister.onRegister (D := (Fin a → Bool) × ((Fin n → Bool) × Unit))
        (W := fun _ : X => Option (Fin n → Bool)) x M)) :
    Commute (denseQuery Unit n addr)
      (wireRegOp (Fin a → Bool) ((Fin n → Bool) × Unit) x (blockEmbed (regEmbed n) M N)) := by
  rw [wireRegOp_blockEmbed]
  have hO : xorCompressedQuery Unit n addr = (tableQuery (V := fun _ : X => Fin n → Bool) addr
      (fun _ _ => xorCtrl Unit n) fun _ => 1).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm := by
    rw [tableQuery, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
    rfl
  have hc : Commute (xorCompressedQuery Unit n addr)
      ((1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) ⊗ₖ
        ((1 : Matrix ((Fin n → Bool) × Unit) ((Fin n → Bool) × Unit) ℂ) ⊗ₖ
          TableRegister.tableOp (W := fun _ : X => Option (Fin n → Bool)) x M)) := by
    rw [hO, one_kronecker_one_kronecker]
    exact commute_submatrix hM _
  have h := embedOp_mul_blockEmbed_sub (e := ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool))
    (xorCompressedQuery Unit n addr) ((1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) ⊗ₖ
        ((1 : Matrix ((Fin n → Bool) × Unit) ((Fin n → Bool) × Unit) ℂ) ⊗ₖ
          TableRegister.tableOp (W := fun _ : X => Option (Fin n → Bool)) x M))
    ((wireRegOp (Fin a → Bool) ((Fin n → Bool) × Unit) x
      (blockEmbed (regEmbed n) M N)).submatrix Subtype.val Subtype.val)
  rw [hc.eq, sub_self] at h
  have h0 : embedOpZero (ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool))
      (0 : Matrix ((Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseDB X n))
        ((Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseDB X n)) ℂ) = 0 := by
    rw [embedOpZero, blockEmbed, fromBlocks_zero]
    rfl
  rw [h0] at h
  exact sub_eq_zero.mp h

/-- **Along a nonzero entry of the dense query, the decoded database gains at most one non-empty
register.** -/
private theorem dbSize_le_of_denseQuery_apply_ne_zero {a : ℕ} (addr : (Fin a → Bool) → Option X)
    {b b' : (Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseWires X n)}
    (h : denseQuery Unit n addr b b' ≠ 0) :
    dbSize (dbDec (queryDatabase b)) ≤ dbSize (dbDec (queryDatabase b')) + 1 := by
  let : DecidableEq (EmbCompl (ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool))) :=
    Subtype.instDecidableEq
  obtain ⟨s, rfl⟩ :=
    (embedEquiv (ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool))).surjective b
  obtain ⟨s', rfl⟩ :=
    (embedEquiv (ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool))).surjective b'
  rw [denseQuery, embedOp] at h
  rcases s with p | c <;> rcases s' with p' | c'
  · rw [embedEquiv_inl, embedEquiv_inl, blockEmbed_apply_embed] at h
    simpa using dbSize_le_of_query_apply_ne_zero h
  · rw [embedEquiv_inl, embedEquiv_inr, blockEmbed_apply_embed_compl] at h
    exact absurd rfl h
  · rw [embedEquiv_inr, embedEquiv_inl, blockEmbed_apply_compl_embed] at h
    exact absurd rfl h
  · rw [embedEquiv_inr, embedEquiv_inr, blockEmbed_apply_compl, Matrix.one_apply] at h
    split_ifs at h with hcc
    · rw [hcc]
      exact Nat.le_succ _
    · exact absurd rfl h

/-- **The collision bound of the dense query**, for the digest `fun _ v => v`: `P O (1 - P) S_k` is
bounded by `2 √(2 k / 2ⁿ)` (DFMS Lemma 3.3 and Theorem 3.1). -/
private theorem normBound_colProj_denseQuery {a : ℕ} (addr : (Fin a → Bool) → Option X) (k : ℕ) :
    NormBound (diagonal (fun b : (Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseWires X n) =>
        if HasCollision (fun (_ : X) (v : Fin n → Bool) => v) (dbDec b.2.2) then (1 : ℂ) else 0) *
      denseQuery Unit n addr *
      diagonal (fun b : (Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseWires X n) =>
        if HasCollision (fun (_ : X) (v : Fin n → Bool) => v) (dbDec b.2.2) then (0 : ℂ) else 1) *
      diagonal (fun b : (Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseWires X n) =>
        if dbSize (dbDec b.2.2) ≤ k then (1 : ℂ) else 0))
      (2 * √(2 * k / 2 ^ n)) := by
  -- Instance search does not find these instances on its own, so they are built by hand, as the
  -- lemmas of `DenseLayout` build them.
  let iA : Fintype ((Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseDB X n)) := inferInstance
  let iW : DecidableEq ((Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseWires X n)) :=
    inferInstance
  let : DecidablePred fun w : (Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseWires X n) =>
      ¬∃ b, ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool) b = w := fun w =>
    @instDecidableNot _ (@Fintype.decidableExistsFintype _ _ (fun b => iW _ _) iA)
  let : DecidableEq (EmbCompl (ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool))) :=
    Subtype.instDecidableEq
  let : Fintype (EmbCompl (ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool))) :=
    Subtype.fintype _
  rw [diagonal_eq_blockEmbed (ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool)),
    diagonal_eq_blockEmbed (ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool)),
    diagonal_eq_blockEmbed (ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool)), denseQuery,
    embedOp, blockEmbed_mul, blockEmbed_mul, blockEmbed_mul, Matrix.mul_one, diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  refine normBound_blockEmbed ?_ ?_ (by positivity)
  swap
  · intro φ
    refine (le_of_eq ?_).trans (mul_nonneg (by positivity) (norm_nonneg φ))
    rw [norm_eq_zero]
    ext c
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal, WithLp.ofLp_zero,
      Pi.zero_apply]
    split_ifs <;> simp
  intro φ
  set dig := fun (_ : X) (v : Fin n → Bool) => v
  set ψ := (diagonal (fun b : (Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseDB X n) =>
      if HasCollision dig b.2.2 then (0 : ℂ) else 1) *
    diagonal (fun b : (Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseDB X n) =>
      if dbSize b.2.2 ≤ k then (1 : ℂ) else 0)).toEuclideanLin φ with hψdef
  have hP : ((fun b : (Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseWires X n) =>
      if HasCollision dig (dbDec b.2.2) then (1 : ℂ) else 0) ∘
        ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool)) =
      fun b => if HasCollision dig b.2.2 then (1 : ℂ) else 0 :=
    funext fun b => by simp
  have hN : ((fun b : (Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseWires X n) =>
      if HasCollision dig (dbDec b.2.2) then (0 : ℂ) else 1) ∘
        ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool)) =
      fun b => if HasCollision dig b.2.2 then (0 : ℂ) else 1 :=
    funext fun b => by simp
  have hS : ((fun b : (Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseWires X n) =>
      if dbSize (dbDec b.2.2) ≤ k then (1 : ℂ) else 0) ∘
        ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool)) =
      fun b => if dbSize b.2.2 ≤ k then (1 : ℂ) else 0 :=
    funext fun b => by simp
  rw [hP, hN, hS, Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    ← hψdef]
  have hsp : CSparse k ψ := by
    intro b hb
    simp [hψdef, Matrix.toLpLin_apply, mulVec_diagonal, not_le.mpr hb]
  have hcol : (colProj (Ctrl := Fin a → Bool) (Dev := (Fin n → Bool) × Unit) dig).toEuclideanLin
      ψ = 0 := by
    ext b
    simp only [hψdef, colProj, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal,
      ← mulVec_mulVec, WithLp.ofLp_zero, Pi.zero_apply]
    split_ifs <;> simp
  have hnorm : ‖ψ‖ ≤ ‖φ‖ := by
    have h1 := ((normBound_diagonal (d := fun b : (Fin a → Bool) × (((Fin n → Bool) × Unit) ×
      DenseDB X n) => if HasCollision dig b.2.2 then (0 : ℂ) else 1)
        fun b => by split_ifs <;> simp).mul
      (normBound_diagonal_ite fun b : (Fin a → Bool) × (((Fin n → Bool) × Unit) ×
        DenseDB X n) => dbSize b.2.2 ≤ k)) φ
    rwa [one_mul, one_mul, ← hψdef] at h1
  have hq := norm_colProj_query_le_of_colProj_eq_zero (Γ' := 1) (κ := 2 ^ n) dig
    (fun _ _ _ y => Finset.card_le_one.2 fun u hu u' hu' =>
      (Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hu').2.symm)
    (by positivity) (fun _ => by simp) addr (fun _ _ o => xorCtrl_mem_unitaryGroup Unit n o)
    (fun _ => 1) hsp hcol
  simp only [Nat.cast_one, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hq
  calc _ = ‖(colProj (Ctrl := Fin a → Bool) (Dev := (Fin n → Bool) × Unit) dig).toEuclideanLin
          ((xorCompressedQuery Unit n addr).toEuclideanLin ψ)‖ := rfl
    _ ≤ 2 * √(2 * k / 2 ^ n) * ‖ψ‖ := hq
    _ ≤ 2 * √(2 * k / 2 ^ n) * ‖φ‖ := mul_le_mul_of_nonneg_left hnorm (by positivity)

end DenseQuery

/-! ### The read gate and collisions -/

section DenseRead

variable {X : Type} [Fintype X] [LinearOrder X] {n : ℕ}

/-- The values held by the registers other than `x`. -/
private def otherValues (x : X) (B : DenseWires X n) : Finset (Fin n → Bool) :=
  univ.filter fun v => ∃ y, y ≠ x ∧ regDec (B y) = some v

/-- Two registers other than `x` hold the same value. -/
private def OtherCollide (x : X) (B : DenseWires X n) : Prop :=
  ∃ y y', y ≠ x ∧ y' ≠ x ∧ y ≠ y' ∧ ∃ v, regDec (B y) = some v ∧ regDec (B y') = some v

/-- A collision after setting register `x` to `w` is a collision of the other registers, or a value
of `w` already held by another register. -/
private theorem hasCollision_update_iff (x : X) (B : DenseWires X n) (w : Fin (n + 1) → Bool) :
    HasCollision (fun (_ : X) (v : Fin n → Bool) => v) (dbDec (Function.update B x w)) ↔
      OtherCollide x B ∨ ∃ v ∈ otherValues x B, regDec w = some v := by
  simp only [HasCollision, dbDec, Function.update_apply, OtherCollide, otherValues, mem_filter,
    mem_univ, true_and]
  constructor
  · rintro ⟨y, y', hne, v, v', hy, hy', heq⟩
    subst heq
    split_ifs at hy hy' with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inr ⟨v, ⟨y', h2, hy'⟩, hy⟩
    · exact Or.inr ⟨v, ⟨y, h1, hy⟩, hy'⟩
    · exact Or.inl ⟨y, y', h1, h2, hne, v, hy, hy'⟩
  · rintro (⟨y, y', hy, hy', hne, v, h1, h2⟩ | ⟨v, ⟨y, hy, h1⟩, h2⟩)
    · exact ⟨y, y', hne, v, v, by rw [ite_eq_right hy]; exact h1,
        by rw [ite_eq_right hy']; exact h2, rfl⟩
    · exact ⟨x, y, Ne.symm hy, v, v, by rw [ite_eq_left rfl]; exact h2,
        by rw [ite_eq_right hy]; exact h1, rfl⟩

/-- The other registers hold at most as many distinct values as there are non-empty
registers. -/
private theorem card_otherValues_le (x : X) (B : DenseWires X n) (w : Fin (n + 1) → Bool) :
    (otherValues x B).card ≤ dbSize (dbDec (Function.update B x w)) := by
  unfold dbSize
  calc (otherValues x B).card
      ≤ ((univ.filter fun y => y ≠ x ∧ regDec (B y) ≠ none).image
          fun y => (regDec (B y)).getD fun _ => false).card := by
        refine card_le_card fun v hv => ?_
        simp only [otherValues, mem_filter, mem_univ, true_and] at hv
        obtain ⟨y, hy, hv⟩ := hv
        exact mem_image.2 ⟨y, by simp [hy, hv], by simp [hv]⟩
    _ ≤ (univ.filter fun y => y ≠ x ∧ regDec (B y) ≠ none).card := card_image_le
    _ ≤ (univ.filter fun y => dbDec (Function.update B x w) y ≠ none).card := by
        refine card_le_card fun y hy => ?_
        simp only [mem_filter, mem_univ, true_and] at hy ⊢
        simp only [dbDec, Function.update_apply, ite_eq_right hy.1]
        exact hy.2

/-- **One slice of the read**: with the registers other than `x` fixed to those of `B`, the
read gate's `P G (1 - P) S_k` is bounded by `2 √(2 k / 2ⁿ)`, by Lemma 3.3 (b) for the values
of the other registers. -/
private theorem normBound_slice_read (x : X) (B : DenseWires X n) (k : ℕ) :
    NormBound (diagonal (fun a : (Fin n → Bool) × (Fin (n + 1) → Bool) =>
        if HasCollision (fun (_ : X) (v : Fin n → Bool) => v)
          (dbDec (Function.update B x a.2)) then (1 : ℂ) else 0) *
      denseReadReg n *
      diagonal (fun a : (Fin n → Bool) × (Fin (n + 1) → Bool) =>
        if HasCollision (fun (_ : X) (v : Fin n → Bool) => v)
          (dbDec (Function.update B x a.2)) then (0 : ℂ) else 1) *
      diagonal (fun a : (Fin n → Bool) × (Fin (n + 1) → Bool) =>
        if dbSize (dbDec (Function.update B x a.2)) ≤ k then (1 : ℂ) else 0))
      (2 * √(2 * k / 2 ^ n)) := by
  by_cases hR : OtherCollide x B
  · have hN : (diagonal fun a : (Fin n → Bool) × (Fin (n + 1) → Bool) =>
        if HasCollision (fun (_ : X) (v : Fin n → Bool) => v)
          (dbDec (Function.update B x a.2)) then (0 : ℂ) else 1) = 0 := by
      rw [← diagonal_zero]
      congr 1
      funext a
      rw [ite_eq_left ((hasCollision_update_iff x B a.2).2 (Or.inl hR))]
    rw [hN, Matrix.mul_zero, Matrix.zero_mul]
    exact normBound_zero (by positivity)
  by_cases hC : k < (otherValues x B).card
  · have hS : (diagonal fun a : (Fin n → Bool) × (Fin (n + 1) → Bool) =>
        if dbSize (dbDec (Function.update B x a.2)) ≤ k then (1 : ℂ) else 0) = 0 := by
      rw [← diagonal_zero]
      congr 1
      funext a
      rw [ite_eq_right (by have := card_otherValues_le x B a.2; omega)]
    rw [hS, Matrix.mul_zero]
    exact normBound_zero (by positivity)
  push Not at hC
  set C := otherValues x B with hCdef
  set D : Matrix ((Fin n → Bool) × (Fin (n + 1) → Bool)) ((Fin n → Bool) × (Fin (n + 1) → Bool))
    ℂ := diagonal fun a => if ∃ v ∈ C, regDec a.2 = some v then 1 else 0 with hDdef
  have hP : (diagonal fun a : (Fin n → Bool) × (Fin (n + 1) → Bool) =>
      if HasCollision (fun (_ : X) (v : Fin n → Bool) => v)
        (dbDec (Function.update B x a.2)) then (1 : ℂ) else 0) = D := by
    rw [hDdef]
    congr 1
    funext a
    exact if_congr ((hasCollision_update_iff x B a.2).trans (or_iff_right hR)) rfl rfl
  have hN : (diagonal fun a : (Fin n → Bool) × (Fin (n + 1) → Bool) =>
      if HasCollision (fun (_ : X) (v : Fin n → Bool) => v)
        (dbDec (Function.update B x a.2)) then (0 : ℂ) else 1) = 1 - D := by
    rw [hDdef, ← diagonal_one, diagonal_sub]
    congr 1
    funext a
    rw [if_congr ((hasCollision_update_iff x B a.2).trans (or_iff_right hR)) rfl rfl]
    split_ifs <;> simp
  have hDD : D * D = D := by
    rw [hDdef, diagonal_mul_diagonal]
    congr 1
    funext a
    split_ifs <;> simp
  have hDb : D = blockEmbed (readEmbed n)
      ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ valueProj C) 0 := by
    rw [hDdef, diagonal_eq_blockEmbed (readEmbed n), valueProj, ← diagonal_one,
      diagonal_kronecker_diagonal]
    congr 1
    · congr 1
      funext p
      obtain ⟨s, o⟩ := p
      cases o with
      | none => simp [readEmbed]
      | some v => simp [readEmbed]
    · rw [← diagonal_zero]
      congr 1
      funext c
      have hc : ¬∃ o, regEmbed n o = c.val.2 := fun ⟨o, ho⟩ =>
        c.property ⟨(c.val.1, o), Prod.ext rfl ho⟩
      simp [regDec_of_not_exists hc]
  have hcomm : NormBound (D * denseReadReg n - denseReadReg n * D) (2 * √(2 * k / 2 ^ n)) := by
    have h := embedOp_mul_blockEmbed_sub (e := readEmbed n)
      (compressedQuery (Fin n → Bool) (scratchXor n))
      ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ valueProj C) 0
    rw [hDb, denseReadReg, ← neg_sub, h]
    refine ((normBound_embedOpZero (normBound_commutator_compressedQuery_valueProj
      (scratchXor_mem_unitaryGroup n) C) (by positivity)).neg).mono ?_
    rw [natCast_card_bits]
    have hk : (C.card : ℝ) ≤ k := by exact_mod_cast hC
    gcongr
  have hNb : NormBound (diagonal fun a : (Fin n → Bool) × (Fin (n + 1) → Bool) =>
      if HasCollision (fun (_ : X) (v : Fin n → Bool) => v)
        (dbDec (Function.update B x a.2)) then (0 : ℂ) else 1) 1 :=
    normBound_diagonal fun a => by split_ifs <;> simp
  have hkey : D * denseReadReg n * (1 - D) =
      (D * denseReadReg n - denseReadReg n * D) * (1 - D) := by
    rw [sub_mul (D * denseReadReg n), mul_sub (denseReadReg n * D), Matrix.mul_one,
      Matrix.mul_assoc (denseReadReg n) D D, hDD, sub_self, sub_zero]
  have hprod := (hcomm.mul hNb).mul (normBound_diagonal_ite fun a :
    (Fin n → Bool) × (Fin (n + 1) → Bool) => dbSize (dbDec (Function.update B x a.2)) ≤ k)
  rw [mul_one, mul_one, hN, ← hkey] at hprod
  rwa [hP, hN]

/-- The registers other than `x`, as a full assignment with `x` set to `0`. -/
private def fillAt (x : X) (r : {y // y ≠ x} → Fin (n + 1) → Bool) : DenseWires X n :=
  fun y => if h : y = x then fun _ => false else r ⟨y, h⟩

/-- **The read slices along the other registers**: a bound on every slice is a bound on the read
between diagonal operators of the database. -/
private theorem normBound_denseRead_slice (x : X) (P N S : DenseWires X n → ℂ) {c : ℝ}
    (h : ∀ B : DenseWires X n,
      NormBound (diagonal (fun a : (Fin n → Bool) × (Fin (n + 1) → Bool) =>
          P (Function.update B x a.2)) * denseReadReg n *
        diagonal (fun a : (Fin n → Bool) × (Fin (n + 1) → Bool) => N (Function.update B x a.2)) *
        diagonal (fun a : (Fin n → Bool) × (Fin (n + 1) → Bool) => S (Function.update B x a.2)))
        c) :
    NormBound (diagonal (fun b : (Fin n → Bool) × DenseWires X n => P b.2) * denseRead n x *
      diagonal (fun b : (Fin n → Bool) × DenseWires X n => N b.2) *
      diagonal (fun b : (Fin n → Bool) × DenseWires X n => S b.2)) c := by
  let E : (Fin n → Bool) × DenseWires X n ≃
      ({y // y ≠ x} → Fin (n + 1) → Bool) × ((Fin n → Bool) × (Fin (n + 1) → Bool)) :=
    (wireSplitAt (Fin n → Bool) x).trans (Equiv.prodComm _ _)
  have hE : ∀ i, E i = ((fun y : {y // y ≠ x} => i.2 y), (i.1, i.2 x)) := fun i => rfl
  have hfill : ∀ i : (Fin n → Bool) × DenseWires X n,
      Function.update (fillAt x (E i).1) x (E i).2.2 = i.2 := fun i => by
    funext y
    rw [hE]
    by_cases hy : y = x
    · subst hy
      simp
    · simp [fillAt, hy]
  have hG : denseRead n x =
      (controlled fun _ : {y // y ≠ x} → Fin (n + 1) → Bool => denseReadReg n).submatrix E E := by
    ext i j
    rw [denseRead, atWireRegister_apply, submatrix_apply, controlled_apply, hE, hE]
    dsimp only
    by_cases hij : ∀ y, y ≠ x → i.2 y = j.2 y
    · rw [ite_eq_left hij, ite_eq_left (funext fun y : {y // y ≠ x} => hij y.val y.property)]
    · rw [ite_eq_right hij, ite_eq_right fun he => hij fun y hy => congrFun he ⟨y, hy⟩]
  have hD : ∀ f : DenseWires X n → ℂ,
      diagonal (fun b : (Fin n → Bool) × DenseWires X n => f b.2) =
        (controlled fun r => diagonal fun a : (Fin n → Bool) × (Fin (n + 1) → Bool) =>
          f (Function.update (fillAt x r) x a.2)).submatrix E E := fun f => by
    rw [controlled_diagonal, submatrix_diagonal_equiv]
    congr 1
    funext i
    rw [Function.comp_apply, hfill]
  rw [hD P, hD N, hD S, hG, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv,
    controlled_mul_controlled, controlled_mul_controlled, controlled_mul_controlled]
  exact (normBound_controlled fun r => h (fillAt x r)).submatrix E

/-- **The collision bound of the read gate**, for the digest `fun _ v => v`: `P G (1 - P) S_k` is
bounded by `2 √(2 k / 2ⁿ)`. -/
private theorem normBound_colProj_denseRead (x : X) (k : ℕ) :
    NormBound (diagonal (fun b : (Fin n → Bool) × DenseWires X n =>
        if HasCollision (fun (_ : X) (v : Fin n → Bool) => v) (dbDec b.2) then (1 : ℂ) else 0) *
      denseRead n x *
      diagonal (fun b : (Fin n → Bool) × DenseWires X n =>
        if HasCollision (fun (_ : X) (v : Fin n → Bool) => v) (dbDec b.2) then (0 : ℂ) else 1) *
      diagonal (fun b : (Fin n → Bool) × DenseWires X n =>
        if dbSize (dbDec b.2) ≤ k then (1 : ℂ) else 0))
      (2 * √(2 * k / 2 ^ n)) :=
  normBound_denseRead_slice x
    (fun w => if HasCollision (fun (_ : X) (v : Fin n → Bool) => v) (dbDec w) then 1 else 0)
    (fun w => if HasCollision (fun (_ : X) (v : Fin n → Bool) => v) (dbDec w) then 0 else 1)
    (fun w => if dbSize (dbDec w) ≤ k then 1 else 0) fun B => normBound_slice_read x B k

end DenseRead

namespace DBLayout

variable {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X] {n : ℕ} (L : DBLayout V X n)
  (Ref : Type) [Fintype Ref] [DecidableEq Ref]
  {a : ℕ} (aw : Fin a ↪ V) (ow : Fin n ↪ V) (hq : L.QueryWires aw ow)

omit [LinearOrder X] in
theorem queryEmb_natAdd (k : Fin (Fintype.card X * (n + 1))) :
    L.queryEmb aw ow hq (Fin.natAdd (a + n) k) = L.dbEnum k := by
  rw [queryEmb, appendEmb_natAdd]

omit [LinearOrder X] in
theorem queryWiresEquiv_comp_queryEmb_fst (z : Fin (Wires.card V) → Bool) :
    (queryWiresEquiv X a n
      (z ∘ ((L.queryEmb aw ow hq).trans (Wires.equiv (W := V)).toEmbedding))).1 =
      fun i => z (Wires.equiv (W := V) (aw i)) := by
  funext i
  change z (Wires.equiv (W := V) (L.queryEmb aw ow hq (Fin.castAdd _ (Fin.castAdd n i)))) = _
  rw [queryEmb, appendEmb_castAdd, appendEmb_castAdd]

omit [LinearOrder X] in
theorem queryWiresEquiv_comp_queryEmb_snd_fst (z : Fin (Wires.card V) → Bool) :
    queryDevice (queryWiresEquiv X a n
      (z ∘ ((L.queryEmb aw ow hq).trans (Wires.equiv (W := V)).toEmbedding))) =
      (fun i => z (Wires.equiv (W := V) (ow i)), ()) := by
  refine Prod.ext (funext fun i => ?_) rfl
  change z (Wires.equiv (W := V) (L.queryEmb aw ow hq (Fin.castAdd _ (Fin.natAdd a i)))) = _
  rw [queryEmb, appendEmb_castAdd, appendEmb_natAdd]

omit [LinearOrder X] in
/-- Off the database, two basis states agree iff they agree on the address wires, on the output
wires, and off the query gate's wires. -/
theorem offDB_eq_iff_query (z z' : Fin (Wires.card V) → Bool) :
    (fun j : L.OffDB => z j.val) = (fun j => z' j.val) ↔
      (fun i => z (Wires.equiv (W := V) (aw i))) = (fun i => z' (Wires.equiv (W := V) (aw i))) ∧
      (fun i => z (Wires.equiv (W := V) (ow i))) = (fun i => z' (Wires.equiv (W := V) (ow i))) ∧
      (fun j : {j // ¬∃ i, ((L.queryEmb aw ow hq).trans (Wires.equiv (W := V)).toEmbedding) i = j}
        => z j.val) = fun j => z' j.val := by
  constructor
  · intro h
    refine ⟨funext fun i => congrFun h ⟨Wires.equiv (W := V) (aw i), fun ⟨p, hp⟩ =>
      hq.1.1 i p ((Wires.equiv (W := V)).injective hp).symm⟩, funext fun i => congrFun h
        ⟨Wires.equiv (W := V) (ow i), fun ⟨p, hp⟩ =>
          hq.2.1.1 i p ((Wires.equiv (W := V)).injective hp).symm⟩, funext fun j => congrFun h
        ⟨j.val, fun ⟨p, hp⟩ => j.property ⟨Fin.natAdd (a + n)
          (finProdFinEquiv (Fintype.equivFin X p.1, p.2)), ?_⟩⟩⟩
    rw [Function.Embedding.trans_apply, L.queryEmb_natAdd aw ow hq, dbEnum_finProdFinEquiv]
    exact hp
  · rintro ⟨ha, ho, hr⟩
    funext j
    by_cases hj : ∃ i, ((L.queryEmb aw ow hq).trans (Wires.equiv (W := V)).toEmbedding) i = j.val
    · obtain ⟨i, hi⟩ := hj
      induction i using Fin.addCases with
      | left i =>
        induction i using Fin.addCases with
        | left i =>
          simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, queryEmb,
            appendEmb_castAdd] at hi
          rw [← hi]
          exact congrFun ha i
        | right i =>
          simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, queryEmb,
            appendEmb_castAdd, appendEmb_natAdd] at hi
          rw [← hi]
          exact congrFun ho i
      | right k =>
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, queryEmb,
          appendEmb_natAdd, dbEnum] at hi
        exact absurd ⟨_, hi⟩ j.property
    · exact congrFun hr ⟨j.val, hj⟩

omit [LinearOrder X] [Fintype Ref] in
/-- **An operator on the database wires under the query gate's splitting.** -/
theorem dbOp_eq_query (M : Matrix (DenseWires X n) (DenseWires X n) ℂ) :
    L.dbOp Ref M = ((((1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) ⊗ₖ
      ((1 : Matrix ((Fin n → Bool) × Unit) ((Fin n → Bool) × Unit) ℂ) ⊗ₖ M)).submatrix
        (queryWiresEquiv X a n) (queryWiresEquiv X a n)) ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix
      (gateSplit Ref (L.queryEmb aw ow hq)) (gateSplit Ref (L.queryEmb aw ow hq)) := by
  ext ⟨z, r⟩ ⟨z', r'⟩
  simp only [dbOp_apply, split_apply, submatrix_apply, gateSplit_apply, kroneckerMap_apply,
    L.queryWiresEquiv_comp_queryEmb_fst aw ow hq, L.queryWiresEquiv_comp_queryEmb_snd_fst aw ow hq,
    L.queryWiresEquiv_comp_queryEmb aw ow hq, Matrix.one_apply, Prod.mk.injEq, and_true,
    L.offDB_eq_iff_query aw ow hq]
  by_cases h1 : (fun i => z (Wires.equiv (W := V) (aw i))) =
      fun i => z' (Wires.equiv (W := V) (aw i)) <;>
    by_cases h2 : (fun i => z (Wires.equiv (W := V) (ow i))) =
      fun i => z' (Wires.equiv (W := V) (ow i)) <;>
    by_cases h3 : (fun j : {j // ¬∃ i, ((L.queryEmb aw ow hq).trans
      (Wires.equiv (W := V)).toEmbedding) i = j} => z j.val) = (fun j => z' j.val) <;>
    by_cases h4 : r = r' <;> simp [h1, h2, h4]

/-- **The query gate commutes with an operator on register `x`** that is `M` on the valid states,
if the abstract query commutes with `M` on register `x`. -/
theorem commute_placedGate_query_regOp (addr : (Fin a → Bool) → Option X) (x : X)
    (M : Matrix (Option (Fin n → Bool)) (Option (Fin n → Bool)) ℂ)
    (N : Matrix (EmbCompl (regEmbed n)) (EmbCompl (regEmbed n)) ℂ)
    (hM : Commute (tableQuery (V := fun _ : X => Fin n → Bool) addr
        (fun _ _ => xorCtrl Unit n) fun _ => 1)
      (TableRegister.onRegister (D := (Fin a → Bool) × ((Fin n → Bool) × Unit))
        (W := fun _ : X => Option (Fin n → Bool)) x M)) :
    Commute (placedGate Ref (L.queryEmb aw ow hq) (queryGate n addr))
      (L.regOp Ref x (blockEmbed (regEmbed n) M N)) := by
  rw [placedGate_eq_submatrix, regOp, L.dbOp_eq_query Ref aw ow hq, queryGate_coe]
  exact commute_submatrix (commute_kronecker_one (commute_submatrix
    (commute_denseQuery addr x M N hM) _)) _

/-- **The lock commutes with the query gate** (`commute_L_tableQuery`, on wires). -/
theorem commute_placedGate_query_lock (addr : (Fin a → Bool) → Option X) (x : X)
    (h : Fin n → Bool) :
    Commute (placedGate Ref (L.queryEmb aw ow hq) (queryGate n addr)) (L.lock Ref x h) := by
  have hc : Commute (tableQuery (V := fun _ : X => Fin n → Bool) addr
      (fun _ _ => xorCtrl Unit n) fun _ => 1)
      (TableRegister.onRegister (D := (Fin a → Bool) × ((Fin n → Bool) × Unit))
        (W := fun _ : X => Option (Fin n → Bool)) x
        (F (Fin n → Bool) * Matrix.single (some h) (some h) 1 * F (Fin n → Bool))) :=
    (commute_L_tableQuery (V := fun _ : X => Fin n → Bool) x h addr
      (fun _ _ => xorCtrl Unit n) fun _ => 1).symm
  rw [lock, embedOpZero]
  exact L.commute_placedGate_query_regOp Ref aw ow hq addr x _ 0 hc

variable {L Ref aw ow hq} in
/-- **The query gate keeps the compressed subspace** (`commute_tableQuery_onRegister_plusProj`,
on wires). -/
theorem Compressed.placedGate_query_apply {φ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hφ : L.Compressed Ref φ) (addr : (Fin a → Bool) → Option X) :
    L.Compressed Ref ((placedGate Ref (L.queryEmb aw ow hq) (queryGate n addr)).toEuclideanLin φ) :=
  hφ.of_commute fun x => by
    have hc : Commute (tableQuery (V := fun _ : X => Fin n → Bool) addr
        (fun _ _ => xorCtrl Unit n) fun _ => 1)
        (TableRegister.onRegister (D := (Fin a → Bool) × ((Fin n → Bool) × Unit))
          (W := fun _ : X => Option (Fin n → Bool)) x (plusProj (Fin n → Bool))) :=
      commute_tableQuery_onRegister_plusProj (V := fun _ : X => Fin n → Bool) addr
        (fun _ _ => xorCtrl Unit n) (fun _ => 1) x
    rw [badOp]
    exact L.commute_placedGate_query_regOp Ref aw ow hq addr x _ 1 hc

/-! #### Sparsity and collisions -/

variable {L Ref} in
/-- **The query gate raises sparsity by at most one.** -/
theorem CSparse.placedGate_query_apply {k : ℕ} {ψ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hψ : L.CSparse Ref k ψ) (addr : (Fin a → Bool) → Option X) :
    L.CSparse Ref (k + 1)
      ((placedGate Ref (L.queryEmb aw ow hq) (queryGate n addr)).toEuclideanLin ψ) := by
  refine CSparse.toEuclideanLin' (fun z z' h => ?_) hψ
  rw [placedGate_eq_submatrix, submatrix_apply, kronecker_apply, queryGate_coe, submatrix_apply]
    at h
  have h' := dbSize_le_of_denseQuery_apply_ne_zero addr (left_ne_zero_of_mul h)
  rwa [gateSplit_apply, gateSplit_apply, L.queryWiresEquiv_comp_queryEmb aw ow hq,
    L.queryWiresEquiv_comp_queryEmb aw ow hq] at h'

/-- The projector onto the databases with no collision, the complement of `L.colProj`. -/
noncomputable def noColProj : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  L.diagOp Ref fun y =>
    if HasCollision (fun (_ : X) (v : Fin n → Bool) => v) (dbDec y) then 0 else 1

omit [Fintype Ref] in
theorem colProj_add_noColProj :
    L.colProj Ref (fun (_ : X) (v : Fin n → Bool) => v) + L.noColProj Ref = 1 := by
  rw [colProj, noColProj, diagOp, diagOp, diagonal_add, ← diagonal_one]
  congr 1
  funext z
  split_ifs <;> simp

/-- **The placed query's collision bound**: `P O (1 - P) S_k` is bounded by `2 √(2 k / 2ⁿ)`. -/
theorem normBound_colProj_query (addr : (Fin a → Bool) → Option X) (k : ℕ) :
    NormBound (L.colProj Ref (fun (_ : X) (v : Fin n → Bool) => v) *
      placedGate Ref (L.queryEmb aw ow hq) (queryGate n addr) * L.noColProj Ref *
      L.sparseProj Ref k) (2 * √(2 * k / 2 ^ n)) := by
  have hd : ∀ d : DenseWires X n → ℂ, L.diagOp Ref d = ((diagonal (fun b :
      (Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseWires X n) => d b.2.2)).submatrix
        (queryWiresEquiv X a n) (queryWiresEquiv X a n) ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix
      (gateSplit Ref (L.queryEmb aw ow hq)) (gateSplit Ref (L.queryEmb aw ow hq)) := fun d => by
    rw [diagOp_eq_dbOp, L.dbOp_eq_query Ref aw ow hq, ← diagonal_one, ← diagonal_one,
      diagonal_kronecker_diagonal, diagonal_kronecker_diagonal]
    congr 4
    funext b
    simp
  rw [colProj, noColProj, sparseProj, hd, hd, hd, placedGate_eq_submatrix, queryGate_coe]
  simp only [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]
  exact ((normBound_colProj_denseQuery addr k).submatrix _).kronecker_one.submatrix _



/-- The collision projector is a contraction. -/
theorem normBound_colProj' : NormBound (L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v) 1 :=
  normBound_diagonal_ite _

variable {L Ref} in
/-- An operator that keeps the database wires commutes with the collision projector. -/
theorem KeepsDB.commute_colProj {A : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    (hA : L.KeepsDB Ref A) : Commute A (L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v) :=
  hA.commute_diagOp _

variable {L Ref} in
/-- **A collision needs two non-empty registers**: a `1`-sparse vector has no collision. -/
theorem colProj_apply_eq_zero_of_cSparse_one {χ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hχ : L.CSparse Ref 1 χ) :
    (L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin χ = 0 := by
  ext z
  simp only [colProj, diagOp, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal,
    WithLp.ofLp_zero, Pi.zero_apply]
  split_ifs with hcol
  · rw [hχ z (by have := two_le_dbSize_of_hasCollision hcol; omega), mul_zero]
  · rw [zero_mul]

/-! #### The read gate and collisions -/

omit [LinearOrder X] [Fintype Ref] in
/-- A diagonal operator on the database wires under the read gate's splitting. -/
theorem diagOp_eq_readSplit (d : DenseWires X n → ℂ) :
    L.diagOp Ref d = ((diagonal fun b : (Fin n → Bool) × DenseWires X n => d b.2) ⊗ₖ
      (1 : Matrix ((L.OffSD → Bool) × Ref) ((L.OffSD → Bool) × Ref) ℂ)).submatrix
        (L.readSplit Ref) (L.readSplit Ref) := by
  rw [diagonal_kronecker_one_submatrix, diagOp]
  congr 1

/-- **The read gate's collision bound** on the wires: `P G (1 - P) S_k` is bounded by
`2 √(2 k / 2ⁿ)`. -/
theorem normBound_colProj_read (x : X) (k : ℕ) :
    NormBound (L.colProj Ref (fun (_ : X) (v : Fin n → Bool) => v) *
      placedGate Ref (L.readEmb x) (readGate n) * L.noColProj Ref * L.sparseProj Ref k)
      (2 * √(2 * k / 2 ^ n)) := by
  rw [colProj, noColProj, sparseProj, diagOp_eq_readSplit, diagOp_eq_readSplit,
    diagOp_eq_readSplit, placedGate_readEmb]
  simp only [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]
  -- Instance search does not find this product instance on its own, so it is given by hand.
  let : DecidableEq (((Fin n → Bool) × DenseWires X n) × (L.OffSD → Bool) × Ref) :=
    instDecidableEqProd
  exact ((normBound_colProj_denseRead x k).kronecker_one).submatrix _

variable {L Ref} in
/-- **The read gate raises sparsity by at most one.** -/
theorem CSparse.placedGate_read_apply {k : ℕ} {ψ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hψ : L.CSparse Ref k ψ) (x : X) :
    L.CSparse Ref (k + 1) ((placedGate Ref (L.readEmb x) (readGate n)).toEuclideanLin ψ) := by
  refine CSparse.toEuclideanLin' (fun z z' h => ?_) hψ
  rw [placedGate_readEmb, submatrix_apply, kroneckerMap_apply] at h
  have h' := left_ne_zero_of_mul h
  rw [readSplit_apply, readSplit_apply, denseRead, atWireRegister_apply] at h'
  split_ifs at h' with hy
  · exact dbSize_le_of_eq_off fun y hne => congrArg regDec (hy y hne)
  · exact absurd rfl h'

variable {L Ref} in
/-- **A read raises sparsity by at most one.** -/
theorem CSparse.readOp_apply {k : ℕ} {ψ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hψ : L.CSparse Ref k ψ) (x : X) (v : Fin n → Bool) :
    L.CSparse Ref (k + 1) ((L.readOp Ref x v).toEuclideanLin ψ) := by
  rw [readOp, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  exact (L.keepsDB_placedGate Ref L.missesDB_scr _).cSparse_apply
    ((L.keepsDB_placedOutcome Ref L.scr v).cSparse_apply (hψ.placedGate_read_apply x))

/-- The collision projector after a read: the outcome and the reset of the scratch commute with it,
so the read's collision mass is the read gate's. -/
theorem sum_norm_sq_colProj_readOp (x : X) (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ v, ‖(L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin
        ((L.readOp Ref x v).toEuclideanLin ψ)‖ ^ 2 =
      ‖(L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin
        ((placedGate Ref (L.readEmb x) (readGate n)).toEuclideanLin ψ)‖ ^ 2 := by
  have hX : ∀ v χ, (L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin
      ((placedGate Ref L.scr (xorConstGate v)).toEuclideanLin χ) =
      (placedGate Ref L.scr (xorConstGate v)).toEuclideanLin
        ((L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin χ) := fun v χ =>
    (toEuclideanLin_comm_apply ((L.keepsDB_placedGate Ref L.missesDB_scr _).commute_colProj) χ).symm
  have hO : ∀ v χ, (L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin
      ((placedOutcome Ref L.scr v).toEuclideanLin χ) =
      (placedOutcome Ref L.scr v).toEuclideanLin
        ((L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin χ) := fun v χ =>
    (toEuclideanLin_comm_apply ((L.keepsDB_placedOutcome Ref L.scr v).commute_colProj) χ).symm
  simp only [readOp, toEuclideanLin_mul_apply, hX, hO, norm_sq_placedGate]
  rw [sum_norm_sq_placedOutcome]

end DBLayout

/-! ### Weighted sums over the histories of a program -/

section PathSum

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- The weighted sum `Σ_h weight h · g (output h) (K_h ψ)` over the histories `h` of `Y`. -/
private noncomputable def pathSum (Y : ProbOracleComp (ClosedPorts V) α)
    (g : α → EuclideanSpace ℂ (ClosedDev V Ref) → ℝ) (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ℝ :=
  ∑ h : History Y,
    History.weight Y h * g (History.output Y h) ((placedKraus Ref Y h).toEuclideanLin ψ)

private theorem pathSum_nonneg (Y : ProbOracleComp (ClosedPorts V) α)
    {g : α → EuclideanSpace ℂ (ClosedDev V Ref) → ℝ} (hg : ∀ a χ, 0 ≤ g a χ)
    (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) : 0 ≤ pathSum Y g ψ :=
  Finset.sum_nonneg fun h _ => mul_nonneg (History.weight_nonneg Y h) (hg _ _)

private theorem pathSum_pure (a : α) (g : α → EuclideanSpace ℂ (ClosedDev V Ref) → ℝ)
    (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    pathSum (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) g ψ = g a ψ := by
  rw [pathSum, History.sum_pure, History.weight_pure, one_mul, placedKraus_pure,
    History.output_pure]
  simp only [Matrix.toLpLin_one, LinearMap.id_apply]

private theorem pathSum_sample (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
    (g : α → EuclideanSpace ℂ (ClosedDev V Ref) → ℝ) (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    pathSum (PFunctor.FreeM.liftBind (Sum.inl k) cont : ProbOracleComp (ClosedPorts V) α) g ψ =
      ∑ i, ((k : ℝ) + 1)⁻¹ * pathSum (cont i) g ψ := by
  rw [pathSum, History.sum_sample]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pathSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.weight_sample, placedKraus_sample, History.output_sample, mul_assoc]

private theorem pathSum_unitary {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α)
    (g : α → EuclideanSpace ℂ (ClosedDev V Ref) → ℝ) (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    pathSum (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) g ψ =
      pathSum (cont ()) g ((placedGate Ref w U).toEuclideanLin ψ) := by
  rw [pathSum, History.sum_unitary, pathSum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.weight_unitary, placedKraus_unitary, History.output_unitary,
    toEuclideanLin_mul_apply]

private theorem pathSum_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
    (g : α → EuclideanSpace ℂ (ClosedDev V Ref) → ℝ) (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    pathSum (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) g ψ =
      ∑ x, pathSum (cont x) g ((placedOutcome Ref w x).toEuclideanLin ψ) := by
  rw [pathSum, History.sum_measure]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pathSum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.weight_measure, placedKraus_measure, History.output_measure,
    toEuclideanLin_mul_apply]

private theorem pathSum_readStep {X : Type} {n : ℕ}
    (L : DBLayout V X n) (x : X) (cont : (Fin n → Bool) → ProbOracleComp (ClosedPorts V) α)
    (g : α → EuclideanSpace ℂ (ClosedDev V Ref) → ℝ) (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    pathSum (L.readStep x cont) g ψ =
      ∑ v, pathSum (cont v) g ((L.readOp Ref x v).toEuclideanLin ψ) := by
  simp only [DBLayout.readStep, pathSum_unitary, pathSum_measure, DBLayout.readOp,
    toEuclideanLin_mul_apply]

end PathSum

/-! ### Real inequalities -/

section Real

/-- An average of values at most `B` is at most `B`. -/
private theorem sum_inv_mul_le {m : ℕ} {s : Fin (m + 1) → ℝ} {B : ℝ} (h : ∀ i, s i ≤ B) :
    ∑ i, ((m : ℝ) + 1)⁻¹ * s i ≤ B := by
  calc ∑ i, ((m : ℝ) + 1)⁻¹ * s i ≤ ∑ _i : Fin (m + 1), ((m : ℝ) + 1)⁻¹ * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp

/-- A bound on each term, with weights summing to `T`. -/
private theorem sum_le_of_le_mul {R : Type} [Fintype R] {s t : R → ℝ} {C T : ℝ}
    (h : ∀ r, s r ≤ C * t r) (ht : ∑ r, t r = T) : ∑ r, s r ≤ C * T := by
  rw [← ht, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => h r

/-- The collision cost of `q` queries from a `k`-sparse vector: `Σ_{i<q} 2 √(2 (k + i) / 2ⁿ)`. -/
private noncomputable def colCost (n k q : ℕ) : ℝ :=
  ∑ i ∈ range q, 2 * √(2 * ((k : ℝ) + i) / 2 ^ n)

private theorem colCost_nonneg (n k q : ℕ) : 0 ≤ colCost n k q :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem colCost_mono (n k : ℕ) {q q' : ℕ} (h : q ≤ q') :
    colCost n k q ≤ colCost n k q' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => by positivity

private theorem colCost_succ (n k q : ℕ) :
    colCost n k (q + 1) = 2 * √(2 * k / 2 ^ n) + colCost n (k + 1) q := by
  have e : ∀ i : ℕ, (k : ℝ) + ((i + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + i := fun i => by
    push_cast
    ring
  rw [colCost, colCost, Finset.sum_range_succ']
  simp only [e, Nat.cast_zero, add_zero]
  ring

/-- **The collision cost from `0`**: `Σ_{i<q} 2 √(2 i / 2ⁿ) ≤ (4/3) √(2 / 2ⁿ) q √q`. -/
private theorem colCost_zero_le (n q : ℕ) :
    colCost n 0 q ≤ 4 / 3 * √(2 / 2 ^ n) * q * √q := by
  calc colCost n 0 q = ∑ i ∈ range q, 2 * √(2 / 2 ^ n) * √(i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.cast_zero, zero_add, mul_assoc,
          ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 / 2 ^ n by positivity)]
        congr 2
        ring
    _ = 2 * √(2 / 2 ^ n) * ∑ i ∈ range q, √(i : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 2 * √(2 / 2 ^ n) * (2 / 3 * q * √q) :=
        mul_le_mul_of_nonneg_left (sum_range_sqrt_le q) (by positivity)
    _ = 4 / 3 * √(2 / 2 ^ n) * q * √q := by ring

/-- **One step of the collision bound**: with `P + N = 1`, `P` and `G` contractions, and
`‖P G N S‖ ≤ c`, a vector fixed by `S` has `‖P G ψ‖ ≤ ‖P ψ‖ + c ‖ψ‖`. -/
private theorem norm_apply_le_of_normBound {ι : Type} [Fintype ι] [DecidableEq ι]
    {P N G S : Matrix ι ι ℂ} {c : ℝ} (hPN : P + N = 1) (hP : NormBound P 1)
    (hG : NormBound G 1) (hc : NormBound (P * G * N * S) c) {ψ : EuclideanSpace ℂ ι}
    (hS : S.toEuclideanLin ψ = ψ) :
    ‖P.toEuclideanLin (G.toEuclideanLin ψ)‖ ≤ ‖P.toEuclideanLin ψ‖ + c * ‖ψ‖ := by
  have hψ : P.toEuclideanLin ψ + N.toEuclideanLin (S.toEuclideanLin ψ) = ψ := by
    rw [hS, ← LinearMap.add_apply, ← map_add, hPN, Matrix.toLpLin_one, LinearMap.id_apply]
  have e : (P * G * N * S).toEuclideanLin ψ =
      P.toEuclideanLin (G.toEuclideanLin (N.toEuclideanLin (S.toEuclideanLin ψ))) := by
    simp only [toEuclideanLin_mul_apply]
  have hPG : ‖P.toEuclideanLin (G.toEuclideanLin (P.toEuclideanLin ψ))‖ ≤
      ‖P.toEuclideanLin ψ‖ := by
    calc _ ≤ 1 * ‖G.toEuclideanLin (P.toEuclideanLin ψ)‖ := hP _
      _ ≤ 1 * (1 * ‖P.toEuclideanLin ψ‖) := by gcongr; exact hG _
      _ = ‖P.toEuclideanLin ψ‖ := by ring
  calc ‖P.toEuclideanLin (G.toEuclideanLin ψ)‖
      = ‖P.toEuclideanLin (G.toEuclideanLin (P.toEuclideanLin ψ)) +
          (P * G * N * S).toEuclideanLin ψ‖ := by
        rw [e, ← map_add, ← map_add, hψ]
    _ ≤ ‖P.toEuclideanLin (G.toEuclideanLin (P.toEuclideanLin ψ))‖ +
          ‖(P * G * N * S).toEuclideanLin ψ‖ := norm_add_le _ _
    _ ≤ ‖P.toEuclideanLin ψ‖ + c * ‖ψ‖ := add_le_add hPG (hc ψ)

/-- The pointwise bound of a weighted sum split by a function `f`. -/
theorem sum_ite_mul_le {ι O R : Type} [Fintype ι] [Fintype O] [DecidableEq O]
    (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (f : ι → O) (c : O → ℝ) (col : ι → ℝ) (T : Finset R)
    (r : R → ι → ℝ) (h : ∀ i, c (f i) ≤ col i + ∑ x ∈ T, r x i) :
    ∑ ξ, c ξ * ∑ i, (if f i = ξ then (1 : ℝ) else 0) * m i ≤
      ∑ i, col i * m i + ∑ x ∈ T, ∑ i, r x i * m i := by
  calc ∑ ξ, c ξ * ∑ i, (if f i = ξ then (1 : ℝ) else 0) * m i = ∑ i, c (f i) * m i := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
    _ ≤ ∑ i, (col i + ∑ x ∈ T, r x i) * m i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hm i)
    _ = ∑ i, col i * m i + ∑ x ∈ T, ∑ i, r x i * m i := by
        simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm

/-- The squared norm of a `1`/`0` indicator is the same indicator. -/
theorem norm_sq_ite_one_zero (p : Prop) [Decidable p] :
    ‖(if p then (1 : ℂ) else 0)‖ ^ 2 = if p then (1 : ℝ) else 0 := by
  split_ifs <;> simp

/-- The squared norm of a `0`/`1` indicator is the same indicator. -/
theorem norm_sq_ite_zero_one (p : Prop) [Decidable p] :
    ‖(if p then (0 : ℂ) else 1)‖ ^ 2 = if p then (0 : ℝ) else 1 := by
  split_ifs <;> simp

end Real

/-! ### Logged programs -/

section Logged

variable {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X] {n : ℕ} {α : Type}

/-- **`Logged L cutOf log c S q r Y`**: the program `Y` is local to the database, and once the
target `t` is fixed, the log of its output is among the registers it read with the reply `t`.
The index `c` is the target, fixed by the ghost step `cut` (`none` before it), and `S` holds the
registers already read with the reply `t`. An output `a` has the target `cutOf a` and the log
`log a`. -/
inductive Logged (L : DBLayout V X n) (cutOf : α → Option (Fin n → Bool)) (log : α → Finset X) :
    Option (Fin n → Bool) → Finset X → ℕ → ℕ → ProbOracleComp (ClosedPorts V) α → Prop
  /-- A returned value of the target `c`, whose log is among the registers read. -/
  | pure {c : Option (Fin n → Bool)} {S : Finset X} {q r : ℕ} (a : α) (hc : cutOf a = c)
      (hS : log a ⊆ S) : Logged L cutOf log c S q r (PFunctor.FreeM.pure a)
  /-- At most `q` queries and `r` reads are at most `q'` and `r'`. -/
  | mono {c : Option (Fin n → Bool)} {S : Finset X} {q q' r r' : ℕ}
      {Y : ProbOracleComp (ClosedPorts V) α} (hq : q ≤ q') (hr : r ≤ r')
      (h : Logged L cutOf log c S q r Y) : Logged L cutOf log c S q' r' Y
  /-- A uniform sample. -/
  | sample {c : Option (Fin n → Bool)} {S : Finset X} {q r : ℕ} (k : ℕ)
      (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ i, Logged L cutOf log c S q r (cont i)) :
      Logged L cutOf log c S q r (PFunctor.FreeM.liftBind (Sum.inl k) cont)
  /-- A measurement of wires that are not the oracle's. -/
  | measure {c : Option (Fin n → Bool)} {S : Finset X} {q r k : ℕ} (w : Fin k ↪ V)
      (hw : L.OwnsNot w) (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ x, Logged L cutOf log c S q r (cont x)) :
      Logged L cutOf log c S q r
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont)
  /-- A gate on wires that are not the oracle's. -/
  | same {c : Option (Fin n → Bool)} {S : Finset X} {q r k : ℕ} (w : Fin k ↪ V)
      (hw : L.OwnsNot w) (U : Gate k) (cont : Unit → ProbOracleComp (ClosedPorts V) α)
      (h : Logged L cutOf log c S q r (cont ())) :
      Logged L cutOf log c S q r
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont)
  /-- A query, of cost `1`. -/
  | query {c : Option (Fin n → Bool)} {S : Finset X} {q r a : ℕ} (aw : Fin a ↪ V)
      (ow : Fin n ↪ V) (hq : L.QueryWires aw ow) (addr : (Fin a → Bool) → Option X)
      (cont : Unit → ProbOracleComp (ClosedPorts V) α)
      (h : Logged L cutOf log c S q r (cont ())) :
      Logged L cutOf log c S (q + 1) r (PFunctor.FreeM.liftBind
        (Sum.inr (Sum.inl ⟨a + n + Fintype.card X * (n + 1), L.queryEmb aw ow hq,
          .unitary (queryGate n addr)⟩)) cont)
  /-- A read at `x`: when the reply `v` is the target, `x` joins the registers read. -/
  | read {c : Option (Fin n → Bool)} {S : Finset X} {q r : ℕ} (x : X)
      (cont : (Fin n → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ v, Logged L cutOf log c (if c = some v then insert x S else S) q r (cont v)) :
      Logged L cutOf log c S (q + 1) (r + 1) (L.readStep x cont)
  /-- **The cut**: a ghost step that fixes the target `t`, before any register is logged. -/
  | cut {q r : ℕ} {Y : ProbOracleComp (ClosedPorts V) α} (t : Fin n → Bool)
      (h : Logged L cutOf log (some t) ∅ q r Y) : Logged L cutOf log none ∅ q r Y

variable {L : DBLayout V X n} {cutOf : α → Option (Fin n → Bool)} {log : α → Finset X}

/-- A logged program is local to the database. -/
theorem Logged.dbLocal {c : Option (Fin n → Bool)} {S : Finset X} {q r : ℕ}
    {Y : ProbOracleComp (ClosedPorts V) α} (h : Logged L cutOf log c S q r Y) :
    DBLocal L q r Y := by
  induction h with
  | pure a _ _ => exact .pure a
  | mono hq hr _ ih => exact .mono hq hr ih
  | sample k cont _ ih => exact .sample k cont ih
  | measure w hw cont _ ih => exact .measure w hw cont ih
  | same w hw U cont _ ih => exact .same w hw U cont ih
  | query aw ow hq addr cont _ ih => exact .query aw ow hq addr cont ih
  | read x cont _ ih => exact .read x cont ih
  | cut t _ ih => exact ih

variable (Ref : Type) [Fintype Ref] [DecidableEq Ref]

/-- The squared distances of the logged registers from the target,
`Σ_{x ∈ log a} ‖(1 - valueIs x t) χ‖²` for `t` the target of `a`. -/
private noncomputable def logMiss (L : DBLayout V X n) (cutOf : α → Option (Fin n → Bool))
    (log : α → Finset X) (a : α) (χ : EuclideanSpace ℂ (ClosedDev V Ref)) : ℝ :=
  ∑ x ∈ log a, ‖(1 - L.valueIs Ref x ((cutOf a).getD fun _ => false)).toEuclideanLin χ‖ ^ 2

variable {Ref}

/-- An operator that commutes with the locks keeps the registers locked. -/
private theorem locked_of_commute {c : Option (Fin n → Bool)} {S : Finset X}
    {ψ : EuclideanSpace ℂ (ClosedDev V Ref)} {B : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    (hB : ∀ y t, Commute B (L.lock Ref y t))
    (hl : ∀ x ∈ S, ∃ t, c = some t ∧ (L.lock Ref x t).toEuclideanLin ψ = ψ) :
    ∀ x ∈ S, ∃ t, c = some t ∧
      (L.lock Ref x t).toEuclideanLin (B.toEuclideanLin ψ) = B.toEuclideanLin ψ :=
  fun x hx => (hl x hx).imp fun t ⟨hct, hlt⟩ =>
    ⟨hct, by rw [← toEuclideanLin_comm_apply (hB x t), hlt]⟩

/-- **Item 3, by induction on the program.** -/
private theorem Logged.pathSum_logMiss_le {c : Option (Fin n → Bool)} {S : Finset X} {q r : ℕ}
    {Y : ProbOracleComp (ClosedPorts V) α} (hY : Logged L cutOf log c S q r Y) :
    ∀ ψ : EuclideanSpace ℂ (ClosedDev V Ref), L.Compressed Ref ψ → L.ScrZero Ref ψ →
      (∀ x ∈ S, ∃ t, c = some t ∧ (L.lock Ref x t).toEuclideanLin ψ = ψ) →
      pathSum Y (logMiss Ref L cutOf log) ψ ≤ 2 / 2 ^ n * (S.card + r) * ‖ψ‖ ^ 2 := by
  induction hY with
  | @pure c S q r a hc hS =>
    intro ψ _ _ hl
    rw [pathSum_pure, logMiss]
    calc ∑ x ∈ log a,
          ‖(1 - L.valueIs Ref x ((cutOf a).getD fun _ => false)).toEuclideanLin ψ‖ ^ 2
        ≤ ∑ _x ∈ log a, 2 / 2 ^ n * ‖ψ‖ ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨t, hct, hlt⟩ := hl x (hS hx)
          rw [hc, hct, Option.getD_some, ← hlt]
          exact L.norm_sq_one_sub_valueIs_lock_le Ref x t ψ
      _ = (log a).card * (2 / 2 ^ n * ‖ψ‖ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((S.card : ℝ) + r) * (2 / 2 ^ n * ‖ψ‖ ^ 2) := by
          gcongr
          have h1 : ((log a).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hS
          have h2 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          linarith
      _ = 2 / 2 ^ n * (S.card + r) * ‖ψ‖ ^ 2 := by ring
  | mono hq hr _ ih =>
    intro ψ hc hs hl
    refine (ih ψ hc hs hl).trans ?_
    gcongr
  | sample k cont _ ih =>
    intro ψ hc hs hl
    rw [pathSum_sample]
    exact sum_inv_mul_le fun i => ih i ψ hc hs hl
  | measure w hw cont _ ih =>
    intro ψ hc hs hl
    rw [pathSum_measure]
    exact sum_le_of_le_mul (fun x => ih x _ (hc.placedOutcome_apply hw.1 x)
      (L.scrZero_toEuclideanLin Ref (L.scrBits_eq_of_placedOutcome Ref w x) hs)
      (locked_of_commute (fun y t => L.commute_placedOutcome_lock Ref hw.1 x y t) hl))
      (sum_norm_sq_placedOutcome w ψ)
  | same w hw U cont _ ih =>
    intro ψ hc hs hl
    rw [pathSum_unitary]
    refine (ih _ (hc.placedGate_apply hw.1 U)
      (L.scrZero_toEuclideanLin Ref (L.scrBits_eq_of_placedGate Ref hw.2 U) hs)
      (locked_of_commute (fun y t => L.commute_placedGate_lock Ref hw.1 U y t) hl)).trans_eq ?_
    rw [norm_placedGate]
  | query aw ow hq addr cont _ ih =>
    intro ψ hc hs hl
    rw [pathSum_unitary]
    refine (ih _ (hc.placedGate_query_apply (aw := aw) (ow := ow) (hq := hq) addr)
      (L.scrZero_toEuclideanLin Ref
        (L.scrBits_eq_of_placedGate Ref (L.queryEmb_ne_scr aw ow hq) _) hs)
      (locked_of_commute
        (fun y t => L.commute_placedGate_query_lock Ref aw ow hq addr y t) hl)).trans_eq ?_
    rw [norm_placedGate]
  | @read c S q r x cont _ ih =>
    intro ψ hc hs hl
    rw [pathSum_readStep]
    have hlv : ∀ v, ∀ y ∈ (if c = some v then insert x S else S), ∃ t, c = some t ∧
        (L.lock Ref y t).toEuclideanLin ((L.readOp Ref x v).toEuclideanLin ψ) =
          (L.readOp Ref x v).toEuclideanLin ψ := by
      intro v
      rw [DBLayout.readOp_apply_of_compressed hc hs]
      have hold := locked_of_commute (fun y t => L.commute_lock_lock Ref x y v t) hl
      split_ifs with hcv
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hyS
        · refine ⟨v, hcv, ?_⟩
          rw [← toEuclideanLin_mul_apply, DBLayout.lock_mul_self]
        · exact hold y hyS
      · exact hold
    refine sum_le_of_le_mul (fun v => ?_) (L.sum_norm_sq_readOp Ref x ψ)
    refine (ih v _ (hc.readOp_apply hs x v) (L.scrZero_readOp Ref x v ψ) (hlv v)).trans ?_
    have hcard : ((if c = some v then insert x S else S).card : ℝ) ≤ S.card + 1 := by
      split_ifs
      · exact_mod_cast Finset.card_insert_le _ _
      · linarith
    gcongr 2 / 2 ^ n * ?_ * _
    push_cast
    linarith
  | cut t _ ih =>
    intro ψ hc hs _
    exact ih ψ hc hs (by simp)

/-- **DFMS Prop 4.5, item 3**: a logged program, run from a compressed vector whose scratch is `0`
and which is locked at the target on every register already read, ends with its logged registers
off the target with total weight at most `(2 / 2ⁿ) (|S| + r) ‖ψ‖²`. -/
theorem Logged.sum_norm_sq_one_sub_valueIs_le {c : Option (Fin n → Bool)} {S : Finset X}
    {q r : ℕ} {Y : ProbOracleComp (ClosedPorts V) α} (hY : Logged L cutOf log c S q r Y)
    {ψ : EuclideanSpace ℂ (ClosedDev V Ref)} (hc : L.Compressed Ref ψ) (hs : L.ScrZero Ref ψ)
    (hl : ∀ x ∈ S, ∃ t, c = some t ∧ (L.lock Ref x t).toEuclideanLin ψ = ψ) :
    ∑ h : History Y, History.weight Y h * ∑ x ∈ log (History.output Y h),
      ‖(1 - L.valueIs Ref x ((cutOf (History.output Y h)).getD fun _ => false)).toEuclideanLin
        ((placedKraus Ref Y h).toEuclideanLin ψ)‖ ^ 2 ≤
      2 / 2 ^ n * (S.card + r) * ‖ψ‖ ^ 2 :=
  hY.pathSum_logMiss_le ψ hc hs hl

end Logged

/-! ### The collision bound of a program local to the database -/

section Collisions

variable {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X] {n : ℕ} {α : Type}
  {L : DBLayout V X n} {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- The squared norm of the collision component. -/
private noncomputable def colMass (L : DBLayout V X n) (Ref : Type) [Fintype Ref]
    [DecidableEq Ref] (_ : α) (χ : EuclideanSpace ℂ (ClosedDev V Ref)) : ℝ :=
  ‖(L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin χ‖ ^ 2

/-- **Item 4, by induction on the program.** -/
private theorem DBLocal.sqrt_pathSum_colMass_le {q r : ℕ}
    {Y : ProbOracleComp (ClosedPorts V) α} (hY : DBLocal L q r Y) :
    ∀ (k : ℕ) (ψ : EuclideanSpace ℂ (ClosedDev V Ref)), L.CSparse Ref k ψ →
      √(pathSum Y (colMass L Ref) ψ) ≤
        ‖(L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin ψ‖ +
          colCost n k q * ‖ψ‖ := by
  have hg : ∀ (a : α) (χ : EuclideanSpace ℂ (ClosedDev V Ref)), 0 ≤ colMass L Ref a χ :=
    fun _ _ => sq_nonneg _
  have hG : ∀ {m : ℕ} (w : Fin m ↪ V) (U : Gate m), NormBound (placedGate Ref w U) 1 :=
    fun w U φ => (norm_placedGate w U φ).le.trans (one_mul _).symm.le
  induction hY with
  | pure a =>
    intro k ψ _
    rw [pathSum_pure, colMass, Real.sqrt_sq (norm_nonneg _)]
    exact le_add_of_nonneg_right (mul_nonneg (colCost_nonneg _ _ _) (norm_nonneg _))
  | mono hq _ _ ih =>
    intro k ψ hψ
    refine (ih k ψ hψ).trans ?_
    gcongr
    exact colCost_mono _ _ hq
  | @sample q r k' cont _ ih =>
    intro k ψ hψ
    rw [pathSum_sample]
    have hB : 0 ≤ ‖(L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin ψ‖ +
        colCost n k q * ‖ψ‖ :=
      add_nonneg (norm_nonneg _) (mul_nonneg (colCost_nonneg _ _ _) (norm_nonneg _))
    calc √(∑ i, ((k' : ℝ) + 1)⁻¹ * pathSum (cont i) (colMass L Ref) ψ)
        ≤ √((‖(L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin ψ‖ +
            colCost n k q * ‖ψ‖) ^ 2) :=
          Real.sqrt_le_sqrt (sum_inv_mul_le fun i => (Real.sqrt_le_left hB).1 (ih i k ψ hψ))
      _ = _ := Real.sqrt_sq hB
  | measure w hw cont _ ih =>
    intro k ψ hψ
    rw [pathSum_measure]
    refine (sqrt_sum_le_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) (colCost_nonneg _ _ _) fun x =>
        ih x k _ ((L.keepsDB_placedOutcome Ref w x).cSparse_apply hψ)).trans_eq ?_
    have hO : ∀ x, (L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin
        ((placedOutcome Ref w x).toEuclideanLin ψ) = (placedOutcome Ref w x).toEuclideanLin
          ((L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin ψ) := fun x =>
      (toEuclideanLin_comm_apply ((L.keepsDB_placedOutcome Ref w x).commute_colProj) ψ).symm
    simp only [hO]
    rw [sum_norm_sq_placedOutcome, sum_norm_sq_placedOutcome, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  | same w hw U cont _ ih =>
    intro k ψ hψ
    rw [pathSum_unitary]
    refine (ih k _ ((L.keepsDB_placedGate Ref hw.1 U).cSparse_apply hψ)).trans_eq ?_
    rw [← toEuclideanLin_comm_apply ((L.keepsDB_placedGate Ref hw.1 U).commute_colProj),
      norm_placedGate, norm_placedGate]
  | query aw ow hq addr cont _ ih =>
    intro k ψ hψ
    rw [pathSum_unitary]
    refine (ih (k + 1) _ (hψ.placedGate_query_apply aw ow hq addr)).trans ?_
    have h1 := norm_apply_le_of_normBound (L.colProj_add_noColProj Ref)
      (L.normBound_colProj' Ref) (hG _ _) (L.normBound_colProj_query Ref aw ow hq addr k)
      ((L.cSparse_iff Ref k ψ).1 hψ)
    rw [norm_placedGate, colCost_succ, add_mul]
    linarith
  | read x cont _ ih =>
    intro k ψ hψ
    rw [pathSum_readStep]
    refine (sqrt_sum_le_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) (colCost_nonneg _ _ _) fun v =>
        ih v (k + 1) _ (hψ.readOp_apply x v)).trans ?_
    have h1 := norm_apply_le_of_normBound (L.colProj_add_noColProj Ref)
      (L.normBound_colProj' Ref) (hG _ _) (L.normBound_colProj_read Ref x k)
      ((L.cSparse_iff Ref k ψ).1 hψ)
    rw [L.sum_norm_sq_readOp Ref x ψ, L.sum_norm_sq_colProj_readOp Ref x ψ,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), colCost_succ, add_mul]
    linarith

/-- **DFMS Prop 4.5, item 4** (DFMS Theorem 3.1 with Lemma 3.3): for a program local to the
database and a `k`-sparse `ψ`, the collision component after the run is at most the one before,
plus `2 √(2 (k + i) / 2ⁿ) ‖ψ‖` for the `i`-th query or read. -/
theorem DBLocal.sqrt_sum_norm_sq_colProj_le {q r : ℕ} {Y : ProbOracleComp (ClosedPorts V) α}
    (hY : DBLocal L q r Y) {k : ℕ} {ψ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hψ : L.CSparse Ref k ψ) :
    √(∑ h : History Y, History.weight Y h *
        ‖(L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin
          ((placedKraus Ref Y h).toEuclideanLin ψ)‖ ^ 2) ≤
      ‖(L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin ψ‖ +
        ∑ i ∈ range q, 2 * √(2 * ((k : ℝ) + i) / 2 ^ n) * ‖ψ‖ := by
  rw [← Finset.sum_mul]
  exact hY.sqrt_pathSum_colMass_le k ψ hψ

/-- **Item 4 from a collision-free `0`-sparse vector**: after `q` queries and reads the collision
mass is at most `(32/9) q³ / 2ⁿ ‖ψ‖²`. -/
theorem DBLocal.sum_norm_sq_colProj_le {q r : ℕ} {Y : ProbOracleComp (ClosedPorts V) α}
    (hY : DBLocal L q r Y) {ψ : EuclideanSpace ℂ (ClosedDev V Ref)} (hψ : L.CSparse Ref 0 ψ)
    (hcol : (L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin ψ = 0) :
    ∑ h : History Y, History.weight Y h *
        ‖(L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin
          ((placedKraus Ref Y h).toEuclideanLin ψ)‖ ^ 2 ≤
      32 / 9 * q ^ 3 / 2 ^ n * ‖ψ‖ ^ 2 := by
  have h2 := hY.sqrt_pathSum_colMass_le 0 ψ hψ
  rw [hcol, norm_zero, zero_add] at h2
  have hs : 0 ≤ pathSum Y (colMass L Ref) ψ := pathSum_nonneg _ (fun _ _ => sq_nonneg _) ψ
  calc pathSum Y (colMass L Ref) ψ = √(pathSum Y (colMass L Ref) ψ) ^ 2 :=
        (Real.sq_sqrt hs).symm
    _ ≤ (4 / 3 * √(2 / 2 ^ n) * q * √q * ‖ψ‖) ^ 2 := by
        gcongr
        exact h2.trans (by gcongr; exact colCost_zero_le n q)
    _ = 32 / 9 * q ^ 3 / 2 ^ n * ‖ψ‖ ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (show (0 : ℝ) ≤ 2 / 2 ^ n by positivity),
          Real.sq_sqrt (Nat.cast_nonneg q)]
        ring

end Collisions

/-! ### The all-zero start -/

section Zero

variable {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X] {n : ℕ}
  (L : DBLayout V X n) {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- The plus projector of a register, extended by `1` on the junk, has no entry into `|⊥⟩`. -/
theorem blockEmbed_plusProj_apply_none (w : Fin (n + 1) → Bool) :
    blockEmbed (regEmbed n) (plusProj (Fin n → Bool)) 1 w (regEmbed n none) = 0 := by
  by_cases hw : ∃ o, regEmbed n o = w
  · obtain ⟨o, rfl⟩ := hw
    rw [blockEmbed_apply_embed, plusProj, vecMulVec_apply, Pi.star_apply, plus_none, star_zero,
      mul_zero]
  · exact blockEmbed_apply_compl_embed (e := regEmbed n) (M := plusProj (Fin n → Bool)) (N := 1)
      ⟨w, hw⟩ none

theorem compressed_zeroVec (ρ : EuclideanSpace ℂ Ref) : L.Compressed Ref (zeroVec ρ) := by
  intro x
  ext z
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, WithLp.ofLp_zero,
    Pi.zero_apply]
  refine Finset.sum_eq_zero fun z' _ => ?_
  by_cases h0 : z'.1 = fun _ => false
  · have hw : L.dbWires z'.1 x = regEmbed n none := by
      rw [regEmbed_none]
      funext i
      simp [DBLayout.dbWires, h0]
    have hb : L.badOp Ref x z z' = 0 := by
      rw [DBLayout.badOp, DBLayout.regOp, DBLayout.dbOp_apply, TableRegister.tableOp_apply, hw,
        blockEmbed_plusProj_apply_none]
      split_ifs <;> rfl
    rw [hb, zero_mul]
  · simp [zeroVec, h0]

theorem colProj_zeroVec (ρ : EuclideanSpace ℂ Ref) :
    (L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin (zeroVec ρ) = 0 :=
  DBLayout.colProj_apply_eq_zero_of_cSparse_one fun z hz =>
    cSparse_zeroVec L ρ z (by omega)

end Zero

/-! ### The headline -/

section Headline

variable {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X] {n : ℕ} {α : Type}
  {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **The union bound on a basis state**: the first hit of `t` misses a register of `T` only on a
collision, or on a register of `T` that does not decode to `some t`. -/
theorem firstHit_miss_le (t : Fin n → Bool) (T : Finset X) (y : DenseWires X n) :
    (if ∃ x ∈ T, firstHit (valueHit t) y ≠ some x then (1 : ℝ) else 0) ≤
      (if HasCollision (fun (_ : X) (v : Fin n → Bool) => v) (dbDec y) then 1 else 0) +
        ∑ x ∈ T, if regDec (y x) = some t then (0 : ℝ) else 1 := by
  have hS : 0 ≤ ∑ x ∈ T, if regDec (y x) = some t then (0 : ℝ) else 1 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases hm : ∃ x ∈ T, firstHit (valueHit t) y ≠ some x
  swap
  · rw [ite_eq_right hm]
    split_ifs <;> linarith
  rw [ite_eq_left hm]
  by_cases hc : HasCollision (fun (_ : X) (v : Fin n → Bool) => v) (dbDec y)
  · rw [ite_eq_left hc]
    linarith
  rw [ite_eq_right hc, zero_add]
  obtain ⟨x, hxT, hne⟩ := hm
  by_cases hall : ∀ x' ∈ T, regDec (y x') = some t
  · exfalso
    have hx : valueHit t x y := hall x hxT
    obtain ⟨ξ, hξ⟩ : ∃ ξ, firstHit (valueHit t) y = some ξ := by
      cases h : firstHit (valueHit t) y with
      | none => exact absurd hx (firstHit_eq_none_iff.1 h x)
      | some ξ => exact ⟨ξ, rfl⟩
    have hξx : ξ ≠ x := fun e => hne (by rw [hξ, e])
    exact hc ⟨ξ, x, hξx, t, t, (firstHit_eq_some_iff.1 hξ).1, hall x hxT, rfl⟩
  · push Not at hall
    obtain ⟨x', hx'T, hx'⟩ := hall
    calc (1 : ℝ) = if regDec (y x') = some t then 0 else 1 := by rw [ite_eq_right hx']
      _ ≤ ∑ x ∈ T, if regDec (y x) = some t then (0 : ℝ) else 1 :=
        Finset.single_le_sum (f := fun x => if regDec (y x) = some t then (0 : ℝ) else 1)
          (fun _ _ => by split_ifs <;> norm_num) hx'T

/-- **The union bound on vectors**: the first-hit mass off the registers of `T` is at most the
collision mass plus the masses of the registers of `T` off `t`. -/
theorem sum_firstHitMeas_le (L : DBLayout V X n) (t : Fin n → Bool) (T : Finset X)
    (χ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ ξ, (if ∃ x ∈ T, ξ ≠ some x then (1 : ℝ) else 0) *
        ‖(L.firstHitMeas Ref t ξ).toEuclideanLin χ‖ ^ 2 ≤
      ‖(L.colProj Ref fun (_ : X) (v : Fin n → Bool) => v).toEuclideanLin χ‖ ^ 2 +
        ∑ x ∈ T, ‖(1 - L.valueIs Ref x t).toEuclideanLin χ‖ ^ 2 := by
  have hv : ∀ x, 1 - L.valueIs Ref x t =
      L.diagOp Ref fun y => if regDec (y x) = some t then 0 else 1 := fun x => by
    rw [DBLayout.valueIs, DBLayout.diagOp, DBLayout.diagOp, ← diagonal_one, diagonal_sub]
    congr 1
    funext z
    split_ifs <;> simp
  simp only [DBLayout.firstHitMeas_eq_diagOp, hv, DBLayout.colProj, DBLayout.diagOp,
    norm_sq_diagonal_apply, norm_sq_ite_one_zero, norm_sq_ite_zero_one]
  exact sum_ite_mul_le (fun z => ‖χ.ofLp z‖ ^ 2) (fun _ => sq_nonneg _)
    (fun z => firstHit (valueHit t) (L.dbWires z.1)) _ _ T _ fun z => firstHit_miss_le t T _

variable {L : DBLayout V X n} {cutOf : α → Option (Fin n → Bool)} {log : α → Finset X}

/-- **DFMS Prop 4.5 (game `G1`)**: a logged program run from `|0⟩` ends, except with probability
`2 r / 2ⁿ + (32/9) q³ / 2ⁿ`, with the first hit of the target on every logged register: the
first-hit measurement of the target `t_h` never answers anything but a logged register. -/
theorem Logged.sum_firstHit_le {q r : ℕ} {Y : ProbOracleComp (ClosedPorts V) α}
    (hY : Logged L cutOf log none ∅ q r Y) {ρ : EuclideanSpace ℂ Ref} (hρ : ‖ρ‖ = 1) :
    ∑ h : History Y, History.weight Y h *
        ∑ ξ, (if ∃ x ∈ log (History.output Y h), ξ ≠ some x then (1 : ℝ) else 0) *
          ‖(L.firstHitMeas Ref ((cutOf (History.output Y h)).getD fun _ => false) ξ).toEuclideanLin
            ((placedKraus Ref Y h).toEuclideanLin (zeroVec ρ))‖ ^ 2 ≤
      2 * r / 2 ^ n + 32 / 9 * q ^ 3 / 2 ^ n := by
  have h3 := hY.sum_norm_sq_one_sub_valueIs_le (compressed_zeroVec L ρ) (scrZero_zeroVec L ρ)
    (by simp)
  have h4 := hY.dbLocal.sum_norm_sq_colProj_le (cSparse_zeroVec L ρ) (colProj_zeroVec L ρ)
  rw [norm_zeroVec, hρ, one_pow, mul_one] at h3 h4
  rw [Finset.card_empty, Nat.cast_zero, zero_add] at h3
  refine (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
    (sum_firstHitMeas_le L _ _ _) (History.weight_nonneg Y h)).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  exact (add_le_add h4 h3).trans_eq (by ring)

end Headline

end Cslib.Crypto.Protocols.UC.Quantum.Extraction
