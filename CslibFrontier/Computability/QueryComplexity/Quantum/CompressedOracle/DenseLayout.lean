/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Collision
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Compressed

/-!
# The compressed database on qubit wires

The compressed oracle of [Zhandry2019], in the variant of
[Don, Fehr, Majenz, Schaffner][DonFehrMajenzSchaffner2022], is analysed in
`Database.lean`, `Collision.lean` and `Commutator.lean` on abstract index types: register `x` has
the basis `Option (V x)`. This file places it on qubit wires, with the values `V = Fin n → Bool`
of DFMS, and transports the operators and the bounds there.

* **Operators on an embedded subspace.** For an embedding `e : A ↪ W` of finite types,
  `blockEmbed e M N` is `M` on the range of `e` and `N` on its complement, with no entries between
  the two. `embedOp e M` takes `N = 1` (the identity off the range) and `embedOpZero e M` takes
  `N = 0`. These are multiplicative, keep adjoints, unitaries and bounds, and
  `[embedOp e O, blockEmbed e P N] = embedOpZero e [O, P]`: the commutator vanishes off the range.
  So a sum-of-squares commutator bound against a projector family transfers from `A` to `W`
  whatever the family does off the range
  (`sum_norm_sq_commutator_embedOp_blockEmbed_le`).
* **The register layout.** One register is `n + 1` wires, a flag and `n` value wires:
  `regEmbed n : Option (Fin n → Bool) ↪ (Fin (n + 1) → Bool)` sends `⊥` to `|0…0⟩` and `some v` to
  the flag `1` followed by `v`. The decoding `regDec` reads flag `1` as `some v` and flag `0` as
  `⊥`; a flag `0` with a nonzero value is *junk*, and junk is read as `⊥`. The database wires
  `DenseWires X n = X → Fin (n + 1) → Bool` carry one register per address (`dbEmbed`, `dbDec`),
  and their `|0⟩` is the empty database `initDB` (`embedVec_dbEmbed_initDB`).
* **The query.** The control `Ctrl` holds the address wires, decoded by `addr`, and the device
  `Dev = (Fin n → Bool) × R` holds the `n` output wires and every other non-database wire `R`.
  The value `some v` XORs `v` into the output wires, `⊥` does nothing, and a control with no
  address does nothing: this is `xorCompressedQuery`, an instance of `query`. Its dense form
  `denseQuery` is `embedOp` of it, the identity as soon as one register is junk.
* **Measurements.** The first-hit measurement and the collision and sparsity projectors read the
  database wires through `dbDec`, so junk counts as `⊥`. They are diagonal, and they restrict to
  the abstract ones on the range of the embedding (`outcomeProj_denseQueryHit`,
  `denseColProj_eq_blockEmbed`, `denseCSparse_embedVec_iff`).
* **Theorem 3.1 on wires.** For every vector `φ` on the wires,
  `∑ ξ, ‖[denseQuery, Σ ξ] φ‖² ≤ (8 √(2 / 2ⁿ))² ‖φ‖²`, for the first-hit measurement of a target
  value `t` (`sum_norm_sq_commutator_denseQuery_firstHit_le`); the same holds for the gate
  `queryGate` (`sum_norm_sq_commutator_queryGate_le`).
* **The classical read.** A read at `x` is the compressed query of register `x` into `n` scratch
  wires, `compressedQuery (Fin n → Bool) (scratchXor n)`, which XORs the register value into the
  scratch and writes nothing for `⊥`. On the wires it is the gate `denseReadReg n` on the scratch
  and the `n + 1` wires of register `x`, placed on register `x` as `denseRead n x`. Unlike the
  query it acts on register `x` whenever that register is valid, since a gate on these wires cannot
  see the other registers; on the valid subspace it is the abstract read
  (`denseRead_toEuclideanLin_embedVec`). Measuring the scratch, started in `|0⟩`, has the Kraus
  operator `(⟨h| ⊗ 1) O (|0⟩ ⊗ 1) = F (|some h⟩⟨some h| + [h = 0] |⊥⟩⟨⊥|) F` on register `x`
  (`scratchBlock_compressedQuery_scratchXor`), and on wires the same operator with junk sent to the
  outcome `0` (`scratchBlock_denseReadReg`). Its commutator with the first-hit measurement obeys
  the bound of DFMS Lemma 3.4 (`sum_norm_sq_commutator_denseRead_outcomeProj_le`).
* **Gates.** `queryGate` on `a + n + |X| (n + 1)` wires and `readGate` on `n + (n + 1)` wires are
  `Gate`s whose matrices are `denseQuery` and `denseReadReg` under explicit equivalences of bit
  strings (`queryWiresEquiv`, enumerating `X` by `Fintype.equivFin`, and `readWiresEquiv`).

## Main definitions

* `Cslib.Quantum.CompressedOracle.blockEmbed`, `Cslib.Quantum.CompressedOracle.embedOp`,
  `Cslib.Quantum.CompressedOracle.embedOpZero`: operators on an embedded subspace.
* `Cslib.Quantum.CompressedOracle.embedVec`, `Cslib.Quantum.CompressedOracle.restrictVec`: vectors
  extended by zero and restricted.
* `Cslib.Quantum.CompressedOracle.piEmbed`: one embedding per register.
* `Cslib.Quantum.CompressedOracle.regEmbed`, `Cslib.Quantum.CompressedOracle.regDec`,
  `Cslib.Quantum.CompressedOracle.dbEmbed`, `Cslib.Quantum.CompressedOracle.dbDec`: the dense
  layout of a register and of the database.
* `Cslib.Quantum.CompressedOracle.xorMat`, `Cslib.Quantum.CompressedOracle.xorCompressedQuery`,
  `Cslib.Quantum.CompressedOracle.denseQuery`: the XOR query, abstract and on wires.
* `Cslib.Quantum.CompressedOracle.denseF`: `F` on the wires of one register.
* `Cslib.Quantum.CompressedOracle.denseQueryHit`, `Cslib.Quantum.CompressedOracle.denseDbHit`,
  `Cslib.Quantum.CompressedOracle.denseColProj`, `Cslib.Quantum.CompressedOracle.DenseCSparse`,
  `Cslib.Quantum.CompressedOracle.denseSparseProj`: hits, collisions and sparsity on wires.
* `Cslib.Quantum.CompressedOracle.scratchBlock`, `Cslib.Quantum.CompressedOracle.regReadKraus`:
  the Kraus operator of a scratch measurement, and the read formula.
* `Cslib.Quantum.CompressedOracle.compressedRead`, `Cslib.Quantum.CompressedOracle.denseReadReg`,
  `Cslib.Quantum.CompressedOracle.denseRead`: the classical read, abstract and on wires.
* `Cslib.Quantum.CompressedOracle.queryGate`, `Cslib.Quantum.CompressedOracle.readGate`: the gates.

## Main results

* `Cslib.Quantum.CompressedOracle.blockEmbed_mul`,
  `Cslib.Quantum.CompressedOracle.conjTranspose_blockEmbed`,
  `Cslib.Quantum.CompressedOracle.embedOp_mem_unitaryGroup`,
  `Cslib.Quantum.CompressedOracle.normBound_blockEmbed`,
  `Cslib.Quantum.CompressedOracle.embedOp_mul_blockEmbed_sub`: the embedded operators.
* `Cslib.Quantum.CompressedOracle.sum_norm_sq_commutator_embedOp_blockEmbed_le`: the transfer of a
  sum-of-squares commutator bound.
* `Cslib.Quantum.CompressedOracle.regDec_regEmbed`,
  `Cslib.Quantum.CompressedOracle.embedVec_dbEmbed_initDB`: the layout.
* `Cslib.Quantum.CompressedOracle.sum_norm_sq_commutator_denseQuery_outcomeProj_le`,
  `Cslib.Quantum.CompressedOracle.sum_norm_sq_commutator_denseQuery_firstHit_le`: **Theorem 3.1
  on wires**.
* `Cslib.Quantum.CompressedOracle.sum_norm_sq_commutator_atRegister_outcomeProj_le`,
  `Cslib.Quantum.CompressedOracle.sum_norm_sq_commutator_denseRead_outcomeProj_le`: the read's
  commutator bound, abstract and on wires.
* `Cslib.Quantum.CompressedOracle.scratchBlock_compressedRead`,
  `Cslib.Quantum.CompressedOracle.one_kronecker_scratchBlock_compressedRead`,
  `Cslib.Quantum.CompressedOracle.scratchBlock_denseRead`: the read's Kraus family, which is
  `readKraus x 0 h`.
* `Cslib.Quantum.CompressedOracle.queryGate_coe`, `Cslib.Quantum.CompressedOracle.readGate_coe`,
  `Cslib.Quantum.CompressedOracle.sum_norm_sq_commutator_queryGate_le`: the gates.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum Random-Oracle
  Model*][DonFehrMajenzSchaffner2022]
-/

@[expose] public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset
open scoped Kronecker InnerProductSpace

/-! ### Operators on an embedded subspace -/

section Embed

variable {A W : Type*} [Fintype A] [DecidableEq W] (e : A ↪ W)

/-- The basis states of `W` outside the range of the embedding `e`. -/
abbrev EmbCompl : Type _ := {w : W // ¬∃ a, e a = w}

/-- `W` splits into the range of `e`, a copy of `A`, and its complement. -/
noncomputable def embedEquiv : A ⊕ EmbCompl e ≃ W :=
  ((Equiv.ofBijective (fun a => (⟨e a, a, rfl⟩ : {w // ∃ a, e a = w}))
    ⟨fun _ _ h => e.injective (congrArg Subtype.val h),
      fun w => ⟨w.property.choose, Subtype.ext w.property.choose_spec⟩⟩).sumCongr
    (Equiv.refl (EmbCompl e))).trans (Equiv.sumCompl fun w => ∃ a, e a = w)

/-- The operator `M` on the range of `e` and `N` on its complement, with no entries between the
two. -/
noncomputable def blockEmbed (M : Matrix A A ℂ) (N : Matrix (EmbCompl e) (EmbCompl e) ℂ) :
    Matrix W W ℂ :=
  (fromBlocks M 0 0 N).submatrix (embedEquiv e).symm (embedEquiv e).symm

/-- The operator `M` on the range of `e`, and the identity on its complement. -/
noncomputable def embedOp (M : Matrix A A ℂ) : Matrix W W ℂ :=
  blockEmbed e M 1

/-- The operator `M` on the range of `e`, and `0` on its complement. -/
noncomputable def embedOpZero (M : Matrix A A ℂ) : Matrix W W ℂ :=
  blockEmbed e M 0

/-- The restriction of a vector on `W` to the range of `e`. -/
def restrictVec (φ : EuclideanSpace ℂ W) : EuclideanSpace ℂ A :=
  WithLp.toLp 2 fun a => φ.ofLp (e a)

/-- The restriction of a vector on `W` to the complement of the range of `e`. -/
def complVec (φ : EuclideanSpace ℂ W) : EuclideanSpace ℂ (EmbCompl e) :=
  WithLp.toLp 2 fun c => φ.ofLp c.val

/-- A vector on `A`, extended by zero off the range of `e`. -/
noncomputable def embedVec (ψ : EuclideanSpace ℂ A) : EuclideanSpace ℂ W :=
  WithLp.toLp 2 fun w => Sum.elim ψ.ofLp 0 ((embedEquiv e).symm w)

@[simp] theorem embedEquiv_inl (a : A) : embedEquiv e (Sum.inl a) = e a :=
  rfl

@[simp] theorem embedEquiv_inr (c : EmbCompl e) : embedEquiv e (Sum.inr c) = c.val :=
  rfl

@[simp] theorem embedEquiv_symm_embed (a : A) : (embedEquiv e).symm (e a) = Sum.inl a := by
  rw [Equiv.symm_apply_eq, embedEquiv_inl]

@[simp] theorem embedEquiv_symm_compl (c : EmbCompl e) :
    (embedEquiv e).symm c.val = Sum.inr c := by
  rw [Equiv.symm_apply_eq, embedEquiv_inr]

variable {e}

theorem submatrix_blockEmbed (M : Matrix A A ℂ) (N : Matrix (EmbCompl e) (EmbCompl e) ℂ) :
    (blockEmbed e M N).submatrix (embedEquiv e) (embedEquiv e) = fromBlocks M 0 0 N := by
  rw [blockEmbed, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

theorem eq_blockEmbed_iff {B : Matrix W W ℂ} {M : Matrix A A ℂ}
    {N : Matrix (EmbCompl e) (EmbCompl e) ℂ} :
    B = blockEmbed e M N ↔ B.submatrix (embedEquiv e) (embedEquiv e) = fromBlocks M 0 0 N := by
  constructor
  · rintro rfl
    exact submatrix_blockEmbed M N
  · intro h
    rw [blockEmbed, ← h, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]

section Entries

variable (M : Matrix A A ℂ) (N : Matrix (EmbCompl e) (EmbCompl e) ℂ)

@[simp] theorem blockEmbed_apply_embed (a b : A) : blockEmbed e M N (e a) (e b) = M a b := by
  simp [blockEmbed]

@[simp] theorem blockEmbed_apply_embed_compl (a : A) (c : EmbCompl e) :
    blockEmbed e M N (e a) c.val = 0 := by
  simp [blockEmbed]

@[simp] theorem blockEmbed_apply_compl_embed (c : EmbCompl e) (b : A) :
    blockEmbed e M N c.val (e b) = 0 := by
  simp [blockEmbed]

@[simp] theorem blockEmbed_apply_compl (c c' : EmbCompl e) :
    blockEmbed e M N c.val c'.val = N c c' := by
  simp [blockEmbed]

end Entries

/-! #### Algebra of the embedded operators -/

theorem blockEmbed_sub (M M' : Matrix A A ℂ) (N N' : Matrix (EmbCompl e) (EmbCompl e) ℂ) :
    blockEmbed e M N - blockEmbed e M' N' = blockEmbed e (M - M') (N - N') := by
  rw [eq_blockEmbed_iff]
  ext (a | c) (b | d) <;> simp

/-- `blockEmbed` is additive in its two blocks. -/
theorem blockEmbed_add (M M' : Matrix A A ℂ) (N N' : Matrix (EmbCompl e) (EmbCompl e) ℂ) :
    blockEmbed e M N + blockEmbed e M' N' = blockEmbed e (M + M') (N + N') := by
  rw [eq_blockEmbed_iff]
  ext (a | c) (b | d) <;> simp

/-- `blockEmbed` commutes with scalars. -/
theorem blockEmbed_smul (c : ℂ) (M : Matrix A A ℂ) (N : Matrix (EmbCompl e) (EmbCompl e) ℂ) :
    c • blockEmbed e M N = blockEmbed e (c • M) (c • N) := by
  rw [eq_blockEmbed_iff]
  ext (a | k) (b | l) <;> simp

/-- `blockEmbed` of two zero blocks is zero. -/
theorem blockEmbed_zero : blockEmbed e (0 : Matrix A A ℂ) 0 = 0 := by
  have h := blockEmbed_smul (e := e) 0 0 0
  rwa [zero_smul, zero_smul, zero_smul, eq_comm] at h

theorem conjTranspose_blockEmbed (M : Matrix A A ℂ) (N : Matrix (EmbCompl e) (EmbCompl e) ℂ) :
    (blockEmbed e M N)ᴴ = blockEmbed e Mᴴ Nᴴ := by
  rw [blockEmbed, conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_zero, blockEmbed]

/-- `embedOp` keeps adjoints. -/
theorem conjTranspose_embedOp (M : Matrix A A ℂ) : (embedOp e M)ᴴ = embedOp e Mᴴ := by
  rw [embedOp, embedOp, conjTranspose_blockEmbed, conjTranspose_one]

/-! #### Vectors -/

omit [Fintype A] [DecidableEq W] in
/-- A vector is determined by its restrictions to the range and to the complement. -/
theorem ext_restrictVec_complVec {φ φ' : EuclideanSpace ℂ W}
    (h1 : restrictVec e φ = restrictVec e φ') (h2 : complVec e φ = complVec e φ') : φ = φ' := by
  ext w
  by_cases hw : ∃ a, e a = w
  · obtain ⟨a, rfl⟩ := hw
    exact congrArg (fun v => v.ofLp a) h1
  · exact congrArg (fun v => v.ofLp (⟨w, hw⟩ : EmbCompl e)) h2

@[simp] theorem embedVec_apply_embed (ψ : EuclideanSpace ℂ A) (a : A) :
    (embedVec e ψ).ofLp (e a) = ψ.ofLp a := by
  simp [embedVec]

@[simp] theorem embedVec_apply_compl (ψ : EuclideanSpace ℂ A) (c : EmbCompl e) :
    (embedVec e ψ).ofLp c.val = 0 := by
  simp [embedVec]

theorem embedVec_apply_of_not (ψ : EuclideanSpace ℂ A) {w : W} (hw : ¬∃ a, e a = w) :
    (embedVec e ψ).ofLp w = 0 :=
  embedVec_apply_compl ψ ⟨w, hw⟩

@[simp] theorem restrictVec_embedVec (ψ : EuclideanSpace ℂ A) :
    restrictVec e (embedVec e ψ) = ψ := by
  ext a
  simp [restrictVec]

@[simp] theorem complVec_embedVec (ψ : EuclideanSpace ℂ A) : complVec e (embedVec e ψ) = 0 := by
  ext c
  simp [complVec]

/-! #### Operators on `A` with decidable equality -/

section DecidableEq

variable [DecidableEq A]

@[simp] theorem blockEmbed_one : blockEmbed e (1 : Matrix A A ℂ) 1 = 1 := by
  rw [blockEmbed, fromBlocks_one, submatrix_one_equiv]

@[simp] theorem embedOp_one : embedOp e (1 : Matrix A A ℂ) = 1 :=
  blockEmbed_one

variable (e) in
/-- A diagonal operator is block diagonal for every embedding. -/
theorem diagonal_eq_blockEmbed (d : W → ℂ) :
    diagonal d = blockEmbed e (diagonal (d ∘ e)) (diagonal fun c : EmbCompl e => d c.val) := by
  rw [eq_blockEmbed_iff, submatrix_diagonal_equiv, fromBlocks_diagonal]
  congr 1
  funext s
  cases s <;> rfl

theorem embedVec_single (a : A) (z : ℂ) :
    embedVec e (EuclideanSpace.single a z) = EuclideanSpace.single (e a) z := by
  refine ext_restrictVec_complVec (e := e) ?_ ?_
  · ext b
    simp [restrictVec]
  · ext c
    have hc : c.val ≠ e a := fun h => c.property ⟨a, h.symm⟩
    simp [complVec, hc]

end DecidableEq

/-! #### Products and norms -/

variable [Fintype W]

variable (e) in
/-- A sum over `W` is a sum over the range of `e` and one over its complement. -/
theorem sum_embed {M : Type*} [AddCommMonoid M] (f : W → M) :
    ∑ w, f w = ∑ a, f (e a) + ∑ c : EmbCompl e, f c.val := by
  rw [← (embedEquiv e).sum_comp, Fintype.sum_sum_type]
  simp only [embedEquiv_inl, embedEquiv_inr]

theorem blockEmbed_mul (M M' : Matrix A A ℂ) (N N' : Matrix (EmbCompl e) (EmbCompl e) ℂ) :
    blockEmbed e M N * blockEmbed e M' N' = blockEmbed e (M * M') (N * N') := by
  rw [blockEmbed, blockEmbed, blockEmbed, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- `embedOp` multiplies. -/
theorem embedOp_mul (M M' : Matrix A A ℂ) : embedOp e (M * M') = embedOp e M * embedOp e M' := by
  rw [embedOp, embedOp, embedOp, blockEmbed_mul, Matrix.mul_one]

/-- **The commutator vanishes off the range**: `[embedOp e O, blockEmbed e P N]` is
`embedOpZero e [O, P]`, whatever `N` is. -/
theorem embedOp_mul_blockEmbed_sub (O P : Matrix A A ℂ) (N : Matrix (EmbCompl e) (EmbCompl e) ℂ) :
    embedOp e O * blockEmbed e P N - blockEmbed e P N * embedOp e O =
      embedOpZero e (O * P - P * O) := by
  rw [embedOp, blockEmbed_mul, blockEmbed_mul, blockEmbed_sub, Matrix.one_mul, Matrix.mul_one,
    sub_self, embedOpZero]

/-- `[embedOp e A, embedOp e B] = embedOpZero e [A, B]`. -/
theorem embedOp_commutator (O P : Matrix A A ℂ) :
    embedOp e O * embedOp e P - embedOp e P * embedOp e O = embedOpZero e (O * P - P * O) :=
  embedOp_mul_blockEmbed_sub O P 1

theorem norm_sq_eq_restrictVec_add_complVec (φ : EuclideanSpace ℂ W) :
    ‖φ‖ ^ 2 = ‖restrictVec e φ‖ ^ 2 + ‖complVec e φ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, restrictVec, complVec]
  exact sum_embed e _

omit [DecidableEq W] in
theorem norm_restrictVec_sq_le (φ : EuclideanSpace ℂ W) : ‖restrictVec e φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  classical
  rw [norm_sq_eq_restrictVec_add_complVec (e := e) φ]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem complVec_blockEmbed (M : Matrix A A ℂ) (N : Matrix (EmbCompl e) (EmbCompl e) ℂ)
    (φ : EuclideanSpace ℂ W) :
    complVec e ((blockEmbed e M N).toEuclideanLin φ) = N.toEuclideanLin (complVec e φ) := by
  ext c
  simp only [complVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
  rw [sum_embed e]
  simp

/-- Extension by zero is an isometry. -/
theorem norm_embedVec (ψ : EuclideanSpace ℂ A) : ‖embedVec e ψ‖ = ‖ψ‖ := by
  have h := norm_sq_eq_restrictVec_add_complVec (e := e) (embedVec e ψ)
  simp only [restrictVec_embedVec, complVec_embedVec, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

variable [DecidableEq A]

/-- `embedOp` keeps unitaries. -/
theorem embedOp_mem_unitaryGroup {M : Matrix A A ℂ} (hM : M ∈ unitaryGroup A ℂ) :
    embedOp e M ∈ unitaryGroup W ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_embedOp, ← embedOp_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hM, embedOp_one]

theorem restrictVec_blockEmbed (M : Matrix A A ℂ) (N : Matrix (EmbCompl e) (EmbCompl e) ℂ)
    (φ : EuclideanSpace ℂ W) :
    restrictVec e ((blockEmbed e M N).toEuclideanLin φ) = M.toEuclideanLin (restrictVec e φ) := by
  ext a
  simp only [restrictVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
  rw [sum_embed e]
  simp

theorem norm_sq_blockEmbed_apply (M : Matrix A A ℂ) (N : Matrix (EmbCompl e) (EmbCompl e) ℂ)
    (φ : EuclideanSpace ℂ W) :
    ‖(blockEmbed e M N).toEuclideanLin φ‖ ^ 2 =
      ‖M.toEuclideanLin (restrictVec e φ)‖ ^ 2 + ‖N.toEuclideanLin (complVec e φ)‖ ^ 2 := by
  rw [norm_sq_eq_restrictVec_add_complVec (e := e), restrictVec_blockEmbed, complVec_blockEmbed]

/-- `blockEmbed` keeps a common bound of its two blocks. -/
theorem normBound_blockEmbed {M : Matrix A A ℂ} {N : Matrix (EmbCompl e) (EmbCompl e) ℂ} {c : ℝ}
    (hM : NormBound M c) (hN : NormBound N c) (hc : 0 ≤ c) : NormBound (blockEmbed e M N) c := by
  intro φ
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg φ))
    two_ne_zero).mp ?_
  rw [norm_sq_blockEmbed_apply, mul_pow, norm_sq_eq_restrictVec_add_complVec (e := e) φ, mul_add]
  exact add_le_add (hM.norm_sq_le _) (hN.norm_sq_le _)

/-- `embedOp` keeps a bound of at least `1`. -/
theorem normBound_embedOp {M : Matrix A A ℂ} {c : ℝ} (hM : NormBound M c) (hc : 1 ≤ c) :
    NormBound (embedOp e M) c :=
  normBound_blockEmbed hM (normBound_one.mono hc) (zero_le_one.trans hc)

/-- `embedOpZero` keeps a nonnegative bound. -/
theorem normBound_embedOpZero {M : Matrix A A ℂ} {c : ℝ} (hM : NormBound M c) (hc : 0 ≤ c) :
    NormBound (embedOpZero e M) c :=
  normBound_blockEmbed hM (normBound_zero hc) hc

/-- **The transfer of a sum-of-squares commutator bound.** If
`∑ ξ, ‖[O, P ξ] ψ‖² ≤ c² ‖ψ‖²` for every `ψ` on `A`, then the same holds on `W` for `embedOp e O`
against the projectors `P ξ` embedded with any family `N ξ` off the range of `e`. -/
theorem sum_norm_sq_commutator_embedOp_blockEmbed_le {ι : Type*} [Fintype ι] (O : Matrix A A ℂ)
    (P : ι → Matrix A A ℂ) (N : ι → Matrix (EmbCompl e) (EmbCompl e) ℂ) {c : ℝ}
    (h : ∀ ψ : EuclideanSpace ℂ A,
      ∑ ξ, ‖(O * P ξ - P ξ * O).toEuclideanLin ψ‖ ^ 2 ≤ c ^ 2 * ‖ψ‖ ^ 2)
    (φ : EuclideanSpace ℂ W) :
    ∑ ξ, ‖(embedOp e O * blockEmbed e (P ξ) (N ξ) -
        blockEmbed e (P ξ) (N ξ) * embedOp e O).toEuclideanLin φ‖ ^ 2 ≤ c ^ 2 * ‖φ‖ ^ 2 := by
  simp only [embedOp_mul_blockEmbed_sub, embedOpZero, norm_sq_blockEmbed_apply, map_zero,
    LinearMap.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  calc _ ≤ c ^ 2 * ‖restrictVec e φ‖ ^ 2 := h _
    _ ≤ c ^ 2 * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_left (norm_restrictVec_sq_le φ) (sq_nonneg c)

/-- **An operator that keeps the range intertwines with the embedding.** If `B` agrees with `M`
on the range of `e` and has no entries from the range to the complement, then `B` maps the
extension by zero of `ψ` to that of `M ψ`. -/
theorem toEuclideanLin_embedVec_of_apply {B : Matrix W W ℂ} {M : Matrix A A ℂ}
    (h1 : ∀ a b, B (e a) (e b) = M a b) (h2 : ∀ (c : EmbCompl e) b, B c.val (e b) = 0)
    (ψ : EuclideanSpace ℂ A) :
    B.toEuclideanLin (embedVec e ψ) = embedVec e (M.toEuclideanLin ψ) := by
  refine ext_restrictVec_complVec (e := e) ?_ ?_
  · ext a
    simp only [restrictVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
    rw [sum_embed e]
    simp [h1, mulVec, dotProduct]
  · ext c
    simp only [complVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
    rw [sum_embed e]
    simp [h2]

theorem blockEmbed_toEuclideanLin_embedVec (M : Matrix A A ℂ)
    (N : Matrix (EmbCompl e) (EmbCompl e) ℂ) (ψ : EuclideanSpace ℂ A) :
    (blockEmbed e M N).toEuclideanLin (embedVec e ψ) = embedVec e (M.toEuclideanLin ψ) :=
  toEuclideanLin_embedVec_of_apply (blockEmbed_apply_embed M N) (blockEmbed_apply_compl_embed M N)
    ψ

end Embed

/-! #### One embedding per register -/

section Pi

/-- One embedding per register gives an embedding of the tables. -/
def piEmbed {X : Type*} {A W : X → Type*} (e : ∀ x, A x ↪ W x) :
    ((x : X) → A x) ↪ ((x : X) → W x) :=
  Function.Embedding.piCongrRight e

@[simp] theorem piEmbed_apply {X : Type*} {A W : X → Type*} (e : ∀ x, A x ↪ W x)
    (b : (x : X) → A x) (x : X) : piEmbed e b x = e x (b x) :=
  rfl

/-- A table is in the range of `piEmbed e` iff each of its registers is in the range of its
embedding. -/
theorem exists_piEmbed_eq_iff {X : Type*} {A W : X → Type*} (e : ∀ x, A x ↪ W x)
    (w : (x : X) → W x) : (∃ b, piEmbed e b = w) ↔ ∀ x, ∃ a, e x a = w x := by
  constructor
  · rintro ⟨b, rfl⟩ x
    exact ⟨b x, rfl⟩
  · intro h
    choose b hb using h
    exact ⟨b, funext hb⟩

theorem exists_prodMap_refl_eq_iff {D A W : Type*} (e : A ↪ W) (q : D × W) :
    (∃ p, (Function.Embedding.refl D).prodMap e p = q) ↔ ∃ a, e a = q.2 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.2, rfl⟩
  · rintro ⟨a, ha⟩
    exact ⟨(q.1, a), Prod.ext rfl ha⟩

end Pi

/-! ### The register layout -/

section Layout

variable (n : ℕ)

/-- The wires of a register: `⊥` is `|0…0⟩`, and `some v` is the flag `1` followed by `v`. -/
def regEnc (o : Option (Fin n → Bool)) : Fin (n + 1) → Bool :=
  o.elim (fun _ => false) fun v => (Fin.cons true v : Fin (n + 1) → Bool)

variable {n}

/-- **The decoding of a register**: flag `1` reads `some v`, flag `0` reads `⊥`. A flag `0` with a
nonzero value is junk, and junk is read as `⊥`. -/
def regDec (w : Fin (n + 1) → Bool) : Option (Fin n → Bool) :=
  if w 0 then some (Fin.tail w) else none

@[simp] theorem regDec_regEnc (o : Option (Fin n → Bool)) : regDec (regEnc n o) = o := by
  cases o with
  | none => simp [regDec, regEnc]
  | some v => simp [regDec, regEnc]

variable (n)

/-- **The register layout** `Option (Fin n → Bool) ↪ (Fin (n + 1) → Bool)`. -/
def regEmbed : Option (Fin n → Bool) ↪ (Fin (n + 1) → Bool) :=
  ⟨regEnc n, Function.LeftInverse.injective regDec_regEnc⟩

variable {n}

@[simp] theorem regDec_regEmbed (o : Option (Fin n → Bool)) : regDec (regEmbed n o) = o :=
  regDec_regEnc o

/-- `dec ∘ embed = id`. -/
theorem regDec_comp_regEmbed : regDec ∘ regEmbed n = id :=
  funext regDec_regEmbed

@[simp] theorem regEmbed_none : regEmbed n none = fun _ => false :=
  rfl

theorem regEmbed_some (v : Fin n → Bool) :
    regEmbed n (some v) = (Fin.cons true v : Fin (n + 1) → Bool) :=
  rfl

/-- The valid register states: flag `1`, or all wires `0`. The others are junk. -/
theorem exists_regEmbed_eq_iff (w : Fin (n + 1) → Bool) :
    (∃ o, regEmbed n o = w) ↔ w 0 = true ∨ w = fun _ => false := by
  constructor
  · rintro ⟨_ | v, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl (by rw [regEmbed_some]; exact Fin.cons_zero _ _)
  · rintro (h | h)
    · refine ⟨some (Fin.tail w), ?_⟩
      rw [regEmbed_some, ← h, Fin.cons_self_tail]
    · exact ⟨none, h.symm⟩

/-- Junk is read as `⊥`. -/
@[simp] theorem regDec_false : regDec (fun _ : Fin (n + 1) => false) = none := by
  simp [regDec]

theorem regDec_of_not_exists {w : Fin (n + 1) → Bool} (h : ¬∃ o, regEmbed n o = w) :
    regDec w = none := by
  rw [exists_regEmbed_eq_iff, not_or] at h
  simp [regDec, h.1]

end Layout

section DB

variable (X : Type*) (n : ℕ)

/-- The abstract database with the values `Fin n → Bool` at every address. -/
abbrev DenseDB : Type _ := Database fun _ : X => Fin n → Bool

/-- The database wires: `n + 1` wires per address. -/
abbrev DenseWires : Type _ := X → Fin (n + 1) → Bool

/-- **The database layout**, one register layout per address. -/
def dbEmbed : DenseDB X n ↪ DenseWires X n :=
  piEmbed fun _ => regEmbed n

variable {X n}

/-- The decoding of the database wires, register by register; junk is read as `⊥`. -/
def dbDec (w : DenseWires X n) : DenseDB X n :=
  fun x => regDec (w x)

@[simp] theorem dbEmbed_apply (b : DenseDB X n) (x : X) : dbEmbed X n b x = regEmbed n (b x) :=
  rfl

@[simp] theorem dbDec_dbEmbed (b : DenseDB X n) : dbDec (dbEmbed X n b) = b :=
  funext fun x => regDec_regEmbed (b x)

theorem exists_dbEmbed_eq_iff (w : DenseWires X n) :
    (∃ b, dbEmbed X n b = w) ↔ ∀ x, ∃ o, regEmbed n o = w x :=
  exists_piEmbed_eq_iff _ w

variable [Fintype X] [DecidableEq X] in
/-- **The empty database is `|0⟩` on the database wires.** -/
theorem embedVec_dbEmbed_initDB :
    embedVec (dbEmbed X n) (initDB fun _ : X => Fin n → Bool) =
      EuclideanSpace.single (fun _ _ => false) 1 := by
  rw [initDB, embedVec_single]
  rfl

variable (X n) (D : Type*) (Ctrl : Type*)

/-- The database layout, next to a device `D` that is not touched. -/
def dbEmbedWith : D × DenseDB X n ↪ D × DenseWires X n :=
  (Function.Embedding.refl D).prodMap (dbEmbed X n)

/-- The database layout, next to a control `Ctrl` and a device `D` that are not touched. -/
def ctrlDbEmbed : Ctrl × (D × DenseDB X n) ↪ Ctrl × (D × DenseWires X n) :=
  (Function.Embedding.refl Ctrl).prodMap (dbEmbedWith X n D)

variable {X n D Ctrl}

@[simp] theorem dbEmbedWith_apply (p : D × DenseDB X n) :
    dbEmbedWith X n D p = (p.1, dbEmbed X n p.2) :=
  rfl

@[simp] theorem ctrlDbEmbed_apply (b : Ctrl × (D × DenseDB X n)) :
    ctrlDbEmbed X n D Ctrl b = (b.1, queryDevice b, dbEmbed X n (queryDatabase b)) :=
  rfl

/-- The wires are valid iff every register is valid. -/
theorem exists_dbEmbedWith_eq_iff (q : D × DenseWires X n) :
    (∃ p, dbEmbedWith X n D p = q) ↔ ∀ x, ∃ o, regEmbed n o = q.2 x := by
  rw [dbEmbedWith, exists_prodMap_refl_eq_iff, exists_dbEmbed_eq_iff]

/-- Off the valid wires, some register is junk. -/
theorem exists_junk_of_not_exists_dbEmbedWith {q : D × DenseWires X n}
    (h : ¬∃ p, dbEmbedWith X n D p = q) : ∃ x, ¬∃ o, regEmbed n o = q.2 x := by
  rw [exists_dbEmbedWith_eq_iff, not_forall] at h
  exact h

end DB

/-! ### `F` on the wires of one register -/

section DenseF

variable (n : ℕ)

/-- `F` on the `n + 1` wires of one register, the identity on junk. -/
noncomputable def denseF : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ :=
  embedOp (regEmbed n) (F (Fin n → Bool))

theorem denseF_mem_unitaryGroup : denseF n ∈ unitaryGroup (Fin (n + 1) → Bool) ℂ :=
  embedOp_mem_unitaryGroup F_mem_unitaryGroup

theorem denseF_mul_self : denseF n * denseF n = 1 := by
  rw [denseF, ← embedOp_mul, F_mul_self, embedOp_one]

variable {X : Type*} [Fintype X] [DecidableEq X] {n}

/-- **`F` on register `x`, on wires**: on the valid database wires it is `F` on register `x`. -/
theorem tableOp_denseF_toEuclideanLin_embedVec (x : X) (ψ : EuclideanSpace ℂ (DenseDB X n)) :
    (TableRegister.tableOp (W := fun _ : X => Fin (n + 1) → Bool) x (denseF n)).toEuclideanLin
        (embedVec (dbEmbed X n) ψ) =
      embedVec (dbEmbed X n)
        ((TableRegister.tableOp (W := fun _ : X => Option (Fin n → Bool)) x
          (F (Fin n → Bool))).toEuclideanLin ψ) := by
  refine toEuclideanLin_embedVec_of_apply (fun b b' => ?_) (fun c b' => ?_) ψ
  · rw [TableRegister.tableOp_apply, TableRegister.tableOp_apply]
    refine if_congr ?_ (blockEmbed_apply_embed (e := regEmbed n) _ _ (b x) (b' x)) rfl
    simp only [Function.update_eq_iff, true_and, dbEmbed_apply, EmbeddingLike.apply_eq_iff_eq]
  · obtain ⟨y, hy⟩ : ∃ y, ¬∃ o, regEmbed n o = c.val y := by
      by_contra hall
      simp only [not_exists, not_forall, not_not] at hall
      exact c.property ((exists_dbEmbed_eq_iff _).mpr hall)
    rw [TableRegister.tableOp_apply]
    split_ifs with hu
    · rw [Function.update_eq_iff] at hu
      by_cases hyx : y = x
      · rw [hyx] at hy
        exact blockEmbed_apply_compl_embed (e := regEmbed n) _ _ ⟨c.val x, hy⟩ (b' x)
      · exact absurd ⟨b' y, (hu.2 y hyx).symm⟩ hy
    · rfl

end DenseF

/-! ### The XOR query -/

section Xor

variable {n : ℕ}

/-- XOR with a fixed value `v`, as a permutation of bit strings. -/
def xorValue (v : Fin n → Bool) : Equiv.Perm (Fin n → Bool) where
  toFun y i := Bool.xor (y i) (v i)
  invFun y i := Bool.xor (y i) (v i)
  left_inv y := funext fun i => by
    change Bool.xor (Bool.xor (y i) (v i)) (v i) = y i
    cases y i <;> cases v i <;> rfl
  right_inv y := funext fun i => by
    change Bool.xor (Bool.xor (y i) (v i)) (v i) = y i
    cases y i <;> cases v i <;> rfl

/-- The unitary `|y⟩ ↦ |y ⊕ v⟩`. -/
noncomputable def xorMat (v : Fin n → Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (xorValue v).permMatrix ℂ

theorem xorMat_apply (v y y' : Fin n → Bool) :
    xorMat v y y' = if (fun i => Bool.xor (y i) (v i)) = y' then 1 else 0 := by
  simp [xorMat, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, xorValue]

theorem xorMat_mem_unitaryGroup (v : Fin n → Bool) : xorMat v ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, xorMat, conjTranspose_permMatrix,
    ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- `⟨h| X^v |0⟩ = [v = h]`. -/
theorem xorMat_apply_zero (v h : Fin n → Bool) :
    xorMat v h (fun _ => false) = if v = h then 1 else 0 := by
  rw [xorMat_apply]
  refine if_congr ?_ rfl rfl
  simp only [funext_iff]
  exact forall_congr' fun i => by cases h i <;> cases v i <;> decide

theorem natCast_card_bits : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by
  simp

end Xor

/-! ### Unitarity of the abstract query -/

section Unitary

private theorem conjTranspose_controlled {κ ι : Type*} [DecidableEq κ] (A : κ → Matrix ι ι ℂ) :
    (controlled A)ᴴ = controlled fun k => (A k)ᴴ := by
  ext ⟨k, i⟩ ⟨k', j⟩
  simp only [conjTranspose_apply, controlled_apply]
  by_cases h : k = k'
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem controlled_mem_unitaryGroup {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {A : κ → Matrix ι ι ℂ} (h : ∀ k, A k ∈ unitaryGroup ι ℂ) :
    controlled A ∈ unitaryGroup (κ × ι) ℂ := by
  have h1 : (fun k => A k * (A k)ᴴ) = fun _ => (1 : Matrix ι ι ℂ) :=
    funext fun k => by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp (h k)
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_controlled,
    controlled_mul_controlled, h1, ← one_kronecker_eq_controlled, one_kronecker_one]

theorem compressedQuery_mem_unitaryGroup {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {Dev : Type*} [Fintype Dev] [DecidableEq Dev] {C : Option V → Matrix Dev Dev ℂ}
    (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ) :
    compressedQuery V C ∈ unitaryGroup (Dev × Option V) ℂ := by
  have hF : (1 : Matrix Dev Dev ℂ) ⊗ₖ F V ∈ unitaryGroup (Dev × Option V) ℂ :=
    kronecker_mem_unitary (one_mem _) F_mem_unitaryGroup
  have hV : valueControlled V C ∈ unitaryGroup (Dev × Option V) ℂ := by
    rw [valueControlled_eq_submatrix]
    exact submatrix_equiv_mem_unitary.mpr (controlled_mem_unitaryGroup hC)
  exact mul_mem (mul_mem hF hV) hF

theorem query_mem_unitaryGroup {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*}
    [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] [∀ x, Nonempty (V x)] {Dev : Type*}
    [Fintype Dev] [DecidableEq Dev] {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl]
    (addr : Ctrl → Option X) {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) {C₀ : Ctrl → Matrix Dev Dev ℂ}
    (hC₀ : ∀ c, C₀ c ∈ unitaryGroup Dev ℂ) :
    query (V := V) addr C C₀ ∈ unitaryGroup (Ctrl × (Dev × Database V)) ℂ := by
  unfold query
  refine controlled_mem_unitaryGroup fun c => ?_
  split
  · next x _ =>
    unfold atRegister
    exact submatrix_equiv_mem_unitary.mpr
      (kronecker_mem_unitary (compressedQuery_mem_unitaryGroup (hC c x)) (one_mem _))
  · exact kronecker_mem_unitary (hC₀ c) (one_mem _)

end Unitary

/-! ### The query on wires -/

section Query

variable {X : Type*} [Fintype X] [DecidableEq X] {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl]
  (R : Type*) [Fintype R] [DecidableEq R] (n : ℕ)

/-- The controlled operator of the XOR oracle on the device `(Fin n → Bool) × R`: the value
`some v` XORs `v` into the output wires, and `⊥` does nothing. -/
noncomputable def xorCtrl (o : Option (Fin n → Bool)) :
    Matrix ((Fin n → Bool) × R) ((Fin n → Bool) × R) ℂ :=
  o.elim 1 fun v => xorMat v ⊗ₖ (1 : Matrix R R ℂ)

theorem xorCtrl_mem_unitaryGroup (o : Option (Fin n → Bool)) :
    xorCtrl R n o ∈ unitaryGroup ((Fin n → Bool) × R) ℂ := by
  cases o with
  | none => exact one_mem _
  | some v => exact kronecker_mem_unitary (xorMat_mem_unitaryGroup v) (one_mem _)

/-- **The XOR compressed query** on `Ctrl × (Dev × Database)`, with `Dev = (Fin n → Bool) × R`
the output wires and every other non-database wire: `query addr C C₀` with `C c x = xorCtrl` and
`C₀ c = 1`. -/
noncomputable def xorCompressedQuery (addr : Ctrl → Option X) :
    Matrix (Ctrl × (((Fin n → Bool) × R) × DenseDB X n))
      (Ctrl × (((Fin n → Bool) × R) × DenseDB X n)) ℂ :=
  query (V := fun _ : X => Fin n → Bool) addr (fun _ _ => xorCtrl R n) fun _ => 1

/-- **The query on wires**: the XOR compressed query on the valid wires, the identity as soon as
one register is junk. -/
noncomputable def denseQuery (addr : Ctrl → Option X) :
    Matrix (Ctrl × (((Fin n → Bool) × R) × DenseWires X n))
      (Ctrl × (((Fin n → Bool) × R) × DenseWires X n)) ℂ :=
  embedOp (ctrlDbEmbed X n ((Fin n → Bool) × R) Ctrl) (xorCompressedQuery R n addr)

theorem xorCompressedQuery_mem_unitaryGroup (addr : Ctrl → Option X) :
    xorCompressedQuery R n addr ∈
      unitaryGroup (Ctrl × (((Fin n → Bool) × R) × DenseDB X n)) ℂ :=
  query_mem_unitaryGroup addr (fun _ _ o => xorCtrl_mem_unitaryGroup R n o) fun _ => one_mem _

theorem denseQuery_mem_unitaryGroup (addr : Ctrl → Option X) :
    denseQuery R n addr ∈ unitaryGroup (Ctrl × (((Fin n → Bool) × R) × DenseWires X n)) ℂ :=
  embedOp_mem_unitaryGroup (xorCompressedQuery_mem_unitaryGroup R n addr)

/-- On the valid wires, the dense query is the XOR compressed query. -/
theorem denseQuery_toEuclideanLin_embedVec (addr : Ctrl → Option X)
    (ψ : EuclideanSpace ℂ (Ctrl × (((Fin n → Bool) × R) × DenseDB X n))) :
    (denseQuery R n addr).toEuclideanLin (embedVec (ctrlDbEmbed X n _ Ctrl) ψ) =
      embedVec (ctrlDbEmbed X n _ Ctrl) ((xorCompressedQuery R n addr).toEuclideanLin ψ) :=
  blockEmbed_toEuclideanLin_embedVec _ _ ψ

end Query

/-! ### Hits, collisions and sparsity on wires -/

section Hits

variable {X : Type*} {n : ℕ} {Ctrl D : Type*}

/-- The hit predicate of a relation on `Ctrl × (D × DenseWires X n)`: register `x` decodes to a
value in `Rx x`. Junk decodes to `⊥` and never hits. -/
def denseQueryHit (Rx : X → Finset (Fin n → Bool)) (x : X) (b : Ctrl × (D × DenseWires X n)) :
    Prop :=
  ∃ v ∈ Rx x, regDec (queryDatabase b x) = some v

instance (Rx : X → Finset (Fin n → Bool)) (x : X) (b : Ctrl × (D × DenseWires X n)) :
    Decidable (denseQueryHit Rx x b) :=
  inferInstanceAs (Decidable (∃ v ∈ Rx x, regDec (queryDatabase b x) = some v))

/-- The hit predicate of a relation on `D × DenseWires X n`. -/
def denseDbHit (Rx : X → Finset (Fin n → Bool)) (x : X) (b : D × DenseWires X n) : Prop :=
  ∃ v ∈ Rx x, regDec (b.2 x) = some v

instance (Rx : X → Finset (Fin n → Bool)) (x : X) (b : D × DenseWires X n) :
    Decidable (denseDbHit Rx x b) :=
  inferInstanceAs (Decidable (∃ v ∈ Rx x, regDec (b.2 x) = some v))

theorem denseDbHit_congr (Rx : X → Finset (Fin n → Bool)) {x : X} {i j : D × DenseWires X n}
    (h : i.2 x = j.2 x) : denseDbHit Rx x i ↔ denseDbHit Rx x j := by
  unfold denseDbHit
  rw [h]

theorem denseQueryHit_ctrlDbEmbed (Rx : X → Finset (Fin n → Bool)) (x : X)
    (b : Ctrl × (D × DenseDB X n)) :
    denseQueryHit Rx x (ctrlDbEmbed X n D Ctrl b) ↔
      queryHit (V := fun _ : X => Fin n → Bool) Rx x b := by
  simp [denseQueryHit, queryHit]

theorem denseDbHit_dbEmbedWith (Rx : X → Finset (Fin n → Bool)) (x : X) (b : D × DenseDB X n) :
    denseDbHit Rx x (dbEmbedWith X n D b) ↔ dbHit (V := fun _ : X => Fin n → Bool) Rx x b := by
  simp [denseDbHit, dbHit]

variable [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Fintype Ctrl] [DecidableEq Ctrl]
  {T : Type*} [DecidableEq T]

/-- **The collision projector on wires**: the databases whose decoding has a collision, with junk
read as `⊥`. -/
def denseColProj (dig : X → (Fin n → Bool) → T) :
    Matrix (Ctrl × (D × DenseWires X n)) (Ctrl × (D × DenseWires X n)) ℂ :=
  diagonal fun b => if HasCollision dig (dbDec (queryDatabase b)) then 1 else 0

/-- On the valid wires, the collision projector on wires is `colProj`. -/
theorem denseColProj_eq_blockEmbed (dig : X → (Fin n → Bool) → T) :
    denseColProj (Ctrl := Ctrl) (D := D) dig =
      blockEmbed (ctrlDbEmbed X n D Ctrl) (colProj (V := fun _ : X => Fin n → Bool) dig)
        (diagonal fun c => if HasCollision dig (dbDec (queryDatabase c.val)) then 1 else 0) := by
  rw [denseColProj, diagonal_eq_blockEmbed (ctrlDbEmbed X n D Ctrl), colProj]
  congr 2
  funext b
  simp

/-- `k`-sparsity on wires: the vector vanishes where the decoded database has more than `k`
non-empty registers. -/
def DenseCSparse (k : ℕ) (φ : EuclideanSpace ℂ (Ctrl × (D × DenseWires X n))) : Prop :=
  ∀ b, k < dbSize (dbDec (queryDatabase b)) → φ.ofLp b = 0

/-- The diagonal projector onto the `k`-sparse wires. -/
def denseSparseProj (k : ℕ) :
    Matrix (Ctrl × (D × DenseWires X n)) (Ctrl × (D × DenseWires X n)) ℂ :=
  diagonal fun b => if dbSize (dbDec (queryDatabase b)) ≤ k then 1 else 0

theorem denseCSparse_iff (k : ℕ) (φ : EuclideanSpace ℂ (Ctrl × (D × DenseWires X n))) :
    DenseCSparse k φ ↔ (denseSparseProj k).toEuclideanLin φ = φ := by
  constructor
  · intro h
    ext b
    simp only [denseSparseProj, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal]
    split_ifs with hb
    · rw [one_mul]
    · rw [h b (not_le.mp hb), mul_zero]
  · intro h b hb
    have h' := congrArg (fun v => v.ofLp b) h
    simp only [denseSparseProj, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal,
      ite_eq_right (not_le.mpr hb), zero_mul] at h'
    exact h'.symm

/-- On the valid wires, sparsity on wires is `CSparse`. -/
theorem denseCSparse_embedVec_iff (k : ℕ) (ψ : EuclideanSpace ℂ (Ctrl × (D × DenseDB X n))) :
    DenseCSparse k (embedVec (ctrlDbEmbed X n D Ctrl) ψ) ↔ CSparse k ψ := by
  constructor
  · intro h b hb
    have := h (ctrlDbEmbed X n D Ctrl b) (by simpa using hb)
    rwa [embedVec_apply_embed] at this
  · intro h w hw
    by_cases hv : ∃ b, ctrlDbEmbed X n D Ctrl b = w
    · obtain ⟨b, rfl⟩ := hv
      rw [embedVec_apply_embed]
      exact h b (by simpa using hw)
    · exact embedVec_apply_of_not ψ hv

end Hits

/-! ### Theorem 3.1 on wires -/

section Theorem

variable {X : Type*} [Fintype X] [LinearOrder X] {n : ℕ} {Ctrl D : Type*} [Fintype Ctrl]
  [DecidableEq Ctrl] [Fintype D] [DecidableEq D]

/-- **The first-hit measurement on wires**, junk read as `⊥`: on the valid wires it is the
first-hit measurement of the abstract database. It is diagonal (`outcomeProj_eq`). -/
theorem outcomeProj_denseQueryHit (Rx : X → Finset (Fin n → Bool)) (ξ : Option X) :
    outcomeProj (denseQueryHit (Ctrl := Ctrl) (D := D) Rx) ξ =
      blockEmbed (ctrlDbEmbed X n D Ctrl)
        (outcomeProj (queryHit (V := fun _ : X => Fin n → Bool) (Dev := D) Rx) ξ)
        (diagonal fun c => if firstHit (denseQueryHit Rx) c.val = ξ then 1 else 0) := by
  rw [outcomeProj_eq, outcomeProj_eq, diagonal_eq_blockEmbed (ctrlDbEmbed X n D Ctrl)]
  congr 2
  funext b
  simp only [Function.comp_apply]
  rw [firstHit_eq_of_iff fun ξ => denseQueryHit_ctrlDbEmbed Rx ξ b]

/-- The first-hit measurement on the wires `D × DenseWires X n`, junk read as `⊥`. -/
theorem outcomeProj_denseDbHit (Rx : X → Finset (Fin n → Bool)) (ξ : Option X) :
    outcomeProj (denseDbHit (D := D) Rx) ξ =
      blockEmbed (dbEmbedWith X n D)
        (outcomeProj (dbHit (V := fun _ : X => Fin n → Bool) (Dev := D) Rx) ξ)
        (diagonal fun c => if firstHit (denseDbHit Rx) c.val = ξ then 1 else 0) := by
  rw [outcomeProj_eq, outcomeProj_eq, diagonal_eq_blockEmbed (dbEmbedWith X n D)]
  congr 2
  funext b
  simp only [Function.comp_apply]
  rw [firstHit_eq_of_iff fun ξ => denseDbHit_dbEmbedWith Rx ξ b]

variable (R : Type*) [Fintype R] [DecidableEq R] (n)

/-- **DFMS Theorem 3.1 on wires**, sum-of-squares form: if `√(2 |Rx x| / 2ⁿ) ≤ ε` for every
address `x`, then for every vector `φ` on the wires,
`∑ ξ, ‖[denseQuery, Σ ξ] φ‖² ≤ (8 ε)² ‖φ‖²`, for the first-hit measurement with junk read as
`⊥`. -/
theorem sum_norm_sq_commutator_denseQuery_outcomeProj_le (addr : Ctrl → Option X)
    (Rx : X → Finset (Fin n → Bool)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x, Real.sqrt (2 * (Rx x).card / 2 ^ n) ≤ ε)
    (φ : EuclideanSpace ℂ (Ctrl × (((Fin n → Bool) × R) × DenseWires X n))) :
    ∑ ξ, ‖(denseQuery R n addr * outcomeProj (denseQueryHit Rx) ξ -
      outcomeProj (denseQueryHit Rx) ξ * denseQuery R n addr).toEuclideanLin φ‖ ^ 2 ≤
      (8 * ε) ^ 2 * ‖φ‖ ^ 2 := by
  simp only [outcomeProj_denseQueryHit, denseQuery]
  refine sum_norm_sq_commutator_embedOp_blockEmbed_le _ _ _ (fun ψ => ?_) φ
  refine sum_norm_sq_commutator_query_outcomeProj_le (V := fun _ : X => Fin n → Bool) addr
    (fun _ _ o => xorCtrl_mem_unitaryGroup R n o) (fun _ => 1) Rx hε0 (fun x => ?_) ψ
  rw [natCast_card_bits]
  exact hε x

/-- **DFMS Theorem 3.1 on wires**, for the first-hit measurement of a target value `t`:
`∑ ξ, ‖[denseQuery, Σ ξ] φ‖² ≤ (8 √(2 / 2ⁿ))² ‖φ‖²` for every vector `φ` on the wires. -/
theorem sum_norm_sq_commutator_denseQuery_firstHit_le (addr : Ctrl → Option X)
    (t : Fin n → Bool) (φ : EuclideanSpace ℂ (Ctrl × (((Fin n → Bool) × R) × DenseWires X n))) :
    ∑ ξ, ‖(denseQuery R n addr * outcomeProj (denseQueryHit fun _ : X => {t}) ξ -
      outcomeProj (denseQueryHit fun _ : X => {t}) ξ * denseQuery R n addr).toEuclideanLin φ‖ ^ 2 ≤
      (8 * Real.sqrt (2 / 2 ^ n)) ^ 2 * ‖φ‖ ^ 2 :=
  sum_norm_sq_commutator_denseQuery_outcomeProj_le n R addr _ (Real.sqrt_nonneg _)
    (fun _ => by simp) φ

end Theorem

/-! ### The Kraus operator of a scratch measurement -/

section ScratchBlock

variable {S B : Type*}

/-- The block `(⟨s| ⊗ 1) M (|s'⟩ ⊗ 1)` of an operator on `S × B`. For `s'` the start state of the
scratch register `S`, it is the Kraus operator on `B` of the outcome `s` of a measurement of the
scratch after `M`. -/
def scratchBlock (M : Matrix (S × B) (S × B) ℂ) (s s' : S) : Matrix B B ℂ :=
  Matrix.of fun b b' => M (s, b) (s', b')

@[simp] theorem scratchBlock_apply (M : Matrix (S × B) (S × B) ℂ) (s s' : S) (b b' : B) :
    scratchBlock M s s' b b' = M (s, b) (s', b') :=
  rfl

theorem scratchBlock_blockDiagonal [DecidableEq B] (C : B → Matrix S S ℂ) (s s' : S) :
    scratchBlock (blockDiagonal C) s s' = diagonal fun o => C o s s' := by
  ext o o'
  rw [scratchBlock_apply, blockDiagonal_apply, diagonal_apply]

/-- The scratch block of an operator on a register of the database is that operator's block on
the register. -/
theorem scratchBlock_atRegister {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*}
    [∀ x, DecidableEq (V x)] (x : X) (M : Matrix (S × Option (V x)) (S × Option (V x)) ℂ)
    (s s' : S) :
    scratchBlock (atRegister x M) s s' =
      TableRegister.tableOp (W := fun x => Option (V x)) x (scratchBlock M s s') := by
  ext b b'
  rw [scratchBlock_apply, atRegister_apply, TableRegister.tableOp_apply]
  simp [Function.update_eq_iff]

variable [Fintype S] [DecidableEq S] [Fintype B]

theorem scratchBlock_one_kronecker_mul (G : Matrix B B ℂ) (M : Matrix (S × B) (S × B) ℂ)
    (s s' : S) : scratchBlock (((1 : Matrix S S ℂ) ⊗ₖ G) * M) s s' = G * scratchBlock M s s' := by
  ext b b'
  simp only [scratchBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq,
    mem_univ, ite_true]

theorem scratchBlock_mul_one_kronecker (M : Matrix (S × B) (S × B) ℂ) (G : Matrix B B ℂ)
    (s s' : S) : scratchBlock (M * ((1 : Matrix S S ℂ) ⊗ₖ G)) s s' = scratchBlock M s s' * G := by
  ext b b'
  simp only [scratchBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_irrel,
    sum_const_zero, sum_ite_eq', mem_univ, ite_true]

/-- The scratch block of the compressed query: `(⟨s| ⊗ 1) O (|s'⟩ ⊗ 1) = F D F`, for `D` the
diagonal of the entries `⟨s| C o |s'⟩`. -/
theorem scratchBlock_compressedQuery {V : Type*} [Fintype V] [DecidableEq V]
    (C : Option V → Matrix S S ℂ) (s s' : S) :
    scratchBlock (compressedQuery V C) s s' = F V * diagonal (fun o => C o s s') * F V := by
  rw [compressedQuery, scratchBlock_mul_one_kronecker, scratchBlock_one_kronecker_mul,
    valueControlled, scratchBlock_blockDiagonal]

end ScratchBlock

/-! ### Operators on one register of the wires -/

section WireRegister

variable {X : Type*} [DecidableEq X] {Y : Type*} {D : Type*}

variable (D) in
/-- Split register `x` off the wires: `D × (X → Y) ≃ (D × Y) × (the other registers)`. -/
def wireSplitAt (x : X) : D × (X → Y) ≃ (D × Y) × ({y // y ≠ x} → Y) :=
  ((Equiv.refl D).prodCongr (Equiv.piSplitAt x fun _ => Y)).trans
    (Equiv.prodAssoc D Y _).symm

@[simp] theorem wireSplitAt_apply (x : X) (i : D × (X → Y)) :
    wireSplitAt D x i = ((i.1, i.2 x), fun y : {y // y ≠ x} => i.2 y) :=
  rfl

variable [Fintype X] [DecidableEq Y]

/-- The operator `M` on `D × Y`, placed on the device and the wires of register `x`, as `M ⊗ 1` on
the other registers. -/
def atWireRegister (x : X) (M : Matrix (D × Y) (D × Y) ℂ) :
    Matrix (D × (X → Y)) (D × (X → Y)) ℂ :=
  (M ⊗ₖ (1 : Matrix ({y // y ≠ x} → Y) ({y // y ≠ x} → Y) ℂ)).submatrix (wireSplitAt D x)
    (wireSplitAt D x)

theorem atWireRegister_apply (x : X) (M : Matrix (D × Y) (D × Y) ℂ) (i j : D × (X → Y)) :
    atWireRegister x M i j =
      if ∀ y, y ≠ x → i.2 y = j.2 y then M (i.1, i.2 x) (j.1, j.2 x) else 0 := by
  simp only [atWireRegister, submatrix_apply, wireSplitAt_apply, kronecker_apply, Matrix.one_apply]
  by_cases h : ∀ y, y ≠ x → i.2 y = j.2 y
  · have he : (fun y : {y // y ≠ x} => i.2 y) = fun y : {y // y ≠ x} => j.2 y :=
      funext fun y => h y.val y.property
    rw [ite_eq_left he, ite_eq_left h, mul_one]
  · have he : (fun y : {y // y ≠ x} => i.2 y) ≠ fun y : {y // y ≠ x} => j.2 y :=
      fun he => h fun y hy => congrFun he ⟨y, hy⟩
    rw [ite_eq_right he, ite_eq_right h, mul_zero]

theorem atWireRegister_sub (x : X) (M N : Matrix (D × Y) (D × Y) ℂ) :
    atWireRegister x (M - N) = atWireRegister x M - atWireRegister x N := by
  ext i j
  simp only [atWireRegister_apply, Matrix.sub_apply]
  split_ifs <;> simp

variable [DecidableEq D] in
theorem atWireRegister_diagonal (x : X) (f : D × Y → ℂ) :
    atWireRegister x (diagonal f) = diagonal fun i : D × (X → Y) => f (i.1, i.2 x) := by
  rw [atWireRegister, ← diagonal_one, diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
  congr 1
  funext i
  simp

/-- The scratch block of an operator on one register of the wires. -/
theorem scratchBlock_atWireRegister {S : Type*} (x : X)
    (M : Matrix (S × Y) (S × Y) ℂ) (s s' : S) :
    scratchBlock (atWireRegister x M) s s' =
      TableRegister.tableOp (W := fun _ : X => Y) x (scratchBlock M s s') := by
  ext b b'
  rw [scratchBlock_apply, atWireRegister_apply, TableRegister.tableOp_apply]
  simp [Function.update_eq_iff]

variable [Fintype Y] [Fintype D]

theorem atWireRegister_mul (x : X) (M N : Matrix (D × Y) (D × Y) ℂ) :
    atWireRegister x (M * N) = atWireRegister x M * atWireRegister x N := by
  rw [atWireRegister, atWireRegister, atWireRegister, submatrix_mul_equiv, ← mul_kronecker_mul,
    Matrix.one_mul]

variable [DecidableEq D]

theorem normBound_atWireRegister {x : X} {M : Matrix (D × Y) (D × Y) ℂ} {c : ℝ}
    (h : NormBound M c) : NormBound (atWireRegister x M) c :=
  h.kronecker_one.submatrix _

theorem atWireRegister_mem_unitaryGroup {x : X} {M : Matrix (D × Y) (D × Y) ℂ}
    (h : M ∈ unitaryGroup (D × Y) ℂ) : atWireRegister x M ∈ unitaryGroup (D × (X → Y)) ℂ :=
  submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary h (one_mem _))

/-- `atWireRegister x M` commutes with every diagonal matrix that depends only on the registers
other than `x`. -/
theorem atWireRegister_mul_diagonal (x : X) (M : Matrix (D × Y) (D × Y) ℂ)
    {d : D × (X → Y) → ℂ} (hd : ∀ i j : D × (X → Y), (∀ y, y ≠ x → i.2 y = j.2 y) → d i = d j) :
    atWireRegister x M * diagonal d = diagonal d * atWireRegister x M :=
  mul_diagonal_eq_diagonal_mul_of_apply_ne_zero fun i j h => hd i j (by
    by_contra hn
    rw [atWireRegister_apply, ite_eq_right hn] at h
    exact h rfl)

end WireRegister

/-! ### The classical read -/

section Read

variable (n : ℕ)

/-- The controlled operator of a read on `n` scratch wires: the value `some v` XORs `v` into the
scratch, and `⊥` writes nothing. -/
noncomputable def scratchXor (o : Option (Fin n → Bool)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  o.elim 1 xorMat

theorem scratchXor_mem_unitaryGroup (o : Option (Fin n → Bool)) :
    scratchXor n o ∈ unitaryGroup (Fin n → Bool) ℂ := by
  cases o with
  | none => exact one_mem _
  | some v => exact xorMat_mem_unitaryGroup v

/-- **The read formula** `F (|some h⟩⟨some h| + [h = d] |⊥⟩⟨⊥|) F` on one register: the Kraus
operator of the reply `h` of a classical read, which replies `d` on `⊥`. -/
noncomputable def regReadKraus (V : Type*) [Fintype V] [DecidableEq V] (d h : V) :
    Matrix (Option V) (Option V) ℂ :=
  F V * (Matrix.single (some h) (some h) 1 + if h = d then Matrix.single none none 1 else 0) * F V

variable {n}

/-- **The read's Kraus family, on one register**: a read into the scratch started in `|0⟩`,
followed by a measurement of the scratch with outcome `h`, is the read formula with `d = 0`. -/
theorem scratchBlock_compressedQuery_scratchXor (h : Fin n → Bool) :
    scratchBlock (compressedQuery (Fin n → Bool) (scratchXor n)) h (fun _ => false) =
      regReadKraus (Fin n → Bool) (fun _ => false) h := by
  rw [scratchBlock_compressedQuery, regReadKraus]
  congr 2
  by_cases hh : h = fun _ => false
  · rw [ite_eq_left hh]
    ext o o'
    rcases o with _ | u <;> rcases o' with _ | u'
    · simp [scratchXor, hh]
    · simp
    · simp
    · rcases eq_or_ne u u' with rfl | h1
      · rcases eq_or_ne u h with rfl | h2
        · simp [scratchXor, xorMat_apply_zero]
        · simp [scratchXor, xorMat_apply_zero, h2, h2.symm]
      · simpa [Matrix.single_apply, h1] using
          (fun ha hb => h1 (ha.symm.trans hb) : h = u → ¬h = u')
  · rw [ite_eq_right hh, add_zero]
    ext o o'
    rcases o with _ | u <;> rcases o' with _ | u'
    · simp [scratchXor, hh]
    · simp
    · simp
    · rcases eq_or_ne u u' with rfl | h1
      · rcases eq_or_ne u h with rfl | h2
        · simp [scratchXor, xorMat_apply_zero]
        · simp [scratchXor, xorMat_apply_zero, h2, h2.symm]
      · simpa [Matrix.single_apply, h1] using
          (fun ha hb => h1 (ha.symm.trans hb) : h = u → ¬h = u')

variable (n)

/-- The read embedding: `n` scratch wires untouched, next to one register. -/
def readEmbed : (Fin n → Bool) × Option (Fin n → Bool) ↪ (Fin n → Bool) × (Fin (n + 1) → Bool) :=
  (Function.Embedding.refl _).prodMap (regEmbed n)

/-- **The read gate's operator** on the `n` scratch wires and the `n + 1` wires of one register:
the compressed query of the register into the scratch, the identity on junk. -/
noncomputable def denseReadReg :
    Matrix ((Fin n → Bool) × (Fin (n + 1) → Bool)) ((Fin n → Bool) × (Fin (n + 1) → Bool)) ℂ :=
  embedOp (readEmbed n) (compressedQuery (Fin n → Bool) (scratchXor n))

theorem denseReadReg_mem_unitaryGroup :
    denseReadReg n ∈ unitaryGroup ((Fin n → Bool) × (Fin (n + 1) → Bool)) ℂ :=
  embedOp_mem_unitaryGroup (compressedQuery_mem_unitaryGroup (scratchXor_mem_unitaryGroup n))

variable {n}

theorem not_exists_readEmbed_eq {w : Fin (n + 1) → Bool} (hw : ¬∃ o, regEmbed n o = w)
    (s : Fin n → Bool) : ¬∃ p, readEmbed n p = (s, w) := by
  rintro ⟨p, hp⟩
  exact hw ⟨p.2, congrArg Prod.snd hp⟩

/-- **The read's Kraus family, on wires**: on the valid register states it is the read formula,
and junk is sent to the outcome `0`, unchanged. -/
theorem scratchBlock_denseReadReg (h : Fin n → Bool) :
    scratchBlock (denseReadReg n) h (fun _ => false) =
      blockEmbed (regEmbed n) (regReadKraus (Fin n → Bool) (fun _ => false) h)
        (if h = (fun _ => false) then 1 else 0) := by
  rw [eq_blockEmbed_iff]
  ext (o | c) (o' | c')
  · simp only [submatrix_apply, embedEquiv_inl, scratchBlock_apply, fromBlocks_apply₁₁]
    rw [← scratchBlock_compressedQuery_scratchXor, scratchBlock_apply]
    exact blockEmbed_apply_embed (e := readEmbed n) _ _ (h, o) (fun _ => false, o')
  · simp only [submatrix_apply, embedEquiv_inl, embedEquiv_inr, scratchBlock_apply,
      fromBlocks_apply₁₂, Matrix.zero_apply]
    exact blockEmbed_apply_embed_compl (e := readEmbed n) _ _ (h, o)
      ⟨(fun _ => false, c'.val), not_exists_readEmbed_eq c'.property _⟩
  · simp only [submatrix_apply, embedEquiv_inl, embedEquiv_inr, scratchBlock_apply,
      fromBlocks_apply₂₁, Matrix.zero_apply]
    exact blockEmbed_apply_compl_embed (e := readEmbed n) _ _
      ⟨(h, c.val), not_exists_readEmbed_eq c.property _⟩ (fun _ => false, o')
  · simp only [submatrix_apply, embedEquiv_inr, scratchBlock_apply, fromBlocks_apply₂₂]
    refine (blockEmbed_apply_compl (e := readEmbed n) _ _
      ⟨(h, c.val), not_exists_readEmbed_eq c.property _⟩
      ⟨(fun _ => false, c'.val), not_exists_readEmbed_eq c'.property _⟩).trans ?_
    rw [Matrix.one_apply]
    by_cases hh : h = fun _ => false
    · subst hh
      simp [Subtype.ext_iff, Matrix.one_apply]
    · simp [hh, Subtype.ext_iff]

variable {X : Type*} [Fintype X] [DecidableEq X]

variable (n) in
/-- **The classical read** at `x`, abstract: the compressed query of register `x` into `n`
scratch wires. -/
noncomputable def compressedRead (x : X) :
    Matrix ((Fin n → Bool) × DenseDB X n) ((Fin n → Bool) × DenseDB X n) ℂ :=
  atRegister (V := fun _ : X => Fin n → Bool) x (compressedQuery (Fin n → Bool) (scratchXor n))

variable (n) in
/-- **The classical read** at `x`, on the scratch and database wires: the read gate placed on
register `x`. -/
noncomputable def denseRead (x : X) :
    Matrix ((Fin n → Bool) × DenseWires X n) ((Fin n → Bool) × DenseWires X n) ℂ :=
  atWireRegister x (denseReadReg n)

theorem denseRead_mem_unitaryGroup (x : X) :
    denseRead n x ∈ unitaryGroup ((Fin n → Bool) × DenseWires X n) ℂ :=
  atWireRegister_mem_unitaryGroup (denseReadReg_mem_unitaryGroup n)

/-- **The read's Kraus family**: the scratch block of the read at `x`, for the outcome `h` and the
scratch started in `|0⟩`, is the read formula `F (|some h⟩⟨some h| + [h = 0] |⊥⟩⟨⊥|) F` on
register `x`. -/
theorem scratchBlock_compressedRead (x : X) (h : Fin n → Bool) :
    scratchBlock (compressedRead n x) h (fun _ => false) =
      TableRegister.tableOp (W := fun _ : X => Option (Fin n → Bool)) x
        (regReadKraus (Fin n → Bool) (fun _ => false) h) := by
  rw [compressedRead, scratchBlock_atRegister, scratchBlock_compressedQuery_scratchXor]

/-- **The read's Kraus family is `readKraus x 0 h`**: with every other wire `D` left alone, the
scratch block of the read at `x` is `Cslib.Quantum.CompressedOracle.readKraus x 0 h`. -/
theorem one_kronecker_scratchBlock_compressedRead {D : Type*} [DecidableEq D] (x : X)
    (h : Fin n → Bool) :
    (1 : Matrix D D ℂ) ⊗ₖ scratchBlock (compressedRead n x) h (fun _ => false) =
      readKraus (D := D) (V := fun _ : X => Fin n → Bool) x (fun _ => false) h := by
  rw [scratchBlock_compressedRead]
  rfl

/-- **The read's Kraus family on wires**: the read formula on the valid states of register `x`,
with junk sent to the outcome `0`. -/
theorem scratchBlock_denseRead (x : X) (h : Fin n → Bool) :
    scratchBlock (denseRead n x) h (fun _ => false) =
      TableRegister.tableOp (W := fun _ : X => Fin (n + 1) → Bool) x
        (blockEmbed (regEmbed n) (regReadKraus (Fin n → Bool) (fun _ => false) h)
          (if h = (fun _ => false) then 1 else 0)) := by
  rw [denseRead, scratchBlock_atWireRegister, scratchBlock_denseReadReg]

/-- **On the valid wires, the read on wires is the abstract read.** -/
theorem denseRead_toEuclideanLin_embedVec (x : X)
    (ψ : EuclideanSpace ℂ ((Fin n → Bool) × DenseDB X n)) :
    (denseRead n x).toEuclideanLin (embedVec (dbEmbedWith X n (Fin n → Bool)) ψ) =
      embedVec (dbEmbedWith X n (Fin n → Bool)) ((compressedRead n x).toEuclideanLin ψ) := by
  refine toEuclideanLin_embedVec_of_apply (fun p p' => ?_) (fun c p' => ?_) ψ
  · rw [denseRead, compressedRead, atWireRegister_apply, atRegister_apply]
    refine if_congr ?_ (blockEmbed_apply_embed (e := readEmbed n) _ _ (p.1, p.2 x) (p'.1, p'.2 x))
      rfl
    simp only [dbEmbedWith_apply, dbEmbed_apply, EmbeddingLike.apply_eq_iff_eq]
  · obtain ⟨y, hy⟩ := exists_junk_of_not_exists_dbEmbedWith c.property
    rw [denseRead, atWireRegister_apply]
    split_ifs with hag
    · by_cases hyx : y = x
      · rw [hyx] at hy
        exact blockEmbed_apply_compl_embed (e := readEmbed n) _ _
          ⟨(c.val.1, c.val.2 x), not_exists_readEmbed_eq hy _⟩ (p'.1, p'.2 x)
      · exact absurd ⟨p'.2 y, (hag y hyx).symm⟩ hy
    · rfl

end Read

/-! ### The read's commutator bound -/

section ReadTheorem

variable {X : Type*} [Fintype X] [LinearOrder X]

/-- **The read's commutator bound, abstract**: an operator `O = (1 ⊗ F) C (1 ⊗ F)` on register `x`
satisfies `∑ ξ, ‖[O, Σ ξ] φ‖² ≤ (8 √(2 |Rx x| / |V x|))² ‖φ‖²`, by DFMS Lemma 3.4 with Lemma 3.3 (b)
and (c). -/
theorem sum_norm_sq_commutator_atRegister_outcomeProj_le {V : X → Type*} [∀ x, Fintype (V x)]
    [∀ x, DecidableEq (V x)] [∀ x, Nonempty (V x)] {Dev : Type*} [Fintype Dev] [DecidableEq Dev]
    (Rx : (x : X) → Finset (V x)) (x : X) {C : Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ o, C o ∈ unitaryGroup Dev ℂ) (φ : EuclideanSpace ℂ (Dev × Database V)) :
    ∑ ξ, ‖(atRegister x (compressedQuery (V x) C) * outcomeProj (dbHit Rx) ξ -
      outcomeProj (dbHit Rx) ξ * atRegister x (compressedQuery (V x) C)).toEuclideanLin φ‖ ^ 2 ≤
      (8 * Real.sqrt (2 * (Rx x).card / Fintype.card (V x))) ^ 2 * ‖φ‖ ^ 2 :=
  (sum_norm_sq_commutator_outcomeProj_le' _ x (fun ξ hξ => atRegister_mul_hitProj Rx x _ ξ hξ)
    (normBound_commutator_atRegister_hitProj Rx x hC)
    (normBound_commutator_atRegister_noHitProj Rx x hC) φ).trans_eq (by ring)

variable {n : ℕ}

/-- The hit projector of register `x` on wires is diagonal on that register. -/
private theorem hitProj_denseDbHit (Rx : X → Finset (Fin n → Bool)) (x : X) :
    hitProj (denseDbHit (D := Fin n → Bool) Rx) x =
      atWireRegister x (diagonal fun p : (Fin n → Bool) × (Fin (n + 1) → Bool) =>
        if ∃ v ∈ Rx x, regDec p.2 = some v then 1 else 0) := by
  rw [atWireRegister_diagonal]
  rfl

omit [Fintype X] [LinearOrder X] in
/-- On the valid register states, the hit projector of register `x` is `1 ⊗ Π (Rx x)`. -/
private theorem diagonal_hit_comp_readEmbed (Rx : X → Finset (Fin n → Bool)) (x : X) :
    diagonal ((fun p : (Fin n → Bool) × (Fin (n + 1) → Bool) =>
        if ∃ v ∈ Rx x, regDec p.2 = some v then (1 : ℂ) else 0) ∘ readEmbed n) =
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ valueProj (Rx x) := by
  rw [valueProj, ← diagonal_one, diagonal_kronecker_diagonal]
  congr 1
  funext p
  obtain ⟨s, o⟩ := p
  cases o <;> simp [readEmbed]

/-- **The read's commutator bound on wires**: for every vector `φ` on the scratch and database
wires, `∑ ξ, ‖[denseRead n x, Σ ξ] φ‖² ≤ (8 √(2 |Rx x| / 2ⁿ))² ‖φ‖²`, for the first-hit
measurement with junk read as `⊥`. -/
theorem sum_norm_sq_commutator_denseRead_outcomeProj_le (Rx : X → Finset (Fin n → Bool)) (x : X)
    (φ : EuclideanSpace ℂ ((Fin n → Bool) × DenseWires X n)) :
    ∑ ξ, ‖(denseRead n x * outcomeProj (denseDbHit Rx) ξ -
      outcomeProj (denseDbHit Rx) ξ * denseRead n x).toEuclideanLin φ‖ ^ 2 ≤
      (8 * Real.sqrt (2 * (Rx x).card / 2 ^ n)) ^ 2 * ‖φ‖ ^ 2 := by
  have hcomm : ∀ ξ, ξ ≠ x → denseRead n x * hitProj (denseDbHit Rx) ξ =
      hitProj (denseDbHit Rx) ξ * denseRead n x := fun ξ hξ => by
    unfold denseRead hitProj
    exact atWireRegister_mul_diagonal x _ fun i j hij =>
      if_congr (denseDbHit_congr Rx (x := ξ) (hij ξ hξ)) rfl rfl
  have ha : NormBound (denseRead n x * hitProj (denseDbHit Rx) x -
      hitProj (denseDbHit Rx) x * denseRead n x)
      (2 * Real.sqrt (2 * (Rx x).card / 2 ^ n)) := by
    rw [hitProj_denseDbHit, denseRead, ← atWireRegister_mul, ← atWireRegister_mul,
      ← atWireRegister_sub, denseReadReg, diagonal_eq_blockEmbed (readEmbed n),
      embedOp_mul_blockEmbed_sub, diagonal_hit_comp_readEmbed]
    refine normBound_atWireRegister (normBound_embedOpZero ?_ (by positivity))
    have h := normBound_commutator_compressedQuery_valueProj (scratchXor_mem_unitaryGroup n) (Rx x)
    rwa [natCast_card_bits] at h
  have hb := normBound_commutator_noHitProj _ (denseRead n x) x
    (by
      unfold denseRead noHitOffProj
      exact atWireRegister_mul_diagonal x _ fun i j hij =>
        if_congr (forall_congr' fun ξ => imp_congr_right fun hξ =>
          not_congr (denseDbHit_congr Rx (x := ξ) (hij ξ hξ))) rfl rfl) ha
  exact (sum_norm_sq_commutator_outcomeProj_le' _ x hcomm ha hb φ).trans_eq (by ring)

end ReadTheorem

/-! ### Gates -/

section Gates

/-- Reindexing the coordinates of a vector along an equivalence keeps its norm. -/
theorem norm_toLp_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (u : ι → ℂ) :
    ‖(WithLp.toLp 2 (u ∘ e) : EuclideanSpace ℂ κ)‖ = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ := by
  simp only [EuclideanSpace.norm_eq, Function.comp_apply]
  congr 1
  exact e.sum_comp fun i => ‖u i‖ ^ 2

/-- Reindexing a matrix reindexes its action. -/
theorem norm_submatrix_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ) (e : κ ≃ ι) (φ : EuclideanSpace ℂ κ) :
    ‖(A.submatrix e e).toEuclideanLin φ‖ =
      ‖A.toEuclideanLin (WithLp.toLp 2 (φ.ofLp ∘ e.symm))‖ := by
  rw [Matrix.toLpLin_apply, submatrix_mulVec_equiv, norm_toLp_comp_equiv, Matrix.toLpLin_apply]

/-- Reindexing a vector along the inverse of an equivalence keeps its norm. -/
theorem norm_toLp_comp_symm {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (φ : EuclideanSpace ℂ κ) :
    ‖(WithLp.toLp 2 (φ.ofLp ∘ e.symm) : EuclideanSpace ℂ ι)‖ = ‖φ‖ := by
  rw [← norm_toLp_comp_equiv e]
  simp [Function.comp_def]

private theorem submatrix_commutator {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι ι ℂ)
    (e : κ ≃ ι) :
    A.submatrix e e * B.submatrix e e - B.submatrix e e * A.submatrix e e =
      (A * B - B * A).submatrix e e := by
  rw [submatrix_mul_equiv, submatrix_mul_equiv]
  rfl

variable (X : Type*) [Fintype X] [DecidableEq X] (a n : ℕ)

/-- The database wires as `|X| (n + 1)` qubits, register by register, with `X` enumerated by
`Fintype.equivFin`. -/
noncomputable def dbWiresEquiv : (Fin (Fintype.card X * (n + 1)) → Bool) ≃ DenseWires X n :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans <|
    (Equiv.curry (Fin (Fintype.card X)) (Fin (n + 1)) Bool).trans <|
      Equiv.arrowCongr (Fintype.equivFin X).symm (Equiv.refl _)

/-- The wires of the query gate: `a` address wires, then `n` output wires, then the database
wires. -/
noncomputable def queryWiresEquiv :
    (Fin (a + n + Fintype.card X * (n + 1)) → Bool) ≃
      (Fin a → Bool) × (((Fin n → Bool) × Unit) × DenseWires X n) :=
  (Fin.appendEquiv (a + n) (Fintype.card X * (n + 1))).symm.trans <|
    ((Fin.appendEquiv a n).symm.prodCongr (dbWiresEquiv X n)).trans <|
      (Equiv.prodAssoc _ _ _).trans <|
        (Equiv.refl _).prodCongr ((Equiv.prodPUnit _).symm.prodCongr (Equiv.refl _))

/-- The wires of the read gate: `n` scratch wires, then the `n + 1` wires of one register. -/
noncomputable def readWiresEquiv :
    (Fin (n + (n + 1)) → Bool) ≃ (Fin n → Bool) × (Fin (n + 1) → Bool) :=
  (Fin.appendEquiv n (n + 1)).symm

variable {X a}

/-- **The query gate** on the `a + n + |X| (n + 1)` wires of the address, the output and the
database. -/
noncomputable def queryGate (addr : (Fin a → Bool) → Option X) :
    Gate (a + n + Fintype.card X * (n + 1)) :=
  ⟨(denseQuery Unit n addr).submatrix (queryWiresEquiv X a n) (queryWiresEquiv X a n),
    submatrix_equiv_mem_unitary.mpr (denseQuery_mem_unitaryGroup Unit n addr)⟩

/-- The query gate's matrix is the dense query under `queryWiresEquiv`. -/
theorem queryGate_coe (addr : (Fin a → Bool) → Option X) :
    (queryGate n addr : Matrix _ _ ℂ) =
      (denseQuery Unit n addr).submatrix (queryWiresEquiv X a n) (queryWiresEquiv X a n) :=
  rfl

/-- **The read gate** on the `n + (n + 1)` wires of the scratch and one register. -/
noncomputable def readGate : Gate (n + (n + 1)) :=
  ⟨(denseReadReg n).submatrix (readWiresEquiv n) (readWiresEquiv n),
    submatrix_equiv_mem_unitary.mpr (denseReadReg_mem_unitaryGroup n)⟩

/-- The read gate's matrix is `denseReadReg` under `readWiresEquiv`. -/
theorem readGate_coe :
    (readGate n : Matrix _ _ ℂ) =
      (denseReadReg n).submatrix (readWiresEquiv n) (readWiresEquiv n) :=
  rfl

end Gates

section GateTheorem

variable {X : Type*} [Fintype X] [LinearOrder X] {a : ℕ} (n : ℕ)

/-- **DFMS Theorem 3.1 for the query gate**: for every vector `φ` on its wires,
`∑ ξ, ‖[queryGate, Σ ξ] φ‖² ≤ (8 √(2 / 2ⁿ))² ‖φ‖²`, for the first-hit measurement of `t` with
junk read as `⊥`, carried to the gate's wires by `queryWiresEquiv`. -/
theorem sum_norm_sq_commutator_queryGate_le (addr : (Fin a → Bool) → Option X) (t : Fin n → Bool)
    (φ : EuclideanSpace ℂ (Fin (a + n + Fintype.card X * (n + 1)) → Bool)) :
    ∑ ξ, ‖((queryGate n addr : Matrix _ _ ℂ) *
        (outcomeProj (denseQueryHit (Ctrl := Fin a → Bool) (D := (Fin n → Bool) × Unit)
          fun _ : X => {t}) ξ).submatrix (queryWiresEquiv X a n) (queryWiresEquiv X a n) -
      (outcomeProj (denseQueryHit (Ctrl := Fin a → Bool) (D := (Fin n → Bool) × Unit)
          fun _ : X => {t}) ξ).submatrix (queryWiresEquiv X a n) (queryWiresEquiv X a n) *
        (queryGate n addr : Matrix _ _ ℂ)).toEuclideanLin φ‖ ^ 2 ≤
      (8 * Real.sqrt (2 / 2 ^ n)) ^ 2 * ‖φ‖ ^ 2 := by
  have h := sum_norm_sq_commutator_denseQuery_firstHit_le n Unit addr t
    (WithLp.toLp 2 (φ.ofLp ∘ (queryWiresEquiv X a n).symm))
  rw [norm_toLp_comp_symm] at h
  simpa only [queryGate_coe, submatrix_commutator, norm_submatrix_toEuclideanLin] using h

end GateTheorem

end Cslib.Quantum.CompressedOracle
