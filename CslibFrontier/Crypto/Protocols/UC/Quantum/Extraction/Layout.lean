/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.Swap
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleLayout
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.DenseLayout

/-! # The compressed database inside a closed program

`Swap.lean` moves a projective measurement `M` from the start of a closed program
`Y : ProbOracleComp (ClosedPorts V) α` to its end, at a cost of `c` per costly gate
(`AlmostCommuting`). `DenseLayout.lean` puts the compressed database of
[Zhandry2019] / [DonFehrMajenzSchaffner2022] on qubit wires and proves DFMS Theorem 3.1 there, for
the gates `queryGate` and `readGate`. This file places that database on the wires `V` of a closed
program and joins the two.

* **The layout** (`DBLayout V X n`): register `x`'s flag and value wires `db (x, ·)` and the `n`
  wires `scr` of the read scratch, disjoint. A basis state `z` of the register reads the database
  wires `L.dbWires z : DenseWires X n`. Device steps carry `L.OwnsNot w`: the wires `w` miss the
  database and the scratch. The query gate is placed on `L.queryEmb aw ow h` (address wires, output
  wires, then the database in the order of `queryWiresEquiv`), the read gate on `L.readEmb x`
  (scratch, then register `x`, in the order of `readWiresEquiv`).
* **The splittings.** `L.split Ref : ClosedDev V Ref ≃ ((L.OffDB → Bool) × Ref) × DenseWires X n`
  separates the database wires. A diagonal operator that reads only the database wires is
  `1 ⊗ₖ D` under it (`diagOp_eq_submatrix`), and a gate or a measurement outcome on wires that miss
  the database is `G ⊗ₖ 1` (`exists_placedGate_eq_kronecker_one`,
  `exists_placedOutcome_eq_kronecker_one`), so the two commute (`KeepsDB.commute_diagOp`). The
  placed query gate is `queryGate ⊗ₖ 1` under `gateSplit` (`placedGate_eq_submatrix`), and the
  placed read gate is `denseRead n x ⊗ₖ 1` under `L.readSplit Ref` (`placedGate_readEmb`).
* **The transported operators**, all diagonal and reading `L.dbWires` with junk read as `⊥`: the
  first-hit measurement `L.firstHitMeas Ref t` of a target value `t` (DFMS `M_t` with
  `Γ = Γ' = 1`), projective (`isProjectiveMeas_firstHitMeas`) and equal to the `DenseLayout` one
  under each splitting; the collision and sparsity projectors `L.colProj`, `L.sparseProj`,
  `L.CSparse`; and `L.valueIs x v`, the projector onto "register `x` decodes to `some v`".
* **The costly bounds.** A sum-of-squares commutator bound survives `⊗ₖ 1` and reindexing
  (`sum_norm_sq_commutator_kronecker_one_submatrix_le`). So the placed query and read gates have
  `∑ ξ, ‖[G, M_t ξ] φ‖² ≤ (8 √(2 / 2ⁿ))² ‖φ‖²` for every vector `φ`
  (`sum_norm_sq_commutator_query_le`, `sum_norm_sq_commutator_read_le`).
* **The predicate** `DBLocal L q r Y`: programs that touch the database and the scratch only through
  `q` queries and reads, `r` of them reads. A read (`DBLayout.readStep`) is the read gate, a
  measurement of the scratch with outcome `v`, the reset `xorConstGate v` of the scratch, then the
  continuation at `v`. Between reads the scratch is `0` (`DBLocal.scrZero_placedKraus`).
* **The headline** (`DBLocal.almostCommuting`): a `DBLocal` program is
  `AlmostCommuting (L.firstHitMeas Ref t) (8 √(2 / 2ⁿ)) q`. A read costs `1`: its gate is
  costly, its measurement and its reset commute with `M_t`. With
  `AlmostCommuting.abs_massFirst_sub_massLast_le`, measuring first and measuring last differ by at
  most `8 q √(2 / 2ⁿ) ‖φ‖²` (`DBLocal.abs_massFirst_sub_massLast_le`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout`: the wires of the database and of the
  read scratch, with `DBLayout.dbWires`, `DBLayout.OwnsNot`, `DBLayout.QueryWires`,
  `DBLayout.queryEmb` and `DBLayout.readEmb`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.gateSplit`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.split`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.readSplit`: the splittings of the register.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.diagOp`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.KeepsDB`: diagonal operators on the
  database wires, and operators that never change them.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.firstHitMeas`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.colProj`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.sparseProj`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.CSparse`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.valueIs`: the transported operators.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.xorConstGate`: the reset `|s⟩ ↦ |s ⊕ v⟩`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.readStep`: a classical read.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLocal`: the program predicate.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.sum_norm_sq_commutator_kronecker_one_submatrix_le`:
  a sum-of-squares commutator bound survives `⊗ₖ 1` and reindexing.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.placedGate_eq_submatrix`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.placedGate_readEmb`: the placed gates.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.diagOp_eq_submatrix`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.exists_placedGate_eq_kronecker_one`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.KeepsDB.commute_diagOp`: the splitting.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.isProjectiveMeas_firstHitMeas`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.firstHitMeas_eq_split`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.colProj_eq`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.sparseProj_eq`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.cSparse_iff_denseCSparse`: the relation
  with `DenseLayout`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.sum_norm_sq_commutator_query_le`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.sum_norm_sq_commutator_read_le`: the costly
  bounds.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLocal.scrZero_placedKraus`: the scratch is `0`
  between reads.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLocal.almostCommuting`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLocal.abs_massFirst_sub_massLast_le`: the
  headline.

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
open scoped Kronecker

/-! ### Reindexing and tensoring a commutator bound -/

section Generic

variable {ι κ ρ : Type}

/-- **The outcome projectors of a function form a projective measurement.** -/
theorem isProjectiveMeas_outcomeProjection [Fintype ι] [DecidableEq ι] {Ξ : Type} [Fintype Ξ]
    [DecidableEq Ξ] (f : ι → Ξ) :
    IsProjectiveMeas (outcomeProjection f) where
  isHermitian ξ := outcomeProjection_conjTranspose f ξ
  mul_self ξ := outcomeProjection_mul_self f ξ
  mul_of_ne ξ ξ' hξ := by
    rw [outcomeProjection_eq_diagonal, outcomeProjection_eq_diagonal, diagonal_mul_diagonal,
      ← diagonal_zero]
    congr 1
    funext i
    by_cases hi : f i = ξ
    · rw [ite_eq_left hi, ite_eq_right fun h => hξ (hi.symm.trans h), mul_zero]
    · rw [ite_eq_right hi, zero_mul]
  sum_eq_one := sum_outcomeProjection f

/-- Two families of outcome projectors commute. -/
theorem commute_outcomeProjection [Fintype ι] [DecidableEq ι] {A B : Type} [DecidableEq A]
    [DecidableEq B] (f : ι → A)
    (g : ι → B) (a : A) (b : B) : Commute (outcomeProjection f a) (outcomeProjection g b) := by
  rw [outcomeProjection_eq_diagonal, outcomeProjection_eq_diagonal]
  change _ * _ = _ * _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  ring

/-- A diagonal operator on the first factor, reindexed. -/
theorem diagonal_kronecker_one_submatrix [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]
    (p : κ → ℂ) (e : ι ≃ κ × ρ) :
    (diagonal p ⊗ₖ (1 : Matrix ρ ρ ℂ)).submatrix e e = diagonal fun i => p (e i).1 := by
  rw [← diagonal_one, diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
  congr 1
  funext i
  simp

/-- A diagonal operator on the second factor, reindexed. -/
theorem one_kronecker_diagonal_submatrix [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]
    (p : ρ → ℂ) (e : ι ≃ κ × ρ) :
    ((1 : Matrix κ κ ℂ) ⊗ₖ diagonal p).submatrix e e = diagonal fun i => p (e i).2 := by
  rw [← diagonal_one, diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
  congr 1
  funext i
  simp

/-- A matrix whose entries, read through `e`, are those of `G ⊗ₖ 1`, is `G ⊗ₖ 1` reindexed. -/
theorem eq_kronecker_one_submatrix [DecidableEq ρ] {B : Matrix ι ι ℂ} (e : ι ≃ κ × ρ)
    (G : Matrix κ κ ℂ)
    (h : ∀ u u' : κ × ρ, B (e.symm u) (e.symm u') = G u.1 u'.1 * (1 : Matrix ρ ρ ℂ) u.2 u'.2) :
    B = (G ⊗ₖ (1 : Matrix ρ ρ ℂ)).submatrix e e := by
  ext i j
  have := h (e i) (e j)
  rw [e.symm_apply_apply, e.symm_apply_apply] at this
  rw [this, submatrix_apply, kronecker_apply]

private theorem sub_kronecker_one [DecidableEq ρ] (A B : Matrix κ κ ℂ) :
    (A - B) ⊗ₖ (1 : Matrix ρ ρ ℂ) = A ⊗ₖ 1 - B ⊗ₖ 1 := by
  ext ⟨k, r⟩ ⟨k', r'⟩
  simp [sub_mul]

private theorem commutator_kronecker_one_submatrix [Fintype ι] [Fintype κ] [Finite ρ]
    [DecidableEq ρ] (e : ι ≃ κ × ρ) (G P : Matrix κ κ ℂ) :
    (G ⊗ₖ (1 : Matrix ρ ρ ℂ)).submatrix e e * (P ⊗ₖ (1 : Matrix ρ ρ ℂ)).submatrix e e -
      (P ⊗ₖ (1 : Matrix ρ ρ ℂ)).submatrix e e * (G ⊗ₖ (1 : Matrix ρ ρ ℂ)).submatrix e e =
    ((G * P - P * G) ⊗ₖ (1 : Matrix ρ ρ ℂ)).submatrix e e := by
  have := Fintype.ofFinite ρ
  rw [submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, sub_kronecker_one]
  rfl

/-- The squared norm of `(A ⊗ₖ 1) ψ` is the sum over the second factor of those of `A` on the
slices of `ψ`. -/
private theorem norm_sq_kronecker_one_toEuclideanLin [Fintype κ] [DecidableEq κ] [Fintype ρ]
    [DecidableEq ρ] (A : Matrix κ κ ℂ) (ψ : EuclideanSpace ℂ (κ × ρ)) :
    ‖(A ⊗ₖ (1 : Matrix ρ ρ ℂ)).toEuclideanLin ψ‖ ^ 2 =
      ∑ r, ‖A.toEuclideanLin (WithLp.toLp 2 fun k => ψ.ofLp (k, r))‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, Fintype.sum_prod_type,
    Matrix.kronecker_one_mulVec_apply]
  exact Finset.sum_comm

private theorem norm_sq_eq_sum_slice' [Fintype κ] [Fintype ρ] (ψ : EuclideanSpace ℂ (κ × ρ)) :
    ‖ψ‖ ^ 2 = ∑ r, ‖(WithLp.toLp 2 fun k => ψ.ofLp (k, r) : EuclideanSpace ℂ κ)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **A sum-of-squares commutator bound survives `⊗ₖ 1` and reindexing.** If
`∑ ξ, ‖[G, P ξ] ψ‖² ≤ c² ‖ψ‖²` for every `ψ` on `κ`, then the same holds on `ι` for `G ⊗ₖ 1` and
`P ξ ⊗ₖ 1`, reindexed along `e : ι ≃ κ × ρ`. -/
theorem sum_norm_sq_commutator_kronecker_one_submatrix_le [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Finite ρ] [DecidableEq ρ] {Ξ : Type} [Fintype Ξ] (e : ι ≃ κ × ρ)
    (G : Matrix κ κ ℂ) (P : Ξ → Matrix κ κ ℂ) {c : ℝ}
    (h : ∀ ψ : EuclideanSpace ℂ κ,
      ∑ ξ, ‖(G * P ξ - P ξ * G).toEuclideanLin ψ‖ ^ 2 ≤ c ^ 2 * ‖ψ‖ ^ 2)
    (φ : EuclideanSpace ℂ ι) :
    ∑ ξ, ‖((G ⊗ₖ (1 : Matrix ρ ρ ℂ)).submatrix e e * (P ξ ⊗ₖ (1 : Matrix ρ ρ ℂ)).submatrix e e -
      (P ξ ⊗ₖ (1 : Matrix ρ ρ ℂ)).submatrix e e *
        (G ⊗ₖ (1 : Matrix ρ ρ ℂ)).submatrix e e).toEuclideanLin φ‖ ^ 2 ≤
      c ^ 2 * ‖φ‖ ^ 2 := by
  have := Fintype.ofFinite ρ
  simp only [commutator_kronecker_one_submatrix, norm_submatrix_toEuclideanLin,
    norm_sq_kronecker_one_toEuclideanLin]
  rw [Finset.sum_comm, ← norm_toLp_comp_symm e φ,
    norm_sq_eq_sum_slice' (WithLp.toLp 2 (φ.ofLp ∘ e.symm)), Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => h _

end Generic

/-! ### Splitting the wires of a register -/

section WireSplit

variable {I : Type} [Fintype I] {N : ℕ}

/-- Splitting a bit string of `N` wires into its restriction to the wires `E` and its values on
the other wires. -/
noncomputable def wireSplit (E : I ↪ Fin N) :
    (Fin N → Bool) ≃ (I → Bool) × ({j // ¬∃ i, E i = j} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (fun j => ∃ i, E i = j) fun _ => Bool).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective E E.injective).symm (Equiv.refl _))
      (Equiv.refl _))

@[simp] theorem wireSplit_apply (E : I ↪ Fin N) (z : Fin N → Bool) :
    wireSplit E z = (z ∘ E, fun j => z j.val) :=
  rfl

end WireSplit

/-! ### Gates on a closed program's register -/

section GateSplit

variable {V : Type} [Wires V] (Ref : Type)

/-- The register of a closed program, split into the `k` wires `w`, the other wires and the
reference, as `place` splits it. -/
noncomputable def gateSplit {k : ℕ} (w : Fin k ↪ V) :
    ClosedDev V Ref ≃ (Fin k → Bool) ×
      (({j // ¬∃ i, (w.trans (Wires.equiv (W := V)).toEmbedding) i = j} → Bool) × Ref) :=
  ((splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding)).prodCongr (Equiv.refl Ref)).trans
    (Equiv.prodAssoc _ _ _)

theorem gateSplit_apply {k : ℕ} (w : Fin k ↪ V) (z : ClosedDev V Ref) :
    gateSplit Ref w z = (z.1 ∘ (w.trans (Wires.equiv (W := V)).toEmbedding),
      (fun j => z.1 j.val), z.2) :=
  rfl

/-- **A placed gate is the gate tensored with the identity**, under `gateSplit`. -/
theorem placedGate_eq_submatrix [DecidableEq Ref] {k : ℕ} (w : Fin k ↪ V) (U : Gate k) :
    placedGate Ref w U = ((U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) ⊗ₖ
      (1 : Matrix (({j // ¬∃ i, (w.trans (Wires.equiv (W := V)).toEmbedding) i = j} → Bool) × Ref)
        _ ℂ)).submatrix (gateSplit Ref w) (gateSplit Ref w) := by
  ext ⟨z, r⟩ ⟨z', r'⟩
  have hp : (place (w.trans (Wires.equiv (W := V)).toEmbedding) U : Matrix _ _ ℂ) =
      ((U : Matrix _ _ ℂ) ⊗ₖ 1).submatrix (splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding))
        (splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding)) := rfl
  rw [placedGate, kronecker_apply, hp, submatrix_apply, submatrix_apply, gateSplit_apply,
    gateSplit_apply, kroneckerMap_apply, kroneckerMap_apply, splitEquiv_apply_fst,
    splitEquiv_apply_fst, splitEquiv_apply_snd, splitEquiv_apply_snd]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

end GateSplit

/-! ### The layout -/

/-- Register `x` decodes to `some t`, junk read as `⊥`: the hit predicate of the first-hit
measurement of the target value `t`. -/
def valueHit {X : Type} {n : ℕ} (t : Fin n → Bool) (x : X) (y : DenseWires X n) : Prop :=
  regDec (y x) = some t

instance {X : Type} {n : ℕ} (t : Fin n → Bool) (x : X) (y : DenseWires X n) :
    Decidable (valueHit t x y) :=
  inferInstanceAs (Decidable (regDec (y x) = some t))

namespace DBLayout

variable {V : Type} [Wires V] {X : Type} {n : ℕ} (L : DBLayout V X n) [Fintype X]

/-! #### The splittings -/

/-- The wires off the database. -/
abbrev OffDB : Type :=
  {j : Fin (Wires.card V) // ¬∃ p, L.dbPos p = j}

/-- The positions of the scratch and the database wires. -/
def sdPos : Fin n ⊕ X × Fin (n + 1) ↪ Fin (Wires.card V) :=
  ⟨Sum.elim L.scrPos L.dbPos, by
    rintro (i | p) (j | p') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, scrPos_apply, dbPos_apply] at h
    · exact congrArg Sum.inl (L.scr.injective ((Wires.equiv (W := V)).injective h))
    · exact absurd ((Wires.equiv (W := V)).injective h).symm (L.db_ne_scr p' i)
    · exact absurd ((Wires.equiv (W := V)).injective h) (L.db_ne_scr p j)
    · exact congrArg Sum.inr (L.db.injective ((Wires.equiv (W := V)).injective h))⟩

/-- The wires off the scratch and the database. -/
abbrev OffSD : Type :=
  {j : Fin (Wires.card V) // ¬∃ s, L.sdPos s = j}

omit [Fintype X] in
/-- Off the scratch wires, two basis states agree iff they agree on the database wires and off the
scratch and the database. -/
theorem agree_off_scr_iff (z z' : Fin (Wires.card V) → Bool) :
    (∀ j, (¬∃ i, (L.scr.trans (Wires.equiv (W := V)).toEmbedding) i = j) → z j = z' j) ↔
      L.dbWires z = L.dbWires z' ∧ (fun j : L.OffSD => z j.val) = fun j => z' j.val := by
  constructor
  · intro h
    refine ⟨funext fun x => funext fun i => h _ ?_, funext fun j => h _ ?_⟩
    · rintro ⟨k, hk⟩
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, dbPos_apply] at hk
      exact L.db_ne_scr (x, i) k ((Wires.equiv (W := V)).injective hk).symm
    · rintro ⟨k, hk⟩
      exact j.property ⟨Sum.inl k, hk⟩
  · rintro ⟨hdb, hoff⟩ j hj
    by_cases hs : ∃ s, L.sdPos s = j
    · obtain ⟨s, rfl⟩ := hs
      rcases s with k | p
      · exact absurd ⟨k, rfl⟩ hj
      · exact congrFun (congrFun hdb p.1) p.2
    · exact congrFun hoff ⟨j, hs⟩

variable (Ref : Type)

/-- **The splitting of the register at the database**: the wires off the database with the
reference, and the database wires. -/
noncomputable def split : ClosedDev V Ref ≃ ((L.OffDB → Bool) × Ref) × DenseWires X n :=
  ((wireSplit L.dbPos).prodCongr (Equiv.refl Ref)).trans <|
    (Equiv.prodAssoc _ _ _).trans <| (Equiv.prodComm _ _).trans <|
      (Equiv.refl _).prodCongr (Equiv.curry _ _ _)

theorem split_apply (z : ClosedDev V Ref) :
    L.split Ref z = (((fun j => z.1 j.val), z.2), L.dbWires z.1) :=
  rfl

/-- The splitting at the database, with an empty control, as `DenseLayout`'s collision and
sparsity projectors expect. -/
noncomputable def splitU : ClosedDev V Ref ≃ Unit × (((L.OffDB → Bool) × Ref) × DenseWires X n) :=
  (L.split Ref).trans (Equiv.punitProd _).symm

theorem splitU_apply (z : ClosedDev V Ref) :
    L.splitU Ref z = ((), ((fun j => z.1 j.val), z.2), L.dbWires z.1) :=
  rfl

/-- **The splitting of the register for a read**: the scratch and the database wires, then the
other wires with the reference. -/
noncomputable def readSplit :
    ClosedDev V Ref ≃ ((Fin n → Bool) × DenseWires X n) × ((L.OffSD → Bool) × Ref) :=
  ((wireSplit L.sdPos).prodCongr (Equiv.refl Ref)).trans <|
    (Equiv.prodAssoc _ _ _).trans <|
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        ((Equiv.refl _).prodCongr (Equiv.curry _ _ _))).prodCongr (Equiv.refl _)

theorem readSplit_apply (z : ClosedDev V Ref) :
    L.readSplit Ref z = ((L.scrBits z.1, L.dbWires z.1), ((fun j => z.1 j.val), z.2)) :=
  rfl

omit [Fintype X] in
/-- Outside the read gate's wires, two basis states agree iff they agree on the other registers and
off the scratch and the database. -/
theorem agree_off_readEmb_iff (x : X) (z z' : Fin (Wires.card V) → Bool) :
    (∀ j, (¬∃ i, ((L.readEmb x).trans (Wires.equiv (W := V)).toEmbedding) i = j) → z j = z' j) ↔
      (∀ y, y ≠ x → L.dbWires z y = L.dbWires z' y) ∧
        (fun j : L.OffSD => z j.val) = fun j => z' j.val := by
  constructor
  · intro hA
    refine ⟨fun y hy => funext fun i => hA _ ?_, funext fun j => hA _ ?_⟩
    · rintro ⟨k, hk⟩
      induction k using Fin.addCases with
      | left k =>
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, readEmb,
          appendEmb_castAdd, dbPos_apply] at hk
        exact L.db_ne_scr (y, i) k ((Wires.equiv (W := V)).injective hk).symm
      | right k =>
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, readEmb,
          appendEmb_natAdd, dbPos_apply] at hk
        exact hy (Prod.ext_iff.1 (L.db.injective ((Wires.equiv (W := V)).injective hk))).1.symm
    · rintro ⟨k, hk⟩
      refine j.property ?_
      induction k using Fin.addCases with
      | left k =>
        refine ⟨Sum.inl k, ?_⟩
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, readEmb,
          appendEmb_castAdd] at hk
        exact hk
      | right k =>
        refine ⟨Sum.inr (x, k), ?_⟩
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, readEmb,
          appendEmb_natAdd] at hk
        exact hk
  · rintro ⟨hdb, hoff⟩ j hj
    by_cases hs : ∃ s, L.sdPos s = j
    · obtain ⟨s, rfl⟩ := hs
      rcases s with k | ⟨y, i⟩
      · exact absurd ⟨Fin.castAdd (n + 1) k, by
          simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, readEmb,
            appendEmb_castAdd]
          rfl⟩ hj
      · by_cases hy : y = x
        · subst hy
          exact absurd ⟨Fin.natAdd n i, by
            simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, readEmb,
              appendEmb_natAdd]
            rfl⟩ hj
        · exact congrFun (hdb y hy) i
    · exact congrFun hoff ⟨j, hs⟩

/-! #### Inverting the splitting -/

/-- The wires outside the database in the coordinates of `L.split Ref`. -/
abbrev offBits (u : ((L.OffDB → Bool) × Ref) × DenseWires X n) : L.OffDB → Bool := u.1.1

/-- The reference in the coordinates of `L.split Ref`. -/
abbrev splitRef (u : ((L.OffDB → Bool) × Ref) × DenseWires X n) : Ref := u.1.2

theorem dbWires_split_symm (u : ((L.OffDB → Bool) × Ref) × DenseWires X n) :
    L.dbWires ((L.split Ref).symm u).1 = u.2 := by
  conv_rhs => rw [← (L.split Ref).apply_symm_apply u]
  rfl

theorem split_symm_apply_off (u : ((L.OffDB → Bool) × Ref) × DenseWires X n) (j : L.OffDB) :
    ((L.split Ref).symm u).1 j.val = L.offBits Ref u j := by
  conv_rhs => rw [← (L.split Ref).apply_symm_apply u]
  rfl

theorem split_symm_snd (u : ((L.OffDB → Bool) × Ref) × DenseWires X n) :
    ((L.split Ref).symm u).2 = L.splitRef Ref u := by
  conv_rhs => rw [← (L.split Ref).apply_symm_apply u]
  rfl

/-- Off a set `S` of wires that misses the database, two inverted splittings agree iff their
database wires agree and their other wires agree off `S`. -/
theorem agree_split_symm_iff {S : Fin (Wires.card V) → Prop} (hS : ∀ p, ¬S (L.dbPos p))
    (u u' : ((L.OffDB → Bool) × Ref) × DenseWires X n) :
    (∀ j, ¬S j → ((L.split Ref).symm u).1 j = ((L.split Ref).symm u').1 j) ↔
      u.2 = u'.2 ∧ ∀ j : L.OffDB, ¬S j.val → L.offBits Ref u j = L.offBits Ref u' j := by
  constructor
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · rw [← L.dbWires_split_symm Ref u, ← L.dbWires_split_symm Ref u']
      funext x i
      exact h _ (hS (x, i))
    · rw [← L.split_symm_apply_off Ref u j, ← L.split_symm_apply_off Ref u' j]
      exact h _ hj
  · rintro ⟨h2, h1⟩ j hj
    by_cases hd : ∃ p, L.dbPos p = j
    · obtain ⟨p, rfl⟩ := hd
      exact congrFun (congrFun ((L.dbWires_split_symm Ref u).trans
        (h2.trans (L.dbWires_split_symm Ref u').symm)) p.1) p.2
    · have := h1 ⟨j, hd⟩ hj
      rwa [← L.split_symm_apply_off Ref u, ← L.split_symm_apply_off Ref u'] at this

theorem split_symm_fst_eq_iff (u u' : ((L.OffDB → Bool) × Ref) × DenseWires X n) :
    ((L.split Ref).symm u).1 = ((L.split Ref).symm u').1 ↔
      u.2 = u'.2 ∧ L.offBits Ref u = L.offBits Ref u' := by
  have h := L.agree_split_symm_iff Ref (S := fun _ => False) (fun _ h => h) u u'
  constructor
  · intro he
    have h' := h.1 fun j _ => congrFun he j
    exact ⟨h'.1, funext fun j => h'.2 j not_false⟩
  · rintro ⟨h2, h1⟩
    funext j
    exact h.2 ⟨h2, fun j _ => congrFun h1 j⟩ j not_false

/-- On wires that miss the database, an inverted splitting reads the wires off the database. -/
theorem split_symm_comp {k : ℕ} {A : Fin k ↪ Fin (Wires.card V)} (hA : ∀ i p, A i ≠ L.dbPos p)
    (u : ((L.OffDB → Bool) × Ref) × DenseWires X n) :
    ((L.split Ref).symm u).1 ∘ A = fun i => L.offBits Ref u ⟨A i, fun ⟨p, hp⟩ => hA i p hp.symm⟩ :=
  funext fun i => L.split_symm_apply_off Ref u ⟨A i, _⟩

/-- The entries of a unitary placed on wires that miss the database, read through the inverted
splitting. -/
theorem place_split_symm {k : ℕ} {A : Fin k ↪ Fin (Wires.card V)} (hA : ∀ i p, A i ≠ L.dbPos p)
    (U : Gate k) (u u' : ((L.OffDB → Bool) × Ref) × DenseWires X n) :
    (place A U : Matrix _ _ ℂ) ((L.split Ref).symm u).1 ((L.split Ref).symm u').1 =
      if u.2 = u'.2 ∧ ∀ j : L.OffDB, (¬∃ i, A i = j.val) →
          L.offBits Ref u j = L.offBits Ref u' j then
        (U : Matrix _ _ ℂ) (fun i => L.offBits Ref u ⟨A i, fun ⟨p, hp⟩ => hA i p hp.symm⟩)
          (fun i => L.offBits Ref u' ⟨A i, fun ⟨p, hp⟩ => hA i p hp.symm⟩) else 0 := by
  rw [place_apply, L.split_symm_comp Ref hA, L.split_symm_comp Ref hA]
  exact if_congr (L.agree_split_symm_iff Ref (S := fun j => ∃ i, A i = j)
    (fun p ⟨i, hi⟩ => hA i p hi) u u') rfl rfl

/-! #### Diagonal operators on the database wires -/

variable [DecidableEq Ref]

/-- **A diagonal operator that reads only the database wires**. -/
def diagOp (d : DenseWires X n → ℂ) : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  diagonal fun z => d (L.dbWires z.1)

/-- **A diagonal operator on the database wires is `1 ⊗ₖ D`** under the splitting. -/
theorem diagOp_eq_submatrix (d : DenseWires X n → ℂ) :
    L.diagOp Ref d = ((1 : Matrix ((L.OffDB → Bool) × Ref) ((L.OffDB → Bool) × Ref) ℂ) ⊗ₖ
      diagonal d).submatrix (L.split Ref) (L.split Ref) := by
  rw [one_kronecker_diagonal_submatrix]
  rfl

/-- An operator that **never changes the database wires**: its entries vanish between basis states
with different database wires. -/
def KeepsDB (A : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ) : Prop :=
  ∀ z z', A z z' ≠ 0 → L.dbWires z.1 = L.dbWires z'.1

omit [Fintype X] in
variable {L Ref} in
/-- An operator that keeps the database wires commutes with every diagonal operator on them. -/
theorem KeepsDB.commute_diagOp [Fintype Ref] {A : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    (hA : L.KeepsDB Ref A) (d : DenseWires X n → ℂ) : Commute A (L.diagOp Ref d) :=
  mul_diagonal_eq_diagonal_mul_of_apply_ne_zero fun z z' h => congrArg d (hA z z' h)

omit [Fintype X] in
/-- **A gate on wires that miss the database keeps the database wires.** -/
theorem keepsDB_placedGate {k : ℕ} {w : Fin k ↪ V} (hw : L.MissesDB w) (U : Gate k) :
    L.KeepsDB Ref (placedGate Ref w U) := by
  rintro ⟨z, r⟩ ⟨z', r'⟩ h
  rw [placedGate, kronecker_apply, place_apply] at h
  by_cases hc : ∀ j, (¬∃ i, (w.trans (Wires.equiv (W := V)).toEmbedding) i = j) → z j = z' j
  · funext x i
    refine hc _ ?_
    rintro ⟨i', hi'⟩
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, dbPos_apply] at hi'
    exact hw i' (x, i) ((Wires.equiv (W := V)).injective hi')
  · rw [ite_eq_right hc, zero_mul] at h
    exact absurd rfl h

omit [Fintype X] in
/-- A measurement outcome keeps the database wires. -/
theorem keepsDB_placedOutcome {k : ℕ} (w : Fin k ↪ V) (v : Fin k → Bool) :
    L.KeepsDB Ref (placedOutcome Ref w v) := by
  rintro ⟨z, r⟩ ⟨z', r'⟩ h
  rw [placedOutcome, kronecker_apply, outcomeProjection_eq_diagonal] at h
  by_cases hzz : z = z'
  · subst hzz
    rfl
  · rw [diagonal_apply_ne _ hzz, zero_mul] at h
    exact absurd rfl h

/-- **A gate on wires that miss the database is `G ⊗ₖ 1`** under the splitting. -/
theorem exists_placedGate_eq_kronecker_one {k : ℕ} {w : Fin k ↪ V} (hw : L.MissesDB w)
    (U : Gate k) : ∃ G : Matrix ((L.OffDB → Bool) × Ref) ((L.OffDB → Bool) × Ref) ℂ,
      placedGate Ref w U = (G ⊗ₖ (1 : Matrix (DenseWires X n) (DenseWires X n) ℂ)).submatrix
        (L.split Ref) (L.split Ref) := by
  have hA : ∀ i p, (w.trans (Wires.equiv (W := V)).toEmbedding) i ≠ L.dbPos p := fun i p h =>
    hw i p ((Wires.equiv (W := V)).injective (by
      simpa only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, dbPos_apply] using h))
  refine ⟨fun o o' => placedGate Ref w U ((L.split Ref).symm (o, fun _ _ => false))
    ((L.split Ref).symm (o', fun _ _ => false)), eq_kronecker_one_submatrix _ _ fun u u' => ?_⟩
  simp only [placedGate, kroneckerMap_apply, L.place_split_symm Ref hA, Matrix.one_apply,
    L.split_symm_snd Ref]
  by_cases h2 : u.2 = u'.2 <;> simp [h2]

/-- A measurement outcome on wires that miss the database is `G ⊗ₖ 1` under the splitting. -/
theorem exists_placedOutcome_eq_kronecker_one {k : ℕ} {w : Fin k ↪ V} (hw : L.MissesDB w)
    (v : Fin k → Bool) : ∃ G : Matrix ((L.OffDB → Bool) × Ref) ((L.OffDB → Bool) × Ref) ℂ,
      placedOutcome Ref w v = (G ⊗ₖ (1 : Matrix (DenseWires X n) (DenseWires X n) ℂ)).submatrix
        (L.split Ref) (L.split Ref) := by
  have hA : ∀ i p, (w.trans (Wires.equiv (W := V)).toEmbedding) i ≠ L.dbPos p := fun i p h =>
    hw i p ((Wires.equiv (W := V)).injective (by
      simpa only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, dbPos_apply] using h))
  refine ⟨fun o o' => placedOutcome Ref w v ((L.split Ref).symm (o, fun _ _ => false))
    ((L.split Ref).symm (o', fun _ _ => false)), eq_kronecker_one_submatrix _ _ fun u u' => ?_⟩
  simp only [placedOutcome, kroneckerMap_apply, outcomeProjection_eq_diagonal, diagonal_apply,
    L.split_symm_fst_eq_iff Ref, L.split_symm_comp Ref hA, Matrix.one_apply, L.split_symm_snd Ref]
  by_cases h2 : u.2 = u'.2 <;> simp [h2]

/-! #### The transported operators -/

variable [Fintype Ref] [LinearOrder X]

/-- **The first-hit measurement** of the target value `t` on the database wires, junk read as `⊥`:
the outcome `some x` for the least `x` whose register decodes to `some t`, and `none` if there is
none. This is DFMS's `M_t` for `f(x, y) = y`, so `Γ = Γ' = 1`. -/
noncomputable def firstHitMeas (t : Fin n → Bool) :
    Option X → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  outcomeProjection fun z : ClosedDev V Ref => firstHit (valueHit t) (L.dbWires z.1)

theorem isProjectiveMeas_firstHitMeas (t : Fin n → Bool) :
    IsProjectiveMeas (L.firstHitMeas Ref t) :=
  isProjectiveMeas_outcomeProjection _

theorem firstHitMeas_eq_diagOp (t : Fin n → Bool) (ξ : Option X) :
    L.firstHitMeas Ref t ξ = L.diagOp Ref fun y => if firstHit (valueHit t) y = ξ then 1 else 0 :=
  outcomeProjection_eq_diagonal _ _

/-- **The first-hit measurement is `DenseLayout`'s**, `outcomeProj (denseDbHit …)`, under the
splitting at the database. -/
theorem firstHitMeas_eq_split (t : Fin n → Bool) (ξ : Option X) :
    L.firstHitMeas Ref t ξ =
      (outcomeProj (denseDbHit (D := (L.OffDB → Bool) × Ref) fun _ : X => {t}) ξ).submatrix
        (L.split Ref) (L.split Ref) := by
  rw [firstHitMeas_eq_diagOp, outcomeProj_eq, submatrix_diagonal_equiv, diagOp]
  congr 1
  funext z
  refine if_congr ?_ rfl rfl
  have hb : ∀ x, denseDbHit (D := (L.OffDB → Bool) × Ref) (fun _ : X => ({t} : Finset _)) x
      (L.split Ref z) ↔ valueHit t x (L.dbWires z.1) := fun x => by
    simp [denseDbHit, valueHit, split_apply]
  rw [firstHit_eq_of_iff hb]

/-- Under the read splitting, the first-hit measurement is `DenseLayout`'s on the scratch and the
database wires, tensored with the identity. -/
theorem firstHitMeas_eq_readSplit (t : Fin n → Bool) (ξ : Option X) :
    L.firstHitMeas Ref t ξ =
      (outcomeProj (denseDbHit (D := Fin n → Bool) fun _ : X => {t}) ξ ⊗ₖ
        (1 : Matrix ((L.OffSD → Bool) × Ref) ((L.OffSD → Bool) × Ref) ℂ)).submatrix
        (L.readSplit Ref) (L.readSplit Ref) := by
  rw [outcomeProj_eq, diagonal_kronecker_one_submatrix, firstHitMeas_eq_diagOp, diagOp]
  congr 1
  funext z
  refine if_congr ?_ rfl rfl
  have hb : ∀ x, denseDbHit (D := Fin n → Bool) (fun _ : X => ({t} : Finset _)) x
      (L.readSplit Ref z).1 ↔ valueHit t x (L.dbWires z.1) := fun x => by
    simp [denseDbHit, valueHit, readSplit_apply]
  rw [firstHit_eq_of_iff hb]

/-- Under `gateSplit` of the query gate's wires, the first-hit measurement is the one of
`sum_norm_sq_commutator_queryGate_le` on the gate's wires, tensored with the identity. -/
theorem firstHitMeas_eq_query {a : ℕ} (aw : Fin a ↪ V) (ow : Fin n ↪ V) (h : L.QueryWires aw ow)
    (t : Fin n → Bool) (ξ : Option X) :
    L.firstHitMeas Ref t ξ =
      ((outcomeProj (denseQueryHit (Ctrl := Fin a → Bool) (D := (Fin n → Bool) × Unit)
          fun _ : X => {t}) ξ).submatrix (queryWiresEquiv X a n) (queryWiresEquiv X a n) ⊗ₖ
        (1 : Matrix _ _ ℂ)).submatrix (gateSplit Ref (L.queryEmb aw ow h))
          (gateSplit Ref (L.queryEmb aw ow h)) := by
  rw [outcomeProj_eq, submatrix_diagonal_equiv, diagonal_kronecker_one_submatrix,
    firstHitMeas_eq_diagOp, diagOp]
  congr 1
  funext z
  refine if_congr ?_ rfl rfl
  have hb : ∀ x, denseQueryHit (Ctrl := Fin a → Bool) (D := (Fin n → Bool) × Unit)
      (fun _ : X => ({t} : Finset _)) x
      (queryWiresEquiv X a n (gateSplit Ref (L.queryEmb aw ow h) z).1) ↔
        valueHit t x (L.dbWires z.1) := fun x => by
    simp only [denseQueryHit, gateSplit_apply, L.queryWiresEquiv_comp_queryEmb aw ow h z.1,
      Finset.mem_singleton, exists_eq_left, valueHit]
  rw [firstHit_eq_of_iff hb]

/-- The projector onto "register `x` decodes to `some v`", junk read as `⊥`. -/
def valueIs (x : X) (v : Fin n → Bool) : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  L.diagOp Ref fun y => if regDec (y x) = some v then 1 else 0

omit [Fintype Ref] [LinearOrder X] in
theorem valueIs_eq_submatrix (x : X) (v : Fin n → Bool) :
    L.valueIs Ref x v = ((1 : Matrix ((L.OffDB → Bool) × Ref) ((L.OffDB → Bool) × Ref) ℂ) ⊗ₖ
      diagonal fun y : DenseWires X n => if regDec (y x) = some v then 1 else 0).submatrix
        (L.split Ref) (L.split Ref) :=
  L.diagOp_eq_submatrix Ref _

omit [Fintype X] [Fintype Ref] [LinearOrder X] in
theorem isHermitian_valueIs (x : X) (v : Fin n → Bool) : (L.valueIs Ref x v).IsHermitian := by
  rw [valueIs, diagOp, IsHermitian, diagonal_conjTranspose]
  congr 1
  funext z
  split_ifs <;> simp_all

omit [Fintype X] [LinearOrder X] in
theorem valueIs_mul_self (x : X) (v : Fin n → Bool) :
    L.valueIs Ref x v * L.valueIs Ref x v = L.valueIs Ref x v := by
  rw [valueIs, diagOp, diagonal_mul_diagonal]
  congr 1
  funext z
  split_ifs <;> simp

/-- The collision projector on the database wires, junk read as `⊥`. -/
def colProj {T : Type} [DecidableEq T] (dig : X → (Fin n → Bool) → T) :
    Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  L.diagOp Ref fun y => if HasCollision dig (dbDec y) then 1 else 0

omit [Fintype Ref] in
/-- The collision projector is `DenseLayout`'s `denseColProj`, under the splitting. -/
theorem colProj_eq {T : Type} [DecidableEq T] (dig : X → (Fin n → Bool) → T) :
    L.colProj Ref dig = (denseColProj (Ctrl := Unit) (D := (L.OffDB → Bool) × Ref) dig).submatrix
      (L.splitU Ref) (L.splitU Ref) := by
  -- Instance search does not find this product instance on its own, so it is given by hand.
  let : DecidableEq (Unit × ((L.OffDB → Bool) × Ref) × DenseWires X n) := instDecidableEqProd
  rw [denseColProj, submatrix_diagonal_equiv]
  rfl

/-- The projector onto the vectors whose decoded database has at most `k` non-empty registers. -/
def sparseProj (k : ℕ) : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  L.diagOp Ref fun y => if dbSize (dbDec y) ≤ k then 1 else 0

omit [Fintype Ref] [LinearOrder X] in
/-- The sparsity projector is `DenseLayout`'s `denseSparseProj`, under the splitting. -/
theorem sparseProj_eq (k : ℕ) :
    L.sparseProj Ref k = (denseSparseProj (Ctrl := Unit) (D := (L.OffDB → Bool) × Ref) k).submatrix
      (L.splitU Ref) (L.splitU Ref) := by
  -- Instance search does not find this product instance on its own, so it is given by hand.
  let : DecidableEq (Unit × ((L.OffDB → Bool) × Ref) × DenseWires X n) := instDecidableEqProd
  rw [denseSparseProj, submatrix_diagonal_equiv]
  rfl

/-- **`k`-sparsity** on the register: the vector vanishes where the decoded database has more than
`k` non-empty registers. -/
def CSparse (k : ℕ) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) : Prop :=
  ∀ z, k < dbSize (dbDec (L.dbWires z.1)) → φ.ofLp z = 0

omit [LinearOrder X] in
theorem cSparse_iff (k : ℕ) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    L.CSparse Ref k φ ↔ (L.sparseProj Ref k).toEuclideanLin φ = φ := by
  constructor
  · intro h
    ext z
    simp only [sparseProj, diagOp, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal]
    split_ifs with hz
    · rw [one_mul]
    · rw [h z (not_le.mp hz), mul_zero]
  · intro h z hz
    have h' := congrArg (fun v => v.ofLp z) h
    simp only [sparseProj, diagOp, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal,
      ite_eq_right (not_le.mpr hz), zero_mul] at h'
    exact h'.symm

omit [Fintype Ref] [DecidableEq Ref] [LinearOrder X] in
/-- **Sparsity is `DenseLayout`'s `DenseCSparse`**, under the splitting. -/
theorem cSparse_iff_denseCSparse (k : ℕ) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    L.CSparse Ref k φ ↔ DenseCSparse (Ctrl := Unit) (D := (L.OffDB → Bool) × Ref) k
      (WithLp.toLp 2 (φ.ofLp ∘ (L.splitU Ref).symm)) := by
  constructor
  · intro h b hb
    have hb' : L.dbWires ((L.splitU Ref).symm b).1 = b.2.2 := by
      conv_rhs => rw [← (L.splitU Ref).apply_symm_apply b]
      rfl
    exact h _ (hb' ▸ hb)
  · intro h z hz
    have := h (L.splitU Ref z) hz
    simpa using this

/-! #### The costly bounds -/

/-- **DFMS Theorem 3.1 for the placed query gate**: for every vector `φ` of the register and the
reference, `∑ ξ, ‖[G, M_t ξ] φ‖² ≤ (8 √(2 / 2ⁿ))² ‖φ‖²`. -/
theorem sum_norm_sq_commutator_query_le {a : ℕ} (aw : Fin a ↪ V) (ow : Fin n ↪ V)
    (h : L.QueryWires aw ow) (addr : (Fin a → Bool) → Option X) (t : Fin n → Bool)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ ξ, ‖(placedGate Ref (L.queryEmb aw ow h) (queryGate n addr) * L.firstHitMeas Ref t ξ -
      L.firstHitMeas Ref t ξ *
        placedGate Ref (L.queryEmb aw ow h) (queryGate n addr)).toEuclideanLin φ‖ ^ 2 ≤
      (8 * √(2 / 2 ^ n)) ^ 2 * ‖φ‖ ^ 2 := by
  rw [placedGate_eq_submatrix]
  simp only [L.firstHitMeas_eq_query Ref aw ow h t]
  exact sum_norm_sq_commutator_kronecker_one_submatrix_le _ _ _
    (sum_norm_sq_commutator_queryGate_le n addr t) φ

omit [Fintype Ref] in
/-- **The placed read gate is `denseRead n x ⊗ₖ 1`** under the read splitting. -/
theorem placedGate_readEmb (x : X) :
    placedGate Ref (L.readEmb x) (readGate n) =
      (denseRead n x ⊗ₖ (1 : Matrix ((L.OffSD → Bool) × Ref) ((L.OffSD → Bool) × Ref) ℂ)).submatrix
        (L.readSplit Ref) (L.readSplit Ref) := by
  ext ⟨z, r⟩ ⟨z', r'⟩
  rw [placedGate, kronecker_apply, place_apply, submatrix_apply, readSplit_apply, readSplit_apply,
    kronecker_apply, denseRead, atWireRegister_apply, readGate_coe, submatrix_apply,
    L.readWiresEquiv_comp_readEmb, L.readWiresEquiv_comp_readEmb]
  dsimp only
  by_cases hdb : ∀ y, y ≠ x → L.dbWires z y = L.dbWires z' y
  · by_cases hoff : (fun j : L.OffSD => z j.val) = fun j => z' j.val
    · rw [ite_eq_left ((L.agree_off_readEmb_iff x z z').2 ⟨hdb, hoff⟩), ite_eq_left hdb, hoff]
      simp [Matrix.one_apply]
    · rw [ite_eq_right fun h => hoff ((L.agree_off_readEmb_iff x z z').1 h).2]
      simp [Matrix.one_apply, hoff]
  · rw [ite_eq_right fun h => hdb ((L.agree_off_readEmb_iff x z z').1 h).1, ite_eq_right hdb]
    simp

/-- **DFMS Lemma 3.4 for the placed read gate**: for every vector `φ` of the register and the
reference, `∑ ξ, ‖[G, M_t ξ] φ‖² ≤ (8 √(2 / 2ⁿ))² ‖φ‖²`. -/
theorem sum_norm_sq_commutator_read_le (x : X) (t : Fin n → Bool)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ ξ, ‖(placedGate Ref (L.readEmb x) (readGate n) * L.firstHitMeas Ref t ξ -
      L.firstHitMeas Ref t ξ * placedGate Ref (L.readEmb x) (readGate n)).toEuclideanLin φ‖ ^ 2 ≤
      (8 * √(2 / 2 ^ n)) ^ 2 * ‖φ‖ ^ 2 := by
  have h := fun ψ => sum_norm_sq_commutator_denseRead_outcomeProj_le
    (fun _ : X => ({t} : Finset (Fin n → Bool))) x ψ
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at h
  rw [L.placedGate_readEmb]
  simp only [L.firstHitMeas_eq_readSplit Ref t]
  exact sum_norm_sq_commutator_kronecker_one_submatrix_le _ _ _ h φ

/-- A gate on wires that miss the database commutes with the first-hit measurement. -/
theorem commute_placedGate_firstHitMeas {k : ℕ} {w : Fin k ↪ V} (hw : L.MissesDB w) (U : Gate k)
    (t : Fin n → Bool) (ξ : Option X) :
    Commute (placedGate Ref w U) (L.firstHitMeas Ref t ξ) := by
  rw [firstHitMeas_eq_diagOp]
  exact (L.keepsDB_placedGate Ref hw U).commute_diagOp _

/-- A measurement outcome commutes with the first-hit measurement. -/
theorem commute_placedOutcome_firstHitMeas {k : ℕ} (w : Fin k ↪ V) (v : Fin k → Bool)
    (t : Fin n → Bool) (ξ : Option X) :
    Commute (placedOutcome Ref w v) (L.firstHitMeas Ref t ξ) := by
  rw [firstHitMeas_eq_diagOp]
  exact (L.keepsDB_placedOutcome Ref w v).commute_diagOp _

/-! #### A classical read -/

variable {α : Type}

omit [Fintype X] [LinearOrder X] in
/-- The Kraus operator of a history of a read: the read gate, the outcome `v` of the scratch
measurement, the reset, then a history of the continuation at `v`. -/
theorem placedKraus_readStep (x : X) (cont : (Fin n → Bool) → ProbOracleComp (ClosedPorts V) α)
    (h : History (L.readStep x cont)) :
    ∃ (v : Fin n → Bool) (h' : History (cont v)), placedKraus Ref (L.readStep x cont) h =
      placedKraus Ref (cont v) h' * placedGate Ref L.scr (xorConstGate v) *
        placedOutcome Ref L.scr v * placedGate Ref (L.readEmb x) (readGate n) := by
  obtain ⟨v, h'⟩ := h
  refine ⟨v, h', ?_⟩
  simp only [placedKraus, placedGate, placedOutcome, ← mul_kronecker_mul, Matrix.mul_one]
  rfl

/-! #### The scratch between reads -/

/-- **The scratch is `0`**: the vector vanishes on the basis states whose scratch wires are not
all `0`. -/
def ScrZero (φ : EuclideanSpace ℂ (ClosedDev V Ref)) : Prop :=
  ∀ z : ClosedDev V Ref, L.scrBits z.1 ≠ (fun _ => false) → φ.ofLp z = 0

omit [Fintype X] [LinearOrder X] in
/-- An operator whose entries vanish between basis states with different scratch wires keeps the
scratch at `0`. -/
theorem scrZero_toEuclideanLin {B : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    (hB : ∀ z z', B z z' ≠ 0 → L.scrBits z.1 = L.scrBits z'.1)
    {φ : EuclideanSpace ℂ (ClosedDev V Ref)} (hφ : L.ScrZero Ref φ) :
    L.ScrZero Ref (B.toEuclideanLin φ) := by
  intro z hz
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
  refine Finset.sum_eq_zero fun z' _ => ?_
  by_cases h : B z z' = 0
  · rw [h, zero_mul]
  · rw [hφ z' fun h' => hz ((hB z z' h).trans h'), mul_zero]

omit [Fintype X] [Fintype Ref] [LinearOrder X] in
/-- A gate on wires that miss the scratch never changes the scratch wires. -/
theorem scrBits_eq_of_placedGate {k : ℕ} {w : Fin k ↪ V} (hw : ∀ i j, w i ≠ L.scr j) (U : Gate k)
    (z z' : ClosedDev V Ref) (h : placedGate Ref w U z z' ≠ 0) :
    L.scrBits z.1 = L.scrBits z'.1 := by
  obtain ⟨z, r⟩ := z
  obtain ⟨z', r'⟩ := z'
  rw [placedGate, kronecker_apply, place_apply] at h
  by_cases hc : ∀ j, (¬∃ i, (w.trans (Wires.equiv (W := V)).toEmbedding) i = j) → z j = z' j
  · funext i
    refine hc _ ?_
    rintro ⟨i', hi'⟩
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, scrPos_apply] at hi'
    exact hw i' i ((Wires.equiv (W := V)).injective hi')
  · rw [ite_eq_right hc, zero_mul] at h
    exact absurd rfl h

omit [Fintype X] [Fintype Ref] [LinearOrder X] in
/-- A measurement outcome never changes the scratch wires. -/
theorem scrBits_eq_of_placedOutcome {k : ℕ} (w : Fin k ↪ V) (v : Fin k → Bool)
    (z z' : ClosedDev V Ref) (h : placedOutcome Ref w v z z' ≠ 0) :
    L.scrBits z.1 = L.scrBits z'.1 := by
  obtain ⟨z, r⟩ := z
  obtain ⟨z', r'⟩ := z'
  rw [placedOutcome, kronecker_apply, outcomeProjection_eq_diagonal] at h
  by_cases hzz : z = z'
  · subst hzz
    rfl
  · rw [diagonal_apply_ne _ hzz, zero_mul] at h
    exact absurd rfl h

omit [LinearOrder X] in
/-- The query gate's wires miss the scratch. -/
theorem queryEmb_ne_scr {a : ℕ} (aw : Fin a ↪ V) (ow : Fin n ↪ V) (h : L.QueryWires aw ow)
    (i : Fin (a + n + Fintype.card X * (n + 1))) (j : Fin n) : L.queryEmb aw ow h i ≠ L.scr j := by
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      rw [queryEmb, appendEmb_castAdd, appendEmb_castAdd]
      exact h.1.2 i j
    | right i =>
      rw [queryEmb, appendEmb_castAdd, appendEmb_natAdd]
      exact h.2.1.2 i j
  | right i =>
    rw [queryEmb, appendEmb_natAdd]
    exact L.db_ne_scr _ j

omit [Fintype X] [LinearOrder X] in
/-- **A read leaves the scratch at `0`**: measuring the scratch with outcome `v` and resetting it
by `xorConstGate v` gives a vector whose scratch is `0`, from any vector. -/
theorem scrZero_reset (v : Fin n → Bool) (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    L.ScrZero Ref ((placedGate Ref L.scr (xorConstGate v)).toEuclideanLin
      ((placedOutcome Ref L.scr v).toEuclideanLin ψ)) := by
  intro z hz
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
  refine Finset.sum_eq_zero fun z' _ => ?_
  by_cases hv : L.scrBits z'.1 = v
  · have hx : ((xorConstGate v : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        (z.1 ∘ (L.scr.trans (Wires.equiv (W := V)).toEmbedding))
        (z'.1 ∘ (L.scr.trans (Wires.equiv (W := V)).toEmbedding)) = 0 := by
      change xorMat v (L.scrBits z.1) (L.scrBits z'.1) = 0
      rw [xorMat_apply, ite_eq_right]
      intro hxv
      apply hz
      funext i
      have h1 : Bool.xor (L.scrBits z.1 i) (v i) = v i := congrFun (hxv.trans hv) i
      revert h1
      cases L.scrBits z.1 i <;> cases v i <;> decide
    rw [placedGate, kroneckerMap_apply, place_apply, hx]
    simp
  · have hv' : ¬(z'.1 ∘ (L.scr.trans (Wires.equiv (W := V)).toEmbedding)) = v := hv
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, placedOutcome_eq, outcomeProjection_eq_diagonal,
      mulVec_diagonal]
    simp only [Function.comp_apply, ite_eq_right hv', zero_mul, mul_zero]

end DBLayout

/-! ### Programs local to the database -/

section DBLocal

variable {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X] {n : ℕ} {α : Type}

/-- **`DBLocal L q r Y`**: the closed program `Y` touches the database and the scratch of the
layout `L` only through at most `q` queries and reads, at most `r` of them reads. Its other steps
are samples, and gates and measurements on wires that are not the oracle's (`L.OwnsNot`). Every
read is charged among the `q` queries. -/
inductive DBLocal (L : DBLayout V X n) : ℕ → ℕ → ProbOracleComp (ClosedPorts V) α → Prop
  /-- A returned value. -/
  | pure {q r : ℕ} (a : α) : DBLocal L q r (PFunctor.FreeM.pure a)
  /-- At most `q` queries and `r` reads are at most `q'` and `r'`. -/
  | mono {q q' r r' : ℕ} {Y : ProbOracleComp (ClosedPorts V) α} (hq : q ≤ q') (hr : r ≤ r')
      (h : DBLocal L q r Y) : DBLocal L q' r' Y
  /-- A uniform sample. -/
  | sample {q r : ℕ} (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ i, DBLocal L q r (cont i)) :
      DBLocal L q r (PFunctor.FreeM.liftBind (Sum.inl k) cont)
  /-- A measurement of wires that are not the oracle's. -/
  | measure {q r k : ℕ} (w : Fin k ↪ V) (hw : L.OwnsNot w)
      (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ x, DBLocal L q r (cont x)) :
      DBLocal L q r (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont)
  /-- A gate on wires that are not the oracle's. -/
  | same {q r k : ℕ} (w : Fin k ↪ V) (hw : L.OwnsNot w) (U : Gate k)
      (cont : Unit → ProbOracleComp (ClosedPorts V) α) (h : DBLocal L q r (cont ())) :
      DBLocal L q r (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont)
  /-- A query: the gate `queryGate n addr` on the address wires `aw`, the output wires `ow` and the
  database, of cost `1`. -/
  | query {q r a : ℕ} (aw : Fin a ↪ V) (ow : Fin n ↪ V) (hq : L.QueryWires aw ow)
      (addr : (Fin a → Bool) → Option X) (cont : Unit → ProbOracleComp (ClosedPorts V) α)
      (h : DBLocal L q r (cont ())) :
      DBLocal L (q + 1) r (PFunctor.FreeM.liftBind
        (Sum.inr (Sum.inl ⟨a + n + Fintype.card X * (n + 1), L.queryEmb aw ow hq,
          .unitary (queryGate n addr)⟩)) cont)
  /-- A classical read at `x` (`DBLayout.readStep`), of cost `1` among the queries and `1` among the
  reads. -/
  | read {q r : ℕ} (x : X) (cont : (Fin n → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ v, DBLocal L q r (cont v)) : DBLocal L (q + 1) (r + 1) (L.readStep x cont)

variable {L : DBLayout V X n}

/-- **The scratch is `0` between reads**: the Kraus operator of every history of a program local
to the database maps a vector whose scratch is `0` to one whose scratch is `0`. -/
theorem DBLocal.scrZero_placedKraus (Ref : Type) [Fintype Ref] [DecidableEq Ref] {q r : ℕ}
    {Y : ProbOracleComp (ClosedPorts V) α} (hY : DBLocal L q r Y) :
    ∀ (h : History Y) (φ : EuclideanSpace ℂ (ClosedDev V Ref)), L.ScrZero Ref φ →
      L.ScrZero Ref ((placedKraus Ref Y h).toEuclideanLin φ) := by
  induction hY with
  | pure a =>
    intro h φ hφ
    rw [show placedKraus Ref (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) h = 1 from
      placedKraus_pure a]
    simpa only [Matrix.toLpLin_one, LinearMap.id_apply] using hφ
  | mono _ _ _ ih => exact ih
  | sample k cont _ ih =>
    rintro ⟨i, h⟩ φ hφ
    rw [placedKraus_sample]
    exact ih i h φ hφ
  | measure w _ cont _ ih =>
    rintro ⟨x, h⟩ φ hφ
    rw [placedKraus_measure, toEuclideanLin_mul_apply]
    exact ih x h _ (L.scrZero_toEuclideanLin Ref (L.scrBits_eq_of_placedOutcome Ref w x) hφ)
  | same w hw U cont _ ih =>
    intro h φ hφ
    rw [placedKraus_unitary (Ref := Ref) w U cont h, toEuclideanLin_mul_apply]
    exact ih h _ (L.scrZero_toEuclideanLin Ref (L.scrBits_eq_of_placedGate Ref hw.2 U) hφ)
  | query aw ow hq addr cont _ ih =>
    intro h φ hφ
    rw [placedKraus_unitary (Ref := Ref) _ _ cont h, toEuclideanLin_mul_apply]
    exact ih h _ (L.scrZero_toEuclideanLin Ref
      (L.scrBits_eq_of_placedGate Ref (L.queryEmb_ne_scr aw ow hq) _) hφ)
  | read x cont _ ih =>
    intro h φ hφ
    obtain ⟨v, h', e⟩ := L.placedKraus_readStep Ref x cont h
    rw [e, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    exact ih v h' _ (L.scrZero_reset Ref v _)

/-- **A program local to the database almost commutes with the first-hit measurement**: with
`c = 8 √(2 / 2ⁿ)` per query or read. A read costs `1`: its gate is costly, and its measurement of
the scratch and its reset commute with `M_t`, since the scratch is not the database. -/
theorem DBLocal.almostCommuting (Ref : Type) [Fintype Ref] [DecidableEq Ref] {q r : ℕ}
    {Y : ProbOracleComp (ClosedPorts V) α} (hY : DBLocal L q r Y) (t : Fin n → Bool) :
    AlmostCommuting (L.firstHitMeas Ref t) (8 * √(2 / 2 ^ n)) q Y := by
  induction hY with
  | pure a => exact .pure a
  | mono hq _ _ ih => exact .mono hq ih
  | sample k cont _ ih => exact .sample k cont ih
  | measure w _ cont _ ih =>
    exact .measure w (fun v ξ => L.commute_placedOutcome_firstHitMeas Ref w v t ξ) cont ih
  | same w hw U cont _ ih =>
    exact .same w U (fun ξ => L.commute_placedGate_firstHitMeas Ref hw.1 U t ξ) cont ih
  | query aw ow hq addr cont _ ih =>
    exact .costly _ _ (L.sum_norm_sq_commutator_query_le Ref aw ow hq addr t) cont ih
  | read x cont _ ih =>
    exact .costly _ _ (L.sum_norm_sq_commutator_read_le Ref x t) _
      (.measure L.scr (fun v ξ => L.commute_placedOutcome_firstHitMeas Ref L.scr v t ξ) _
        fun v => .same L.scr _
          (fun ξ => L.commute_placedGate_firstHitMeas Ref L.missesDB_scr _ t ξ) _ (ih v))

/-- **Measuring first and measuring last differ by at most `8 q √(2 / 2ⁿ) ‖φ‖²`**, for a program
local to the database and a score `f` with values in `[0, 1]`. -/
theorem DBLocal.abs_massFirst_sub_massLast_le (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    {q r : ℕ} {Y : ProbOracleComp (ClosedPorts V) α} (hY : DBLocal L q r Y) (t : Fin n → Bool)
    (f : α → Option X → ℝ) (hf0 : ∀ a ξ, 0 ≤ f a ξ) (hf1 : ∀ a ξ, f a ξ ≤ 1)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    |massFirst (L.firstHitMeas Ref t) Y φ f - massLast (L.firstHitMeas Ref t) Y φ f| ≤
      q * (8 * √(2 / 2 ^ n)) * ‖φ‖ ^ 2 :=
  (hY.almostCommuting Ref t).abs_massFirst_sub_massLast_le (L.isProjectiveMeas_firstHitMeas Ref t)
    (by positivity) f hf0 hf1 φ

end DBLocal

/-! ### Sparsity under a placed operator -/

namespace DBLayout

variable {V : Type} [Wires V] {X : Type} [Fintype X] {n : ℕ} {L : DBLayout V X n}
  {Ref : Type} [Fintype Ref] [DecidableEq Ref]

theorem CSparse.toEuclideanLin' {A : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ} {k m : ℕ}
    (hA : ∀ z z', A z z' ≠ 0 →
      dbSize (dbDec (L.dbWires z.1)) ≤ dbSize (dbDec (L.dbWires z'.1)) + m)
    {ψ : EuclideanSpace ℂ (ClosedDev V Ref)} (hψ : L.CSparse Ref k ψ) :
    L.CSparse Ref (k + m) (A.toEuclideanLin ψ) := by
  intro z hz
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
  refine Finset.sum_eq_zero fun z' _ => ?_
  by_cases h : A z z' = 0
  · rw [h, zero_mul]
  · rw [hψ z' (by have := hA z z' h; omega), mul_zero]

theorem KeepsDB.cSparse_apply {A : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    (hA : L.KeepsDB Ref A) {k : ℕ} {ψ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hψ : L.CSparse Ref k ψ) : L.CSparse Ref k (A.toEuclideanLin ψ) :=
  CSparse.toEuclideanLin' (m := 0) (fun z z' h => by rw [hA z z' h]; omega) hψ

end DBLayout

section Zero

variable {V : Type} [Wires V] {X : Type} [Fintype X] {n : ℕ}
  (L : DBLayout V X n) {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **The start `|0⟩`**: every wire `0`, next to a vector `ρ` of the reference. -/
noncomputable def zeroVec (ρ : EuclideanSpace ℂ Ref) : EuclideanSpace ℂ (ClosedDev V Ref) :=
  WithLp.toLp 2 fun z => if z.1 = (fun _ => false) then ρ.ofLp z.2 else 0

omit [DecidableEq Ref] in
theorem norm_zeroVec (ρ : EuclideanSpace ℂ Ref) :
    ‖(zeroVec ρ : EuclideanSpace ℂ (ClosedDev V Ref))‖ = ‖ρ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_prod_type,
    Finset.sum_eq_single (fun _ => false)]
  · simp [zeroVec]
  · intro z _ hz
    simp [zeroVec, hz]
  · simp

omit [Fintype X] [Fintype Ref] [DecidableEq Ref] in
theorem scrZero_zeroVec (ρ : EuclideanSpace ℂ Ref) : L.ScrZero Ref (zeroVec ρ) := by
  intro z hz
  simp only [zeroVec, WithLp.ofLp_toLp]
  rw [ite_eq_right]
  intro h
  apply hz
  funext i
  simp [DBLayout.scrBits, h]

omit [Fintype Ref] [DecidableEq Ref] in
theorem cSparse_zeroVec (ρ : EuclideanSpace ℂ Ref) : L.CSparse Ref 0 (zeroVec ρ) := by
  intro z hz
  simp only [zeroVec, WithLp.ofLp_toLp]
  rw [ite_eq_right]
  intro h
  have hd : dbDec (L.dbWires z.1) = fun _ => none := by
    funext x
    have hx : L.dbWires z.1 x = fun _ => false := by
      funext i
      simp [DBLayout.dbWires, h]
    simp [dbDec, hx, regDec]
  rw [hd] at hz
  simp [dbSize] at hz

end Zero

end Cslib.Crypto.Protocols.UC.Quantum.Extraction
