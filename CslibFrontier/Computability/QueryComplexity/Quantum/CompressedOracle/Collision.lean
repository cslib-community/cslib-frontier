/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Database

/-!
# Collisions in the compressed database

A progress bound in the style of [Zhandry2019] for collisions in the database of the compressed
oracle, in the setting of `Database.lean`. It takes the place of the collision bound that
[Don, Fehr, Majenz, Schaffner, Lemma D.1][DonFehrMajenzSchaffner2022] quotes from the literature,
with a better constant.

A *digest map* `dig : (x : X) → V x → T` gives every value of every register a digest. A database
has a *collision* when two distinct non-empty registers hold values with equal digests. For the
hash commitment, `V x = Y` for every `x` and `dig x y = y`.

* **Sparsity.** A vector on `Ctrl × (Dev × Database V)` is `k`-sparse (`CSparse k`) when it vanishes
  on the basis states whose database has more than `k` non-empty registers. Operators that act
  block-diagonally on the database (`IsDBBlockDiagonal`: operators on the control and output wires,
  diagonal projectors) keep `k`-sparsity, a query maps `k`-sparse vectors to `(k + 1)`-sparse
  ones, and a start vector with the empty database `initDB` is `0`-sparse.
  This is sparsity in the compressed basis. Its counterpart for the purified oracle is
  `Cslib.Quantum.PurifiedOracle.Sparse`, on the space `D × Table V` of uniform tables: there a
  register counts when it fails the test `E x`, that is, when it is not in the state `|+⟩`. The
  unitary `F` maps `|+⟩` to the empty symbol `|⊥⟩` by `F_toEuclideanLin` and
  `Cslib.Crypto.QROM.localDecomp_uniformSome`, so the two notions
  correspond under `F` on every register (`FAll`); that correspondence is not formalized here, and
  the two are used separately.
* **The one-query step.** Let `Γ'` bound, for `x ≠ x'` and a value `y` of register `x'`, the
  number of values of register `x` with the digest of `y`, and let `κ ≤ |V x|` for every `x`. If `ψ`
  is `k`-sparse and has no collision, then `‖colProj (O ψ)‖ ≤ 2 √(2 k Γ' / κ) ‖ψ‖` for the query
  `O`.
  After a query at the address `x` a collision must involve register `x`, so `colProj O ψ = Pₓ O ψ`
  for the projector `Pₓ` onto *register `x` collides with another register*; and `Pₓ ψ = 0`, so
  `Pₓ O ψ = [Pₓ, O] ψ`. For each value of the other registers, `Pₓ` is a value projector of
  register `x` onto a set of at most `k Γ'` values, and DFMS Lemma 3.3 (b) bounds the commutator;
  Corollary 2.2 combines the blocks (`normBound_commutator_atRegister_diagonal`, in
  `Database.lean`). The set is capped at the basis states with at most `k`
  non-empty registers, which is where `ψ` lives.
* **The accumulation step.** For every `k`-sparse `ψ`,
  `‖colProj (O ψ)‖ ≤ ‖colProj ψ‖ + 2 √(2 k Γ' / κ) ‖ψ‖`.
* **Straight-line sequences.** If `φ (j + 1) = O (D j (φ j))` for contractions `D j` that act
  block-diagonally on the database, and `φ 0` is `0`-sparse, then
  `‖colProj (φ q)‖ ≤ (4/3) √(2 Γ' / κ) q^{3/2} ‖φ 0‖`, from `∑_{j < q} √j ≤ (2/3) q √q`.

## Main definitions

* `Cslib.Quantum.CompressedOracle.dbSize`: the number of non-empty registers of a database.
* `Cslib.Quantum.CompressedOracle.CSparse`: `k`-sparsity in the compressed basis.
* `Cslib.Quantum.CompressedOracle.IsDBBlockDiagonal`: an operator that never changes the database.
* `Cslib.Quantum.CompressedOracle.HasCollision`: a database has a collision under a digest map.
* `Cslib.Quantum.CompressedOracle.colProj`: the projector onto the databases with a collision.

## Main results

* `Cslib.Quantum.CompressedOracle.CSparse.of_isDBBlockDiagonal`,
  `Cslib.Quantum.CompressedOracle.CSparse.toEuclideanLin_query`,
  `Cslib.Quantum.CompressedOracle.cSparse_zero_initDB`: the closure of sparsity.
* `Cslib.Quantum.CompressedOracle.norm_colProj_query_le_of_colProj_eq_zero`: the one-query step.
* `Cslib.Quantum.CompressedOracle.norm_colProj_query_le`: the accumulation step.
* `Cslib.Quantum.CompressedOracle.sum_range_sqrt_le`: `∑_{j < q} √j ≤ (2/3) q √q`.
* `Cslib.Quantum.CompressedOracle.norm_colProj_le_of_interleaved`: the bound for a straight-line
  sequence of queries and database-preserving contractions.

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

/-! ### Sparsity in the compressed basis -/

section Sparse

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {Dev : Type*} [Fintype Dev] [DecidableEq Dev]
  {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl]

/-- The number of non-empty registers of a database. -/
def dbSize (D : Database V) : ℕ :=
  (univ.filter fun x => D x ≠ none).card

/-- A vector on `Ctrl × (Dev × Database V)` is **`k`-sparse** when it vanishes on the basis states
whose database has more than `k` non-empty registers. This is sparsity in the compressed basis,
where an occupied register is a non-empty one; `Cslib.Quantum.PurifiedOracle.Sparse` is the
uncompressed notion, where an occupied register is one that fails the test `E x`. -/
def CSparse (k : ℕ) (φ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))) : Prop :=
  ∀ b, k < dbSize (queryDatabase b) → φ.ofLp b = 0

/-- The operator `A` acts block-diagonally on the database: its entries vanish between basis
states with different databases. Up to the order of the factors, these are the operators
`Cslib.Quantum.TableRegister.ctrl` controlled by the database, which never change it, so they keep
`CSparse k`. On the purified side the operators that keep `Cslib.Quantum.PurifiedOracle.Sparse k`
are instead the operators on the device and the tests `E x`, `R x`. -/
def IsDBBlockDiagonal (A : Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ) :
    Prop :=
  ∀ b b', A b b' ≠ 0 → queryDatabase b = queryDatabase b'

omit [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] [Fintype Dev] [DecidableEq Dev]
  [Fintype Ctrl] [DecidableEq Ctrl] in
theorem CSparse.mono {k k' : ℕ} {φ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))}
    (hφ : CSparse k φ) (hk : k ≤ k') : CSparse k' φ :=
  fun b hb => hφ b (lt_of_le_of_lt hk hb)

/-- An operator that adds at most `m` non-empty registers along each of its nonzero entries maps
`k`-sparse vectors to `(k + m)`-sparse ones. -/
theorem CSparse.toEuclideanLin {k m : ℕ} {φ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))}
    (hφ : CSparse k φ) {A : Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ}
    (hA : ∀ b b', A b b' ≠ 0 → dbSize (queryDatabase b) ≤ dbSize (queryDatabase b') + m) :
    CSparse (k + m) (A.toEuclideanLin φ) := by
  intro b hb
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
  refine sum_eq_zero fun b' _ => ?_
  by_cases h0 : A b b' = 0
  · rw [h0, zero_mul]
  · rw [hφ b' (by have := hA b b' h0; omega), mul_zero]

/-- An operator that acts block-diagonally on the database keeps `k`-sparsity. -/
theorem CSparse.of_isDBBlockDiagonal {k : ℕ} {φ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))}
    (hφ : CSparse k φ) {A : Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ}
    (hA : IsDBBlockDiagonal A) : CSparse k (A.toEuclideanLin φ) := by
  have h := hφ.toEuclideanLin (m := 0) fun b b' h => by rw [hA b b' h]; omega
  rwa [add_zero] at h

omit [DecidableEq X] [∀ x, Fintype (V x)] [Fintype Dev] [Fintype Ctrl] in
/-- A diagonal operator acts block-diagonally on the database; this covers every projector that
is diagonal in the database basis. -/
theorem isDBBlockDiagonal_diagonal (d : Ctrl × (Dev × Database V) → ℂ) :
    IsDBBlockDiagonal (diagonal d) := by
  intro b b' h
  rw [diagonal_apply] at h
  split_ifs at h with hbb
  · rw [hbb]
  · exact absurd rfl h

omit [DecidableEq X] [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] [Fintype Ctrl] in
/-- A controlled operator on the output wires, `∑ c, |c⟩⟨c| ⊗ G c ⊗ 1`, acts block-diagonally on
the database. -/
theorem isDBBlockDiagonal_controlled (G : Ctrl → Matrix Dev Dev ℂ) :
    IsDBBlockDiagonal (controlled fun c => G c ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)) := by
  rintro ⟨c, d, D⟩ ⟨c', d', D'⟩ h
  change D = D'
  rw [controlled_apply] at h
  split_ifs at h
  · rw [kronecker_apply] at h
    by_contra hne
    rw [Matrix.one_apply_ne hne, mul_zero] at h
    exact h rfl
  · exact absurd rfl h

omit [DecidableEq X] [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] [Fintype Ctrl]
  [DecidableEq Ctrl] in
/-- An operator `G ⊗ 1` on the control and output wires acts block-diagonally on the database. -/
theorem isDBBlockDiagonal_kronecker_one (G : Matrix (Ctrl × Dev) (Ctrl × Dev) ℂ) :
    IsDBBlockDiagonal ((G ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)).submatrix
      (Equiv.prodAssoc Ctrl Dev (Database V)).symm
      (Equiv.prodAssoc Ctrl Dev (Database V)).symm) := by
  rintro ⟨c, d, D⟩ ⟨c', d', D'⟩ h
  change D = D'
  simp only [submatrix_apply, Equiv.prodAssoc_symm_apply, kronecker_apply] at h
  by_contra hne
  rw [Matrix.one_apply_ne hne, mul_zero] at h
  exact h rfl

omit [∀ x, DecidableEq (V x)] [DecidableEq Dev] [DecidableEq Ctrl] in
theorem IsDBBlockDiagonal.mul
    {A B : Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ}
    (hA : IsDBBlockDiagonal A) (hB : IsDBBlockDiagonal B) : IsDBBlockDiagonal (A * B) := by
  intro b b' h
  rw [Matrix.mul_apply] at h
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (hA b m (left_ne_zero_of_mul hm)).trans (hB m b' (right_ne_zero_of_mul hm))

omit [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] in
/-- Two databases that agree off the register `x` differ by at most one non-empty register. -/
theorem dbSize_le_of_eq_off {x : X} {D D' : Database V} (h : ∀ y, y ≠ x → D y = D' y) :
    dbSize D ≤ dbSize D' + 1 := by
  classical
  unfold dbSize
  refine (card_le_card (t := insert x (univ.filter fun y => D' y ≠ none)) ?_).trans
    (card_insert_le _ _)
  intro y hy
  rw [mem_insert, mem_filter]
  by_cases hyx : y = x
  · exact Or.inl hyx
  · exact Or.inr ⟨mem_univ _, h y hyx ▸ (mem_filter.mp hy).2⟩

omit [Fintype Ctrl] in
/-- Along a nonzero entry of the query, the database gains at most one non-empty register. -/
theorem dbSize_le_of_query_apply_ne_zero {addr : Ctrl → Option X}
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ} {C₀ : Ctrl → Matrix Dev Dev ℂ}
    {b b' : Ctrl × (Dev × Database V)} (h : query addr C C₀ b b' ≠ 0) :
    dbSize (queryDatabase b) ≤ dbSize (queryDatabase b') + 1 := by
  obtain ⟨c, i⟩ := b
  obtain ⟨c', j⟩ := b'
  rw [query, controlled_apply] at h
  dsimp only [queryDatabase] at h ⊢
  split_ifs at h with hc
  · subst hc
    cases hx : addr c with
    | some x =>
      simp only [hx] at h
      rw [atRegister_apply] at h
      split_ifs at h with hag
      · exact dbSize_le_of_eq_off hag
      · exact absurd rfl h
    | none =>
      simp only [hx] at h
      rw [kronecker_apply] at h
      have hij : i.2 = j.2 := by
        by_contra hne
        rw [Matrix.one_apply_ne hne, mul_zero] at h
        exact h rfl
      rw [hij]
      exact Nat.le_succ _
  · exact absurd rfl h

/-- A query maps `k`-sparse vectors to `(k + 1)`-sparse ones. -/
theorem CSparse.toEuclideanLin_query {k : ℕ} {φ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))}
    (hφ : CSparse k φ) (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    CSparse (k + 1) ((query addr C C₀).toEuclideanLin φ) :=
  hφ.toEuclideanLin fun _ _ h => dbSize_le_of_query_apply_ne_zero h

omit [DecidableEq X] [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] [Fintype Ctrl]
  [DecidableEq Ctrl] in
/-- A start vector `u ⊗ |⊥ … ⊥⟩`, with the empty database, is `0`-sparse. -/
theorem cSparse_zero_initDB (u : Ctrl × Dev → ℂ) :
    CSparse 0 (WithLp.toLp 2 fun b : Ctrl × (Dev × Database V) =>
      u (b.1, queryDevice b) * (initDB V).ofLp (queryDatabase b)) := by
  intro b hb
  have hne : queryDatabase b ≠ fun _ => none := by
    intro he
    rw [he] at hb
    simp [dbSize] at hb
  simp [initDB, hne]

end Sparse

/-! ### The collision projector -/

section Collision

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {Dev : Type*} [Fintype Dev] [DecidableEq Dev]
  {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl] {T : Type*} [DecidableEq T]

/-- The database `D` has a **collision** under the digest map `dig`: two distinct non-empty
registers hold values with equal digests. -/
def HasCollision (dig : (x : X) → V x → T) (D : Database V) : Prop :=
  ∃ x x', x ≠ x' ∧ ∃ v v', D x = some v ∧ D x' = some v' ∧ dig x v = dig x' v'

instance (dig : (x : X) → V x → T) (D : Database V) : Decidable (HasCollision dig D) :=
  inferInstanceAs (Decidable (∃ x x', x ≠ x' ∧ ∃ v v', D x = some v ∧ D x' = some v' ∧
    dig x v = dig x' v'))

/-- The **collision projector**: the diagonal projector onto the basis states whose database has a
collision under `dig`. -/
def colProj (dig : (x : X) → V x → T) :
    Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ :=
  diagonal fun b => if HasCollision dig (queryDatabase b) then 1 else 0

omit [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] [DecidableEq T] in
/-- A database with a collision has at least two non-empty registers. -/
theorem two_le_dbSize_of_hasCollision {dig : (x : X) → V x → T} {D : Database V}
    (h : HasCollision dig D) : 2 ≤ dbSize D := by
  classical
  obtain ⟨x, x', hne, v, v', hx, hx', -⟩ := h
  unfold dbSize
  calc 2 = ({x, x'} : Finset X).card := (card_pair hne).symm
    _ ≤ _ := card_le_card fun y hy => by
      rw [mem_insert, mem_singleton] at hy
      rw [mem_filter]
      rcases hy with rfl | rfl
      · exact ⟨mem_univ _, by rw [hx]; simp⟩
      · exact ⟨mem_univ _, by rw [hx']; simp⟩

/-- A `1`-sparse vector has no collision. -/
theorem colProj_toEuclideanLin_eq_zero_of_cSparse_one (dig : (x : X) → V x → T)
    {φ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))} (hφ : CSparse 1 φ) :
    (colProj dig).toEuclideanLin φ = 0 := by
  ext b
  simp only [colProj, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal, WithLp.ofLp_zero,
    Pi.zero_apply]
  split_ifs with h
  · rw [hφ b (two_le_dbSize_of_hasCollision h), mul_zero]
  · rw [zero_mul]

theorem normBound_colProj (dig : (x : X) → V x → T) :
    NormBound (colProj (Ctrl := Ctrl) (Dev := Dev) dig) 1 :=
  normBound_diagonal_ite _

theorem colProj_mul_self (dig : (x : X) → V x → T) :
    colProj (Ctrl := Ctrl) (Dev := Dev) dig * colProj dig = colProj dig := by
  rw [colProj, diagonal_mul_diagonal]
  congr 1
  funext b
  split_ifs <;> simp

/-- An operator that acts block-diagonally on the database commutes with the collision
projector. -/
theorem IsDBBlockDiagonal.mul_colProj
    {A : Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ}
    (hA : IsDBBlockDiagonal A) (dig : (x : X) → V x → T) :
    A * colProj dig = colProj dig * A :=
  mul_diagonal_eq_diagonal_mul_of_apply_ne_zero fun b b' h => by simp only [hA b b' h]

/-- A contraction that acts block-diagonally on the database does not increase the collision
mass. -/
theorem norm_colProj_toEuclideanLin_le (dig : (x : X) → V x → T)
    {A : Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ}
    (hA : IsDBBlockDiagonal A) (hA1 : NormBound A 1)
    (φ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))) :
    ‖(colProj dig).toEuclideanLin (A.toEuclideanLin φ)‖ ≤ ‖(colProj dig).toEuclideanLin φ‖ := by
  rw [← toEuclideanLin_mul_apply, ← hA.mul_colProj dig, toEuclideanLin_mul_apply]
  have h := hA1 ((colProj dig).toEuclideanLin φ)
  rwa [one_mul] at h

/-- The projector onto the databases with no collision. -/
private def ncolProj (dig : (x : X) → V x → T) :
    Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ :=
  diagonal fun b => if HasCollision dig b.2.2 then 0 else 1

omit [Fintype Dev] [Fintype Ctrl] in
private theorem colProj_add_ncolProj (dig : (x : X) → V x → T) :
    colProj (Ctrl := Ctrl) (Dev := Dev) dig + ncolProj dig = 1 := by
  rw [colProj, ncolProj, diagonal_add, ← diagonal_one]
  congr 1
  funext b
  split_ifs <;> simp

private theorem colProj_mul_ncolProj (dig : (x : X) → V x → T) :
    colProj (Ctrl := Ctrl) (Dev := Dev) dig * ncolProj dig = 0 := by
  rw [colProj, ncolProj, diagonal_mul_diagonal, ← diagonal_zero]
  congr 1
  funext b
  split_ifs <;> simp

end Collision

/-! ### The one-query step -/

section Step

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {Dev : Type*} [Fintype Dev] [DecidableEq Dev]
  {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl] {T : Type*} [DecidableEq T]

/-- The values of register `x` whose digest equals that of a non-empty register of `r`, the other
registers; empty if `r` has more than `k` non-empty registers. -/
private def collidingValues (dig : (x : X) → V x → T) (k : ℕ) (x : X)
    (r : (y : {y // y ≠ x}) → Option (V y)) : Finset (V x) :=
  if (univ.filter fun y => r y ≠ none).card ≤ k then
    univ.filter fun v => ∃ y, ∃ v', r y = some v' ∧ dig x v = dig y v'
  else ∅

omit [∀ x, DecidableEq (V x)] in
private theorem card_collidingValues_le (dig : (x : X) → V x → T) {Γ' : ℕ}
    (hΓ : ∀ x x', x ≠ x' → ∀ y : V x', (univ.filter fun v : V x => dig x v = dig x' y).card ≤ Γ')
    (k : ℕ) (x : X) (r : (y : {y // y ≠ x}) → Option (V y)) :
    (collidingValues dig k x r).card ≤ k * Γ' := by
  classical
  unfold collidingValues
  split_ifs with hk
  · calc _ ≤ (univ.biUnion fun y : {y // y ≠ x} =>
            univ.filter fun v => ∃ v', r y = some v' ∧ dig x v = dig y v').card := by
          refine card_le_card fun v hv => ?_
          simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hv ⊢
          exact hv
      _ ≤ ∑ y : {y // y ≠ x},
            (univ.filter fun v => ∃ v', r y = some v' ∧ dig x v = dig y v').card :=
          card_biUnion_le
      _ ≤ ∑ y : {y // y ≠ x}, if r y ≠ none then Γ' else 0 := by
          refine sum_le_sum fun y _ => ?_
          rcases hy : r y with _ | v'
          · simp
          · simp only [Option.some.injEq, exists_eq_left', ne_eq, reduceCtorEq, not_false_eq_true,
              ite_true]
            exact hΓ x y (Ne.symm y.property) v'
      _ = (univ.filter fun y => r y ≠ none).card * Γ' := by
          rw [← sum_filter, sum_const, smul_eq_mul]
      _ ≤ k * Γ' := Nat.mul_le_mul_right _ hk
  · simp

/-- The indicator of: register `x` of `D` collides with another register of `D`, capped at the
databases with at most `k` non-empty registers off `x`. -/
private def capInd (dig : (x : X) → V x → T) (k : ℕ) (x : X) (D : Database V) : ℂ :=
  (D x).elim 0 fun v => if v ∈ collidingValues dig k x (fun y => D y) then 1 else 0

private theorem capInd_eq_zero {dig : (x : X) → V x → T} {k : ℕ} {x : X} {D : Database V}
    (hD : ¬ HasCollision dig D) : capInd dig k x D = 0 := by
  unfold capInd
  rcases hx : D x with _ | v
  · rfl
  · rw [Option.elim_some, ite_eq_right]
    intro hv
    unfold collidingValues at hv
    split_ifs at hv
    · simp only [mem_filter, mem_univ, true_and] at hv
      obtain ⟨y, v', hy, hd⟩ := hv
      exact hD ⟨x, y, Ne.symm y.property, v, v', hx, hy, hd⟩
    · simp at hv

/-- If `D` agrees off `x` with a collision-free database `D'` with at most `k` non-empty registers,
then the capped indicator of `x` is the collision indicator of `D`. -/
private theorem capInd_eq_of_eq_off {dig : (x : X) → V x → T} {k : ℕ} {x : X}
    {D D' : Database V} (hag : ∀ y, y ≠ x → D y = D' y) (hD' : ¬ HasCollision dig D')
    (hk : dbSize D' ≤ k) :
    capInd dig k x D = if HasCollision dig D then 1 else 0 := by
  split_ifs with hD
  · have hcount : (univ.filter fun y : {y // y ≠ x} => D y ≠ none).card ≤ k := by
      refine le_trans ?_ hk
      refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro y hy
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      rwa [← hag y y.property]
    have key : ∃ v, D x = some v ∧
        ∃ y : {y // y ≠ x}, ∃ v', D y = some v' ∧ dig x v = dig y v' := by
      obtain ⟨x1, x2, hne, v1, v2, h1, h2, hd⟩ := hD
      by_cases hx1 : x1 = x
      · subst hx1
        exact ⟨v1, h1, ⟨x2, Ne.symm hne⟩, v2, h2, hd⟩
      · by_cases hx2 : x2 = x
        · subst hx2
          exact ⟨v2, h2, ⟨x1, hne⟩, v1, h1, hd.symm⟩
        · exact absurd ⟨x1, x2, hne, v1, v2, (hag x1 hx1).symm.trans h1,
            (hag x2 hx2).symm.trans h2, hd⟩ hD'
    obtain ⟨v, hv, y, v', hy, hd⟩ := key
    rw [capInd, hv, Option.elim_some, ite_eq_left]
    rw [collidingValues, ite_eq_left hcount, mem_filter]
    exact ⟨mem_univ _, y, v', hy, hd⟩
  · exact capInd_eq_zero hD

/-- The capped projector onto *register `x` collides with another register*. -/
private def capProj (dig : (x : X) → V x → T) (k : ℕ) (x : X) :
    Matrix (Dev × Database V) (Dev × Database V) ℂ :=
  diagonal fun i => capInd dig k x i.2

/-- The commutator `[Pₓ, O^x]` on the control `c` with the address `x`, and `0` on a control with no
address. -/
private noncomputable def colComm (dig : (x : X) → V x → T) (k : ℕ) (addr : Ctrl → Option X)
    (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ) (c : Ctrl) :
    Matrix (Dev × Database V) (Dev × Database V) ℂ :=
  match addr c with
  | some x => capProj dig k x * atRegister x (compressedQuery (V x) (C c x)) -
      atRegister x (compressedQuery (V x) (C c x)) * capProj dig k x
  | none => 0

private theorem two_mul_sqrt_le {n k Γ' κ N : ℕ} (hn : n ≤ k * Γ') (hκ0 : 0 < κ) (hκ : κ ≤ N) :
    2 * Real.sqrt (2 * n / N) ≤ 2 * Real.sqrt (2 * k * Γ' / κ) := by
  have hn' : (n : ℝ) ≤ k * Γ' := by exact_mod_cast hn
  have hκ0' : (0 : ℝ) < κ := by exact_mod_cast hκ0
  have hκ' : (κ : ℝ) ≤ N := by exact_mod_cast hκ
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div₀ (by positivity) ?_ hκ0' hκ'))
    zero_le_two
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hn' zero_le_two

/-- **The one-query step.** Let `Γ'` bound, for `x ≠ x'` and each value `y` of register `x'`, the
number of values of register `x` with the digest of `y`, and let `0 < κ ≤ |V x|` for every `x`. If
`ψ` is `k`-sparse and has no collision, then after one query
`‖colProj (O ψ)‖ ≤ 2 √(2 k Γ' / κ) ‖ψ‖`. -/
theorem norm_colProj_query_le_of_colProj_eq_zero [∀ x, Nonempty (V x)]
    (dig : (x : X) → V x → T) {Γ' κ k : ℕ}
    (hΓ : ∀ x x', x ≠ x' → ∀ y : V x', (univ.filter fun v : V x => dig x v = dig x' y).card ≤ Γ')
    (hκ0 : 0 < κ) (hκ : ∀ x, κ ≤ Fintype.card (V x)) (addr : Ctrl → Option X)
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) (C₀ : Ctrl → Matrix Dev Dev ℂ)
    {ψ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))} (hψ : CSparse k ψ)
    (hcol : (colProj dig).toEuclideanLin ψ = 0) :
    ‖(colProj dig).toEuclideanLin ((query addr C C₀).toEuclideanLin ψ)‖ ≤
      2 * Real.sqrt (2 * k * Γ' / κ) * ‖ψ‖ := by
  -- The commutators `[Pₓ, O^x]`, controlled, are bounded by Lemma 3.3 (b) and Corollary 2.2.
  have hK : NormBound (controlled (colComm dig k addr C)) (2 * Real.sqrt (2 * k * Γ' / κ)) := by
    refine normBound_controlled fun c => ?_
    unfold colComm
    split
    · next x _ =>
      have h := (normBound_commutator_atRegister_diagonal x (compressedQuery (V x) (C c x))
        (collidingValues dig k x) fun r =>
          (normBound_commutator_compressedQuery_valueProj (hC c x) _).mono
            (two_mul_sqrt_le (card_collidingValues_le dig hΓ k x r) hκ0 (hκ x))).neg
      rw [neg_sub] at h
      exact h
    · exact normBound_zero (by positivity)
  have hcolψ : ∀ b, HasCollision dig b.2.2 → ψ.ofLp b = 0 := fun b hb => by
    have h := congrArg (fun v => v.ofLp b) hcol
    simpa [colProj, Matrix.toLpLin_apply, mulVec_diagonal, hb] using h
  -- On `ψ`, the collision projector after the query is the controlled commutator.
  have heq : (colProj dig).toEuclideanLin ((query addr C C₀).toEuclideanLin ψ) =
      (controlled (colComm dig k addr C)).toEuclideanLin ψ := by
    rw [← toEuclideanLin_mul_apply]
    ext ⟨c, i⟩
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
    refine sum_congr rfl fun ⟨c', j⟩ _ => ?_
    rw [colProj, diagonal_mul, query, controlled_apply, controlled_apply]
    dsimp only [queryDatabase]
    by_cases hcc : c = c'
    swap
    · simp [hcc]
    subst hcc
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases hψ0 : ψ.ofLp (c, j) = 0
    · rw [hψ0, mul_zero, mul_zero]
    have hj : ¬ HasCollision dig j.2 := fun h => hψ0 (hcolψ (c, j) h)
    have hjk : dbSize j.2 ≤ k := by
      by_contra h
      exact hψ0 (hψ (c, j) (not_le.mp h))
    unfold colComm
    cases hx : addr c with
    | none =>
      dsimp only
      rw [kronecker_apply, Matrix.zero_apply, zero_mul]
      by_cases hij : i.2 = j.2
      · simp [show ¬ HasCollision dig i.2 from hij.symm ▸ hj]
      · rw [Matrix.one_apply_ne hij]
        ring
    | some x =>
      dsimp only
      rw [Matrix.sub_apply, capProj, diagonal_mul, mul_diagonal]
      by_cases hQ : atRegister x (compressedQuery (V x) (C c x)) i j = 0
      · rw [hQ]
        ring
      have hag : ∀ y, y ≠ x → i.2 y = j.2 y := by
        by_contra hn
        rw [atRegister_apply, ite_eq_right hn] at hQ
        exact hQ rfl
      rw [capInd_eq_zero hj, capInd_eq_of_eq_off hag hj hjk]
      ring
  rw [heq]
  exact hK ψ

/-- **The accumulation step.** For every `k`-sparse `ψ`,
`‖colProj (O ψ)‖ ≤ ‖colProj ψ‖ + 2 √(2 k Γ' / κ) ‖ψ‖`. -/
theorem norm_colProj_query_le [∀ x, Nonempty (V x)] (dig : (x : X) → V x → T) {Γ' κ k : ℕ}
    (hΓ : ∀ x x', x ≠ x' → ∀ y : V x', (univ.filter fun v : V x => dig x v = dig x' y).card ≤ Γ')
    (hκ0 : 0 < κ) (hκ : ∀ x, κ ≤ Fintype.card (V x)) (addr : Ctrl → Option X)
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) {C₀ : Ctrl → Matrix Dev Dev ℂ}
    (hC₀ : ∀ c, NormBound (C₀ c) 1)
    {ψ : EuclideanSpace ℂ (Ctrl × (Dev × Database V))} (hψ : CSparse k ψ) :
    ‖(colProj dig).toEuclideanLin ((query addr C C₀).toEuclideanLin ψ)‖ ≤
      ‖(colProj dig).toEuclideanLin ψ‖ + 2 * Real.sqrt (2 * k * Γ' / κ) * ‖ψ‖ := by
  have hsplit : (colProj dig).toEuclideanLin ψ + (ncolProj dig).toEuclideanLin ψ = ψ := by
    rw [← LinearMap.add_apply, ← map_add, colProj_add_ncolProj, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hP0 : (colProj dig).toEuclideanLin ((ncolProj dig).toEuclideanLin ψ) = 0 := by
    rw [← toEuclideanLin_mul_apply, colProj_mul_ncolProj, map_zero, LinearMap.zero_apply]
  have hsp0 : CSparse k ((ncolProj dig).toEuclideanLin ψ) :=
    hψ.of_isDBBlockDiagonal (isDBBlockDiagonal_diagonal _)
  have hn0 : ‖(ncolProj dig).toEuclideanLin ψ‖ ≤ ‖ψ‖ := by
    have h := normBound_diagonal (d := fun b : Ctrl × (Dev × Database V) =>
      if HasCollision dig b.2.2 then (0 : ℂ) else 1) (fun b => by split_ifs <;> simp) ψ
    rwa [one_mul] at h
  have hQ := normBound_query addr hC hC₀
  have h1 : ‖(colProj dig).toEuclideanLin
      ((query addr C C₀).toEuclideanLin ((colProj dig).toEuclideanLin ψ))‖ ≤
        ‖(colProj dig).toEuclideanLin ψ‖ := by
    refine ((normBound_colProj dig) _).trans ?_
    rw [one_mul]
    have h := hQ ((colProj dig).toEuclideanLin ψ)
    rwa [one_mul] at h
  have h0 := norm_colProj_query_le_of_colProj_eq_zero dig hΓ hκ0 hκ addr hC C₀ hsp0 hP0
  calc _ = ‖(colProj dig).toEuclideanLin
        ((query addr C C₀).toEuclideanLin ((colProj dig).toEuclideanLin ψ)) +
        (colProj dig).toEuclideanLin
          ((query addr C C₀).toEuclideanLin ((ncolProj dig).toEuclideanLin ψ))‖ := by
        rw [← map_add, ← map_add, hsplit]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 (h0.trans (mul_le_mul_of_nonneg_left hn0 (by positivity)))

end Step

/-! ### Straight-line sequences -/

/-- `∑_{j < q} √j ≤ (2/3) q √q`. -/
theorem sum_range_sqrt_le (q : ℕ) : ∑ j ∈ range q, Real.sqrt j ≤ 2 / 3 * q * Real.sqrt q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    push_cast
    have hs := Real.sqrt_nonneg (q : ℝ)
    have ht := Real.sqrt_nonneg ((q : ℝ) + 1)
    have hs2 := Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    have ht2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q + 1)
    have key : 0 ≤ (Real.sqrt ((q : ℝ) + 1) - Real.sqrt q) ^ 2 *
        (2 * Real.sqrt ((q : ℝ) + 1) + Real.sqrt q) := by positivity
    have e : 2 / 3 * ((q : ℝ) + 1) * Real.sqrt ((q : ℝ) + 1) -
        (2 / 3 * q * Real.sqrt q + Real.sqrt q) =
        (Real.sqrt ((q : ℝ) + 1) - Real.sqrt q) ^ 2 *
          (2 * Real.sqrt ((q : ℝ) + 1) + Real.sqrt q) / 3 := by
      linear_combination (-(2 / 3) * Real.sqrt ((q : ℝ) + 1) + Real.sqrt q) * ht2 +
        (-(Real.sqrt q / 3)) * hs2
    linarith

section Sequence

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] [∀ x, Nonempty (V x)] {Dev : Type*} [Fintype Dev] [DecidableEq Dev]
  {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl] {T : Type*} [DecidableEq T]

/-- The invariant of a straight-line sequence: after `j` queries the vector is `j`-sparse, no
longer than the start, and its collision mass is at most `∑_{i < j} 2 √(2 i Γ' / κ)` times the
norm of the start. -/
theorem norm_colProj_le_sum_of_interleaved (dig : (x : X) → V x → T) {Γ' κ : ℕ}
    (hΓ : ∀ x x', x ≠ x' → ∀ y : V x', (univ.filter fun v : V x => dig x v = dig x' y).card ≤ Γ')
    (hκ0 : 0 < κ) (hκ : ∀ x, κ ≤ Fintype.card (V x)) (addr : Ctrl → Option X)
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) {C₀ : Ctrl → Matrix Dev Dev ℂ}
    (hC₀ : ∀ c, NormBound (C₀ c) 1)
    (D : ℕ → Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ)
    (hD : ∀ j, IsDBBlockDiagonal (D j)) (hD1 : ∀ j, NormBound (D j) 1) {q : ℕ}
    (φ : ℕ → EuclideanSpace ℂ (Ctrl × (Dev × Database V))) (h0 : CSparse 0 (φ 0))
    (hstep : ∀ j < q, φ (j + 1) = (query addr C C₀).toEuclideanLin ((D j).toEuclideanLin (φ j))) :
    ∀ j ≤ q, CSparse j (φ j) ∧ ‖φ j‖ ≤ ‖φ 0‖ ∧
      ‖(colProj dig).toEuclideanLin (φ j)‖ ≤
        (∑ i ∈ range j, 2 * Real.sqrt (2 * i * Γ' / κ)) * ‖φ 0‖ := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨h0, le_rfl, ?_⟩
    rw [colProj_toEuclideanLin_eq_zero_of_cSparse_one dig (h0.mono zero_le_one)]
    simp
  | succ j ih =>
    intro hj
    obtain ⟨hsp, hn, hc⟩ := ih (by omega)
    rw [hstep j (by omega)]
    have hsp' := hsp.of_isDBBlockDiagonal (hD j)
    have hn' : ‖(D j).toEuclideanLin (φ j)‖ ≤ ‖φ 0‖ := ((hD1 j) _).trans (by rw [one_mul]; exact hn)
    have hc' := norm_colProj_toEuclideanLin_le dig (hD j) (hD1 j) (φ j)
    refine ⟨hsp'.toEuclideanLin_query addr C C₀,
      ((normBound_query addr hC hC₀) _).trans (by rw [one_mul]; exact hn'), ?_⟩
    refine (norm_colProj_query_le dig hΓ hκ0 hκ addr hC hC₀ hsp').trans ?_
    rw [sum_range_succ, add_mul]
    have hc0 : 0 ≤ 2 * Real.sqrt (2 * (j : ℝ) * Γ' / κ) := by positivity
    exact add_le_add (hc'.trans hc) (mul_le_mul_of_nonneg_left hn' hc0)

/-- **The collision bound for a straight-line sequence.** Let `φ (j + 1) = O (D j (φ j))` for
`j < q`, for the query `O` and contractions `D j` that act block-diagonally on the database, and let
`φ 0` be `0`-sparse. Then `‖colProj (φ q)‖ ≤ (4/3) √(2 Γ' / κ) q √q ‖φ 0‖`. -/
theorem norm_colProj_le_of_interleaved (dig : (x : X) → V x → T) {Γ' κ : ℕ}
    (hΓ : ∀ x x', x ≠ x' → ∀ y : V x', (univ.filter fun v : V x => dig x v = dig x' y).card ≤ Γ')
    (hκ0 : 0 < κ) (hκ : ∀ x, κ ≤ Fintype.card (V x)) (addr : Ctrl → Option X)
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ}
    (hC : ∀ c x o, C c x o ∈ unitaryGroup Dev ℂ) {C₀ : Ctrl → Matrix Dev Dev ℂ}
    (hC₀ : ∀ c, NormBound (C₀ c) 1)
    (D : ℕ → Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ)
    (hD : ∀ j, IsDBBlockDiagonal (D j)) (hD1 : ∀ j, NormBound (D j) 1) {q : ℕ}
    (φ : ℕ → EuclideanSpace ℂ (Ctrl × (Dev × Database V))) (h0 : CSparse 0 (φ 0))
    (hstep : ∀ j < q, φ (j + 1) = (query addr C C₀).toEuclideanLin ((D j).toEuclideanLin (φ j))) :
    ‖(colProj dig).toEuclideanLin (φ q)‖ ≤
      4 / 3 * Real.sqrt (2 * Γ' / κ) * (q * Real.sqrt q) * ‖φ 0‖ := by
  have hsum : ∑ i ∈ range q, 2 * Real.sqrt (2 * (i : ℝ) * Γ' / κ) =
      2 * Real.sqrt (2 * Γ' / κ) * ∑ i ∈ range q, Real.sqrt i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show (2 : ℝ) * i * Γ' / κ = 2 * Γ' / κ * i by ring,
      Real.sqrt_mul (by positivity) (i : ℝ)]
    ring
  calc _ ≤ (∑ i ∈ range q, 2 * Real.sqrt (2 * (i : ℝ) * Γ' / κ)) * ‖φ 0‖ :=
        (norm_colProj_le_sum_of_interleaved dig hΓ hκ0 hκ addr hC hC₀ D hD hD1 φ h0 hstep q
          le_rfl).2.2
    _ = 2 * Real.sqrt (2 * Γ' / κ) * (∑ i ∈ range q, Real.sqrt i) * ‖φ 0‖ := by rw [hsum]
    _ ≤ 2 * Real.sqrt (2 * Γ' / κ) * (2 / 3 * q * Real.sqrt q) * ‖φ 0‖ := by
        gcongr
        exact sum_range_sqrt_le q
    _ = _ := by ring

end Sequence

end Cslib.Quantum.CompressedOracle
