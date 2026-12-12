/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.Layout
public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.LocalQuery
import CslibFrontier.Crypto.Protocols.UC.Quantum.FreshPair.TableOracle

/-! # The table oracle and the compressed oracle have the same runs

A program that queries a uniformly random table `T` (the table oracle of `FreshPair`) and a program
that queries the compressed database of [Zhandry2019] / [DonFehrMajenzSchaffner2022], placed on the
wires of a closed program by `Layout.lean`, have the same output law, when they make the same
steps. This file proves it through the isometry `J` of `Compressed.lean`, on the purified space
`ψ ⊗ |T⟩` of the table oracle.

* **The table query gate** `tableQueryGate addr T` is `xorGate (tableAnswer addr T)`: XOR of `T x`
  into the `n` output wires when the address wires read `x`, the identity on a junk address. It is
  the purified query `purifiedQuery addr (fun _ _ => xorCtrl) (fun _ => 1)` at `T`
  (`coe_tableQueryGate`, `placedGate_tableQueryGate`), the one `xorCompressedQuery` compresses,
  and it is table-local (`isLocalKraus_tableQueryGate`).
* **The embedding** `DBLayout.bridge Ref hι` (`Jw`): the program's wires `W` sit in the wires `V` of
  the layout along `ι`, avoiding the database and the scratch (`DBLayout.Avoids`). `Jw` is `J`
  (the table `T` to the database `some ∘ T`, then `F` on every register) followed by the dense
  layout of the database, with every other wire `0`. It is an isometry (`DBLayout.norm_bridge`)
  and maps `ψ ⊗ |+⟩^X` to `ψ` on `ι` alone (`DBLayout.bridge_allPlus`).
* **The steps commute with `Jw`**: a gate or a measurement on the program's wires
  (`DBLayout.bridge_same`, `DBLayout.bridge_measure`), a query (`DBLayout.bridge_query`, DFMS
  Theorem 4.3.1 through the layout) and a classical read (`DBLayout.bridge_read`).
* **The coupling** `Couples L ι q r Y Y'` of a family `Y T` with a program `Y'` on the layout, step
  by step. `Y'` is then `DBLocal` (`Couples.dbLocal`) and `Y` is `TableLocal`
  (`Couples.tableLocal`), with the same counts.
* **The invariant (B3)** `Couples.pathMass_eq_histMass`: the purified path functional of `Y` at `φ`
  is the path functional of `Y'` at `Jw φ`. At `φ = ψ ⊗ |+⟩^X`, the mean over uniform `T` of the
  output law of `Y T` from `ψ` is the output law of `Y'` from `Jw (ψ ⊗ |+⟩^X)`
  (`Couples.expect_eq`, `Couples.law_eq`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.tableAnswer`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.tableQueryGate`: the table query gate.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.dbQueryGate`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.purifiedQueryGate`: the query to a database and the
  purified query, as gates.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.Avoids`: the program's wires miss the
  database and the scratch.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.bridgeEmb`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.bridge`: the embedding `Jw`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.Couples`: the coupling of the two programs.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.coe_tableQueryGate`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.placedGate_tableQueryGate`: the table query gate is
  the purified query.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.isLocalKraus_tableQueryGate`: it is table-local.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.norm_bridge`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.bridge_allPlus`: `Jw` is an isometry, and
  its value at the purified state.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.bridge_same`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.bridge_measure`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.bridge_query`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLayout.bridge_read`: the steps commute with `Jw`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.Couples.dbLocal`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.Couples.tableLocal`: the locality of both sides.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.Couples.pathMass_eq_histMass`: the invariant.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.Couples.expect_eq`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.Couples.law_eq`: the output laws agree.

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
open Cslib.Quantum.TableRegister hiding valueProj
open scoped Kronecker

/-! ### Generic facts -/

section Generic

/-- **Extension by zero along an embedding**, as a linear map. -/
noncomputable def embedVecLin {A B : Type} [Fintype A] [DecidableEq B] (e : A ↪ B) :
    EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ B where
  toFun := embedVec e
  map_add' ψ φ := by
    ext w
    simp only [embedVec, WithLp.ofLp_add, PiLp.add_apply]
    generalize (embedEquiv e).symm w = s
    cases s <;> simp
  map_smul' c ψ := by
    ext w
    simp only [embedVec, WithLp.ofLp_smul, PiLp.smul_apply, RingHom.id_apply]
    generalize (embedEquiv e).symm w = s
    cases s <;> simp

theorem embedVecLin_apply {A B : Type} [Fintype A] [DecidableEq B] (e : A ↪ B)
    (ψ : EuclideanSpace ℂ A) : embedVecLin e ψ = embedVec e ψ :=
  rfl

/-- Extending a product state `ψ ⊗ |b₀⟩` by zero is extending `ψ` along `a ↦ e (a, b₀)`. -/
theorem embedVec_prodState_single {A B C : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [DecidableEq C] (e : A × B ↪ C) (b₀ : B) (e₀ : A ↪ C) (he₀ : ∀ a, e₀ a = e (a, b₀))
    (ψ : EuclideanSpace ℂ A) :
    embedVec e (prodState ψ (EuclideanSpace.single b₀ 1)) = embedVec e₀ ψ := by
  ext c
  by_cases hc : ∃ p, e p = c
  · obtain ⟨⟨a, b⟩, rfl⟩ := hc
    rw [embedVec_apply_embed, prodState_apply]
    by_cases hb : b = b₀
    · subst hb
      rw [← he₀, embedVec_apply_embed]
      simp
    · rw [embedVec_apply_of_not]
      · simp [hb]
      · rintro ⟨a', ha'⟩
        rw [he₀] at ha'
        exact hb (congrArg Prod.snd (e.injective ha')).symm
  · rw [embedVec_apply_of_not _ hc, embedVec_apply_of_not]
    rintro ⟨a, ha⟩
    exact hc ⟨(a, b₀), by rw [← he₀, ha]⟩

section Database

variable {X : Type} [Fintype X] [DecidableEq X] {Vx : X → Type} [∀ x, Fintype (Vx x)]
  [∀ x, DecidableEq (Vx x)] {D : Type} [Fintype D] [DecidableEq D]

/-- The entries of `F^{⊗X} · ctrl K · F^{⊗X}` next to a device. -/
theorem FAllD_mul_ctrl_mul_FAllD_apply (K : Database Vx → Matrix D D ℂ) (d d' : D)
    (b b' : Database Vx) :
    (FAllD D Vx * ctrl K * FAllD D Vx) (d, b) (d', b') =
      ∑ b₁, FAll Vx b b₁ * K b₁ d d' * FAll Vx b₁ b' := by
  have h1 : ∀ d₁ b₁, (FAllD D Vx * ctrl K) (d, b) (d₁, b₁) = FAll Vx b b₁ * K b₁ d d₁ := by
    intro d₁ b₁
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single b₁]
      · simp [FAllD, ctrl_apply]
      · intro b₂ _ hb₂
        simp [ctrl_apply, hb₂]
      · simp
    · intro d₂ _ hd₂
      refine Finset.sum_eq_zero fun b₂ _ => ?_
      simp [FAllD, Matrix.one_apply_ne (Ne.symm hd₂)]
    · simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single d']
  · refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [h1]
    simp [FAllD]
  · intro d₁ _ hd₁
    refine Finset.sum_eq_zero fun b₁ _ => ?_
    simp [FAllD, Matrix.one_apply_ne hd₁]
  · simp

end Database

/-- The entries of `(|s₀⟩⟨v| ⊗ 1) M`. -/
theorem single_kronecker_one_mul_apply {S B : Type} [Fintype S] [DecidableEq S] [Fintype B]
    [DecidableEq B] (s₀ v : S) (M : Matrix (S × B) (S × B) ℂ) (s : S) (y : B) (q : S × B) :
    ((Matrix.single s₀ v (1 : ℂ) ⊗ₖ (1 : Matrix B B ℂ)) * M) (s, y) q =
      if s₀ = s then M (v, y) q else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single y]
    · by_cases h : s₀ = s <;> simp [h]
    · intro y₁ _ hy₁
      simp [Matrix.one_apply_ne (Ne.symm hy₁)]
    · simp
  · intro s₁ _ hs₁
    refine Finset.sum_eq_zero fun y₁ _ => ?_
    simp [Ne.symm hs₁]
  · simp

end Generic

/-! ### The query gate of the table oracle -/

section TableQuery

variable {X : Type} {a n : ℕ}

variable (a n) in
/-- The `a + n` wires of a query gate: the `a` address wires, then the `n` output wires next to an
empty reference, the layout of `xorCompressedQuery Unit n`. -/
def addrOutEquiv : (Fin (a + n) → Bool) ≃ (Fin a → Bool) × ((Fin n → Bool) × Unit) :=
  (Fin.appendEquiv a n).symm.trans ((Equiv.refl _).prodCongr (Equiv.prodPUnit _).symm)

theorem addrOutEquiv_apply (z : Fin (a + n) → Bool) :
    addrOutEquiv a n z = (BitString.fstBits z, (BitString.sndBits z, ())) :=
  rfl

/-- The answer of the database `b` to the address string `s`: the value at the address `addr s`,
and `0` when there is no address or the register is empty. -/
def dbAnswer (addr : (Fin a → Bool) → Option X) (b : DenseDB X n) (s : Fin a → Bool) :
    Fin n → Bool :=
  match addr s with
  | some x => (b x).getD fun _ => false
  | none => fun _ => false

/-- The answer of the table `T` to the address string `s`: the value at the address `addr s`, and
`0` when there is no address. -/
def tableAnswer (addr : (Fin a → Bool) → Option X) (T : Table fun _ : X => Fin n → Bool) :
    (Fin a → Bool) → (Fin n → Bool) :=
  fun s => match addr s with
    | some x => T x
    | none => fun _ => false

theorem dbAnswer_some (addr : (Fin a → Bool) → Option X) (T : Table fun _ : X => Fin n → Bool) :
    dbAnswer addr (fun x => some (T x)) = tableAnswer addr T := by
  funext s
  unfold dbAnswer tableAnswer
  cases addr s <;> rfl

theorem eq_xorPerm_iff (f : (Fin a → Bool) → Fin n → Bool) (y z : Fin (a + n) → Bool) :
    y = xorPerm f z ↔ BitString.fstBits y = BitString.fstBits z ∧
      BitString.sndBits y = BitString.sndBits z + f (BitString.fstBits z) := by
  constructor
  · rintro rfl
    exact ⟨fstBits_xorPerm f z, sndBits_xorPerm f z⟩
  · rintro ⟨h1, h2⟩
    rw [← BitString.append_fstBits_sndBits y, h1, h2, xorPerm_apply]

private theorem xorCtrl_unit_apply (o : Option (Fin n → Bool)) (y z : Fin n → Bool) :
    xorCtrl Unit n o (y, ()) (z, ()) = if y = z + o.getD (fun _ => false) then 1 else 0 := by
  have hxor : ∀ v : Fin n → Bool, ((fun i => Bool.xor (y i) (v i)) = z) ↔ y = z + v := by
    intro v
    simp only [funext_iff, Pi.add_apply]
    exact forall_congr' fun i => by cases y i <;> cases z i <;> cases v i <;> decide
  cases o with
  | none =>
    have h0 : z + (fun _ => false : Fin n → Bool) = z := funext fun i => by
      simp only [Pi.add_apply]
      cases z i <;> rfl
    simp only [Option.getD_none, h0, xorCtrl, Option.elim_none, Matrix.one_apply, Prod.mk.injEq,
      and_true]
  | some v =>
    rw [xorCtrl, Option.elim_some, kronecker_apply, xorMat_apply, Matrix.one_apply_eq, mul_one,
      Option.getD_some]
    exact if_congr (hxor v) rfl rfl

/-- **The query to a database is an XOR gate**: on the address and output wires, the classical
query to `b` with `xorCtrl` is the XOR oracle gate of the database's answers. -/
theorem dbQuery_submatrix_addrOutEquiv (addr : (Fin a → Bool) → Option X) (b : DenseDB X n) :
    (dbQuery (V := fun _ : X => Fin n → Bool) addr (fun _ _ => xorCtrl Unit n) (fun _ => 1)
        b).submatrix (addrOutEquiv a n) (addrOutEquiv a n) =
      (xorGate (dbAnswer addr b) : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) := by
  ext y z
  rw [submatrix_apply, addrOutEquiv_apply, addrOutEquiv_apply, xorGate_apply, dbQuery,
    controlled_apply]
  simp only [eq_xorPerm_iff]
  by_cases hi : BitString.fstBits y = BitString.fstBits z
  · rw [ite_eq_left hi, hi]
    simp only [true_and]
    unfold dbAnswer
    cases addr (BitString.fstBits z) with
    | none => exact xorCtrl_unit_apply none _ _
    | some x => exact xorCtrl_unit_apply (b x) _ _
  · rw [ite_eq_right hi, ite_eq_right fun h => hi h.1]

/-- The gate of a query to the database `b` on the `a` address wires and the `n` output wires. -/
noncomputable def dbQueryGate (addr : (Fin a → Bool) → Option X) (b : DenseDB X n) :
    Gate (a + n) :=
  ⟨(dbQuery (V := fun _ : X => Fin n → Bool) addr (fun _ _ => xorCtrl Unit n) (fun _ => 1)
      b).submatrix (addrOutEquiv a n) (addrOutEquiv a n), by
    rw [dbQuery_submatrix_addrOutEquiv]
    exact (xorGate _).property⟩

/-- **The table query gate**: the gate the table oracle applies to the `a` address wires and the
`n` output wires at the table `T`, the XOR oracle gate of the table's answers `tableAnswer addr T`:
XOR of `T x` into the output wires when `addr s = some x`, the identity when `addr s = none`. By
`coe_tableQueryGate` it is the purified query `purifiedQuery addr (fun _ _ => xorCtrl) (fun _ => 1)`
of `Compressed.lean` at `T`, the one `xorCompressedQuery` compresses. -/
noncomputable def tableQueryGate (addr : (Fin a → Bool) → Option X)
    (T : Table fun _ : X => Fin n → Bool) : Gate (a + n) :=
  xorGate (tableAnswer addr T)

theorem tableQueryGate_eq_xorGate (addr : (Fin a → Bool) → Option X)
    (T : Table fun _ : X => Fin n → Bool) :
    tableQueryGate addr T = xorGate (tableAnswer addr T) :=
  rfl

theorem coe_tableQueryGate_eq_xorGate (addr : (Fin a → Bool) → Option X)
    (T : Table fun _ : X => Fin n → Bool) :
    (tableQueryGate addr T : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) =
      xorGate (tableAnswer addr T) :=
  rfl

theorem coe_dbQueryGate (addr : (Fin a → Bool) → Option X) (b : DenseDB X n) :
    (dbQueryGate addr b : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) =
      (dbQuery (V := fun _ : X => Fin n → Bool) addr (fun _ _ => xorCtrl Unit n) (fun _ => 1)
        b).submatrix (addrOutEquiv a n) (addrOutEquiv a n) :=
  rfl

/-- **The table query gate is the purified query** at `T`: on the address and output wires, it is
`purifiedQuery addr (fun _ _ => xorCtrl) (fun _ => 1) T` of `Compressed.lean`. -/
theorem coe_tableQueryGate (addr : (Fin a → Bool) → Option X)
    (T : Table fun _ : X => Fin n → Bool) :
    (tableQueryGate addr T : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) =
      (purifiedQuery (V := fun _ : X => Fin n → Bool) addr (fun _ _ => xorCtrl Unit n)
        (fun _ => 1) T).submatrix (addrOutEquiv a n) (addrOutEquiv a n) := by
  rw [coe_tableQueryGate_eq_xorGate, purifiedQuery_eq_dbQuery, dbQuery_submatrix_addrOutEquiv,
    dbAnswer_some]

/-- The table query gate at `T` is the database query gate at the full database of `T`. -/
theorem tableQueryGate_eq_dbQueryGate (addr : (Fin a → Bool) → Option X)
    (T : Table fun _ : X => Fin n → Bool) :
    tableQueryGate addr T = dbQueryGate addr fun x => some (T x) :=
  Subtype.ext <| by rw [coe_tableQueryGate, coe_dbQueryGate, purifiedQuery_eq_dbQuery]

/-- The purified query `purifiedQuery addr (fun _ _ => xorCtrl) (fun _ => 1)` of `Compressed.lean`
at the table `T`, as a gate on the `a` address wires and the `n` output wires. -/
noncomputable def purifiedQueryGate (addr : (Fin a → Bool) → Option X)
    (T : Table fun _ : X => Fin n → Bool) : Gate (a + n) :=
  ⟨(purifiedQuery (V := fun _ : X => Fin n → Bool) addr (fun _ _ => xorCtrl Unit n) (fun _ => 1)
      T).submatrix (addrOutEquiv a n) (addrOutEquiv a n),
    coe_tableQueryGate addr T ▸ (tableQueryGate addr T).property⟩

theorem tableQueryGate_eq_purifiedQueryGate (addr : (Fin a → Bool) → Option X)
    (T : Table fun _ : X => Fin n → Bool) :
    tableQueryGate addr T = purifiedQueryGate addr T :=
  Subtype.ext (coe_tableQueryGate addr T)

/-- **The placed table query family is the purified query**: placed on the wires `w`, the family
of table query gates is the placed purified query `purifiedQuery addr (fun _ _ => xorCtrl)
(fun _ => 1)` at each table `T`. -/
theorem placedGate_tableQueryGate (Ref : Type) [DecidableEq Ref] {W : Type} [Wires W]
    (w : Fin (a + n) ↪ W) (addr : (Fin a → Bool) → Option X) :
    (fun T => placedGate Ref w (tableQueryGate addr T)) =
      fun T => placedGate Ref w (purifiedQueryGate addr T) :=
  funext fun T => by rw [tableQueryGate_eq_purifiedQueryGate]

end TableQuery

/-! ### An operator on one register, on the valid database wires -/

section DenseRegister

variable {X : Type} [Fintype X] [LinearOrder X] {n : ℕ}

/-- On the valid database wires, an operator on register `x` that is `M` on the valid wires of the
register is `M` on register `x`. -/
theorem tableOp_blockEmbed_dbEmbed (x : X)
    (M : Matrix (Option (Fin n → Bool)) (Option (Fin n → Bool)) ℂ)
    (N : Matrix (EmbCompl (regEmbed n)) (EmbCompl (regEmbed n)) ℂ) (b b' : DenseDB X n) :
    tableOp (W := fun _ : X => Fin (n + 1) → Bool) x (blockEmbed (regEmbed n) M N)
        (dbEmbed X n b) (dbEmbed X n b') =
      tableOp (W := fun _ : X => Option (Fin n → Bool)) x M b b' := by
  rw [tableOp_apply, tableOp_apply]
  refine if_congr ?_ (blockEmbed_apply_embed (e := regEmbed n) _ _ (b x) (b' x)) rfl
  simp only [Function.update_eq_iff, true_and, dbEmbed_apply, EmbeddingLike.apply_eq_iff_eq]

/-- Such an operator has no entries from the valid database wires to the junk ones. -/
theorem exists_dbEmbed_of_tableOp_blockEmbed_ne_zero (x : X)
    (M : Matrix (Option (Fin n → Bool)) (Option (Fin n → Bool)) ℂ)
    (N : Matrix (EmbCompl (regEmbed n)) (EmbCompl (regEmbed n)) ℂ) {y : DenseWires X n}
    {b' : DenseDB X n}
    (h : tableOp (W := fun _ : X => Fin (n + 1) → Bool) x (blockEmbed (regEmbed n) M N) y
      (dbEmbed X n b') ≠ 0) : ∃ b, dbEmbed X n b = y := by
  rw [exists_dbEmbed_eq_iff]
  intro x'
  by_contra hy
  rw [tableOp_apply] at h
  split_ifs at h with hu
  · rw [Function.update_eq_iff] at hu
    by_cases hyx : x' = x
    · rw [hyx] at hy
      exact h (blockEmbed_apply_compl_embed (e := regEmbed n) _ _ ⟨y x, hy⟩ (b' x))
    · exact hy ⟨b' x', (hu.2 x' hyx).symm⟩
  · exact h rfl

end DenseRegister

/-! ### The program's wires inside the wires of the layout -/

section Wires

variable {W : Type} [Wires W] {V : Type} [Wires V] (ι : W ↪ V)

/-- The positions in the register of `V` of the program's wires `ι`. -/
def progPos : Fin (Wires.card W) ↪ Fin (Wires.card V) :=
  ((Wires.equiv (W := W)).symm.toEmbedding.trans ι).trans (Wires.equiv (W := V)).toEmbedding

@[simp] theorem progPos_equiv (w : W) :
    progPos ι (Wires.equiv (W := W) w) = Wires.equiv (W := V) (ι w) := by
  simp [progPos]

/-- The wires `ι ∘ w` sit at the positions of `w`, moved by `progPos`. -/
theorem trans_equiv_apply {k : ℕ} (w : Fin k ↪ W) (i : Fin k) :
    ((w.trans ι).trans (Wires.equiv (W := V)).toEmbedding) i =
      progPos ι ((w.trans (Wires.equiv (W := W)).toEmbedding) i) := by
  simp

theorem trans_equiv_eq {k : ℕ} (w : Fin k ↪ W) :
    (w.trans ι).trans (Wires.equiv (W := V)).toEmbedding =
      (w.trans (Wires.equiv (W := W)).toEmbedding).trans (progPos ι) :=
  Function.Embedding.ext (trans_equiv_apply ι w)

end Wires

namespace DBLayout

variable {W : Type} [Wires W] {V : Type} [Wires V] {X : Type}
  {n : ℕ} (L : DBLayout V X n) (ι : W ↪ V)

/-- **The program's wires are not the oracle's**: the embedding `ι` of the program's wires misses
the database and the scratch of the layout. -/
def Avoids : Prop :=
  ∀ w, (∀ p, ι w ≠ L.db p) ∧ ∀ j, ι w ≠ L.scr j

variable {L ι}

omit [Wires W] in
/-- The query wires `ι ∘ aw` and `ι ∘ ow` are disjoint, so `aw` and `ow` are. -/
theorem QueryWires.ne_of_trans {a : ℕ} {aw : Fin a ↪ W} {ow : Fin n ↪ W}
    (hq : L.QueryWires (aw.trans ι) (ow.trans ι)) (i : Fin a) (j : Fin n) : aw i ≠ ow j :=
  fun h => hq.2.2 i j (by simp [h])

omit [Wires W] in
/-- The program's wires on `ι` are not the oracle's. -/
theorem Avoids.ownsNot (hι : L.Avoids ι) {k : ℕ} (w : Fin k ↪ W) : L.OwnsNot (w.trans ι) :=
  ⟨fun i p => (hι (w i)).1 p, fun i j => (hι (w i)).2 j⟩

theorem Avoids.progPos_ne_dbPos (hι : L.Avoids ι) (i : Fin (Wires.card W))
    (p : X × Fin (n + 1)) : progPos ι i ≠ L.dbPos p := by
  intro h
  simp only [progPos, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, dbPos_apply] at h
  exact (hι _).1 p ((Wires.equiv (W := V)).injective h)

theorem Avoids.progPos_ne_scrPos (hι : L.Avoids ι) (i : Fin (Wires.card W)) (j : Fin n) :
    progPos ι i ≠ L.scrPos j := by
  intro h
  simp only [progPos, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, scrPos_apply] at h
  exact (hι _).2 j ((Wires.equiv (W := V)).injective h)

variable (L ι)

/-- **A basis state of the layout from the program's wires and the database wires**: `zW` on the
wires `ι`, `y` on the database wires, and `0` on every other wire (the scratch among them). -/
noncomputable def assemble (zW : Fin (Wires.card W) → Bool) (y : DenseWires X n) :
    Fin (Wires.card V) → Bool :=
  Function.extend (progPos ι) zW (Function.extend L.dbPos (fun p => y p.1 p.2) fun _ => false)

@[simp] theorem assemble_progPos (zW : Fin (Wires.card W) → Bool) (y : DenseWires X n)
    (i : Fin (Wires.card W)) : L.assemble ι zW y (progPos ι i) = zW i :=
  (progPos ι).injective.extend_apply _ _ _

theorem assemble_comp_progPos (zW : Fin (Wires.card W) → Bool) (y : DenseWires X n) :
    L.assemble ι zW y ∘ progPos ι = zW :=
  funext fun i => L.assemble_progPos ι zW y i

theorem assemble_comp_trans (zW : Fin (Wires.card W) → Bool) (y : DenseWires X n) {k : ℕ}
    (A : Fin k ↪ Fin (Wires.card W)) : L.assemble ι zW y ∘ (A.trans (progPos ι)) = zW ∘ A :=
  funext fun i => L.assemble_progPos ι zW y (A i)

theorem assemble_of_not (zW : Fin (Wires.card W) → Bool) (y : DenseWires X n)
    {j : Fin (Wires.card V)} (h1 : ¬∃ i, progPos ι i = j) (h2 : ¬∃ p, L.dbPos p = j) :
    L.assemble ι zW y j = false := by
  rw [assemble, Function.extend_apply' _ _ _ h1, Function.extend_apply' _ _ _ h2]

variable {L ι}

theorem Avoids.assemble_dbPos (hι : L.Avoids ι) (zW : Fin (Wires.card W) → Bool)
    (y : DenseWires X n) (p : X × Fin (n + 1)) : L.assemble ι zW y (L.dbPos p) = y p.1 p.2 := by
  rw [assemble, Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hι.progPos_ne_dbPos i p hi,
    L.dbPos.injective.extend_apply]

theorem Avoids.dbWires_assemble (hι : L.Avoids ι) (zW : Fin (Wires.card W) → Bool)
    (y : DenseWires X n) : L.dbWires (L.assemble ι zW y) = y :=
  funext fun x => funext fun i => hι.assemble_dbPos zW y (x, i)

theorem Avoids.scrBits_assemble (hι : L.Avoids ι) (zW : Fin (Wires.card W) → Bool)
    (y : DenseWires X n) : L.scrBits (L.assemble ι zW y) = fun _ => false :=
  funext fun j => L.assemble_of_not ι zW y (fun ⟨i, hi⟩ => hι.progPos_ne_scrPos i j hi)
    fun ⟨p, hp⟩ => L.db_ne_scr p j ((Wires.equiv (W := V)).injective hp)

/-- A basis state that is `0` off the program's wires and the database wires is assembled from its
own wires. -/
theorem Avoids.eq_assemble (hι : L.Avoids ι) {z : Fin (Wires.card V) → Bool}
    (h0 : ∀ j, (¬∃ i, progPos ι i = j) → (¬∃ p, L.dbPos p = j) → z j = false) :
    z = L.assemble ι (z ∘ progPos ι) (L.dbWires z) := by
  funext j
  by_cases h1 : ∃ i, progPos ι i = j
  · obtain ⟨i, rfl⟩ := h1
    rw [assemble_progPos]
    rfl
  · by_cases h2 : ∃ p, L.dbPos p = j
    · obtain ⟨p, rfl⟩ := h2
      rw [hι.assemble_dbPos]
      rfl
    · rw [L.assemble_of_not ι _ _ h1 h2, h0 j h1 h2]

/-- Off the positions of the wires `A`, two assembled basis states agree iff the program's wires
agree off `A` and the database wires agree. -/
theorem Avoids.assemble_agree_iff (hι : L.Avoids ι) {k : ℕ} (A : Fin k ↪ Fin (Wires.card W))
    (zW zW' : Fin (Wires.card W) → Bool) (y y' : DenseWires X n) :
    (∀ j, (¬∃ i, (A.trans (progPos ι)) i = j) → L.assemble ι zW y j = L.assemble ι zW' y' j) ↔
      (∀ j, (¬∃ i, A i = j) → zW j = zW' j) ∧ y = y' := by
  simp only [Function.Embedding.trans_apply]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, funext fun x => funext fun i => ?_⟩
    · have := h (progPos ι j) fun ⟨i, hi⟩ => hj ⟨i, (progPos ι).injective hi⟩
      rwa [assemble_progPos, assemble_progPos] at this
    · have := h (L.dbPos (x, i)) fun ⟨i', hi'⟩ => hι.progPos_ne_dbPos _ _ hi'
      rwa [hι.assemble_dbPos, hι.assemble_dbPos] at this
  · rintro ⟨h1, rfl⟩ j hj
    by_cases hp : ∃ i, progPos ι i = j
    · obtain ⟨i, rfl⟩ := hp
      rw [assemble_progPos, assemble_progPos]
      exact h1 i fun ⟨i', hi'⟩ => hj ⟨i', by rw [hi']⟩
    · by_cases hd : ∃ p, L.dbPos p = j
      · obtain ⟨p, rfl⟩ := hd
        rw [hι.assemble_dbPos, hι.assemble_dbPos]
      · rw [L.assemble_of_not ι _ _ hp hd, L.assemble_of_not ι _ _ hp hd]

/-- Off the positions of the wires `A` and all the database wires, two assembled basis states
agree iff the program's wires agree off `A`. -/
theorem Avoids.assemble_agree_db_iff (hι : L.Avoids ι) {k : ℕ} (A : Fin k ↪ Fin (Wires.card W))
    (zW zW' : Fin (Wires.card W) → Bool) (y y' : DenseWires X n) :
    (∀ j, ¬((∃ i, progPos ι (A i) = j) ∨ ∃ p, L.dbPos p = j) →
      L.assemble ι zW y j = L.assemble ι zW' y' j) ↔
      ∀ j, (¬∃ i, A i = j) → zW j = zW' j := by
  constructor
  · intro h j hj
    have := h (progPos ι j) fun hor => hor.elim (fun ⟨i, hi⟩ => hj ⟨i, (progPos ι).injective hi⟩)
      fun ⟨p, hp⟩ => hι.progPos_ne_dbPos j p hp.symm
    rwa [assemble_progPos, assemble_progPos] at this
  · intro h j hj
    obtain ⟨hj1, hj2⟩ := not_or.1 hj
    by_cases hp : ∃ i, progPos ι i = j
    · obtain ⟨i, rfl⟩ := hp
      rw [assemble_progPos, assemble_progPos]
      exact h i fun ⟨i', hi'⟩ => hj1 ⟨i', by rw [hi']⟩
    · rw [L.assemble_of_not ι _ _ hp hj2, L.assemble_of_not ι _ _ hp hj2]

/-- Off the scratch and the database, two assembled basis states agree iff the program's wires
agree. -/
theorem Avoids.offSD_assemble_eq_iff (hι : L.Avoids ι) (zW zW' : Fin (Wires.card W) → Bool)
    (y y' : DenseWires X n) :
    ((fun j : L.OffSD => L.assemble ι zW y j.val) = fun j => L.assemble ι zW' y' j.val) ↔
      zW = zW' := by
  constructor
  · intro h
    funext i
    have hi : ¬∃ s, L.sdPos s = progPos ι i := by
      rintro ⟨k | p, hk⟩
      · exact hι.progPos_ne_scrPos i k hk.symm
      · exact hι.progPos_ne_dbPos i p hk.symm
    have := congrFun h ⟨progPos ι i, hi⟩
    simpa only [assemble_progPos] using this
  · rintro rfl
    funext j
    by_cases hp : ∃ i, progPos ι i = j.val
    · obtain ⟨i, hi⟩ := hp
      rw [← hi, assemble_progPos, assemble_progPos]
    · have hd : ¬∃ p, L.dbPos p = j.val := fun ⟨p, hp'⟩ => j.property ⟨Sum.inr p, hp'⟩
      rw [L.assemble_of_not ι _ _ hp hd, L.assemble_of_not ι _ _ hp hd]

/-! #### The wires of a query -/

section QueryWires

variable [Fintype X] [LinearOrder X] {a : ℕ} {aw : Fin a ↪ W} {ow : Fin n ↪ W}

omit [Wires W] [LinearOrder X] in
variable (L) in
/-- The address and output wires of the query gate on `V` are the program's wires `aw ++ ow`,
moved by `ι`. -/
theorem queryEmb_castAdd (hq : L.QueryWires (aw.trans ι) (ow.trans ι)) (i : Fin (a + n)) :
    L.queryEmb (aw.trans ι) (ow.trans ι) hq (Fin.castAdd _ i) =
      ι (appendEmb aw ow hq.ne_of_trans i) := by
  rw [queryEmb, appendEmb_castAdd]
  induction i using Fin.addCases with
  | left i =>
    rw [appendEmb_castAdd, appendEmb_castAdd]
    rfl
  | right i =>
    rw [appendEmb_natAdd, appendEmb_natAdd]
    rfl

omit [LinearOrder X] in
/-- **The positions of the query gate on `V`** are those of the program's address and output
wires and all the database wires. -/
theorem exists_queryPos_iff (hq : L.QueryWires (aw.trans ι) (ow.trans ι))
    (j : Fin (Wires.card V)) :
    (∃ i, ((L.queryEmb (aw.trans ι) (ow.trans ι) hq).trans (Wires.equiv (W := V)).toEmbedding) i =
        j) ↔
      (∃ i, progPos ι (((appendEmb aw ow hq.ne_of_trans).trans
        (Wires.equiv (W := W)).toEmbedding) i) = j) ∨ ∃ p, L.dbPos p = j := by
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      refine Or.inl ⟨i, ?_⟩
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, progPos_equiv,
        L.queryEmb_castAdd hq]
    | right k =>
      refine Or.inr ?_
      obtain ⟨⟨x', i'⟩, rfl⟩ := finProdFinEquiv.surjective k
      obtain ⟨x, rfl⟩ := (Fintype.equivFin X).surjective x'
      refine ⟨(x, i'), ?_⟩
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, queryEmb,
        appendEmb_natAdd, dbEnum_finProdFinEquiv, dbPos_apply]
  · rintro (⟨i, rfl⟩ | ⟨⟨x, i'⟩, rfl⟩)
    · refine ⟨Fin.castAdd _ i, ?_⟩
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, progPos_equiv,
        L.queryEmb_castAdd hq]
    · refine ⟨Fin.natAdd _ (finProdFinEquiv (Fintype.equivFin X x, i')), ?_⟩
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, queryEmb,
        appendEmb_natAdd, dbEnum_finProdFinEquiv, dbPos_apply]

omit [LinearOrder X] in
/-- **The query gate's wires in an assembled basis state**: the program's address and output
wires, and the database. -/
theorem Avoids.queryWiresEquiv_assemble (hι : L.Avoids ι)
    (hq : L.QueryWires (aw.trans ι) (ow.trans ι)) (zW : Fin (Wires.card W) → Bool)
    (b : DenseDB X n) :
    queryWiresEquiv X a n (L.assemble ι zW (dbEmbed X n b) ∘
        ((L.queryEmb (aw.trans ι) (ow.trans ι) hq).trans (Wires.equiv (W := V)).toEmbedding)) =
      ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool)
        ((addrOutEquiv a n (zW ∘ ((appendEmb aw ow hq.ne_of_trans).trans
            (Wires.equiv (W := W)).toEmbedding))).1,
          (addrOutEquiv a n (zW ∘ ((appendEmb aw ow hq.ne_of_trans).trans
            (Wires.equiv (W := W)).toEmbedding))).2, b) := by
  have hdb := L.queryWiresEquiv_comp_queryEmb (aw.trans ι) (ow.trans ι) hq
    (L.assemble ι zW (dbEmbed X n b))
  rw [hι.dbWires_assemble] at hdb
  have hpos : ∀ i : Fin (a + n), L.assemble ι zW (dbEmbed X n b)
      (Wires.equiv (W := V) (L.queryEmb (aw.trans ι) (ow.trans ι) hq (Fin.castAdd _ i))) =
      zW (Wires.equiv (W := W) (appendEmb aw ow hq.ne_of_trans i)) := by
    intro i
    rw [L.queryEmb_castAdd hq, ← progPos_equiv, assemble_progPos]
  exact Prod.ext (funext fun i => hpos (Fin.castAdd n i))
    (Prod.ext (Prod.ext (funext fun i => hpos (Fin.natAdd a i)) rfl) hdb)

end QueryWires

/-! #### The embedding of the basis states -/

variable (Ref : Type)

/-- Caller wire values in a basis coordinate of the device and an oracle database. -/
abbrev callerBits {B : Type} (p : ClosedDev W Ref × B) : Fin (Wires.card W) → Bool := p.1.1

/-- Reference component in a basis coordinate of the device and an oracle database. -/
abbrev callerRef {B : Type} (p : ClosedDev W Ref × B) : Ref := p.1.2

/-- **The embedding of the basis states** of the program's register with the reference, next to a
database, into the register of `V`: the program's wires on `ι`, the database on the database wires
in the dense layout, and every other wire `0`. -/
noncomputable def bridgeEmb (hι : L.Avoids ι) :
    ClosedDev W Ref × DenseDB X n ↪ ClosedDev V Ref where
  toFun p :=
    (L.assemble ι (callerBits (W := W) Ref p) (dbEmbed X n p.2),
      callerRef (W := W) Ref p)
  inj' := by
    rintro ⟨⟨z, r⟩, b⟩ ⟨⟨z', r'⟩, b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have hz : z = z' := by
      rw [← L.assemble_comp_progPos ι z (dbEmbed X n b), h1, L.assemble_comp_progPos]
    have hb : b = b' := (dbEmbed X n).injective (by
      rw [← hι.dbWires_assemble z (dbEmbed X n b), h1, hι.dbWires_assemble])
    rw [hz, hb]

theorem bridgeEmb_apply (hι : L.Avoids ι) (p : ClosedDev W Ref × DenseDB X n) :
    bridgeEmb Ref hι p =
      (L.assemble ι (callerBits (W := W) Ref p) (dbEmbed X n p.2),
      callerRef (W := W) Ref p) :=
  rfl

/-- A basis state that is `0` off the program's wires and the database wires, and whose database
wires are valid, is in the range of the embedding. -/
theorem Avoids.exists_bridgeEmb_eq (hι : L.Avoids ι) {c : ClosedDev V Ref}
    (h0 : ∀ j, (¬∃ i, progPos ι i = j) → (¬∃ p, L.dbPos p = j) → c.1 j = false)
    (hb : ∃ b, dbEmbed X n b = L.dbWires c.1) : ∃ p, bridgeEmb Ref hι p = c := by
  obtain ⟨b, hb⟩ := hb
  refine ⟨((c.1 ∘ progPos ι, c.2), b), ?_⟩
  rw [bridgeEmb_apply, hb, ← hι.eq_assemble h0]

/-- A basis state that agrees with an assembled one off a set `S` of positions, is `0` on the
positions of `S` off the program's wires and the database wires, and whose database wires are
valid, is in the range of the embedding. -/
theorem Avoids.exists_bridgeEmb_eq_of_agree (hι : L.Avoids ι) {c : ClosedDev V Ref}
    {zW : Fin (Wires.card W) → Bool} {y : DenseWires X n} (S : Fin (Wires.card V) → Prop)
    (hS : ∀ j, S j → (¬∃ i, progPos ι i = j) → (¬∃ p, L.dbPos p = j) → c.1 j = false)
    (hag : ∀ j, ¬S j → c.1 j = L.assemble ι zW y j)
    (hb : ∃ b, dbEmbed X n b = L.dbWires c.1) : ∃ p, bridgeEmb Ref hι p = c :=
  hι.exists_bridgeEmb_eq Ref (fun j h1 h2 => by
    by_cases hj : S j
    · exact hS j hj h1 h2
    · rw [hag j hj, L.assemble_of_not ι _ _ h1 h2]) hb

/-- The program's register alone: `ψ` on the wires `ι`, every other wire `0`. -/
noncomputable def devEmb (hι : L.Avoids ι) : ClosedDev W Ref ↪ ClosedDev V Ref where
  toFun d := bridgeEmb Ref hι (d, fun _ => none)
  inj' _ _ h := congrArg Prod.fst ((bridgeEmb Ref hι).injective h)

variable [Fintype X] [LinearOrder X] [Fintype Ref] [DecidableEq Ref]

/-- **The embedding `Jw` of the purified oracle into the layout**: the isometry `J` of
`Compressed.lean` (a table `T` goes to the database `some ∘ T`, then `F` on every register),
followed by the dense layout of the database and the placement of the program's wires on `ι`, with
every other wire `0`. -/
noncomputable def bridge (hι : L.Avoids ι) :
    EuclideanSpace ℂ (ClosedDev W Ref × Table (fun _ : X => Fin n → Bool)) →ₗ[ℂ]
      EuclideanSpace ℂ (ClosedDev V Ref) :=
  (embedVecLin (bridgeEmb Ref hι)).comp
    (J (ClosedDev W Ref) (fun _ : X => Fin n → Bool)).toEuclideanLin

theorem bridge_apply (hι : L.Avoids ι)
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table (fun _ : X => Fin n → Bool))) :
    bridge Ref hι φ = embedVec (bridgeEmb Ref hι)
      ((J (ClosedDev W Ref) (fun _ : X => Fin n → Bool)).toEuclideanLin φ) :=
  rfl

/-- **`Jw` is an isometry.** -/
theorem norm_bridge (hι : L.Avoids ι)
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table (fun _ : X => Fin n → Bool))) :
    ‖bridge Ref hι φ‖ = ‖φ‖ := by
  rw [bridge_apply, norm_embedVec, norm_J_apply]

/-- **`Jw` maps the purified state to the program's state alone**: `Jw (ψ ⊗ |+⟩^X)` is `ψ` on the
wires `ι` and `0` on every other wire (the database is empty, `|⊥ … ⊥⟩ = |0⟩`). -/
theorem bridge_allPlus (hι : L.Avoids ι) (ψ : EuclideanSpace ℂ (ClosedDev W Ref)) :
    bridge Ref hι (PurifiedOracle.allPlus ψ) = embedVec (devEmb Ref hι) ψ := by
  rw [bridge_apply, J_allPlus, initDB]
  exact embedVec_prodState_single _ _ _ (fun _ => rfl) ψ

theorem norm_bridge_allPlus (hι : L.Avoids ι) {ψ : EuclideanSpace ℂ (ClosedDev W Ref)}
    (hψ : ‖ψ‖ = 1) : ‖bridge Ref hι (PurifiedOracle.allPlus ψ)‖ = 1 := by
  rw [norm_bridge, PurifiedOracle.norm_allPlus, hψ]

/-! #### The steps through the embedding -/

/-- **The intertwining criterion**: an operator `B` on the layout that is `M` on the range of the
embedding and has no entries from the range out of it, with `M J = J K`, maps `Jw φ` to
`Jw (K φ)`. -/
private theorem bridge_intertwine (hι : L.Avoids ι)
    {B : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    {M : Matrix (ClosedDev W Ref × DenseDB X n) (ClosedDev W Ref × DenseDB X n) ℂ}
    {K : Matrix (ClosedDev W Ref × Table (fun _ : X => Fin n → Bool))
      (ClosedDev W Ref × Table (fun _ : X => Fin n → Bool)) ℂ}
    (h1 : ∀ p p', B (bridgeEmb Ref hι p) (bridgeEmb Ref hι p') = M p p')
    (h2 : ∀ (c : EmbCompl (bridgeEmb Ref hι)) p', B c.val (bridgeEmb Ref hι p') = 0)
    (hMJ : M * J (ClosedDev W Ref) (fun _ : X => Fin n → Bool) =
      J (ClosedDev W Ref) (fun _ : X => Fin n → Bool) * K)
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table (fun _ : X => Fin n → Bool))) :
    B.toEuclideanLin (bridge Ref hι φ) = bridge Ref hι (K.toEuclideanLin φ) := by
  rw [bridge_apply, bridge_apply, toEuclideanLin_embedVec_of_apply h1 h2]
  exact congrArg (embedVec _) (by
    simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
      congrArg (fun A : Matrix _ _ ℂ => A.toEuclideanLin φ) hMJ)

/-! ##### Gates and measurements of the program's wires -/

omit [LinearOrder X] [Fintype Ref] in
theorem Avoids.placedGate_bridgeEmb (hι : L.Avoids ι) {k : ℕ} (w : Fin k ↪ W) (U : Gate k)
    (p p' : ClosedDev W Ref × DenseDB X n) :
    placedGate Ref (w.trans ι) U (bridgeEmb Ref hι p) (bridgeEmb Ref hι p') =
      onDevice (W := fun _ : X => Option (Fin n → Bool)) (placedGate Ref w U) p p' := by
  obtain ⟨⟨z, r⟩, b⟩ := p
  obtain ⟨⟨z', r'⟩, b'⟩ := p'
  have key := hι.assemble_agree_iff (w.trans (Wires.equiv (W := W)).toEmbedding) z z'
    (dbEmbed X n b) (dbEmbed X n b')
  rw [bridgeEmb_apply, bridgeEmb_apply]
  dsimp only [callerBits, callerRef]
  rw [placedGate, kronecker_apply, trans_equiv_eq, place_apply, onDevice, kronecker_apply,
    placedGate, kronecker_apply, place_apply, L.assemble_comp_trans, L.assemble_comp_trans]
  split_ifs with h1 h2 h2
  · obtain ⟨-, hdb⟩ := key.1 h1
    rw [(dbEmbed X n).injective hdb, Matrix.one_apply_eq, mul_one]
  · exact absurd (key.1 h1).1 h2
  · by_cases hb : b = b'
    · exact absurd (key.2 ⟨h2, by rw [hb]⟩) h1
    · rw [Matrix.one_apply_ne hb, mul_zero, zero_mul]
  · simp

omit [Fintype X] [LinearOrder X] [Fintype Ref] in
theorem Avoids.placedGate_compl (hι : L.Avoids ι) {k : ℕ} (w : Fin k ↪ W) (U : Gate k)
    (c : EmbCompl (bridgeEmb Ref hι)) (p' : ClosedDev W Ref × DenseDB X n) :
    placedGate Ref (w.trans ι) U c.val (bridgeEmb Ref hι p') = 0 := by
  obtain ⟨⟨zc, rc⟩, hc⟩ := c
  obtain ⟨⟨z', r'⟩, b'⟩ := p'
  by_contra hne
  apply hc
  rw [bridgeEmb_apply, placedGate, kronecker_apply, trans_equiv_eq, place_apply] at hne
  dsimp only [callerBits, callerRef] at hne
  split_ifs at hne with hag
  · refine hι.exists_bridgeEmb_eq_of_agree Ref
      (fun j => ∃ i, ((w.trans (Wires.equiv (W := W)).toEmbedding).trans (progPos ι)) i = j)
      ?_ hag ⟨b', ?_⟩
    · rintro j ⟨i, rfl⟩ h1 -
      exact absurd ⟨_, (Function.Embedding.trans_apply _ _ _).symm⟩ h1
    · funext x i
      refine ((hag (L.dbPos (x, i)) ?_).trans (hι.assemble_dbPos z' _ (x, i))).symm
      rintro ⟨i', hi'⟩
      exact hι.progPos_ne_dbPos _ (x, i) ((Function.Embedding.trans_apply _ _ _).symm.trans hi')
  · exact absurd (zero_mul _) hne

/-- **A gate on the program's wires commutes with `Jw`.** -/
theorem bridge_same (hι : L.Avoids ι) {k : ℕ} (w : Fin k ↪ W) (U : Gate k)
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table (fun _ : X => Fin n → Bool))) :
    (placedGate Ref (w.trans ι) U).toEuclideanLin (bridge Ref hι φ) =
      bridge Ref hι ((onDevice (placedGate Ref w U)).toEuclideanLin φ) :=
  bridge_intertwine Ref hι (hι.placedGate_bridgeEmb Ref w U) (hι.placedGate_compl Ref w U)
    (onDevice_mul_J _) φ

omit [LinearOrder X] [Fintype Ref] in
theorem Avoids.placedOutcome_bridgeEmb (hι : L.Avoids ι) {k : ℕ} (w : Fin k ↪ W)
    (x : Fin k → Bool) (p p' : ClosedDev W Ref × DenseDB X n) :
    placedOutcome Ref (w.trans ι) x (bridgeEmb Ref hι p) (bridgeEmb Ref hι p') =
      onDevice (W := fun _ : X => Option (Fin n → Bool)) (placedOutcome Ref w x) p p' := by
  obtain ⟨⟨z, r⟩, b⟩ := p
  obtain ⟨⟨z', r'⟩, b'⟩ := p'
  rw [bridgeEmb_apply, bridgeEmb_apply]
  dsimp only [callerBits, callerRef]
  rw [placedOutcome, kronecker_apply, outcomeProjection_eq_diagonal, onDevice, kronecker_apply,
    placedOutcome, kronecker_apply, outcomeProjection_eq_diagonal]
  simp only [diagonal_apply, trans_equiv_eq, L.assemble_comp_trans]
  by_cases hz : z = z'
  · subst hz
    by_cases hb : b = b'
    · subst hb
      simp
    · have hne : L.assemble ι z (dbEmbed X n b) ≠ L.assemble ι z (dbEmbed X n b') := fun h =>
        hb ((dbEmbed X n).injective (by
          rw [← hι.dbWires_assemble z (dbEmbed X n b), h, hι.dbWires_assemble]))
      simp [hne, hb]
  · have hne : L.assemble ι z (dbEmbed X n b) ≠ L.assemble ι z' (dbEmbed X n b') := fun h =>
      hz (by rw [← L.assemble_comp_progPos ι z (dbEmbed X n b), h, L.assemble_comp_progPos])
    simp [hne, hz]

/-- **A measurement of the program's wires commutes with `Jw`.** -/
theorem bridge_measure (hι : L.Avoids ι) {k : ℕ} (w : Fin k ↪ W) (x : Fin k → Bool)
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table (fun _ : X => Fin n → Bool))) :
    (placedOutcome Ref (w.trans ι) x).toEuclideanLin (bridge Ref hι φ) =
      bridge Ref hι ((onDevice (placedOutcome Ref w x)).toEuclideanLin φ) := by
  refine bridge_intertwine Ref hι (hι.placedOutcome_bridgeEmb Ref w x) (fun c p' => ?_)
    (onDevice_mul_J _) φ
  rw [placedOutcome_eq, outcomeProjection_eq_diagonal]
  exact diagonal_apply_ne _ fun h => c.property ⟨p', h.symm⟩

/-! ##### The query -/

section Query

variable {a : ℕ} {aw : Fin a ↪ W} {ow : Fin n ↪ W}

theorem Avoids.placedGate_query_bridgeEmb (hι : L.Avoids ι)
    (hq : L.QueryWires (aw.trans ι) (ow.trans ι)) (addr : (Fin a → Bool) → Option X)
    (p p' : ClosedDev W Ref × DenseDB X n) :
    placedGate Ref (L.queryEmb (aw.trans ι) (ow.trans ι) hq) (queryGate n addr)
        (bridgeEmb Ref hι p) (bridgeEmb Ref hι p') =
      (FAllD (ClosedDev W Ref) (fun _ : X => Fin n → Bool) *
        ctrl (fun b => placedGate Ref (appendEmb aw ow hq.ne_of_trans) (dbQueryGate addr b)) *
        FAllD (ClosedDev W Ref) (fun _ : X => Fin n → Bool)) p p' := by
  obtain ⟨⟨z, r⟩, b⟩ := p
  obtain ⟨⟨z', r'⟩, b'⟩ := p'
  have hcond : (∀ j, (¬∃ i, ((L.queryEmb (aw.trans ι) (ow.trans ι) hq).trans
        (Wires.equiv (W := V)).toEmbedding) i = j) →
        L.assemble ι z (dbEmbed X n b) j = L.assemble ι z' (dbEmbed X n b') j) ↔
      ∀ j, (¬∃ i, ((appendEmb aw ow hq.ne_of_trans).trans (Wires.equiv (W := W)).toEmbedding) i =
        j) → z j = z' j := by
    rw [← hι.assemble_agree_db_iff _ z z' (dbEmbed X n b) (dbEmbed X n b')]
    exact forall_congr' fun j => imp_congr_left (not_congr (exists_queryPos_iff hq j))
  have hentry : (queryGate n addr : Matrix _ _ ℂ)
      (L.assemble ι z (dbEmbed X n b) ∘
        ((L.queryEmb (aw.trans ι) (ow.trans ι) hq).trans (Wires.equiv (W := V)).toEmbedding))
      (L.assemble ι z' (dbEmbed X n b') ∘
        ((L.queryEmb (aw.trans ι) (ow.trans ι) hq).trans (Wires.equiv (W := V)).toEmbedding)) =
      ∑ b₁, FAll (fun _ : X => Fin n → Bool) b b₁ *
        dbQuery (V := fun _ : X => Fin n → Bool) addr (fun _ _ => xorCtrl Unit n) (fun _ => 1) b₁
          (addrOutEquiv a n (z ∘ ((appendEmb aw ow hq.ne_of_trans).trans
            (Wires.equiv (W := W)).toEmbedding)))
          (addrOutEquiv a n (z' ∘ ((appendEmb aw ow hq.ne_of_trans).trans
            (Wires.equiv (W := W)).toEmbedding))) *
        FAll (fun _ : X => Fin n → Bool) b₁ b' := by
    rw [queryGate_coe, submatrix_apply, hι.queryWiresEquiv_assemble, hι.queryWiresEquiv_assemble,
      denseQuery, embedOp, blockEmbed_apply_embed]
    change tableQuery (V := fun _ : X => Fin n → Bool) addr (fun _ _ => xorCtrl Unit n)
      (fun _ => 1) (addrOutEquiv a n (z ∘ ((appendEmb aw ow hq.ne_of_trans).trans
            (Wires.equiv (W := W)).toEmbedding)), b)
        (addrOutEquiv a n (z' ∘ ((appendEmb aw ow hq.ne_of_trans).trans
            (Wires.equiv (W := W)).toEmbedding)), b') = _
    rw [tableQuery_eq, FAllD_mul_ctrl_mul_FAllD_apply]
  rw [bridgeEmb_apply, bridgeEmb_apply]
  dsimp only [callerBits, callerRef]
  rw [placedGate, kronecker_apply, place_apply, FAllD_mul_ctrl_mul_FAllD_apply]
  simp only [placedGate, kronecker_apply, place_apply]
  by_cases hw : ∀ j, (¬∃ i, ((appendEmb aw ow hq.ne_of_trans).trans
      (Wires.equiv (W := W)).toEmbedding) i = j) → z j = z' j
  · rw [ite_eq_left (hcond.2 hw), hentry, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [ite_eq_left hw, coe_dbQueryGate, submatrix_apply]
    ring
  · rw [ite_eq_right (mt hcond.1 hw), zero_mul]
    refine (Finset.sum_eq_zero fun b₁ _ => ?_).symm
    rw [ite_eq_right hw, zero_mul, mul_zero, zero_mul]

omit [Fintype Ref] in
theorem Avoids.placedGate_query_compl (hι : L.Avoids ι)
    (hq : L.QueryWires (aw.trans ι) (ow.trans ι)) (addr : (Fin a → Bool) → Option X)
    (c : EmbCompl (bridgeEmb Ref hι)) (p' : ClosedDev W Ref × DenseDB X n) :
    placedGate Ref (L.queryEmb (aw.trans ι) (ow.trans ι) hq) (queryGate n addr) c.val
      (bridgeEmb Ref hι p') = 0 := by
  obtain ⟨⟨zc, rc⟩, hc⟩ := c
  obtain ⟨⟨z', r'⟩, b'⟩ := p'
  by_contra hne
  apply hc
  rw [bridgeEmb_apply, placedGate, kronecker_apply, place_apply] at hne
  dsimp only [callerBits, callerRef] at hne
  split_ifs at hne with hag
  · have hq0 := left_ne_zero_of_mul hne
    rw [queryGate_coe, submatrix_apply, hι.queryWiresEquiv_assemble, denseQuery, embedOp] at hq0
    have hrange : ∃ u, ctrlDbEmbed X n ((Fin n → Bool) × Unit) (Fin a → Bool) u =
        queryWiresEquiv X a n (zc ∘
          ((L.queryEmb (aw.trans ι) (ow.trans ι) hq).trans
            (Wires.equiv (W := V)).toEmbedding)) := by
      by_contra hn
      exact hq0 (blockEmbed_apply_compl_embed _ _ ⟨_, hn⟩ _)
    obtain ⟨u, hu⟩ := hrange
    refine hι.exists_bridgeEmb_eq_of_agree Ref (fun j => ∃ i, ((L.queryEmb (aw.trans ι)
      (ow.trans ι) hq).trans (Wires.equiv (W := V)).toEmbedding) i = j) ?_ hag ⟨u.2.2, ?_⟩
    · intro j hj h1 h2
      rcases (exists_queryPos_iff hq j).1 hj with ⟨i, hi⟩ | hd
      · exact absurd ⟨_, hi⟩ h1
      · exact absurd hd h2
    · have := congrArg (fun q => q.2.2) hu
      simp only [ctrlDbEmbed_apply] at this
      rw [this]
      exact L.queryWiresEquiv_comp_queryEmb _ _ hq zc
  · exact absurd (zero_mul _) hne

/-- **The query commutes with `Jw`** (DFMS Theorem 4.3.1 through the layout): the query gate
`queryGate n addr` on the program's address and output wires and the database maps `Jw φ` to
`Jw` of the table query gate, controlled by the table. -/
theorem bridge_query (hι : L.Avoids ι) (hq : L.QueryWires (aw.trans ι) (ow.trans ι))
    (addr : (Fin a → Bool) → Option X)
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table (fun _ : X => Fin n → Bool))) :
    (placedGate Ref (L.queryEmb (aw.trans ι) (ow.trans ι) hq) (queryGate n addr)).toEuclideanLin
        (bridge Ref hι φ) =
      bridge Ref hι ((ctrl fun T => placedGate Ref (appendEmb aw ow hq.ne_of_trans)
        (tableQueryGate addr T)).toEuclideanLin φ) := by
  simp only [tableQueryGate_eq_dbQueryGate]
  exact bridge_intertwine Ref hι (hι.placedGate_query_bridgeEmb Ref hq addr)
    (hι.placedGate_query_compl Ref hq addr) (conj_ctrl_mul_J _) φ

end Query

/-! ##### The read -/

omit [LinearOrder X] in
variable (L) in
/-- The scratch measurement with outcome `v` followed by the reset `xorConstGate v`, under the read
splitting: `|0⟩⟨v|` on the scratch. -/
theorem placedGate_scr_mul_placedOutcome (v : Fin n → Bool) :
    placedGate Ref L.scr (xorConstGate v) * placedOutcome Ref L.scr v =
      ((Matrix.single (fun _ => false) v (1 : ℂ) ⊗ₖ
          (1 : Matrix (DenseWires X n) (DenseWires X n) ℂ)) ⊗ₖ
        (1 : Matrix ((L.OffSD → Bool) × Ref) ((L.OffSD → Bool) × Ref) ℂ)).submatrix
        (L.readSplit Ref) (L.readSplit Ref) := by
  have hs : ∀ z : Fin (Wires.card V) → Bool,
      z ∘ (L.scr.trans (Wires.equiv (W := V)).toEmbedding) = L.scrBits z := fun _ => rfl
  have hself : ∀ s : Fin n → Bool, xorMat v s v = if (fun _ => false) = s then 1 else 0 := by
    intro s
    rw [xorMat_apply]
    refine if_congr ?_ rfl rfl
    simp only [funext_iff]
    exact forall_congr' fun i => by cases s i <;> cases v i <;> decide
  ext ⟨z, r⟩ ⟨z', r'⟩
  rw [placedOutcome_eq, outcomeProjection_eq_diagonal, mul_diagonal, placedGate, kronecker_apply,
    place_apply, submatrix_apply, readSplit_apply, readSplit_apply, kronecker_apply,
    kronecker_apply, Matrix.single_apply]
  simp only [Function.comp_apply, hs]
  change (if _ then xorMat v (L.scrBits z) (L.scrBits z') else 0) * _ * _ = _
  by_cases hC : ∀ j, (¬∃ i, (L.scr.trans (Wires.equiv (W := V)).toEmbedding) i = j) → z j = z' j
  · obtain ⟨hdb, hoff⟩ := (L.agree_off_scr_iff z z').1 hC
    rw [ite_eq_left hC, hdb, hoff, Matrix.one_apply_eq, mul_one]
    by_cases hr : r = r'
    · subst hr
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, mul_one]
      by_cases hv : L.scrBits z' = v
      · subst hv
        rw [hself, ite_eq_left rfl, mul_one]
        exact if_congr (and_iff_left rfl).symm rfl rfl
      · rw [ite_eq_right hv, mul_zero, ite_eq_right fun h => hv h.2.symm]
    · rw [Matrix.one_apply_ne hr, Matrix.one_apply_ne fun h => hr (congrArg Prod.snd h)]
      simp
  · rw [ite_eq_right hC, zero_mul, zero_mul]
    by_cases hdb : L.dbWires z = L.dbWires z'
    · have hoff : (fun j : L.OffSD => z j.val) ≠ fun j => z' j.val :=
        fun h => hC ((L.agree_off_scr_iff z z').2 ⟨hdb, h⟩)
      rw [Matrix.one_apply_ne fun h => hoff (congrArg Prod.fst h), mul_zero]
    · rw [Matrix.one_apply_ne hdb, mul_zero, zero_mul]

variable (L) in
/-- **A read with outcome `v` under the read splitting**: the read gate, the scratch measurement
with outcome `v` and the reset are `(|0⟩⟨v| ⊗ 1) · denseRead n x` on the scratch and the database
wires. -/
theorem readKraus_placed_eq (x : X) (v : Fin n → Bool) :
    placedGate Ref L.scr (xorConstGate v) * placedOutcome Ref L.scr v *
        placedGate Ref (L.readEmb x) (readGate n) =
      (((Matrix.single (fun _ => false) v (1 : ℂ) ⊗ₖ
          (1 : Matrix (DenseWires X n) (DenseWires X n) ℂ)) * denseRead n x) ⊗ₖ
        (1 : Matrix ((L.OffSD → Bool) × Ref) ((L.OffSD → Bool) × Ref) ℂ)).submatrix
        (L.readSplit Ref) (L.readSplit Ref) := by
  rw [L.placedGate_scr_mul_placedOutcome Ref v, L.placedGate_readEmb Ref x, submatrix_mul_equiv,
    ← mul_kronecker_mul, Matrix.mul_one]

theorem Avoids.readKraus_bridgeEmb (hι : L.Avoids ι) (x : X) (v : Fin n → Bool)
    (p p' : ClosedDev W Ref × DenseDB X n) :
    (placedGate Ref L.scr (xorConstGate v) * placedOutcome Ref L.scr v *
        placedGate Ref (L.readEmb x) (readGate n)) (bridgeEmb Ref hι p) (bridgeEmb Ref hι p') =
      readKraus (D := ClosedDev W Ref) (V := fun _ : X => Fin n → Bool) x (fun _ => false) v
        p p' := by
  obtain ⟨⟨z, r⟩, b⟩ := p
  obtain ⟨⟨z', r'⟩, b'⟩ := p'
  rw [L.readKraus_placed_eq Ref x v, submatrix_apply, bridgeEmb_apply, bridgeEmb_apply,
    readSplit_apply, readSplit_apply]
  dsimp only [callerBits, callerRef]
  rw [hι.scrBits_assemble, hι.scrBits_assemble, hι.dbWires_assemble, hι.dbWires_assemble,
    kronecker_apply, single_kronecker_one_mul_apply, ite_eq_left rfl,
    show denseRead n x (v, dbEmbed X n b) (fun _ => false, dbEmbed X n b') =
      scratchBlock (denseRead n x) v (fun _ => false) (dbEmbed X n b) (dbEmbed X n b') from rfl,
    scratchBlock_denseRead, tableOp_blockEmbed_dbEmbed, ← one_kronecker_scratchBlock_compressedRead,
    scratchBlock_compressedRead, kronecker_apply, Matrix.one_apply, Matrix.one_apply, mul_comm]
  congr 1
  refine if_congr ?_ rfl rfl
  simp only [Prod.mk.injEq, hι.offSD_assemble_eq_iff]

/-- **A read commutes with `Jw`** (DFMS Theorem 4.3.1 for the read, through the layout): the read
gate on the scratch and register `x`, the outcome `v` of the scratch measurement and the reset
`xorConstGate v` map `Jw φ` to `Jw` of the value projector `|v⟩⟨v|ₓ`. The scratch is `0` in `Jw φ`
and again after the reset. -/
theorem bridge_read (hι : L.Avoids ι) (x : X) (v : Fin n → Bool)
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table (fun _ : X => Fin n → Bool))) :
    (placedGate Ref L.scr (xorConstGate v)).toEuclideanLin
        ((placedOutcome Ref L.scr v).toEuclideanLin
          ((placedGate Ref (L.readEmb x) (readGate n)).toEuclideanLin (bridge Ref hι φ))) =
      bridge Ref hι ((TableRegister.valueProj (D := ClosedDev W Ref)
        (W := fun _ : X => Fin n → Bool) x v).toEuclideanLin φ) := by
  have h2 : ∀ (c : EmbCompl (bridgeEmb Ref hι)) (p' : ClosedDev W Ref × DenseDB X n),
      (placedGate Ref L.scr (xorConstGate v) * placedOutcome Ref L.scr v *
        placedGate Ref (L.readEmb x) (readGate n)) c.val (bridgeEmb Ref hι p') = 0 := by
    intro c p'
    obtain ⟨⟨zc, rc⟩, hc⟩ := c
    obtain ⟨⟨z', r'⟩, b'⟩ := p'
    by_contra hne
    apply hc
    rw [L.readKraus_placed_eq Ref x v, submatrix_apply, bridgeEmb_apply, readSplit_apply,
      readSplit_apply] at hne
    dsimp only [callerBits, callerRef] at hne
    rw [hι.scrBits_assemble, hι.dbWires_assemble, kronecker_apply,
      single_kronecker_one_mul_apply] at hne
    split_ifs at hne with hs
    · have hl := left_ne_zero_of_mul hne
      have hr := right_ne_zero_of_mul hne
      rw [show denseRead n x (v, L.dbWires zc) (fun _ => false, dbEmbed X n b') =
        scratchBlock (denseRead n x) v (fun _ => false) (L.dbWires zc) (dbEmbed X n b') from rfl,
        scratchBlock_denseRead] at hl
      have hoff : (fun j : L.OffSD => zc j.val) =
          fun j => L.assemble ι z' (dbEmbed X n b') j.val := by
        by_contra h
        exact hr (Matrix.one_apply_ne fun h' => h (congrArg Prod.fst h'))
      refine hι.exists_bridgeEmb_eq_of_agree Ref (fun j => ∃ s, L.sdPos s = j) ?_
        (fun j hj => congrFun hoff ⟨j, hj⟩)
        (exists_dbEmbed_of_tableOp_blockEmbed_ne_zero x _ _ hl)
      rintro j ⟨k | p, rfl⟩ _ hd
      · exact congrFun hs.symm k
      · exact absurd ⟨p, rfl⟩ hd
    · exact absurd (zero_mul _) hne
  have hMJ : readKraus (D := ClosedDev W Ref) (V := fun _ : X => Fin n → Bool) x (fun _ => false)
        v * J (ClosedDev W Ref) (fun _ : X => Fin n → Bool) =
      J (ClosedDev W Ref) (fun _ : X => Fin n → Bool) *
        TableRegister.valueProj (D := ClosedDev W Ref) (W := fun _ : X => Fin n → Bool) x v :=
    readKraus_mul_J (D := ClosedDev W Ref) (V := fun _ : X => Fin n → Bool) x (fun _ => false) v
  have h := bridge_intertwine Ref hι (hι.readKraus_bridgeEmb Ref x v) h2 hMJ φ
  simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply] using h

end DBLayout

/-! ### Locality of the table query -/

section TableLocality

variable {X : Type} [Fintype X] [LinearOrder X] {a n : ℕ}

/-- **The table query gate is local**: a local Kraus family with the address projectors of
`addr`. -/
theorem isLocalKraus_tableQueryGate (addr : (Fin a → Bool) → Option X) :
    PurifiedOracle.IsLocalKraus (fun (_ : Unit) (T : Table fun _ : X => Fin n → Bool) =>
        (tableQueryGate addr T : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ))
      (PurifiedOracle.addrProj (b := n) addr) := by
  simp only [coe_tableQueryGate_eq_xorGate]
  exact PurifiedOracle.isLocalKraus_xorGate_decode addr (fun _ v => v) (fun _ _ => false)
    (tableAnswer addr)
    fun T s => by
      unfold tableAnswer
      cases addr s <;> rfl

end TableLocality

/-! ### The coupling of the two programs -/

section Couples

variable {W : Type} [Wires W] {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X]
  {n : ℕ} {α : Type}

/-- **The coupling of the table oracle's programs with one program on the layout.** A family
`Y T`, one closed program on the wires `W` per table `T`, is coupled with the closed program `Y'`
on the wires `V` of the layout `L`, along `ι : W ↪ V`, with at most `q` queries and reads, `r` of
them reads, along every branch:
* samples, measurements and gates on the program's wires `w` are the same on both sides, on `w`
  and on `ι ∘ w`;
* a query is the table query gate `tableQueryGate addr T` on the address and output wires
  `aw ++ ow`, and on `V` the query gate `queryGate n addr` on `ι ∘ aw`, `ι ∘ ow` and the
  database;
* a read at `x` continues with the value `T x` of the table, and on `V` it is the read step
  `L.readStep x`, continued with its outcome. -/
inductive Couples (L : DBLayout V X n) (ι : W ↪ V) :
    ℕ → ℕ → (Table (fun _ : X => Fin n → Bool) → ProbOracleComp (ClosedPorts W) α) →
      ProbOracleComp (ClosedPorts V) α → Prop
  /-- The same value on both sides. -/
  | pure {q r : ℕ} (a : α) :
      Couples L ι q r (fun _ => PFunctor.FreeM.pure a) (PFunctor.FreeM.pure a)
  /-- At most `q` queries and `r` reads are at most `q'` and `r'`. -/
  | mono {q q' r r' : ℕ}
      {Y : Table (fun _ : X => Fin n → Bool) → ProbOracleComp (ClosedPorts W) α}
      {Y' : ProbOracleComp (ClosedPorts V) α} (hq : q ≤ q') (hr : r ≤ r')
      (h : Couples L ι q r Y Y') : Couples L ι q' r' Y Y'
  /-- The same uniform sample. -/
  | sample {q r : ℕ} (k : ℕ)
      (cont : Table (fun _ : X => Fin n → Bool) → Fin (k + 1) → ProbOracleComp (ClosedPorts W) α)
      (cont' : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ i, Couples L ι q r (fun T => cont T i) (cont' i)) :
      Couples L ι q r (fun T => PFunctor.FreeM.liftBind (Sum.inl k) (cont T))
        (PFunctor.FreeM.liftBind (Sum.inl k) cont')
  /-- A measurement of the wires `w`, and of `ι ∘ w`. -/
  | measure {q r k : ℕ} (w : Fin k ↪ W)
      (cont : Table (fun _ : X => Fin n → Bool) → (Fin k → Bool) →
        ProbOracleComp (ClosedPorts W) α)
      (cont' : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ x, Couples L ι q r (fun T => cont T x) (cont' x)) :
      Couples L ι q r
        (fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) (cont T))
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w.trans ι, .measure⟩)) cont')
  /-- The gate `U` on the wires `w`, and on `ι ∘ w`. -/
  | same {q r k : ℕ} (w : Fin k ↪ W) (U : Gate k)
      (cont : Table (fun _ : X => Fin n → Bool) → Unit → ProbOracleComp (ClosedPorts W) α)
      (cont' : Unit → ProbOracleComp (ClosedPorts V) α)
      (h : Couples L ι q r (fun T => cont T ()) (cont' ())) :
      Couples L ι q r
        (fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) (cont T))
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w.trans ι, .unitary U⟩)) cont')
  /-- A query, of cost `1`: the table query gate on `aw ++ ow`, and the query gate on `ι ∘ aw`,
  `ι ∘ ow` and the database. -/
  | query {q r a : ℕ} (aw : Fin a ↪ W) (ow : Fin n ↪ W)
      (hq : L.QueryWires (aw.trans ι) (ow.trans ι)) (addr : (Fin a → Bool) → Option X)
      (cont : Table (fun _ : X => Fin n → Bool) → Unit → ProbOracleComp (ClosedPorts W) α)
      (cont' : Unit → ProbOracleComp (ClosedPorts V) α)
      (h : Couples L ι q r (fun T => cont T ()) (cont' ())) :
      Couples L ι (q + 1) r
        (fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨a + n,
          appendEmb aw ow hq.ne_of_trans, .unitary (tableQueryGate addr T)⟩)) (cont T))
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨a + n + Fintype.card X * (n + 1),
          L.queryEmb (aw.trans ι) (ow.trans ι) hq, .unitary (queryGate n addr)⟩)) cont')
  /-- A read at `x`, of cost `1` among the queries and `1` among the reads: the value `T x` of the
  table, and the read step on the layout. -/
  | read {q r : ℕ} (x : X)
      (cont : (Fin n → Bool) → Table (fun _ : X => Fin n → Bool) →
        ProbOracleComp (ClosedPorts W) α)
      (cont' : (Fin n → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ v, Couples L ι q r (cont v) (cont' v)) :
      Couples L ι (q + 1) (r + 1) (fun T => cont (T x) T) (L.readStep x cont')

variable {L : DBLayout V X n} {ι : W ↪ V} {q r : ℕ}
  {Y : Table (fun _ : X => Fin n → Bool) → ProbOracleComp (ClosedPorts W) α}
  {Y' : ProbOracleComp (ClosedPorts V) α}

omit [Wires W] in
/-- **The program on the layout is local to the database**, with the same counts. -/
theorem Couples.dbLocal (hι : L.Avoids ι) (h : Couples L ι q r Y Y') : DBLocal L q r Y' := by
  induction h with
  | pure a => exact .pure a
  | mono hq hr _ ih => exact .mono hq hr ih
  | sample k _ cont' _ ih => exact .sample k cont' ih
  | measure w _ cont' _ ih => exact .measure (w.trans ι) (hι.ownsNot w) cont' ih
  | same w U _ cont' _ ih => exact .same (w.trans ι) (hι.ownsNot w) U cont' ih
  | query aw ow hq addr _ cont' _ ih => exact .query (aw.trans ι) (ow.trans ι) hq addr cont' ih
  | read x _ cont' _ ih => exact .read x cont' ih

/-- **The table oracle's family is table-local**, with at most `q` queries and reads. -/
theorem Couples.tableLocal (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    (h : Couples L ι q r Y Y') : TableLocal Ref q Y := by
  induction h with
  | pure a => exact .pure a
  | mono hq _ _ ih => exact .mono hq ih
  | sample k cont _ _ ih => exact .sample k cont ih
  | measure w cont _ _ ih => exact .measure w cont ih
  | same w U cont _ _ ih => exact .same w U cont ih
  | query aw ow hq addr cont _ _ ih =>
    exact .query (appendEmb aw ow hq.ne_of_trans) (tableQueryGate addr) _
      (isLocalKraus_placedGate Ref _ (isLocalKraus_tableQueryGate addr)) cont ih
  | read x cont _ _ ih => exact TableLocal.read (Val := fun _ : X => Fin n → Bool) x cont ih

variable (Ref : Type) [Fintype Ref] [DecidableEq Ref]

/-- **The table oracle and the compressed oracle have the same runs (B3).** For coupled programs,
every vector `φ` of the purified space and every score `s` on the outputs, the purified path
functional of the table oracle's family at `φ` is the path functional of the program on the layout
at `Jw φ`. -/
theorem Couples.pathMass_eq_histMass (hι : L.Avoids ι) (h : Couples L ι q r Y Y')
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table (fun _ : X => Fin n → Bool)))
    (s : α → ℝ) :
    pathMass Y φ (fun a _ => s a) = histMass Y' (DBLayout.bridge Ref hι φ) s := by
  induction h generalizing φ with
  | pure a =>
    simp only [pathMass_pure, histMass_pure, DBLayout.norm_bridge, norm_sq_eq_sum_slice,
      Finset.mul_sum]
  | mono _ _ _ ih => exact ih φ
  | sample k cont cont' _ ih =>
    rw [pathMass_sample, histMass_sample]
    exact Finset.sum_congr rfl fun i _ => by rw [ih i φ]
  | measure w cont cont' _ ih =>
    rw [pathMass_measure, histMass_measure]
    exact Finset.sum_congr rfl fun x _ => by rw [ih x, DBLayout.bridge_measure]
  | same w U cont cont' _ ih =>
    rw [pathMass_same, histMass_unitary, DBLayout.bridge_same, ih]
  | query aw ow hq addr cont cont' _ ih =>
    rw [pathMass_query, histMass_unitary, DBLayout.bridge_query, ih]
  | read x cont cont' _ ih =>
    rw [pathMass_read]
    simp only [DBLayout.readStep, histMass_unitary, histMass_measure]
    exact Finset.sum_congr rfl fun v _ => by rw [ih v, DBLayout.bridge_read]

/-- **The register-to-`Empty` bridge**, as expected scores: for a unit `ψ`, the mean over uniform
tables `T` of the expected score of `Y T` from `ψ` is the expected score of `Y'` from
`Jw (ψ ⊗ |+⟩^X)`, which is `ψ` on the wires `ι` and `0` on every other wire
(`DBLayout.bridge_allPlus`). -/
theorem Couples.expect_eq [Fintype α] (hι : L.Avoids ι) (h : Couples L ι q r Y Y')
    {ψ : EuclideanSpace ℂ (ClosedDev W Ref)} (hψ : ‖ψ‖ = 1) (s : α → ℝ) :
    (Fintype.card (Table fun _ : X => Fin n → Bool) : ℝ)⁻¹ * ∑ T, ∑ b, s b *
        ((ProbOracleComp.runWith (closedHandler W) (Y T) (pureDeviceState ψ hψ)).map Prod.fst
          b).toReal =
      ∑ b, s b * ((ProbOracleComp.runWith (closedHandler V) Y'
        (pureDeviceState (DBLayout.bridge Ref hι (PurifiedOracle.allPlus ψ))
          (DBLayout.norm_bridge_allPlus Ref hι hψ))).map Prod.fst b).toReal := by
  have h1 := pathMass_allPlus_eq_expect Y ψ hψ (fun a _ => s a)
  rw [h.pathMass_eq_histMass Ref hι, histMass_eq_sum_runWith Y' _
    (DBLayout.norm_bridge_allPlus Ref hι hψ) s] at h1
  exact h1.symm

/-- **The register-to-`Empty` bridge**, as output laws: for a unit `ψ`, the mean over uniform
tables `T` of the output law of `Y T` from `ψ` is the output law of `Y'` from
`Jw (ψ ⊗ |+⟩^X)`. -/
theorem Couples.law_eq [Finite α] (hι : L.Avoids ι) (h : Couples L ι q r Y Y')
    {ψ : EuclideanSpace ℂ (ClosedDev W Ref)} (hψ : ‖ψ‖ = 1) (b : α) :
    (Fintype.card (Table fun _ : X => Fin n → Bool) : ℝ)⁻¹ * ∑ T,
        ((ProbOracleComp.runWith (closedHandler W) (Y T) (pureDeviceState ψ hψ)).map Prod.fst
          b).toReal =
      ((ProbOracleComp.runWith (closedHandler V) Y'
        (pureDeviceState (DBLayout.bridge Ref hι (PurifiedOracle.allPlus ψ))
          (DBLayout.norm_bridge_allPlus Ref hι hψ))).map Prod.fst b).toReal := by
  classical
  have := Fintype.ofFinite α
  have h1 := h.expect_eq Ref hι hψ fun b' => if b' = b then 1 else 0
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h1

end Couples

end Cslib.Crypto.Protocols.UC.Quantum.Extraction
