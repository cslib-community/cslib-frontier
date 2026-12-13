/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.CSR
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.Algebra
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.Interface

import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.Finite.Basic

/-!
# Core Word-RAM Memory Predicates and Linear-Algebra Subroutines

Internal building blocks for `Cslib.Algorithms.WordRAM.SparseLinearAlgebra`: memory
representation predicates (`HoldsVec`, `HoldsPoly`, `HoldsSeq`, `HoldsCSR`), frame and
initial-memory decoding lemmas, `ZMod p` arithmetic helpers, and the core Word-RAM subroutines
for modular inversion (`modInvCode`), CSR sparse matrix-vector multiplication (`spmvCode`),
modular dot product (`dotProdCode`), and vector operations (`vecCopyCode`, `vecZeroCode`,
`vecAxpyCode`, `vecScaleCode`, `vecEqCode`, `findNonzeroCode`).

Imported privately by `BerlekampMassey`, `PolyEval`, `ProjectedStep`, and `AdaptiveSolver` so
none of these internal declarations enter `KrylovWiedemann`'s public API.

## Main definitions

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal.HoldsVec`, `HoldsPoly`, `HoldsSeq`,
  `HoldsCSR`: memory representation predicates for vectors, polynomials, scalar sequences, and
  CSR matrices.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal.modInvCode`, `spmvCode`, `dotProdCode`,
  `vecCopyCode`, `vecZeroCode`, `vecAxpyCode`, `vecScaleCode`, `vecEqCode`, `findNonzeroCode`:
  verified `Basis.standard` Word-RAM subroutines.

## Implementation notes

* `HoldsCSR` and `HoldsPoly` are `Prop`-valued `structure`s with named fields (`dim`, `offset`,
  `target`, `weight`; `natDegree_le`, `coeff_mem`), avoiding positional projection chains.
* Internal `Code` definitions are marked `@[expose]` so kernel reduction (`decide +kernel`) in
  `ProjectedStep` and `AdaptiveSolver` can verify `¬ReadsWidth` and `IsRandFree`.
-/

public section

namespace Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal

open Cslib.WordRAM Matrix Polynomial
open Cslib.Algorithms.WordRAM.SparseLinearAlgebra

/-! ## Memory representation predicates and frame lemmas -/

/-- Memory slice `[base, base + n)` stores the canonical `ZMod p` residues of `v : Fin n → ZMod p`.
-/
@[expose]
def HoldsVec (base n p : ℕ) (mem : ℕ → ℕ) (v : Fin n → ZMod p) : Prop :=
  ∀ i : Fin n, mem (base + i.val) = (v i).val

/-- Memory slice `[base, base + d]` stores the canonical `ZMod p` coefficients of a polynomial `f`
of degree at most `d`. -/
structure HoldsPoly (base d p : ℕ) (mem : ℕ → ℕ) (f : Polynomial (ZMod p)) : Prop where
  /-- Degree bound `f.natDegree ≤ d`. -/
  natDegree_le : f.natDegree ≤ d
  /-- Every coefficient `j ≤ d` is stored canonically at `base + j`. -/
  coeff_mem : ∀ j ≤ d, mem (base + j) = (f.coeff j).val

/-- Memory slice `[base, base + len)` stores the first `len` terms of `s : ℕ → ZMod p`. -/
@[expose]
def HoldsSeq (base len p : ℕ) (mem : ℕ → ℕ) (s : ℕ → ZMod p) : Prop :=
  ∀ k < len, mem (base + k) = (s k).val

/-- Memory prefix `[1, CSR.dbase S.dim S.rows)` stores the CSR header, row offsets, column
indices, and reduced entry weights of `S`. -/
structure HoldsCSR (S : SparseModPSystem) (mem : ℕ → ℕ) : Prop where
  /-- Address `1` stores the matrix dimension `S.dim`. -/
  dim : mem 1 = S.dim
  /-- Addresses `3 .. S.dim + 3` store `CSR.offset S.dim S.rows u`. -/
  offset : ∀ u ≤ S.dim, mem (u + 3) = CSR.offset S.dim S.rows u
  /-- Column index word of the `i`-th entry in row `u`. -/
  target : ∀ (u : Fin S.dim) (i : ℕ) (hi : i < (S.rows u).length),
    mem (2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 4) = ((S.rows u)[i].fst : ℕ)
  /-- Reduced weight word of the `i`-th entry in row `u`. -/
  weight : ∀ (u : Fin S.dim) (i : ℕ) (hi : i < (S.rows u).length),
    mem (2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 5) = (S.rows u)[i].snd % S.modulus

/-- Frame lemma preserving `HoldsVec` across disjoint memory writes. -/
theorem holdsVec_frame {base n p : ℕ} {F : Finset ℕ} {m m' : ℕ → ℕ}
    {v : Fin n → ZMod p} (h : HoldsVec base n p m v)
    (hdisj : ∀ a ∈ F, a < base ∨ base + n ≤ a) (hmod : Modifies F m m') :
    HoldsVec base n p m' v := by
  intro i
  have hnot : base + i.val ∉ F := by
    intro hmem
    have := hdisj (base + i.val) hmem
    omega
  rw [hmod _ hnot, h i]

/-- Frame lemma preserving `HoldsPoly` across disjoint memory writes. -/
theorem holdsPoly_frame {base d p : ℕ} {F : Finset ℕ} {m m' : ℕ → ℕ}
    {f : Polynomial (ZMod p)} (h : HoldsPoly base d p m f)
    (hdisj : ∀ a ∈ F, a < base ∨ base + (d + 1) ≤ a) (hmod : Modifies F m m') :
    HoldsPoly base d p m' f := by
  refine ⟨h.natDegree_le, fun j hj => ?_⟩
  have hnot : base + j ∉ F := by
    intro hmem
    have := hdisj (base + j) hmem
    omega
  rw [hmod _ hnot, h.coeff_mem j hj]

/-- Frame lemma preserving `HoldsSeq` across disjoint memory writes. -/
theorem holdsSeq_frame {base len p : ℕ} {F : Finset ℕ} {m m' : ℕ → ℕ}
    {s : ℕ → ZMod p} (h : HoldsSeq base len p m s)
    (hdisj : ∀ a ∈ F, a < base ∨ base + len ≤ a) (hmod : Modifies F m m') :
    HoldsSeq base len p m' s := by
  intro k hk
  have hnot : base + k ∉ F := by
    intro hmem
    have := hdisj (base + k) hmem
    omega
  rw [hmod _ hnot, h k hk]

/-- Frame lemma preserving `HoldsCSR` across writes at or above `CSR.dbase S.dim S.rows`. -/
theorem holdsCSR_frame {S : SparseModPSystem} {F : Finset ℕ} {m m' : ℕ → ℕ}
    (h : HoldsCSR S m) (hdisj : ∀ a ∈ F, CSR.dbase S.dim S.rows ≤ a)
    (hmod : Modifies F m m') : HoldsCSR S m' := by
  have hlt : ∀ a < CSR.dbase S.dim S.rows, m' a = m a := by
    intro a ha
    refine hmod a fun hmem => ?_
    have := hdisj a hmem
    omega
  refine ⟨?_, fun u hu => ?_, fun u i hi => ?_, fun u i hi => ?_⟩
  · rw [hlt 1 (by unfold CSR.dbase; omega), h.dim]
  · rw [hlt (u + 3) (by unfold CSR.dbase; omega), h.offset u hu]
  · have hltm := CSR.offset_add_lt_m S.dim S.rows u hi
    rw [hlt _ (by unfold CSR.dbase; omega), h.target u i hi]
  · have hltm := CSR.offset_add_lt_m S.dim S.rows u hi
    rw [hlt _ (by unfold CSR.dbase; omega), h.weight u i hi]

/-! ## `ZMod p` arithmetic, word-width layout, and initial-memory helpers -/

/-- Every prime `p` satisfies `1 ≤ Nat.log 2 p`. -/
theorem prime_one_le_log2 {p : ℕ} [Fact p.Prime] : 1 ≤ Nat.log 2 p :=
  Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using (Fact.out : p.Prime).two_le)

/-- Modular fused multiply-add in `ℕ` equals `(a + b * c).val`. -/
theorem zmod_val_add_mul {p : ℕ} [Fact p.Prime] (a b c : ZMod p) :
    (a.val + b.val * c.val) % p = (a + b * c).val := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h : ((a.val + b.val * c.val : ℕ) : ZMod p) = a + b * c := by
    push_cast
    simp
  rw [← ZMod.val_natCast, h]

/-- Modular product in `ℕ` equals `(a * b).val`. -/
theorem zmod_val_mul {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (a.val * b.val) % p = (a * b).val := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h : ((a.val * b.val : ℕ) : ZMod p) = a * b := by
    push_cast
    simp
  rw [← ZMod.val_natCast, h]

/-- Modular fused multiply-add with a reduced `ℕ` weight equals `(a + (b : ZMod p) * c).val`. -/
private theorem zmod_val_add_mod_mul {p : ℕ} [Fact p.Prime] (a : ZMod p) (b : ℕ) (c : ZMod p) :
    (a.val + (b % p) * c.val) % p = (a + (b : ZMod p) * c).val := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hb : (b % p) = ((b : ZMod p)).val := by rw [ZMod.val_natCast]
  rw [hb]
  exact zmod_val_add_mul a (b : ZMod p) c

/-- Basic positivity and word-width fits extracted from `Fits w (p * p + p + 4)`. -/
theorem fits_mod_p_basics {w p : ℕ} [Fact p.Prime] (hmod : Fits w (p * p + p + 4)) :
    0 < p ∧ Fits w p ∧ Fits w 1 :=
  ⟨(Fact.out : p.Prime).pos, hmod.of_le (by omega), hmod.of_le (by omega)⟩

/-- Additive negation of a nonzero `a : ZMod p` has canonical residue `p - a.val`. -/
private theorem zmod_sub_val_eq_neg_val {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    p - a.val = (-a).val := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have ha_lt : a.val < p := ZMod.val_lt a
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 =>
    ha (by rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
  have hcast : ((p - a.val : ℕ) : ZMod p) = -a := by
    rw [Nat.cast_sub ha_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- Negation residue, word-width fit, and nonzeroness for nonzero `a : ZMod p`. -/
theorem zmod_neg_fits {w p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (hmod : Fits w (p * p + p + 4)) :
    p - a.val = (-a).val ∧ Fits w (p - a.val) ∧ -a ≠ 0 :=
  ⟨zmod_sub_val_eq_neg_val ha, hmod.of_le (by omega), neg_ne_zero.mpr ha⟩

/-- Derived scratch-address fits and arithmetic identities for the `dbase + 10 * n + 24` workspace.
-/
theorem layout_fits_10n {w : ℕ} (dbase n : ℕ) (h : Fits w (dbase + 10 * n + 24)) :
    Fits w (dbase + n) ∧ Fits w (dbase + n + n) ∧ Fits w (dbase + 2 * n + n) ∧
    Fits w (dbase + 3 * n + n) ∧ Fits w (dbase + 4 * n + n) ∧ Fits w (dbase + 4 * n + n + n) ∧
    Fits w (dbase + 6 * n + n) ∧ Fits w (dbase + 6 * n + n + 1) ∧
    Fits w (dbase + 7 * n + 1 + n) ∧ Fits w (dbase + 7 * n + 1 + n + 1) ∧
    Fits w (dbase + 8 * n + 2 + n) ∧ Fits w (dbase + 8 * n + 2 + n + 1) ∧
    dbase + n + n = dbase + 2 * n ∧ dbase + 2 * n + n = dbase + 3 * n ∧
    dbase + 3 * n + n = dbase + 4 * n ∧ dbase + 4 * n + n + n = dbase + 6 * n ∧
    dbase + 6 * n + n + 1 = dbase + 7 * n + 1 ∧
    dbase + 7 * n + 1 + n + 1 = dbase + 8 * n + 2 ∧
    dbase + 8 * n + 2 + n + 1 = dbase + 9 * n + 3 :=
  ⟨h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), h.of_le (by omega),
   h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), h.of_le (by omega),
   h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), h.of_le (by omega),
   by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Derived CSR header word-width fits and `CSR.dbase` decoding identities. -/
theorem csr_dbase_layout {w : ℕ} (S : SparseModPSystem)
    {mem : ℕ → ℕ} (hcsr : HoldsCSR S mem)
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) :
    Fits w 1 ∧ Fits w 2 ∧ Fits w 3 ∧ Fits w 4 ∧
    mem 1 = S.dim ∧ mem (S.dim + 3) = CSR.m S.dim S.rows ∧
    CSR.m S.dim S.rows + CSR.m S.dim S.rows + S.dim + 4 = CSR.dbase S.dim S.rows ∧
    Fits w (S.dim + 3) ∧ Fits w (CSR.m S.dim S.rows + CSR.m S.dim S.rows) ∧
    Fits w (CSR.m S.dim S.rows + CSR.m S.dim S.rows + S.dim) ∧
    Fits w (CSR.dbase S.dim S.rows) :=
  ⟨hspace.of_le (by omega), hspace.of_le (by omega), hspace.of_le (by omega),
   hspace.of_le (by omega), hcsr.dim, by rw [hcsr.offset S.dim le_rfl, CSR.offset_n],
   by unfold CSR.dbase; omega, hspace.of_le (by unfold CSR.dbase; omega),
   hspace.of_le (by unfold CSR.dbase; omega), hspace.of_le (by unfold CSR.dbase; omega),
   hspace.of_le (by omega)⟩

/-- Stepwise `dbase + 2 * n + n + n + n + n = dbase + 6 * n` address-chain fits. -/
theorem layout_fits_6n_chain {w : ℕ} (dbase n : ℕ) (h : Fits w (dbase + 10 * n + 24)) :
    Fits w (dbase + 2 * n + n) ∧ Fits w (dbase + 2 * n + n + n) ∧
    Fits w (dbase + 2 * n + n + n + n) ∧ Fits w (dbase + 2 * n + n + n + n + n) ∧
    dbase + 2 * n + n + n + n + n = dbase + 6 * n :=
  ⟨h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), by omega⟩

/-- Bounds and disjointness for a pair of ping-pong vector buffers `[base, base + n)` and
`[base + n, base + 2 * n)`. -/
theorem pingPong_bounds {w base n r1 r2 bF lF : ℕ}
    (h : (r1 = base ∧ r2 = base + n) ∨ (r1 = base + n ∧ r2 = base))
    (hf2 : Fits w (base + n + n))
    (hF1 : bF ≤ base) (hF2 : base + 2 * n ≤ bF + lF) :
    Fits w (r1 + n) ∧ Fits w (r2 + n) ∧ (r2 + n ≤ r1 ∨ r1 + n ≤ r2) ∧
    base ≤ r2 ∧ (Block.mk r2 n).footprint ⊆ (Block.mk bF lF).footprint ∧
    ((r2 = base ∧ r1 = base + n) ∨ (r2 = base + n ∧ r1 = base)) := by
  have hf1 : Fits w (base + n) := hf2.of_le (Nat.le_add_right _ _)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hf1, hf2, Or.inr le_rfl, Nat.le_add_right _ _,
      Block.footprint_subset (by omega) (by omega), Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨hf2, hf1, Or.inl le_rfl, le_rfl,
      Block.footprint_subset (by omega) (by omega), Or.inl ⟨rfl, rfl⟩⟩

/-- Decoding `decodeVec` from a state satisfying `HoldsVec` recovers `v`. -/
theorem decodeVec_eq_of_holdsVec {S : SparseModPSystem} [Fact S.modulus.Prime]
    {y : Data 32} {v : Fin S.dim → ZMod S.modulus}
    (hv : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem v) :
    decodeVec S y = v := by
  ext i
  simp only [decodeVec, hv i, ZMod.natCast_zmod_val]

/-- Decoding `decodePoly` from a state satisfying `HoldsPoly` and `rDeg = f.natDegree` recovers
`f`. -/
theorem decodePoly_eq_of_holdsPoly {S : SparseModPSystem} [Fact S.modulus.Prime]
    {y : Data 32} {f : Polynomial (ZMod S.modulus)} (hdeg : y.regs rDeg = f.natDegree)
    (hf : HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim) f.natDegree S.modulus y.mem f) :
    decodePoly S y = f := by
  unfold decodePoly
  rw [hdeg]
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkle : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hf.coeff_mem k hkle, ZMod.natCast_zmod_val, Polynomial.C_mul_X_pow_eq_monomial]

private def csrPrefix (S : SparseModPSystem) : List ℕ :=
  S.dim :: S.modulus ::
    ((List.range (S.dim + 1)).map (CSR.offset S.dim S.rows) ++
      (List.finRange S.dim).flatMap fun u =>
        (S.rows u).flatMap fun e => [(e.fst : ℕ), e.snd])

private theorem encodeAdaptiveInput_eq_csrPrefix_append (S : SparseModPSystem) :
    encodeAdaptiveInput S = csrPrefix S ++ (List.finRange S.dim).map S.rhs := by
  simp only [encodeAdaptiveInput, csrPrefix, List.cons_append, List.append_assoc]

private theorem length_csrPrefix (S : SparseModPSystem) :
    (csrPrefix S).length = S.dim + 2 * CSR.m S.dim S.rows + 3 := by
  by_cases h : 0 < S.dim
  · have hlen := CSR.encode_length S.dim ⟨0, h⟩ S.rows id
    simpa only [csrPrefix, CSR.encode, id_eq, List.length_cons] using hlen
  · have hdim : S.dim = 0 := by omega
    cases S with
    | mk dim modulus rows rhs =>
      dsimp only at hdim
      subst hdim
      simp [csrPrefix, CSR.m]

private theorem holdsCSR_init_csrPrefix (S : SparseModPSystem) (hcan : S.IsCanonical)
    (tail : List ℕ) :
    HoldsCSR S (Data.init (csrPrefix S ++ tail) : Data 32).mem := by
  have hget : ∀ k < (csrPrefix S).length,
      (Data.init (csrPrefix S ++ tail) : Data 32).mem (k + 1) = (csrPrefix S).getD k 0 := by
    intro k hk
    rw [Data.init_mem_succ, List.getD_append _ _ _ _ hk]
  have hlen := length_csrPrefix S
  have hcsr_get : ∀ (hpos : 0 < S.dim) (k : ℕ), k + 2 < (csrPrefix S).length →
      (Data.init (csrPrefix S ++ tail) : Data 32).mem (k + 3) =
        (Data.init (CSR.encode S.dim ⟨0, hpos⟩ S.rows id) : Data 32).mem (k + 3) := by
    intro hpos k hk
    rw [hget (k + 2) hk, Data.init_mem_succ]
    simp only [csrPrefix, CSR.encode, id_eq, List.getD_cons_succ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hget 0 (by omega)).trans rfl
  · intro u hu
    by_cases h : 0 < S.dim
    · rw [hcsr_get h u (by omega)]
      exact CSR.init_offset (r := 32) S.dim ⟨0, h⟩ S.rows id hu
    · have hdim : S.dim = 0 := by omega
      have hu0 : u = 0 := by omega
      subst hu0
      have hidx : (0 + 3 : ℕ) = 2 + 1 := rfl
      rw [hidx, hget 2 (by omega)]
      simp [csrPrefix, CSR.offset]
  · intro u i hi
    have hpos : 0 < S.dim := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ u)
    have hltm := CSR.offset_add_lt_m S.dim S.rows u hi
    have hidx : 2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 4 =
        (2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 1) + 3 := by omega
    rw [hidx, hcsr_get hpos _ (by omega), ← hidx]
    exact CSR.init_target (r := 32) S.dim ⟨0, hpos⟩ S.rows id u hi
  · intro u i hi
    have hpos : 0 < S.dim := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ u)
    have hltm := CSR.offset_add_lt_m S.dim S.rows u hi
    have hlt_val : (S.rows u)[i].snd < S.modulus :=
      hcan.rows_lt u (S.rows u)[i] (List.getElem_mem hi)
    have hidx : 2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 5 =
        (2 * (CSR.offset S.dim S.rows u.val + i) + S.dim + 2) + 3 := by omega
    rw [hidx, hcsr_get hpos _ (by omega), ← hidx, Nat.mod_eq_of_lt hlt_val]
    exact CSR.init_weight (r := 32) S.dim ⟨0, hpos⟩ S.rows id u hi

/-- `Data.init (encodeAdaptiveInput S)` satisfies `HoldsCSR S`. -/
theorem holdsCSR_init_adaptive (S : SparseModPSystem) (hcan : S.IsCanonical) :
    HoldsCSR S (Data.init (encodeAdaptiveInput S) : Data 32).mem := by
  rw [encodeAdaptiveInput_eq_csrPrefix_append]
  exact holdsCSR_init_csrPrefix S hcan _

/-- `Data.init (encodeProjectedKrylovInput S u)` satisfies `HoldsCSR S`. -/
theorem holdsCSR_init_wiedemann (S : SparseModPSystem) (u : Fin S.dim → ℕ)
    (hcan : S.IsCanonical) :
    HoldsCSR S (Data.init (encodeProjectedKrylovInput S u) : Data 32).mem := by
  rw [encodeProjectedKrylovInput, encodeAdaptiveInput_eq_csrPrefix_append, List.append_assoc]
  exact holdsCSR_init_csrPrefix S hcan _

/-- Address `2` of `Data.init (encodeAdaptiveInput S)` stores `S.modulus`. -/
theorem mem_two_init_adaptive (S : SparseModPSystem) :
    (Data.init (encodeAdaptiveInput S) : Data 32).mem 2 = S.modulus := rfl

/-- Address `2` of `Data.init (encodeProjectedKrylovInput S u)` stores `S.modulus`. -/
theorem mem_two_init_wiedemann (S : SparseModPSystem) (u : Fin S.dim → ℕ) :
    (Data.init (encodeProjectedKrylovInput S u) : Data 32).mem 2 = S.modulus := rfl

/-- `Data.init (encodeAdaptiveInput S)` stores `S.toRhs` starting at `CSR.dbase S.dim S.rows`. -/
theorem holdsVec_rhs_init_adaptive (S : SparseModPSystem) (hcan : S.IsCanonical) :
    HoldsVec (CSR.dbase S.dim S.rows) S.dim S.modulus
      (Data.init (encodeAdaptiveInput S) : Data 32).mem S.toRhs := by
  intro i
  have haddr : CSR.dbase S.dim S.rows + i.val =
      (S.dim + 2 * CSR.m S.dim S.rows + 3 + i.val) + 1 := by
    unfold CSR.dbase
    omega
  rw [encodeAdaptiveInput_eq_csrPrefix_append, haddr, Data.init_mem_succ,
    List.getD_append_right _ _ _ _ (by rw [length_csrPrefix]; omega),
    length_csrPrefix, Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simp [i.isLt])]
  simp only [List.getElem_map, List.getElem_finRange, SparseModPSystem.toRhs,
    ZMod.val_natCast, Nat.mod_eq_of_lt (hcan.rhs_lt i)]
  rfl

/-- `Data.init (encodeProjectedKrylovInput S u)` stores `S.toRhs` starting at
`CSR.dbase S.dim S.rows`. -/
theorem holdsVec_rhs_init_wiedemann (S : SparseModPSystem) (u : Fin S.dim → ℕ)
    (hcan : S.IsCanonical) :
    HoldsVec (CSR.dbase S.dim S.rows) S.dim S.modulus
      (Data.init (encodeProjectedKrylovInput S u) : Data 32).mem S.toRhs := by
  intro i
  have haddr : CSR.dbase S.dim S.rows + i.val =
      (S.dim + 2 * CSR.m S.dim S.rows + 3 + i.val) + 1 := by
    unfold CSR.dbase
    omega
  rw [encodeProjectedKrylovInput, haddr, Data.init_mem_succ,
    List.getD_append _ _ _ _ (by rw [encodeAdaptiveInput_length]; omega)]
  have h := holdsVec_rhs_init_adaptive S hcan i
  rw [haddr, Data.init_mem_succ] at h
  exact h

/-- `Data.init (encodeProjectedKrylovInput S u)` stores the projection vector `u` starting at
`CSR.dbase S.dim S.rows + S.dim`. -/
theorem holdsVec_u_init_wiedemann (S : SparseModPSystem) (u : Fin S.dim → ℕ)
    (hu_lt : ∀ i : Fin S.dim, u i < S.modulus) :
    HoldsVec (CSR.dbase S.dim S.rows + S.dim) S.dim S.modulus
      (Data.init (encodeProjectedKrylovInput S u) : Data 32).mem
      (fun i => (u i : ZMod S.modulus)) := by
  intro i
  have haddr : CSR.dbase S.dim S.rows + S.dim + i.val =
      (2 * S.dim + 2 * CSR.m S.dim S.rows + 3 + i.val) + 1 := by
    unfold CSR.dbase
    omega
  rw [encodeProjectedKrylovInput, haddr, Data.init_mem_succ,
    List.getD_append_right _ _ _ _ (by rw [encodeAdaptiveInput_length]; omega),
    encodeAdaptiveInput_length, Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simp [i.isLt])]
  simp only [List.getElem_map, List.getElem_finRange, ZMod.val_natCast,
    Nat.mod_eq_of_lt (hu_lt i)]
  rfl

/-! ## Core Word-RAM Subroutines -/

/-! ### 1. Modular inversion modulo prime `p` via binary exponentiation `a ^ (p - 2) % p` -/

/-- Loop body of binary exponentiation for `modInvCode`. -/
@[expose]
def modInvBody : Code .standard 7 :=
  let rBase : Fin 7 := 0
  let rP : Fin 7 := 1
  let rRes : Fin 7 := 2
  let rExp : Fin 7 := 3
  let rOne : Fin 7 := 4
  let rTmp : Fin 7 := 6
  ram[
    rTmp ← rExp &&& rOne;
    if rTmp = rOne then [ rRes ← rRes * rBase; rRes ← rRes % rP ] else [ rTmp ← #0 ];
    rBase ← rBase * rBase; rBase ← rBase % rP; rExp ← rExp >>> rOne
  ]

/-- Word-RAM subroutine computing `a⁻¹ mod p` via `a ^ (p - 2) % p` in `O(log p)` instructions. -/
@[expose]
def modInvCode : Code .standard 7 :=
  let rP : Fin 7 := 1
  let rRes : Fin 7 := 2
  let rExp : Fin 7 := 3
  let rOne : Fin 7 := 4
  let rZero : Fin 7 := 5
  let rTmp : Fin 7 := 6
  ram[
    rRes ← #1; rOne ← #1; rZero ← #0; rTmp ← #2; rExp ← rP - rTmp;
    while rZero < rExp do [ ⟪modInvBody⟫ ]
  ]

/-- Execution specification for `modInvCode`: computes `a⁻¹.val` in register `2` in at most
`9 * Nat.log 2 p + 16` steps without modifying memory. -/
theorem modInvCode_exec {w p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (hmod : Fits w (p * p + p + 4)) (x : Data 7)
    (ha_reg : x.regs 0 = a.val) (hp_reg : x.regs 1 = p) :
    ∃ y, ExecWithin w modInvCode x y (9 * Nat.log 2 p + 16) ∧
      y.regs 2 = a⁻¹.val ∧ y.regs 1 = p ∧ y.mem = x.mem := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨hp_pos, hfit_p, hfit_1⟩ := fits_mod_p_basics hmod
  have ha_lt : a.val < p := ZMod.val_lt a
  have hinv_pow : a ^ (p - 2) = a⁻¹ := eq_inv_of_mul_eq_one_right <| by
    have hexp : p - 2 + 1 = p - 1 := by omega
    rw [← pow_succ', hexp]
    exact ZMod.pow_card_sub_one_eq_one ha
  wram_exec [modInvCode, hp_reg]
  let I (y : Data 7) : Prop :=
    y.regs 0 < p ∧ y.regs 2 < p ∧ y.regs 3 ≤ p ∧
    (y.regs 2 : ZMod p) * (y.regs 0 : ZMod p) ^ (y.regs 3) = a ^ (p - 2) ∧ y.mem = x.mem
  let μ (y : Data 7) : ℕ := if y.regs 3 = 0 then 0 else Nat.log 2 (y.regs 3) + 1
  wram_loop_invariant I measure μ cost 7 [ha_reg, hp_reg]
  · exact ⟨ha_lt, by omega, by omega, by simp⟩
  · rintro v m ⟨hy0, hy2, hy3, hyinv, hym⟩ hc
    have hband_eq : (v 3 &&& 1) = v 3 % 2 := Nat.and_one_is_mod (v 3)
    have hshr_eq : (v 3 >>> 1) = v 3 / 2 := by simp [Nat.shiftRight_eq_div_pow]
    have hdec : (if v 3 >>> 1 = 0 then 0 else Nat.log 2 (v 3 >>> 1) + 1) <
        (if v 3 = 0 then 0 else Nat.log 2 (v 3) + 1) := by
      have hv3_ne : v 3 ≠ 0 := by omega
      rw [hshr_eq]
      simp only [hv3_ne, ↓reduceIte]
      by_cases hdiv : v 3 / 2 = 0
      · simp [hdiv]
      · simp only [hdiv, ↓reduceIte]
        have hv3_ge2 : 2 ≤ v 3 := by omega
        rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hv3_ge2]
        omega
    have hpow_step : ∀ (r b : ZMod p) (e : ℕ),
        (if e % 2 = 1 then r * b else r) * (b * b) ^ (e / 2) = r * b ^ e := fun r b e => by
      have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by rw [← sq, ← pow_mul]
      rw [hsq]
      split_ifs with hodd
      · have he : 2 * (e / 2) + 1 = e := by omega
        rw [mul_assoc, ← pow_succ', he]
      · have he : 2 * (e / 2) = e := by omega
        rw [he]
    have hcast_mul : ∀ u w : ℕ, ((u * w % p : ℕ) : ZMod p) = (u : ZMod p) * (w : ZMod p) :=
      fun u w => by rw [ZMod.natCast_mod, Nat.cast_mul]
    wram_exec [modInvBody, hp_reg] <;>
    · dsimp only [I, μ]
      wram_simp [hym]
      refine ⟨⟨Nat.mod_lt _ hp_pos, ?_, by omega, ?_⟩, hdec⟩
      · first | exact Nat.mod_lt _ hp_pos | exact hy2
      · repeat rw [hcast_mul]
        rw [hshr_eq]
        have hst := hpow_step (v 2 : ZMod p) (v 0 : ZMod p) (v 3)
        first
        | simp only [show v 3 % 2 = 1 by omega, ↓reduceIte] at hst
        | simp only [show v 3 % 2 ≠ 1 by omega, ↓reduceIte] at hst
        rw [hst, hyinv]
  · rintro v m ⟨-, hy2, -, hyinv, hym⟩ hstop
    have he0 : v 3 = 0 := by omega
    have hμ0 : μ (((((x.set 2 1).set 4 1).set 5 0).set 6 2).set 3 (p - 2)) ≤ Nat.log 2 p + 1 := by
      dsimp only [μ]
      wram_simp
      split_ifs
      · omega
      · exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    refine ⟨by omega, ?_, hym⟩
    rw [he0, pow_zero, mul_one, hinv_pow] at hyinv
    rw [← hyinv, ZMod.val_natCast, Nat.mod_eq_of_lt hy2]

/-! ### 2. CSR sparse matrix-vector product `out ← A *ᵥ inp` mod `p` -/

/-- Inner edge-accumulation loop body of `spmvCode`. -/
@[expose]
def spmvInnerBody : Code .standard 14 :=
  let rP : Fin 14 := 1
  let rIn : Fin 14 := 2
  let rOne : Fin 14 := 4
  let rEdgeBase : Fin 14 := 5
  let rCur : Fin 14 := 8
  let rAcc : Fin 14 := 10
  let rAddr : Fin 14 := 11
  let rCol : Fin 14 := 12
  let rVal : Fin 14 := 13
  ram[
    rAddr ← rCur + rCur; rAddr ← rAddr + rEdgeBase; rCol ← *rAddr; rAddr ← rAddr + rOne;
    rVal ← *rAddr; rCol ← rIn + rCol; rCol ← *rCol; rVal ← rVal * rCol; rAcc ← rAcc + rVal;
    rAcc ← rAcc % rP; rCur ← rCur + rOne
  ]

/-- Outer per-row loop body of `spmvCode`. -/
@[expose]
def spmvOuterBody : Code .standard 14 :=
  let rOut : Fin 14 := 3
  let rOne : Fin 14 := 4
  let rRow : Fin 14 := 6
  let rOffPtr : Fin 14 := 7
  let rCur : Fin 14 := 8
  let rEnd : Fin 14 := 9
  let rAcc : Fin 14 := 10
  let rAddr : Fin 14 := 11
  ram[
    rOffPtr ← rOffPtr + rOne; rEnd ← *rOffPtr; rAcc ← #0;
    while rCur < rEnd do [ ⟪spmvInnerBody⟫ ];
    rAddr ← rOut + rRow; *rAddr ← rAcc; rRow ← rRow + rOne
  ]

/-- Word-RAM subroutine computing the CSR sparse matrix-vector product `out ← A *ᵥ inp` mod `p`. -/
@[expose]
def spmvCode : Code .standard 14 :=
  let rN : Fin 14 := 0
  let rOne : Fin 14 := 4
  let rEdgeBase : Fin 14 := 5
  let rRow : Fin 14 := 6
  let rOffPtr : Fin 14 := 7
  let rCur : Fin 14 := 8
  let rAddr : Fin 14 := 11
  ram[
    rOne ← #1; rAddr ← #4; rEdgeBase ← rN + rAddr; rRow ← #0; rOffPtr ← #3; rCur ← *rOffPtr;
    while rRow < rN do [ ⟪spmvOuterBody⟫ ]
  ]

private theorem spmvOuterBody_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {inBase outBase row : ℕ} {v : Fin S.dim → ZMod S.modulus} (hrow_lt : row < S.dim)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hdbase : Fits w (CSR.dbase S.dim S.rows))
    (hin_fit : Fits w (inBase + S.dim)) (hout_fit : Fits w (outBase + S.dim))
    (hdisj_csr : CSR.dbase S.dim S.rows ≤ outBase)
    (hdisj_in : outBase + S.dim ≤ inBase ∨ inBase + S.dim ≤ outBase)
    {y : Data 14} (h0 : y.regs 0 = S.dim) (h1 : y.regs 1 = S.modulus)
    (h2 : y.regs 2 = inBase) (h3 : y.regs 3 = outBase) (h4 : y.regs 4 = 1)
    (h5 : y.regs 5 = S.dim + 4) (h6 : y.regs 6 = row) (h7 : y.regs 7 = row + 3)
    (h8 : y.regs 8 = CSR.offset S.dim S.rows row)
    (hycsr : HoldsCSR S y.mem) (hyv : HoldsVec inBase S.dim S.modulus y.mem v) :
    ∃ y', ExecWithin w spmvOuterBody y y' (13 * (S.rows ⟨row, hrow_lt⟩).length + 8) ∧
      y'.regs 0 = S.dim ∧ y'.regs 1 = S.modulus ∧ y'.regs 2 = inBase ∧ y'.regs 3 = outBase ∧
      y'.regs 4 = 1 ∧ y'.regs 5 = S.dim + 4 ∧ y'.regs 6 = row + 1 ∧ y'.regs 7 = row + 4 ∧
      y'.regs 8 = CSR.offset S.dim S.rows (row + 1) ∧ HoldsCSR S y'.mem ∧
      HoldsVec inBase S.dim S.modulus y'.mem v ∧
      y'.mem (outBase + row) = ((S.toMatrix *ᵥ v) ⟨row, hrow_lt⟩).val ∧
      (∀ a, a ≠ outBase + row → y'.mem a = y.mem a) ∧
      Modifies (Block.mk outBase S.dim).footprint y.mem y'.mem := by
  obtain ⟨hp_pos, hfit_p, _⟩ := fits_mod_p_basics hmod
  let u : Fin S.dim := ⟨row, hrow_lt⟩
  have hoff_next : y.mem (row + 4) = CSR.offset S.dim S.rows (row + 1) := by
    have hidx : row + 1 + 3 = row + 4 := by omega
    rw [← hidx]
    exact hycsr.offset (row + 1) (by omega)
  have hoff_succ := CSR.offset_succ S.dim S.rows hrow_lt
  have hoff_le_m : CSR.offset S.dim S.rows (row + 1) ≤ CSR.m S.dim S.rows :=
    CSR.offset_n S.dim S.rows ▸ CSR.offset_mono S.dim S.rows (by omega)
  unfold CSR.dbase at hdbase
  wram_exec [spmvOuterBody, h4, h7, hoff_next]
  let P (cur : ℕ) (z : Data 14) : Prop :=
    CSR.offset S.dim S.rows row ≤ cur ∧
    z.regs 10 = (((S.rows u).take (cur - CSR.offset S.dim S.rows row)).map
      fun e => (e.snd : ZMod S.modulus) * v e.fst).sum.val ∧
    z.mem = y.mem
  wram_loop_count P limit (CSR.offset S.dim S.rows (row + 1)) cost 11 [h8]
  · exact ⟨le_rfl, by simp⟩
  · intro cur hcur_lt r m hcur_r ⟨hcur_lo, hz10, hzm⟩
    set k := cur - CSR.offset S.dim S.rows row
    have hk_lt : k < (S.rows u).length := by
      dsimp only [u]
      omega
    have hcur_eq : CSR.offset S.dim S.rows u.val + k = cur := by
      dsimp only [u]
      omega
    have hltm : cur < CSR.m S.dim S.rows := by omega
    have htarget := hycsr.target u k hk_lt
    have hweight := hycsr.weight u k hk_lt
    rw [hcur_eq] at htarget hweight
    have haddr_eq1 : cur + cur + (S.dim + 4) = 2 * cur + S.dim + 4 := by omega
    have haddr_eq2 : 2 * cur + S.dim + 4 + 1 = 2 * cur + S.dim + 5 := by omega
    have hcol_lt : ((S.rows u)[k].fst : ℕ) < S.dim := (S.rows u)[k].fst.isLt
    have hv_col : y.mem (inBase + ((S.rows u)[k].fst : ℕ)) = (v (S.rows u)[k].fst).val :=
      hyv (S.rows u)[k].fst
    have hacc_lt : r 10 < S.modulus := by
      rw [hz10]
      exact ZMod.val_lt _
    have hw_lt : (S.rows u)[k].snd % S.modulus < S.modulus := Nat.mod_lt _ hp_pos
    have hv_lt : (v (S.rows u)[k].fst).val < S.modulus := ZMod.val_lt _
    wram_exec [spmvInnerBody, h1, h2, h4, h5, hcur_r, hzm, haddr_eq1, htarget, haddr_eq2, hweight,
      hv_col]
    wram_simp [hcur_r, hzm]
    refine ⟨by omega, ?_⟩
    have hk1 : cur + 1 - CSR.offset S.dim S.rows row = k + 1 := by omega
    rw [hk1, List.take_succ_eq_append_getElem hk_lt, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, hz10]
    exact zmod_val_add_mod_mul _ _ _
  · rintro r m hz8 ⟨-, hz10, hzm⟩
    wram_exec [h3, h4, h6]
    have hz10_eq : r 10 = ((S.toMatrix *ᵥ v) u).val := by
      have hlen : CSR.offset S.dim S.rows (row + 1) - CSR.offset S.dim S.rows row =
          (S.rows u).length := by
        dsimp only [u]
        omega
      rw [hz10, hlen, List.take_length, S.toMatrix_mulVec]
    have hw : Modifies (Block.mk outBase S.dim).footprint y.mem
        (Function.update y.mem (outBase + row) (r 10)) :=
      Modifies.write_of_owns ⟨by omega, by omega⟩ _
    wram_simp [h0, h1, h2, h3, h4, h5, h6, h7, hz8, hzm]
    exact ⟨holdsCSR_frame hycsr (Block.le_of_mem_footprint hdisj_csr) hw,
      holdsVec_frame hyv (hdisj_in.elim Block.disj_left Block.disj_right) hw, hz10_eq,
      fun a ha => by wram_simp [hzm, Function.update_of_ne ha], hw⟩

/-- Execution specification for `spmvCode`: writes `S.toMatrix *ᵥ v` at `outBase` in at most
`13 * m + 10 * n + 9` instructions. -/
theorem spmvCode_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    {inBase outBase : ℕ} {v : Fin S.dim → ZMod S.modulus}
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hin_fit : Fits w (inBase + S.dim)) (hout_fit : Fits w (outBase + S.dim))
    (hdisj_csr : CSR.dbase S.dim S.rows ≤ outBase)
    (hdisj_in : outBase + S.dim ≤ inBase ∨ inBase + S.dim ≤ outBase)
    (x : Data 14) (hn : x.regs 0 = S.dim) (hp : x.regs 1 = S.modulus)
    (hin : x.regs 2 = inBase) (hout : x.regs 3 = outBase)
    (hcsr : HoldsCSR S x.mem) (hv : HoldsVec inBase S.dim S.modulus x.mem v) :
    ∃ y, ExecWithin w spmvCode x y (13 * CSR.m S.dim S.rows + 10 * S.dim + 9) ∧
      HoldsVec outBase S.dim S.modulus y.mem (S.toMatrix *ᵥ v) ∧
      Modifies (Block.mk outBase S.dim).footprint x.mem y.mem ∧
      y.regs 0 = S.dim ∧ y.regs 1 = S.modulus ∧ y.regs 2 = inBase ∧ y.regs 3 = outBase := by
  have hdbase : Fits w (CSR.dbase S.dim S.rows) := hout_fit.of_le (by omega)
  have hdb_u := hdbase
  unfold CSR.dbase at hdb_u
  have hmem3 : x.mem 3 = 0 := by
    simpa [CSR.offset] using hcsr.offset 0 (Nat.zero_le _)
  wram_exec [spmvCode, hn, hmem3]
  let I (row : ℕ) (y : Data 14) : Prop :=
    row ≤ S.dim ∧
    y.regs 0 = S.dim ∧ y.regs 1 = S.modulus ∧ y.regs 2 = inBase ∧ y.regs 3 = outBase ∧
    y.regs 4 = 1 ∧ y.regs 5 = S.dim + 4 ∧ y.regs 6 = row ∧ y.regs 7 = row + 3 ∧
    y.regs 8 = CSR.offset S.dim S.rows row ∧ HoldsCSR S y.mem ∧
    HoldsVec inBase S.dim S.modulus y.mem v ∧
    (∀ i : Fin S.dim, i.val < row → y.mem (outBase + i.val) = ((S.toMatrix *ᵥ v) i).val) ∧
    Modifies (Block.mk outBase S.dim).footprint x.mem y.mem
  let μ (row : ℕ) : ℕ :=
    13 * (CSR.m S.dim S.rows - CSR.offset S.dim S.rows row) + 10 * (S.dim - row)
  refine WP.of_loop_potential_state I μ ?_ (s := 0) ?_ ?_
  · rintro row y ⟨hrow_le, h0, h1, h2, h3, h4, h5, h6, h7, h8, hycsr, hyv, hdone, hymod⟩ hc
    have hrow_lt : row < S.dim := by simpa only [Cond.holds_lt, h6, h0] using hc
    have hoff_succ := CSR.offset_succ S.dim S.rows hrow_lt
    have hoff_le_m : CSR.offset S.dim S.rows (row + 1) ≤ CSR.m S.dim S.rows :=
      CSR.offset_n S.dim S.rows ▸ CSR.offset_mono S.dim S.rows (by omega)
    obtain ⟨y', he, r0, r1, r2, r3, r4, r5, r6, r7, r8, hcsr', hv', hcur, hne, hw⟩ :=
      spmvOuterBody_exec S hrow_lt hmod hdbase hin_fit hout_fit hdisj_csr hdisj_in
        h0 h1 h2 h3 h4 h5 h6 h7 h8 hycsr hyv
    refine ⟨row + 1, y', _, he, ⟨by omega, r0, r1, r2, r3, r4, r5, r6, r7, r8, hcsr', hv',
      fun i hi => ?_, Modifies.trans_self hymod hw⟩, ?_⟩
    · by_cases hir : i.val = row
      · have hiu : i = ⟨row, hrow_lt⟩ := Fin.ext hir
        rw [hir, hiu, hcur]
      · rw [hne _ (by omega)]
        exact hdone i (by omega)
    · dsimp only [μ]
      rw [hoff_succ]
      omega
  · dsimp only [I]
    wram_simp [hn, hp, hin, hout, hcsr, hv]
    exact ⟨Nat.zero_le _, by simp [CSR.offset], fun _ h => False.elim h, Modifies.refl _ _⟩
  · rintro row y ⟨hrow_le, h0, h1, h2, h3, -, -, h6, -, -, -, -, hdone, hymod⟩ hstop
    have hrow_eq : row = S.dim := by
      simp only [Cond.holds_lt, h6, h0] at hstop
      omega
    refine ⟨?_, fun i => hdone i (by omega), hymod, h0, h1, h2, h3⟩
    dsimp only [μ]
    wram_simp
    have hoff0 : CSR.offset S.dim S.rows 0 = 0 := by simp [CSR.offset]
    rw [hoff0]
    omega

/-! ### 3. Modular dot product `acc ← (u ⬝ᵥ v) % p` -/

/-- Loop body of `dotProdCode`. -/
@[expose]
def dotProdBody : Code .standard 9 :=
  let rP : Fin 9 := 1
  let rUPtr : Fin 9 := 2
  let rVPtr : Fin 9 := 3
  let rAcc : Fin 9 := 4
  let rOne : Fin 9 := 6
  let rT1 : Fin 9 := 7
  let rT2 : Fin 9 := 8
  ram[
    rT1 ← *rUPtr; rT2 ← *rVPtr; rT1 ← rT1 * rT2; rAcc ← rAcc + rT1; rAcc ← rAcc % rP;
    rUPtr ← rUPtr + rOne; rVPtr ← rVPtr + rOne
  ]

/-- Word-RAM subroutine computing the dot product `(u ⬝ᵥ v).val` mod `p` into register `4`. -/
@[expose]
def dotProdCode : Code .standard 9 :=
  let rN : Fin 9 := 0
  let rUPtr : Fin 9 := 2
  let rAcc : Fin 9 := 4
  let rUEnd : Fin 9 := 5
  let rOne : Fin 9 := 6
  ram[
    rAcc ← #0; rOne ← #1; rUEnd ← rUPtr + rN;
    while rUPtr < rUEnd do [ ⟪dotProdBody⟫ ]
  ]

/-- Execution specification for `dotProdCode`: computes `(u ⬝ᵥ v).val` in register `4` in at most
`9 * n + 5` instructions without modifying memory. -/
theorem dotProdCode_exec {w n p uBase vBase : ℕ} [Fact p.Prime]
    {u v : Fin n → ZMod p} (hmod : Fits w (p * p + p + 4))
    (hu_fit : Fits w (uBase + n)) (hv_fit : Fits w (vBase + n))
    (x : Data 9) (hn : x.regs 0 = n) (hp : x.regs 1 = p)
    (hu_reg : x.regs 2 = uBase) (hv_reg : x.regs 3 = vBase)
    (hu : HoldsVec uBase n p x.mem u) (hv : HoldsVec vBase n p x.mem v) :
    ∃ y, ExecWithin w dotProdCode x y (9 * n + 5) ∧
      y.regs 4 = (u ⬝ᵥ v).val ∧ y.mem = x.mem := by
  obtain ⟨hp_pos, hfit_p, hfit_1⟩ := fits_mod_p_basics hmod
  wram_exec [dotProdCode, hn, hu_reg]
  let P (pos : ℕ) (z : Data 9) : Prop :=
    uBase ≤ pos ∧ z.regs 3 = vBase + (pos - uBase) ∧
    z.regs 4 = (∑ i : Fin n, if i.val < pos - uBase then u i * v i else 0).val ∧
    z.mem = x.mem
  wram_loop_count P limit (uBase + n) cost 7 [hu_reg, hv_reg]
  · exact ⟨le_rfl, by simp⟩
  · intro pos hlt r m hpos ⟨hlo, hz3, hz4, hzm⟩
    set k := pos - uBase
    have hk_lt : k < n := by omega
    let ki : Fin n := ⟨k, hk_lt⟩
    have hpos_eq : uBase + k = pos := by omega
    have hu_val : x.mem pos = (u ki).val := hpos_eq ▸ hu ki
    have hv_val : x.mem (vBase + k) = (v ki).val := hv ki
    have hacc_lt : r 4 < p := hz4 ▸ ZMod.val_lt _
    have hu_lt : (u ki).val < p := ZMod.val_lt _
    have hv_lt : (v ki).val < p := ZMod.val_lt _
    wram_exec [dotProdBody, hp, hpos, hz3, hzm, hu_val, hv_val]
    wram_simp [hpos, hzm]
    refine ⟨by omega, by omega, ?_⟩
    have hk1 : pos + 1 - uBase = k + 1 := by omega
    rw [hz4, zmod_val_add_mul, hk1]
    congr 1
    have hpt : ∀ i : Fin n, (if i.val < k + 1 then u i * v i else 0) =
        (if i.val < k then u i * v i else 0) + (if i = ki then u i * v i else 0) := fun i => by
      by_cases h1 : i.val < k
      · have hne : i ≠ ki := fun h => by
          subst h
          dsimp only [ki] at h1
          omega
        simp [h1, hne, show i.val < k + 1 by omega]
      · by_cases h2 : i = ki
        · subst h2
          simp [ki]
        · have hnot : ¬ i.val < k + 1 := fun hlt' => h2 (Fin.ext (by dsimp only [ki]; omega))
          simp [h1, h2, hnot]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rintro r m - ⟨-, -, hz4, hzm⟩
    refine ⟨by omega, ?_, hzm⟩
    rw [hz4]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]

/-! ### 4. Vector copy, zero, AXPY, scale, equality, and first-nonzero scan -/

/-- Word-RAM subroutine copying `len` words from `srcBase` to `dstBase`. -/
@[expose]
def vecCopyCode : Code .standard 6 :=
  let rLen : Fin 6 := 0
  let rSrc : Fin 6 := 1
  let rDst : Fin 6 := 2
  let rEnd : Fin 6 := 3
  let rOne : Fin 6 := 4
  let rTmp : Fin 6 := 5
  ram[
    rOne ← #1; rEnd ← rSrc + rLen;
    while rSrc < rEnd do [
      rTmp ← *rSrc; *rDst ← rTmp; rSrc ← rSrc + rOne; rDst ← rDst + rOne
    ]
  ]

/-- Execution specification for `vecCopyCode` on disjoint source and destination buffers. -/
theorem vecCopyCode_exec {w len srcBase dstBase : ℕ}
    (hfit1 : Fits w 1) (hsrc_fit : Fits w (srcBase + len)) (hdst_fit : Fits w (dstBase + len))
    (hdisj : dstBase + len ≤ srcBase ∨ srcBase + len ≤ dstBase)
    (x : Data 6) (hlen : x.regs 0 = len) (hsrc : x.regs 1 = srcBase) (hdst : x.regs 2 = dstBase) :
    ∃ y, ExecWithin w vecCopyCode x y (6 * len + 4) ∧
      (∀ i < len, y.mem (dstBase + i) = x.mem (srcBase + i)) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem := by
  wram_exec [vecCopyCode, hlen, hsrc]
  let P (pos : ℕ) (z : Data 6) : Prop :=
    srcBase ≤ pos ∧ z.regs 2 = dstBase + (pos - srcBase) ∧
    (∀ i < pos - srcBase, z.mem (dstBase + i) = x.mem (srcBase + i)) ∧
    Modifies (Block.mk dstBase len).footprint x.mem z.mem
  wram_loop_count P limit (srcBase + len) cost 4 [hsrc, hdst]
  · exact ⟨le_rfl, Modifies.refl _ _⟩
  · intro pos hlt r m hpos ⟨hlo, hz2, hcopied, hzmod⟩
    let k := pos - srcBase
    have hk_lt : k < len := by omega
    have hsrc_not : pos ∉ (Block.mk dstBase len).footprint := Block.notMem_footprint (by omega)
    have hpos_eq : srcBase + k = pos := by omega
    have hsrc_val : m pos = x.mem (srcBase + k) := by
      rw [hzmod _ hsrc_not, hpos_eq]
    wram_exec [hpos, hz2, hsrc_val]
    wram_simp [hpos]
    refine ⟨by omega, by omega, fun i hi => ?_,
      Modifies.trans_self hzmod (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
    simp only [Data.write_mem, Data.set_mem, Data.havoc_mem]
    by_cases hik : i = k
    · subst hik
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega)]
      exact hcopied i (by omega)
  · rintro r m - ⟨-, -, hcopied, hzmod⟩
    refine ⟨by omega, fun i hi => hcopied i (by omega), hzmod⟩

/-- Word-RAM subroutine zeroing `len` consecutive words starting at `dstBase`. -/
@[expose]
def vecZeroCode : Code .standard 5 :=
  let rLen : Fin 5 := 0
  let rDst : Fin 5 := 1
  let rEnd : Fin 5 := 2
  let rZero : Fin 5 := 3
  let rOne : Fin 5 := 4
  ram[
    rZero ← #0; rOne ← #1; rEnd ← rDst + rLen;
    while rDst < rEnd do [
      *rDst ← rZero; rDst ← rDst + rOne
    ]
  ]

/-- Execution specification for `vecZeroCode`. -/
theorem vecZeroCode_exec {w len dstBase : ℕ}
    (hfit1 : Fits w 1) (hdst_fit : Fits w (dstBase + len))
    (x : Data 5) (hlen : x.regs 0 = len) (hdst : x.regs 1 = dstBase) :
    ∃ y, ExecWithin w vecZeroCode x y (4 * len + 5) ∧
      (∀ i < len, y.mem (dstBase + i) = 0) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem := by
  wram_exec [vecZeroCode, hlen, hdst]
  let P (pos : ℕ) (z : Data 5) : Prop :=
    dstBase ≤ pos ∧ (∀ i < pos - dstBase, z.mem (dstBase + i) = 0) ∧
    Modifies (Block.mk dstBase len).footprint x.mem z.mem
  wram_loop_count P limit (dstBase + len) cost 2 [hdst]
  · exact ⟨le_rfl, Modifies.refl _ _⟩
  · intro pos hlt r m hpos ⟨hlo, hzero, hzmod⟩
    wram_exec [hpos]
    wram_simp [hpos]
    refine ⟨by omega, fun i hi => ?_,
      Modifies.trans_self hzmod (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
    simp only [Data.write_mem, Data.havoc_mem]
    by_cases hik : dstBase + i = pos
    · rw [hik]
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hik]
      exact hzero i (by omega)
  · rintro r m - ⟨-, hzero, hzmod⟩
    refine ⟨by omega, fun i hi => hzero i (by omega), hzmod⟩

/-- Word-RAM subroutine computing `dst[i] ← (src[i] + c * b[i]) % p` for `i < len`. -/
@[expose]
def vecAxpyCode : Code .standard 10 :=
  let rLen : Fin 10 := 0
  let rP : Fin 10 := 1
  let rScalar : Fin 10 := 2
  let rSrc : Fin 10 := 3
  let rB : Fin 10 := 4
  let rDst : Fin 10 := 5
  let rEnd : Fin 10 := 6
  let rOne : Fin 10 := 7
  let rT1 : Fin 10 := 8
  let rT2 : Fin 10 := 9
  ram[
    rOne ← #1; rEnd ← rSrc + rLen;
    while rSrc < rEnd do [
      rT1 ← *rB; rT1 ← rT1 * rScalar; rT2 ← *rSrc; rT2 ← rT2 + rT1; rT2 ← rT2 % rP; *rDst ← rT2;
      rSrc ← rSrc + rOne; rB ← rB + rOne; rDst ← rDst + rOne
    ]
  ]

/-- Execution specification for `vecAxpyCode` (supporting in-place `dstBase = srcBase` or disjoint
`srcBase`). -/
theorem vecAxpyCode_exec {w len p srcBase bBase dstBase : ℕ} [Fact p.Prime]
    {c : ZMod p} {srcVals bVals : ℕ → ZMod p} (hmod : Fits w (p * p + p + 4))
    (hsrc_fit : Fits w (srcBase + len)) (hb_fit : Fits w (bBase + len))
    (hdst_fit : Fits w (dstBase + len))
    (hdisj_src : dstBase = srcBase ∨ dstBase + len ≤ srcBase ∨ srcBase + len ≤ dstBase)
    (hdisj_b : dstBase + len ≤ bBase ∨ bBase + len ≤ dstBase)
    (x : Data 10) (hlen : x.regs 0 = len) (hp : x.regs 1 = p) (hc : x.regs 2 = c.val)
    (hsrc : x.regs 3 = srcBase) (hb : x.regs 4 = bBase) (hdst : x.regs 5 = dstBase)
    (hsrc_mem : ∀ i < len, x.mem (srcBase + i) = (srcVals i).val)
    (hb_mem : ∀ i < len, x.mem (bBase + i) = (bVals i).val) :
    ∃ y, ExecWithin w vecAxpyCode x y (11 * len + 4) ∧
      (∀ i < len, y.mem (dstBase + i) = (srcVals i + c * bVals i).val) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem := by
  obtain ⟨hp_pos, hfit_p, hfit_1⟩ := fits_mod_p_basics hmod
  wram_exec [vecAxpyCode, hlen, hsrc]
  let P (pos : ℕ) (z : Data 10) : Prop :=
    srcBase ≤ pos ∧ z.regs 4 = bBase + (pos - srcBase) ∧ z.regs 5 = dstBase + (pos - srcBase) ∧
    (∀ i < pos - srcBase, z.mem (dstBase + i) = (srcVals i + c * bVals i).val) ∧
    Modifies (Block.mk dstBase (pos - srcBase)).footprint x.mem z.mem
  wram_loop_count P limit (srcBase + len) cost 9 [hsrc, hb, hdst]
  · exact ⟨le_rfl, Modifies.refl _ _⟩
  · intro pos hlt r m hpos ⟨hlo, hz4, hz5, hdone, hzmod⟩
    set k := pos - srcBase
    have hk_lt : k < len := by omega
    have hb_not : bBase + k ∉ (Block.mk dstBase k).footprint := Block.notMem_footprint (by omega)
    have hsrc_not : pos ∉ (Block.mk dstBase k).footprint := by
      rw [Block.mem_footprint]
      dsimp only [Block.Owns]
      rcases hdisj_src with rfl | h1 | h2 <;> omega
    have hb_val : m (bBase + k) = (bVals k).val := by rw [hzmod _ hb_not, hb_mem k hk_lt]
    have hpos_eq : pos = srcBase + k := by omega
    have hsrc_val : m pos = (srcVals k).val := by
      rw [hzmod _ hsrc_not, hpos_eq, hsrc_mem k hk_lt]
    have hsrc_lt : (srcVals k).val < p := ZMod.val_lt _
    have hb_lt : (bVals k).val < p := ZMod.val_lt _
    have hc_lt : c.val < p := ZMod.val_lt _
    wram_exec [hp, hc, hpos, hz4, hz5, hb_val, hsrc_val]
    wram_simp [hpos]
    refine ⟨by omega, by omega, by omega, fun i hi => ?_,
      Modifies.trans_self (Modifies.of_block_subset le_rfl (by omega) hzmod)
        (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
    simp only [Data.write_mem, Data.set_mem, Data.havoc_mem]
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self, Nat.mul_comm (bVals k).val c.val]
      exact zmod_val_add_mul (srcVals k) c (bVals k)
    · rw [Function.update_of_ne (by omega)]
      exact hdone i (by omega)
  · rintro r m - ⟨-, -, -, hdone, hzmod⟩
    exact ⟨by omega, hdone, hzmod⟩

/-- Word-RAM subroutine scaling a vector in place modulo `p`: `dst[i] ← (c * dst[i]) % p`. -/
@[expose]
def vecScaleCode : Code .standard 8 :=
  let rLen : Fin 8 := 0
  let rP : Fin 8 := 1
  let rScalar : Fin 8 := 2
  let rDst : Fin 8 := 3
  let rEnd : Fin 8 := 4
  let rOne : Fin 8 := 5
  let rT1 : Fin 8 := 6
  ram[
    rOne ← #1; rEnd ← rDst + rLen;
    while rDst < rEnd do [
      rT1 ← *rDst; rT1 ← rT1 * rScalar; rT1 ← rT1 % rP; *rDst ← rT1; rDst ← rDst + rOne
    ]
  ]

/-- Execution specification for `vecScaleCode`. -/
theorem vecScaleCode_exec {w len p dstBase : ℕ} [Fact p.Prime]
    {c : ZMod p} {v : Fin len → ZMod p}
    (hmod : Fits w (p * p + p + 4)) (hdst_fit : Fits w (dstBase + len))
    (x : Data 8) (hlen : x.regs 0 = len) (hp : x.regs 1 = p) (hc : x.regs 2 = c.val)
    (hdst : x.regs 3 = dstBase) (hv : HoldsVec dstBase len p x.mem v) :
    ∃ y, ExecWithin w vecScaleCode x y (7 * len + 4) ∧
      HoldsVec dstBase len p y.mem (c • v) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem := by
  obtain ⟨hp_pos, hfit_p, hfit_1⟩ := fits_mod_p_basics hmod
  wram_exec [vecScaleCode, hlen, hdst]
  let P (pos : ℕ) (z : Data 8) : Prop :=
    dstBase ≤ pos ∧
    (∀ i : Fin len, i.val < pos - dstBase → z.mem (dstBase + i.val) = ((c • v) i).val) ∧
    Modifies (Block.mk dstBase (pos - dstBase)).footprint x.mem z.mem
  wram_loop_count P limit (dstBase + len) cost 5 [hdst]
  · exact ⟨le_rfl, Modifies.refl _ _⟩
  · intro pos hlt r m hpos ⟨hlo, hdone, hzmod⟩
    set k := pos - dstBase
    have hk_lt : k < len := by omega
    let ki : Fin len := ⟨k, hk_lt⟩
    have hnot : pos ∉ (Block.mk dstBase k).footprint := Block.notMem_footprint (by omega)
    have hpos_eq : pos = dstBase + k := by omega
    have hval : m pos = (v ki).val := by
      rw [hzmod _ hnot, hpos_eq]
      exact hv ki
    have hv_lt : (v ki).val < p := ZMod.val_lt _
    have hc_lt : c.val < p := ZMod.val_lt _
    wram_exec [hp, hc, hpos, hval]
    wram_simp [hpos]
    refine ⟨by omega, fun i hi => ?_,
      Modifies.trans_self (Modifies.of_block_subset le_rfl (by omega) hzmod)
        (Modifies.write_of_owns ⟨by omega, by omega⟩ _)⟩
    simp only [Data.write_mem, Data.set_mem, Data.havoc_mem]
    by_cases hik : i = ki
    · subst hik
      have haddr : dstBase + ki.val = pos := by
        dsimp only [ki]
        omega
      rw [haddr, Function.update_self, Nat.mul_comm (v ki).val c.val]
      exact zmod_val_mul c (v ki)
    · have hne_val : i.val ≠ k := fun h => hik (Fin.ext h)
      rw [Function.update_of_ne (by omega)]
      exact hdone i (by omega)
  · rintro r m - ⟨-, hdone, hzmod⟩
    exact ⟨by omega, fun i => hdone i i.isLt, hzmod⟩

/-- Word-RAM subroutine checking word-for-word equality of two length-`n` arrays. -/
@[expose]
def vecEqCode : Code .standard 9 :=
  let rN : Fin 9 := 0
  let rA : Fin 9 := 1
  let rB : Fin 9 := 2
  let rRes : Fin 9 := 3
  let rEnd : Fin 9 := 4
  let rOne : Fin 9 := 5
  let rT1 : Fin 9 := 6
  let rT2 : Fin 9 := 7
  let rZero : Fin 9 := 8
  ram[
    rRes ← #1; rOne ← #1; rEnd ← rA + rN;
    while rA < rEnd do [
      rT1 ← *rA; rT2 ← *rB;
      if rT1 = rT2 then [ rZero ← #0 ] else [ rRes ← #0 ];
      rA ← rA + rOne; rB ← rB + rOne
    ]
  ]

/-- Execution specification for `vecEqCode`: sets register `3` to `1` iff the two slices match. -/
theorem vecEqCode_exec {w n aBase bBase : ℕ}
    (hfit1 : Fits w 1) (ha_fit : Fits w (aBase + n)) (hb_fit : Fits w (bBase + n))
    (x : Data 9) (hn : x.regs 0 = n) (ha : x.regs 1 = aBase) (hb : x.regs 2 = bBase) :
    ∃ y, ExecWithin w vecEqCode x y (9 * n + 5) ∧
      (y.regs 3 = 1 ↔ ∀ i < n, x.mem (aBase + i) = x.mem (bBase + i)) ∧
      y.regs 3 ≤ 1 ∧ y.mem = x.mem := by
  wram_exec [vecEqCode, hn, ha]
  let P (pos : ℕ) (z : Data 9) : Prop :=
    aBase ≤ pos ∧ z.regs 2 = bBase + (pos - aBase) ∧
    (z.regs 3 = 1 ↔ ∀ i < pos - aBase, x.mem (aBase + i) = x.mem (bBase + i)) ∧
    z.regs 3 ≤ 1 ∧ z.mem = x.mem
  wram_loop_count P limit (aBase + n) cost 7 [ha, hb]
  · intro pos hlt r m hpos ⟨hlo, hz2, hres, hle1, hzm⟩
    let k := pos - aBase
    wram_exec [hpos, hz2, hzm]
    · wram_simp [hpos, hzm]
      refine ⟨by omega, by omega, ?_, hle1⟩
      rw [hres]
      constructor
      · intro hall i hi
        by_cases hik : i = k
        · subst hik
          have haddr : aBase + k = pos := by omega
          simpa only [haddr] using hc
        · exact hall i (by omega)
      · intro hall i hi
        exact hall i (by omega)
    · wram_simp [hpos, hzm]
      refine ⟨by omega, by omega, False.elim, fun hall => hc ?_⟩
      have haddr : aBase + k = pos := by omega
      simpa only [haddr] using hall k (by omega)
  · rintro r m - ⟨-, -, hres, hle1, hzm⟩
    exact ⟨by omega, hres, hle1, hzm⟩

/-- Word-RAM subroutine scanning `[aBase, aBase + n)` for the first nonzero entry. -/
@[expose]
def findNonzeroCode : Code .standard 8 :=
  let rN : Fin 8 := 0
  let rBase : Fin 8 := 1
  let rIdx : Fin 8 := 2
  let rLim : Fin 8 := 3
  let rAddr : Fin 8 := 4
  let rVal : Fin 8 := 5
  let rZero : Fin 8 := 6
  let rOne : Fin 8 := 7
  ram[
    rIdx ← #0; rLim ← rN; rZero ← #0; rOne ← #1;
    while rIdx < rLim do [
      rAddr ← rBase + rIdx; rVal ← *rAddr;
      if rVal = rZero then [ rIdx ← rIdx + rOne ] else [ rLim ← rIdx ]
    ]
  ]

/-- Execution specification for `findNonzeroCode`: returns in register `2` the least index `< n`
with a nonzero word, or `n` if all `n` words are zero. -/
theorem findNonzeroCode_exec {w n aBase : ℕ}
    (hfit1 : Fits w 1) (ha_fit : Fits w (aBase + n))
    (x : Data 8) (hn : x.regs 0 = n) (hbase : x.regs 1 = aBase) :
    ∃ y, ExecWithin w findNonzeroCode x y (7 * n + 6) ∧
      y.regs 2 ≤ n ∧
      (∀ j < y.regs 2, x.mem (aBase + j) = 0) ∧
      (y.regs 2 < n → x.mem (aBase + y.regs 2) ≠ 0) ∧
      y.mem = x.mem := by
  wram_exec [findNonzeroCode, hn]
  let I (y : Data 8) : Prop :=
    y.regs 2 ≤ y.regs 3 ∧ y.regs 3 ≤ n ∧
    (∀ j < y.regs 2, x.mem (aBase + j) = 0) ∧
    (y.regs 3 < n → y.regs 2 = y.regs 3 ∧ x.mem (aBase + y.regs 2) ≠ 0) ∧
    y.mem = x.mem
  wram_loop_invariant I measure (fun y => y.regs 3 - y.regs 2) cost 5
  · rintro r m ⟨hle, hlim, hzeros, hfound, hym⟩ hlt
    wram_exec [hbase, hym]
    · wram_simp [hym]
      refine ⟨⟨by omega, hlim, fun j hj => ?_, fun hlim_lt => ?_⟩, by omega⟩
      · by_cases hj2 : j = r 2
        · subst hj2
          exact hc
        · exact hzeros j (by omega)
      · exact absurd (hfound hlim_lt).1 (by omega)
    · wram_simp [hym]
      exact ⟨⟨le_rfl, by omega, hzeros, fun _ => hc⟩, by omega⟩
  · rintro r m ⟨hle, hlim, hzeros, hfound, hym⟩ hstop
    refine ⟨by omega, by omega, hzeros, fun hlt => (hfound (by omega)).2, hym⟩

/-- Translates the output flag of `vecEqCode` on two `HoldsVec` slices into `u = v`. -/
theorem vecEq_of_holdsVec {n p aBase bBase r : ℕ} [Fact p.Prime] {mem : ℕ → ℕ}
    {u v : Fin n → ZMod p} (hu : HoldsVec aBase n p mem u) (hv : HoldsVec bBase n p mem v)
    (hiff : r = 1 ↔ ∀ i < n, mem (aBase + i) = mem (bBase + i)) (hle : r ≤ 1) :
    (r = 1 ↔ u = v) ∧ r = if u = v then 1 else 0 := by
  have heq : r = 1 ↔ u = v := hiff.trans
    ⟨fun h => funext fun i => ZMod.val_injective p (hu i ▸ hv i ▸ h i.val i.isLt),
     fun h i hi => by rw [hu ⟨i, hi⟩, hv ⟨i, hi⟩, h]⟩
  refine ⟨heq, ?_⟩
  by_cases huv : u = v
  · simp [huv, heq.mpr huv]
  · simp only [huv, ↓reduceIte]
    have hne : r ≠ 1 := fun h1 => huv (heq.mp h1)
    omega

/-- Translates the output index of `findNonzeroCode` on a `HoldsVec` slice into `v = 0` vs
`v ≠ 0`. -/
theorem holdsVec_eq_zero_iff_findNonzero {n p base idx : ℕ} [Fact p.Prime] {mem : ℕ → ℕ}
    {v : Fin n → ZMod p} (hv : HoldsVec base n p mem v)
    (hz : ∀ j < idx, mem (base + j) = 0) (hnz : idx < n → mem (base + idx) ≠ 0) :
    (idx = n → v = 0) ∧ (idx < n → v ≠ 0) :=
  ⟨fun h => funext fun i => (ZMod.val_eq_zero _).mp (hv i ▸ hz i.val (h ▸ i.isLt)),
   fun h hv0 => hnz h (by rw [hv ⟨idx, h⟩, hv0]; simp)⟩

end Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal
