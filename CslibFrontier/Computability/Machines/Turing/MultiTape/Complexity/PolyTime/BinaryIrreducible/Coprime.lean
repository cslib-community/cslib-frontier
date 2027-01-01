/-
Copyright (c) 2027 David Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.AffineDisperser.Li.Berlekamp
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import CslibFrontier.Computability.Complexity.AffineDisperser.Li.ShoupPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots
import CslibFrontier.Tactic.PolyTime
import Mathlib.RingTheory.AlgebraTower

/-!
# Combining binary irreducibles of coprime degrees

Shoup combines roots of irreducibles of coprime degrees by adding them in a common field.
We compute the minimal polynomial of the sum from a linear dependence among its powers,
instead of multiplying its Frobenius conjugate factors directly.

## Main definitions

* `Cslib.binaryCoprimeIrreducibleBits`: compute the coefficient word from two given moduli.

## Main results

* `Cslib.binaryCoprimeIrreducibleBits_spec`: the result is irreducible of degree the product of the
  two input degrees.
* `Cslib.computableInPolyTime_binaryCoprimeIrreducibleBits`: one deterministic multitape machine
  computes the result in polynomial time.

## References

* [V. Shoup, *New Algorithms for Finding Irreducible Polynomials over Finite Fields*][Shoup1990],
  January 31, 1989 manuscript, §2, Lemma 2.4 and Step 2 (p. 7).
-/

public section

namespace Cslib

open AffineDisperser.Li BitString Polynomial Turing.MultiTapeTM

private def bitGrid (rows cols : ℕ) (entry : ℕ → ℕ → Bool) : List (List Bool) :=
  (List.range rows).map fun i => (List.range cols).map (entry i)

private def gridBit (v : List (List Bool)) (i j : ℕ) : Bool :=
  (v.getD i []).getD j false

private def transposeGrid (rows cols : ℕ) (v : List (List Bool)) : List (List Bool) :=
  bitGrid cols rows fun j i => gridBit v i j

private def gridMulX (rows : ℕ) (f : List Bool) (v : List (List Bool)) : List (List Bool) :=
  (List.range rows).map fun i => mulXMod (f ++ [true]) (v.getD i [])

private def gridXor (rows cols : ℕ) (u v : List (List Bool)) : List (List Bool) :=
  bitGrid rows cols fun i j => xor (gridBit u i j) (gridBit v i j)

private def rootSumStep (f g : List Bool) (v : List (List Bool)) : List (List Bool) :=
  let xRows := gridMulX g.length f v
  let yCols := gridMulX f.length g (transposeGrid g.length f.length v)
  gridXor g.length f.length xRows (transposeGrid f.length g.length yCols)

private def gridOne (rows cols : ℕ) : List (List Bool) :=
  bitGrid rows cols fun i j => i == 0 && j == 0

private def rootSumPowers (f g : List Bool) : List (List (List Bool)) :=
  (List.range (g.length * f.length + 1)).map fun n =>
    (rootSumStep f g)^[n] (gridOne g.length f.length)

private def rootSumMatrix (f g : List Bool) : List (List Bool) :=
  let pows := rootSumPowers f g
  (List.range (g.length * f.length)).map fun i =>
    pows.map fun v => gridBit v (i / f.length) (i % f.length)

/-- Take the lower coefficients of two monic binary polynomials, constant coefficient first.
The output includes its leading coefficient. Correctness requires irreducible inputs of coprime
degrees. -/
def binaryCoprimeIrreducibleBits (f g : List Bool) : List Bool :=
  kernelVecBits (g.length * f.length + 1) (rootSumMatrix f g)

private theorem getD_bitGrid (rows cols : ℕ) (entry : ℕ → ℕ → Bool) {i : ℕ} (hi : i < rows) :
    (bitGrid rows cols entry).getD i [] = (List.range cols).map (entry i) :=
  List.getD_map_range _ _ hi

private theorem gridBit_bitGrid (rows cols : ℕ) (entry : ℕ → ℕ → Bool)
    {i j : ℕ} (hi : i < rows) (hj : j < cols) :
    gridBit (bitGrid rows cols entry) i j = entry i j := by
  rw [gridBit, getD_bitGrid rows cols entry hi, List.getD_map_range _ _ hj]

private noncomputable def evalGrid {L : Type*} [Field L] [Algebra (ZMod 2) L]
    (x y : L) (rows cols : ℕ) (v : List (List Bool)) : L :=
  ∑ i : Fin rows, ∑ j : Fin cols, bitEquiv.symm (gridBit v i.val j.val) • (x ^ j.val * y ^ i.val)

private theorem evalGrid_eq_sum_rows {L : Type*} [Field L] [Algebra (ZMod 2) L]
    (x y : L) (rows cols : ℕ) (v : List (List Bool))
    (hv : ∀ i : Fin rows, (v.getD i.val []).length = cols) :
    evalGrid x y rows cols v = ∑ i : Fin rows, (polyOfBits (v.getD i.val [])).aeval x * y ^ i.val := by
  unfold evalGrid
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_polyOfBits, hv i, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by simp only [gridBit, Algebra.smul_def, mul_assoc]

private theorem evalGrid_transpose {L : Type*} [Field L] [Algebra (ZMod 2) L]
    (x y : L) (rows cols : ℕ) (v : List (List Bool)) :
    evalGrid y x cols rows (transposeGrid rows cols v) = evalGrid x y rows cols v := by
  unfold evalGrid
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [transposeGrid, gridBit_bitGrid _ _ _ j.isLt i.isLt, mul_comm (y ^ i.val)]

private theorem evalGrid_mulX {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {x : L} (y : L) (rows : ℕ) {f : List Bool} (v : List (List Bool))
    (hx : (polyOfBits (f ++ [true])).aeval x = 0)
    (hv : ∀ i : Fin rows, (v.getD i.val []).length = f.length) :
    evalGrid x y rows f.length (gridMulX rows f v) = x * evalGrid x y rows f.length v := by
  have hr (i : Fin rows) : (gridMulX rows f v).getD i.val [] =
      mulXMod (f ++ [true]) (v.getD i.val []) := List.getD_map_range _ _ i.isLt
  have hlen (i : Fin rows) : ((gridMulX rows f v).getD i.val []).length = f.length := by
    rw [hr i, length_mulXMod _ _ (by simpa using hv i)]
    simp
  rw [evalGrid_eq_sum_rows _ _ _ _ _ hlen, evalGrid_eq_sum_rows _ _ _ _ _ hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hr i, aeval_polyOfBits_mulXMod (hv i) hx, mul_assoc]

private theorem evalGrid_xor {L : Type*} [Field L] [Algebra (ZMod 2) L]
    (x y : L) (rows cols : ℕ) (u v : List (List Bool)) :
    evalGrid x y rows cols (gridXor rows cols u v) =
      evalGrid x y rows cols u + evalGrid x y rows cols v := by
  simp only [evalGrid, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [gridXor, gridBit_bitGrid _ _ _ i.isLt j.isLt, ← Bool.add_eq_xor, map_add, add_smul]

private theorem evalGrid_rootSumStep {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {x y : L} {f g : List Bool} (v : List (List Bool))
    (hx : (polyOfBits (f ++ [true])).aeval x = 0) (hy : (polyOfBits (g ++ [true])).aeval y = 0)
    (hv : ∀ i : Fin g.length, (v.getD i.val []).length = f.length) :
    evalGrid x y g.length f.length (rootSumStep f g v) =
      (x + y) * evalGrid x y g.length f.length v := by
  have ht (i : Fin f.length) :
      ((transposeGrid g.length f.length v).getD i.val []).length = g.length := by
    rw [transposeGrid, getD_bitGrid _ _ _ i.isLt, List.length_map, List.length_range]
  rw [rootSumStep, evalGrid_xor, evalGrid_transpose, evalGrid_mulX y g.length v hx hv,
    evalGrid_mulX x f.length _ hy ht, evalGrid_transpose, add_mul]

private theorem evalGrid_one {L : Type*} [Field L] [Algebra (ZMod 2) L]
    (x y : L) {rows cols : ℕ} (hm : 0 < rows) (hn : 0 < cols) :
    evalGrid x y rows cols (gridOne rows cols) = 1 := by
  classical
  let i₀ : Fin rows := ⟨0, hm⟩
  let j₀ : Fin cols := ⟨0, hn⟩
  rw [evalGrid, Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · rw [gridOne, gridBit_bitGrid _ _ _ i₀.isLt j₀.isLt]
      simp [i₀, j₀]
    · intro j _ hj
      have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
      rw [gridOne, gridBit_bitGrid _ _ _ i₀.isLt j.isLt]
      change bitEquiv.symm (true && (j.val == 0)) • _ = 0
      rw [Bool.true_and, beq_eq_false_iff_ne.mpr hj', bitEquiv_symm_false, zero_smul]
    · simp
  · intro i _ hi
    have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [gridOne, gridBit_bitGrid _ _ _ i.isLt j.isLt, beq_eq_false_iff_ne.mpr hi',
      Bool.false_and, bitEquiv_symm_false, zero_smul]
  · simp

private theorem evalGrid_rootSumPowers {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {x y : L} {f g : List Bool} (hf : 0 < f.length) (hg : 0 < g.length)
    (hx : (polyOfBits (f ++ [true])).aeval x = 0) (hy : (polyOfBits (g ++ [true])).aeval y = 0)
    {n : ℕ} (hn : n < g.length * f.length + 1) :
    evalGrid x y g.length f.length ((rootSumPowers f g).getD n []) = (x + y) ^ n := by
  have hrow (k : ℕ) (i : Fin g.length) :
      (((rootSumStep f g)^[k] (gridOne g.length f.length)).getD i.val []).length = f.length := by
    cases k with
    | zero => rw [Function.iterate_zero, id_eq, gridOne, getD_bitGrid _ _ _ i.isLt,
        List.length_map, List.length_range]
    | succ k => rw [Function.iterate_succ_apply', rootSumStep, gridXor,
        getD_bitGrid _ _ _ i.isLt, List.length_map, List.length_range]
  rw [rootSumPowers, List.getD_map_range _ _ hn]
  clear hn
  induction n with
  | zero => simpa only [Function.iterate_zero, id_eq, pow_zero] using evalGrid_one x y hg hf
  | succ n ih =>
      rw [Function.iterate_succ_apply', evalGrid_rootSumStep _ hx hy (hrow n), ih, pow_succ']

private theorem rootSumMatrix_column {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {x y : L} {f g : List Bool} (hf : 0 < f.length) (hg : 0 < g.length)
    (hx : (polyOfBits (f ++ [true])).aeval x = 0) (hy : (polyOfBits (g ++ [true])).aeval y = 0)
    (B : Module.Basis (Fin g.length × Fin f.length) (ZMod 2) L)
    (hB : ∀ p : Fin g.length × Fin f.length, B p = x ^ p.2.val * y ^ p.1.val)
    (i : Fin (g.length * f.length)) (j : Fin (g.length * f.length + 1)) :
    rowsToZModMatrix _ _ (rootSumMatrix f g) i j =
      (B.reindex finProdFinEquiv).equivFun ((x + y) ^ j.val) i := by
  let u := (rootSumPowers f g).getD j.val []
  have h := evalGrid_rootSumPowers hf hg hx hy j.isLt
  have hrepr : ⇑(B.repr (evalGrid x y g.length f.length u)) =
      fun p => bitEquiv.symm (gridBit u p.1.val p.2.val) := by
    simpa only [evalGrid, hB, Fintype.sum_prod_type] using
      B.repr_sum_self (fun p => bitEquiv.symm (gridBit u p.1.val p.2.val))
  rw [← h, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply, hrepr]
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective i
  have hlen : j.val < (rootSumPowers f g).length := by simpa [rootSumPowers] using j.isLt
  rw [rowsToZModMatrix, bitsToZMod, rootSumMatrix, List.getD_map_range _ _ (finProdFinEquiv p).isLt,
    List.getD_map_of_lt _ _ [] _ hlen, Equiv.symm_apply_apply]
  simp only [u, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Nat.add_mul_div_left _ _ hf,
    Nat.div_eq_of_lt p.2.isLt, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]

/-- **Pairwise coprime combination over `𝔽₂`** (after [Shoup1990], §2, Step 2): the trimmed coefficient
word represents an irreducible binary polynomial of degree the product of the input degrees.
Both inputs omit their leading coefficient, which is `true`. -/
theorem binaryCoprimeIrreducibleBits_spec {f g : List Bool}
    (hf : Irreducible (polyOfBits (f ++ [true]))) (hg : Irreducible (polyOfBits (g ++ [true])))
    (hcop : Nat.Coprime f.length g.length) :
    Irreducible (polyOfBits (binaryCoprimeIrreducibleBits f g)) ∧
      (polyOfBits (binaryCoprimeIrreducibleBits f g)).natDegree = f.length * g.length ∧
      polyTrim (binaryCoprimeIrreducibleBits f g) = binaryCoprimeIrreducibleBits f g ∧
      (binaryCoprimeIrreducibleBits f g).length = f.length * g.length + 1 := by
  let P := polyOfBits (f ++ [true])
  let Q := polyOfBits (g ++ [true])
  have hP : P.natDegree = f.length := natDegree_polyOfBits_append_true f
  have hQ : Q.natDegree = g.length := natDegree_polyOfBits_append_true g
  have : Fact (Irreducible P) := ⟨hf⟩
  let K := AdjoinRoot P
  let pbK := AdjoinRoot.powerBasis hf.ne_zero
  have hdimK : pbK.dim = f.length := (AdjoinRoot.powerBasis_dim _).trans hP
  have hrankK : Module.finrank (ZMod 2) K = f.length := pbK.finrank.trans hdimK
  have : Module.Finite (ZMod 2) K := pbK.finite
  have : Finite K := Module.finite_of_finite (ZMod 2)
  let R := Q.map (algebraMap (ZMod 2) K)
  have hR : Irreducible R := by
    apply irreducible_map_of_coprime_finrank (p := Q) hg
    simpa only [hrankK, hQ] using hcop.symm
  have : Fact (Irreducible R) := ⟨hR⟩
  let L := AdjoinRoot R
  let pbL := AdjoinRoot.powerBasis hR.ne_zero
  have hdimL : pbL.dim = g.length :=
    (AdjoinRoot.powerBasis_dim _).trans
      ((natDegree_map_eq_of_injective (algebraMap (ZMod 2) K).injective Q).trans hQ)
  let x : L := algebraMap K L pbK.gen
  let y : L := pbL.gen
  have hx : P.aeval x = 0 := calc
    P.aeval x = algebraMap K L (P.aeval pbK.gen) :=
      aeval_algHom_apply (IsScalarTower.toAlgHom (ZMod 2) K L) pbK.gen P
    _ = 0 := by rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hy : Q.aeval y = 0 := by
    change Q.aeval (AdjoinRoot.root R) = 0
    rw [AdjoinRoot.aeval_eq_of_algebra, show Q.map (algebraMap (ZMod 2) K) = R from rfl,
      AdjoinRoot.mk_self]
  have hminx : P = minpoly (ZMod 2) x :=
    minpoly.eq_of_irreducible_of_monic hf hx (monic_polyOfBits_append_true f)
  have hminy : Q = minpoly (ZMod 2) y :=
    minpoly.eq_of_irreducible_of_monic hg hy (monic_polyOfBits_append_true g)
  have hdeg : (minpoly (ZMod 2) (x + y)).natDegree = g.length * f.length := by
    rw [natDegree_minpoly_add_of_coprime (x := x) (y := y) (by rwa [← hminx, ← hminy, hP, hQ]),
      ← hminx, ← hminy, hP, hQ, Nat.mul_comm]
  let B := (pbK.basis.smulTower' pbL.basis).reindex
    (Equiv.prodCongr (finCongr hdimL) (finCongr hdimK))
  have hB (p : Fin g.length × Fin f.length) : B p = x ^ p.2.val * y ^ p.1.val := by
    simp only [B, Module.Basis.reindex_apply, Module.Basis.smulTower'_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, pbK.basis_eq_pow, pbL.basis_eq_pow,
      Algebra.smul_def, map_pow, x, y, finCongr_symm, finCongr_apply, Fin.val_cast]
    rfl
  have hm := kernelVecBits_eq_minpoly_of_basis hdeg
    (r := g.length * f.length) (M := rootSumMatrix f g) (by simp [rootSumMatrix])
    (B.reindex finProdFinEquiv)
    (rootSumMatrix_column (hP ▸ hf.natDegree_pos) (hQ ▸ hg.natDegree_pos) hx hy B hB)
  simpa only [binaryCoprimeIrreducibleBits, Nat.mul_comm f.length g.length] using hm

open ComputableInPolyTime in
private theorem polyTime_rootSumPowers :
    ComputableInPolyTime (fun p : List Bool × List Bool => rootSumPowers p.1 p.2)
      (encProd encBits encBits) (encList (encList encBits)) := by
  have hstep : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List (List Bool) => rootSumStep p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) (encList encBits)) (encList encBits) := by
    polytime [rootSumStep, gridMulX, gridXor, transposeGrid, gridBit, bitGrid]
  have hiter : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ =>
      (rootSumStep p.1.1 p.1.2)^[p.2] (gridOne p.1.2.length p.1.1.length))
      (encProd (encProd encBits encBits) encUnary) (encList encBits) := by
    refine iterateWith_of_bounded_growth (par := Prod.fst) (count := Prod.snd)
      (init := fun p : (List Bool × List Bool) × ℕ => gridOne p.1.2.length p.1.1.length)
      (step := fun p : List Bool × List Bool => rootSumStep p.1 p.2)
      (fst _ _) (snd _ _) (by polytime [gridOne, bitGrid]) hstep
      (growth := fun p => p.1.2.length * (2 * p.1.1.length + 1)) ?_ ?_
    · exact (by polytime : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × ℕ => p.1.2.length * (2 * p.1.1.length + 1))
        (encProd (encProd encBits encBits) encUnary) encUnary).polyBounded
    · intro p v
      have hlen : (encList encBits (rootSumStep p.1.1 p.1.2 v)).length ≤
          p.1.2.length * (2 * p.1.1.length + 1) := by
        refine length_encList_le_mul encBits (by simp [rootSumStep, gridXor, bitGrid]) ?_
        intro row hrow
        simp only [rootSumStep, gridXor, bitGrid, List.mem_map] at hrow
        obtain ⟨i, _, rfl⟩ := hrow
        simp
      omega
  unfold rootSumPowers
  exact listTabulate (by polytime) hiter

/-- In polynomial time in the two coefficient-list lengths, a deterministic multitape machine
computes the output word. The time bound does not require the inputs to be irreducible or have
coprime degrees. -/
theorem computableInPolyTime_binaryCoprimeIrreducibleBits :
    ComputableInPolyTime (fun p : List Bool × List Bool => binaryCoprimeIrreducibleBits p.1 p.2)
      (encProd encBits encBits) encBits := by
  have _ := polyTime_rootSumPowers
  polytime [binaryCoprimeIrreducibleBits, rootSumMatrix, gridBit]

private example : binaryCoprimeIrreducibleBits [true, true] [true, true, false] =
    [true, false, true, true, false, true, true] := by decide

private example : binaryCoprimeIrreducibleBits [true, true] [true, true] =
    [false, true, true, false, false] := by decide

private example : binaryCoprimeIrreducibleBits [false] [true, true, false] =
    [true, true, false, true] := by decide

private example : binaryCoprimeIrreducibleBits [true, false] [true, true, false] =
    [true, false, false, false, true, false, true] := by decide

end Cslib
