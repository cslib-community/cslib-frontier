/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

/-!
# Berlekamp–Massey LFSR Synthesis, Cyclic Codes, Roos–HT–BCH Bounds, and Forney Decoding

Purely algebraic, zero-`Real`, zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) development of linear
feedback shift register (LFSR) synthesis, cyclic codes over arbitrary fields, generalized
consecutive-root minimum-distance bounds, and algebraic syndrome decoding:

1. **Berlekamp–Massey LFSR synthesis and Hankel rank:** Massey's discrepancy length-change lower
   bound, the computable Berlekamp–Massey recurrence, exact length minimality, Massey's uniqueness
   biconditional `↔ 2 * L ≤ N`, and the Kronecker–Massey rectangular Hankel matrix rank identity
   `rank = L` for all `L ≤ m` with `L + m ≤ N + 1`.
2. **Cyclic codes, reciprocal duals, and separable generating idempotents:** the canonical
   bijection between cyclic submodules of `Fin n → F` and monic divisors `g ∣ X ^ n - 1`, exact
   dimension `n - g.natDegree`, the reciprocal check-polynomial dual theorem, and the complete
   all-field separable generating idempotent characterization `↔ (n : F) ≠ 0`.
3. **Roos, Hartmann–Tzeng, and BCH minimum-weight bounds with strict separations:** a unified
   Vandermonde hole-annihilation proof of the Roos bound, specializing to Hartmann–Tzeng and BCH,
   paired with exact minimum-weight certifications of the `[17, 9, 5]_2` quadratic-residue code
   (Hartmann–Tzeng `= 5 > 4 ≥` all-stride coprime BCH) and the `[21, 7, 8]_2` cyclic code
   (Roos `= 8 > 6 ≥` all-stride coprime Hartmann–Tzeng).
4. **Key equation, Sugiyama Euclidean solver, and computable BM–Chien–Forney decoder:** the
   syndrome key equation and characteristic-free formal-derivative Forney error-magnitude formula,
   uniqueness up to nonzero scalar, Sugiyama's truncated extended Euclidean solver, and the fully
   computable all-field decoder `bmForneyDecode` correcting all errors of weight `≤ t`.

Complements `CslibFrontier.Foundations.Data.Code.Linear`,
`CslibFrontier.Foundations.Data.Code.ParityCheck`,
`CslibFrontier.Foundations.Data.Code.ReedSolomon`, and
`CslibFrontier.Foundations.Data.Code.BerlekampWelch`.
To preserve the `assert_not_exists Real` / `assert_not_exists Complex` boundary and a minimal
four-import public header:
`Mathlib.InformationTheory.Hamming` and
`CslibFrontier.Foundations.Data.Code.{Basic,Linear,ParityCheck,ReedSolomon}` are excluded because
`Mathlib.InformationTheory.Hamming` transitively `public import`s `Real` (hence local
`cyclicWordWeight` and `cyclicDualSubmodule`); and `IsPrimitiveRootOfOrder` avoids importing the
`Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots` header cone (while private polynomial reversal
reuses `Mathlib.Algebra.Polynomial.Reverse`).

## Main definitions

* `Cslib.Code.BerlekampMasseyBCHForney.LFSRConfig`,
  `Cslib.Code.BerlekampMasseyBCHForney.lfsrDiscrepancy`,
  `Cslib.Code.BerlekampMasseyBCHForney.GeneratesSeqPrefix`: computable LFSR configurations,
  discrepancies, and prefix-generation predicate.
* `Cslib.Code.BerlekampMasseyBCHForney.BMState`,
  `Cslib.Code.BerlekampMasseyBCHForney.bmInitState`,
  `Cslib.Code.BerlekampMasseyBCHForney.bmStep`,
  `Cslib.Code.BerlekampMasseyBCHForney.berlekampMasseyRun`,
  `Cslib.Code.BerlekampMasseyBCHForney.berlekampMasseyLFSR`,
  `Cslib.Code.BerlekampMasseyBCHForney.seqHankelMatrix`: computable Berlekamp–Massey synthesis
  and sequence Hankel matrices.
* `Cslib.Code.BerlekampMasseyBCHForney.cyclicWordWeight`,
  `Cslib.Code.BerlekampMasseyBCHForney.cyclicShiftWord`,
  `Cslib.Code.BerlekampMasseyBCHForney.wordToPolyF`,
  `Cslib.Code.BerlekampMasseyBCHForney.polyToWordF`,
  `Cslib.Code.BerlekampMasseyBCHForney.cyclicCodeOfGen`,
  `Cslib.Code.BerlekampMasseyBCHForney.cyclicDualSubmodule`,
  `Cslib.Code.BerlekampMasseyBCHForney.monicReciprocalPoly`,
  `Cslib.Code.BerlekampMasseyBCHForney.IsCyclicSubmodule`,
  `Cslib.Code.BerlekampMasseyBCHForney.IsCyclicGenIdempotent`: cyclic codes, duals, reciprocal
  polynomials, and generating idempotents.
* `Cslib.Code.BerlekampMasseyBCHForney.IsPrimitiveRootOfOrder`,
  `Cslib.Code.BerlekampMasseyBCHForney.qr17GenPoly`,
  `Cslib.Code.BerlekampMasseyBCHForney.roos21GenPoly`: primitive roots of unity and explicit
  binary cyclic generator polynomials for `[17, 9, 5]_2` and `[21, 7, 8]_2`.
* `Cslib.Code.BerlekampMasseyBCHForney.IsAlternantBCHWord`,
  `Cslib.Code.BerlekampMasseyBCHForney.bchSyndromePoly`,
  `Cslib.Code.BerlekampMasseyBCHForney.bchErrorLocator`,
  `Cslib.Code.BerlekampMasseyBCHForney.bchErrorEvaluator`,
  `Cslib.Code.BerlekampMasseyBCHForney.sugiyamaLoop`,
  `Cslib.Code.BerlekampMasseyBCHForney.sugiyamaKeySolve`,
  `Cslib.Code.BerlekampMasseyBCHForney.bmForneyDecode`: syndrome/locator/evaluator polynomials,
  Sugiyama's truncated Euclidean solver, and the computable Berlekamp–Massey–Chien–Forney decoder.

## Main results

* `Cslib.Code.BerlekampMasseyBCHForney.massey_length_lower_bound`,
  `Cslib.Code.BerlekampMasseyBCHForney.bmStep_len_eq`,
  `Cslib.Code.BerlekampMasseyBCHForney.berlekampMasseyLFSR_generates_and_minimal`,
  `Cslib.Code.BerlekampMasseyBCHForney.berlekampMasseyLFSR_unique_iff`,
  `Cslib.Code.BerlekampMasseyBCHForney.seqHankelMatrix_rank_eq_bmLen`: Massey's length-change
  bound, Berlekamp–Massey optimality and `2L ≤ N` uniqueness `iff`, and Hankel rank `= L`.
* `Cslib.Code.BerlekampMasseyBCHForney.polyToWordF_wordToPolyF`,
  `Cslib.Code.BerlekampMasseyBCHForney.wordToPolyF_polyToWordF`,
  `Cslib.Code.BerlekampMasseyBCHForney.mem_cyclicCodeOfGen_iff`,
  `Cslib.Code.BerlekampMasseyBCHForney.mem_cyclicDualSubmodule_iff`,
  `Cslib.Code.BerlekampMasseyBCHForney.isCyclicSubmodule_iff_existsUnique_monic_gen`,
  `Cslib.Code.BerlekampMasseyBCHForney.finrank_cyclicCodeOfGen`,
  `Cslib.Code.BerlekampMasseyBCHForney.cyclicDualSubmodule_eq_reciprocal`,
  `Cslib.Code.BerlekampMasseyBCHForney.existsUnique_cyclicGenIdempotent_of_ne_zero`,
  `Cslib.Code.BerlekampMasseyBCHForney.forall_exists_cyclicGenIdempotent_iff`: word/polynomial
  round-trip identities, Prange's cyclic generator bijection, dimension, reciprocal dual, and
  separable idempotent biconditional.
* `Cslib.Code.BerlekampMasseyBCHForney.roos_cyclic_minWeight_bound`,
  `Cslib.Code.BerlekampMasseyBCHForney.hartmann_tzeng_cyclic_minWeight_bound`,
  `Cslib.Code.BerlekampMasseyBCHForney.bch_cyclic_minWeight_bound`,
  `Cslib.Code.BerlekampMasseyBCHForney.qr17CyclicCode_exact_params_and_bch_gap`,
  `Cslib.Code.BerlekampMasseyBCHForney.roos21CyclicCode_exact_params_and_ht_gap`: Roos,
  Hartmann–Tzeng, and BCH bounds together with strict `[17, 9, 5]_2` and `[21, 7, 8]_2` gaps.
* `Cslib.Code.BerlekampMasseyBCHForney.bch_key_equation_and_forney_formula`,
  `Cslib.Code.BerlekampMasseyBCHForney.bch_key_equation_unique_up_to_unit`,
  `Cslib.Code.BerlekampMasseyBCHForney.sugiyamaKeySolve_eq_locator_evaluator`,
  `Cslib.Code.BerlekampMasseyBCHForney.bmForneyDecode_eq_of_weight_le`: key equation, Forney
  formula, scalar uniqueness, Sugiyama solver correctness, and computable BM–Forney decoding.

## References

* E. Prange, *Cyclic error-correcting codes in two symbols*, AFCRC-TN-57-103, 1957.
* A. Hocquenghem, *Codes correcteurs d'erreurs*, Chiffres 2 (1959), 147–156.
* R. C. Bose and D. K. Ray-Chaudhuri, *On a class of error correcting binary group codes*,
  Inform. and Control 3 (1960), 68–79.
* G. D. Forney Jr., *On decoding BCH codes*, IEEE Trans. Inform. Theory 11 (1965), 549–557.
* E. R. Berlekamp, *Algebraic Coding Theory*, McGraw-Hill, 1968.
* J. L. Massey, *Shift-register synthesis and BCH decoding*, IEEE Trans. Inform. Theory 15 (1969),
  122–127.
* C. R. P. Hartmann and K. K. Tzeng, *Generalizations of the BCH bound*, Inform. and Control 20
  (1972), 489–498.
* Y. Sugiyama, M. Kasahara, S. Hirasawa, and T. Namekawa, *A method for solving key equation for
  decoding Goppa codes*, Inform. and Control 27 (1975), 87–99.
* C. Roos, *A generalization of the BCH bound for cyclic codes, including the Hartmann–Tzeng bound*,
  J. Combin. Theory Ser. A 33 (1982), 229–232.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Code.BerlekampMasseyBCHForney

open scoped BigOperators

universe u v

/-! ### 1. Berlekamp–Massey LFSR synthesis, uniqueness `iff`, and Hankel rank -/

/-- A computable LFSR configuration `(L, conn)` over `F` with constant term `conn 0 = 1` and
support contained in `{0, …, L}`, encoding `Λ(X) = ∑_{j = 0}^L conn j * X ^ j`. -/
structure LFSRConfig (F : Type u) [Semiring F] where
  /-- Register length `L`. -/
  len : ℕ
  /-- Connection coefficients `c_0, c_1, …, c_L`. -/
  conn : ℕ → F
  /-- Normalized leading/constant connection coefficient `c_0 = 1`. -/
  conn_zero : conn 0 = 1
  /-- Vanishing of connection coefficients strictly above `len`. -/
  conn_eq_zero_of_gt : ∀ j : ℕ, len < j → conn j = 0

/-- The `m`-th LFSR discrepancy `Δ_m = ∑_{j = 0}^L c_j * s (m - j)`. -/
@[expose] def lfsrDiscrepancy {F : Type u} [Semiring F] (R : LFSRConfig F)
    (s : ℕ → F) (m : ℕ) : F :=
  ∑ j ∈ Finset.range (R.len + 1), R.conn j * s (m - j)

/-- `R` generates the length-`N` prefix `(s 0, …, s (N - 1))` if `Δ_m = 0` for all `L ≤ m < N`. -/
@[expose] def GeneratesSeqPrefix {F : Type u} [Semiring F] (R : LFSRConfig F)
    (s : ℕ → F) (N : ℕ) : Prop :=
  ∀ m : ℕ, R.len ≤ m → m < N → lfsrDiscrepancy R s m = 0

/-- **Massey's length-change lower bound (1969):** if `R` generates `(s 0, …, s (m - 1))`
with `R.len ≤ m` but has nonzero `m`-th discrepancy, then every LFSR `R'` generating
`(s 0, …, s m)` over a commutative ring satisfies `m + 1 - R.len ≤ R'.len`. -/
theorem massey_length_lower_bound {F : Type u} [CommRing F] (R R' : LFSRConfig F)
    (s : ℕ → F) (m : ℕ) (hlen : R.len ≤ m) (hgen : GeneratesSeqPrefix R s m)
    (hdisc : lfsrDiscrepancy R s m ≠ 0) (hgen' : GeneratesSeqPrefix R' s (m + 1)) :
    m + 1 - R.len ≤ R'.len := by
  by_contra hlt
  have hsum_le : R.len + R'.len ≤ m := by omega
  have hS0 :
      (∑ i ∈ Finset.range (R.len + 1),
        ∑ j ∈ Finset.range (R'.len + 1), R.conn i * R'.conn j * s (m - i - j)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ R.len := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hinner :
        (∑ j ∈ Finset.range (R'.len + 1), R.conn i * R'.conn j * s (m - i - j)) =
          R.conn i * lfsrDiscrepancy R' s (m - i) := by
      unfold lfsrDiscrepancy
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hinner, hgen' (m - i) (by omega) (by omega), mul_zero]
  have hS1 :
      (∑ i ∈ Finset.range (R.len + 1),
        ∑ j ∈ Finset.range (R'.len + 1), R.conn i * R'.conn j * s (m - i - j)) =
        lfsrDiscrepancy R s m := by
    rw [Finset.sum_comm]
    have hswap :
        (∑ j ∈ Finset.range (R'.len + 1),
          ∑ i ∈ Finset.range (R.len + 1), R.conn i * R'.conn j * s (m - i - j)) =
          ∑ j ∈ Finset.range (R'.len + 1), R'.conn j * lfsrDiscrepancy R s (m - j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold lfsrDiscrepancy
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.sub_right_comm]
      ring
    rw [hswap, Finset.sum_range_succ']
    have hrest :
        (∑ k ∈ Finset.range R'.len, R'.conn (k + 1) * lfsrDiscrepancy R s (m - (k + 1))) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_lt : k < R'.len := Finset.mem_range.mp hk
      rw [hgen (m - (k + 1)) (by omega) (by omega), mul_zero]
    rw [hrest, zero_add, R'.conn_zero, one_mul, Nat.sub_zero]
  exact hdisc (hS1.symm.trans hS0)

/-- Internal state of the computable Berlekamp–Massey algorithm over a field `F`. -/
structure BMState (F : Type u) [Field F] where
  /-- Current minimal LFSR. -/
  cur : LFSRConfig F
  /-- Reference LFSR saved at the most recent strict length increase. -/
  prev : LFSRConfig F
  /-- Steps elapsed since the most recent strict length increase. -/
  shift : ℕ
  /-- Positivity of `shift`, guaranteeing `conn 0 = 1` across every update step. -/
  shift_pos : 1 ≤ shift
  /-- Nonzero discrepancy recorded at the most recent strict length increase. -/
  prevDisc : F
  /-- Whether at least one strict length increase has occurred. -/
  hadJump : Bool

/-- Initial Berlekamp–Massey state before reading `s 0` (`L = 0, Λ = 1, shift = 1, b = 1`). -/
@[expose] def bmInitState (F : Type u) [Field F] : BMState F where
  cur :=
    ⟨0, fun j => if j = 0 then 1 else 0, ite_eq_left rfl,
      fun _ hj => ite_eq_right (Nat.ne_of_gt hj)⟩
  prev :=
    ⟨0, fun j => if j = 0 then 1 else 0, ite_eq_left rfl,
      fun _ hj => ite_eq_right (Nat.ne_of_gt hj)⟩
  shift := 1
  shift_pos := Nat.le_refl 1
  prevDisc := 1
  hadJump := false

/-- One computable Berlekamp–Massey update processing `s m` at step `m`. -/
@[expose] def bmStep {F : Type u} [Field F] [DecidableEq F] (st : BMState F)
    (s : ℕ → F) (m : ℕ) : BMState F :=
  let d := lfsrDiscrepancy st.cur s m
  if d = 0 then
    { cur := st.cur, prev := st.prev, shift := st.shift + 1,
      shift_pos := Nat.succ_le_succ (Nat.zero_le st.shift),
      prevDisc := st.prevDisc, hadJump := st.hadJump }
  else
    let newLen := max st.cur.len (m + 1 - st.cur.len)
    let scale := d * st.prevDisc⁻¹
    let coeffs : Array F := Array.ofFn (n := newLen + 1) fun j =>
      st.cur.conn j.val - (if st.shift ≤ j.val then scale * st.prev.conn (j.val - st.shift) else 0)
    let newConn : ℕ → F := fun j =>
      if h : j < coeffs.size then coeffs[j] else 0
    let nextCfg : LFSRConfig F :=
      { len := newLen
        conn := newConn
        conn_zero := by
          have h0 : 0 < coeffs.size := by
            rw [Array.size_ofFn]
            exact Nat.zero_lt_succ newLen
          dsimp only [newConn]
          rw [dite_eq_left h0]
          dsimp only [coeffs]
          rw [Array.getElem_ofFn, ite_eq_right (Nat.not_le_of_gt st.shift_pos),
            st.cur.conn_zero, sub_zero]
        conn_eq_zero_of_gt := fun j hj => by
          have hnot : ¬ j < coeffs.size := by
            rw [Array.size_ofFn]
            omega
          dsimp only [newConn]
          rw [dite_eq_right hnot] }
    if 2 * st.cur.len ≤ m then
      { cur := nextCfg, prev := st.cur, shift := 1, shift_pos := Nat.le_refl 1,
        prevDisc := d, hadJump := true }
    else
      { cur := nextCfg, prev := st.prev, shift := st.shift + 1,
        shift_pos := Nat.succ_le_succ (Nat.zero_le st.shift),
        prevDisc := st.prevDisc, hadJump := st.hadJump }

/-- Run computable Berlekamp–Massey for `N` steps on `(s 0, …, s (N - 1))`. -/
@[expose] def berlekampMasseyRun {F : Type u} [Field F] [DecidableEq F]
    (s : ℕ → F) : ℕ → BMState F
  | 0 => bmInitState F
  | m + 1 => bmStep (berlekampMasseyRun s m) s m

/-- Minimal-length LFSR synthesized by Berlekamp–Massey for `(s 0, …, s (N - 1))`. -/
@[expose] def berlekampMasseyLFSR {F : Type u} [Field F] [DecidableEq F]
    (s : ℕ → F) (N : ℕ) : LFSRConfig F :=
  (berlekampMasseyRun s N).cur

/-- **Massey's exact length-update recurrence (1969):** at step `m`, `L_{m+1} = L_m` if
the discrepancy vanishes and `L_{m+1} = max L_m (m + 1 - L_m)` otherwise. -/
theorem bmStep_len_eq {F : Type u} [Field F] [DecidableEq F] (s : ℕ → F) (m : ℕ) :
    (berlekampMasseyLFSR s (m + 1)).len =
      if lfsrDiscrepancy (berlekampMasseyLFSR s m) s m = 0 then
        (berlekampMasseyLFSR s m).len
      else
        max (berlekampMasseyLFSR s m).len (m + 1 - (berlekampMasseyLFSR s m).len) := by
  unfold berlekampMasseyLFSR
  rw [berlekampMasseyRun, bmStep]
  dsimp only
  by_cases hd : lfsrDiscrepancy (berlekampMasseyRun s m).cur s m = 0
  · rw [ite_eq_left hd, ite_eq_left hd]
  · rw [ite_eq_right hd, ite_eq_right hd]
    split_ifs <;> rfl

private theorem lfsrDiscrepancy_eq_sum_of_le {F : Type u} [Semiring F] (R : LFSRConfig F)
    (s : ℕ → F) (m K : ℕ) (hK : R.len ≤ K) :
    lfsrDiscrepancy R s m = ∑ j ∈ Finset.range (K + 1), R.conn j * s (m - j) := by
  unfold lfsrDiscrepancy
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hK)) fun j _ hnot => ?_
  have hgt : R.len < j := by
    rw [Finset.mem_range] at hnot
    omega
  rw [R.conn_eq_zero_of_gt j hgt, zero_mul]

private theorem sum_range_shift_of_zero_lt {M : Type u} [AddCommMonoid M]
    {L r : ℕ} (hr : r ≤ L) (f : ℕ → M) (hzero : ∀ u < r, f u = 0) :
    (∑ u ∈ Finset.range (L + 1), f u) = ∑ i ∈ Finset.range (L - r + 1), f (i + r) := by
  have hlen : L + 1 = r + (L - r + 1) := by omega
  rw [hlen, Finset.sum_range_add,
    Finset.sum_eq_zero fun u hu => hzero u (Finset.mem_range.mp hu), zero_add]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm]

private theorem lfsrDiscrepancy_linear_comb {F : Type u} [CommRing F]
    (cur prev nextCfg : LFSRConfig F) (s : ℕ → F) (shift : ℕ) (scale : F)
    (hcur_le : cur.len ≤ nextCfg.len) (hprev_le : prev.len + shift ≤ nextCfg.len)
    (hconn : ∀ j ≤ nextCfg.len,
      nextCfg.conn j =
        cur.conn j - (if shift ≤ j then scale * prev.conn (j - shift) else 0)) (k : ℕ) :
    lfsrDiscrepancy nextCfg s k =
      lfsrDiscrepancy cur s k - scale * lfsrDiscrepancy prev s (k - shift) := by
  change (∑ j ∈ Finset.range (nextCfg.len + 1), nextCfg.conn j * s (k - j)) = _
  have hsub :
      (∑ j ∈ Finset.range (nextCfg.len + 1), nextCfg.conn j * s (k - j)) =
        (∑ j ∈ Finset.range (nextCfg.len + 1), cur.conn j * s (k - j)) -
          ∑ j ∈ Finset.range (nextCfg.len + 1),
            (if shift ≤ j then scale * prev.conn (j - shift) else 0) * s (k - j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hconn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), sub_mul]
  rw [hsub, ← lfsrDiscrepancy_eq_sum_of_le cur s k nextCfg.len hcur_le]
  congr 1
  have hshift_sum :
      (∑ j ∈ Finset.range (nextCfg.len + 1),
          (if shift ≤ j then scale * prev.conn (j - shift) else 0) * s (k - j)) =
        ∑ r ∈ Finset.range (nextCfg.len - shift + 1),
          scale * prev.conn r * s (k - shift - r) := by
    rw [sum_range_shift_of_zero_lt (by omega : shift ≤ nextCfg.len) _ fun u hu => by
      rw [ite_eq_right (Nat.not_le_of_gt hu), zero_mul]]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ite_eq_left (Nat.le_add_left shift r), Nat.add_sub_cancel, Nat.add_comm r shift,
      ← Nat.sub_sub]
  rw [hshift_sum]
  have hfac :
      (∑ r ∈ Finset.range (nextCfg.len - shift + 1), scale * prev.conn r * s (k - shift - r)) =
        scale * ∑ r ∈ Finset.range (nextCfg.len - shift + 1), prev.conn r * s (k - shift - r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hfac, ← lfsrDiscrepancy_eq_sum_of_le prev s (k - shift) (nextCfg.len - shift) (by omega)]

private structure BMInv {F : Type u} [Field F] (s : ℕ → F) (m : ℕ) (st : BMState F) : Prop where
  len_le : st.cur.len ≤ m
  gen : GeneratesSeqPrefix st.cur s m
  prevDisc_ne : st.prevDisc ≠ 0
  noJump : st.hadJump = false →
    st.cur.len = 0 ∧ st.prev.len = 0 ∧ st.shift = m + 1 ∧ ∀ k < m, s k = 0
  hasJump : st.hadJump = true →
    st.shift ≤ m ∧
    st.prev.len ≤ m - st.shift ∧
    GeneratesSeqPrefix st.prev s (m - st.shift) ∧
    lfsrDiscrepancy st.prev s (m - st.shift) = st.prevDisc ∧
    st.cur.len + st.prev.len = m - st.shift + 1

private theorem berlekampMasseyRun_inv {F : Type u} [Field F] [DecidableEq F]
    (s : ℕ → F) : ∀ m : ℕ, BMInv s m (berlekampMasseyRun s m)
  | 0 => {
      len_le := Nat.le_refl 0
      gen := fun k _ hk => absurd hk (Nat.not_lt_zero k)
      prevDisc_ne := one_ne_zero
      noJump := fun _ => ⟨rfl, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      hasJump := fun h => absurd h Bool.false_ne_true
    }
  | m + 1 => by
      have ih := berlekampMasseyRun_inv s m
      set st := berlekampMasseyRun s m
      change BMInv s (m + 1) (bmStep st s m)
      unfold bmStep
      dsimp only
      by_cases hd : lfsrDiscrepancy st.cur s m = 0
      · rw [ite_eq_left hd]
        refine {
          len_le := Nat.le_succ_of_le ih.len_le
          gen := fun k hk_ge hk_lt => by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk_lt) with hlt | rfl
            · exact ih.gen k hk_ge hlt
            · exact hd
          prevDisc_ne := ih.prevDisc_ne
          noJump := fun hnj => by
            obtain ⟨hcur0, hprev0, hsh, hs0⟩ := ih.noJump hnj
            refine ⟨hcur0, hprev0, ?_, fun k hk => ?_⟩
            · dsimp only
              omega
            · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | hkm
              · exact hs0 k hlt
              · rw [hkm]
                have hd0 : lfsrDiscrepancy st.cur s m = s m := by
                  unfold lfsrDiscrepancy
                  rw [hcur0, Finset.sum_range_one, st.cur.conn_zero, one_mul, Nat.sub_zero]
                exact hd0.symm.trans hd
          hasJump := fun hhj => by
            obtain ⟨hsh, hpl, hpgen, hpdisc, hsum⟩ := ih.hasJump hhj
            refine ⟨Nat.succ_le_succ hsh, ?_, ?_, ?_, ?_⟩
            · dsimp only; rwa [Nat.succ_sub_succ]
            · dsimp only; rwa [Nat.succ_sub_succ]
            · dsimp only; rwa [Nat.succ_sub_succ]
            · dsimp only; rwa [Nat.succ_sub_succ]
        }
      · rw [ite_eq_right hd]
        set newLen := max st.cur.len (m + 1 - st.cur.len)
        set scale := lfsrDiscrepancy st.cur s m * st.prevDisc⁻¹
        set coeffs : Array F := Array.ofFn (n := newLen + 1) fun j =>
          st.cur.conn j.val -
            (if st.shift ≤ j.val then scale * st.prev.conn (j.val - st.shift) else 0)
        set newConn : ℕ → F := fun j =>
          if h : j < coeffs.size then coeffs[j] else 0
        set nextCfg : LFSRConfig F :=
          { len := newLen
            conn := newConn
            conn_zero := by
              have h0 : 0 < coeffs.size := by
                rw [Array.size_ofFn]
                exact Nat.zero_lt_succ newLen
              dsimp only [newConn]
              rw [dite_eq_left h0]
              dsimp only [coeffs]
              rw [Array.getElem_ofFn, ite_eq_right (Nat.not_le_of_gt st.shift_pos),
                st.cur.conn_zero, sub_zero]
            conn_eq_zero_of_gt := fun j hj => by
              have hnot : ¬ j < coeffs.size := by
                rw [Array.size_ofFn]
                omega
              dsimp only [newConn]
              rw [dite_eq_right hnot] }
        have hprev_le : st.prev.len + st.shift ≤ newLen := by
          cases hbj : st.hadJump
          · obtain ⟨hcur0, hprev0, hsh, _⟩ := ih.noJump hbj
            have hnew : newLen = m + 1 := by simp [newLen, hcur0]
            omega
          · obtain ⟨hsh, _, _, _, hsum⟩ := ih.hasJump hbj
            have hle : m + 1 - st.cur.len ≤ newLen := le_max_right _ _
            have hlen_le := ih.len_le
            omega
        have hnext_disc : ∀ k : ℕ,
            lfsrDiscrepancy nextCfg s k =
              lfsrDiscrepancy st.cur s k - scale * lfsrDiscrepancy st.prev s (k - st.shift) := by
          intro k
          refine lfsrDiscrepancy_linear_comb st.cur st.prev nextCfg s st.shift scale
            (le_max_left _ _) hprev_le (fun j hj => ?_) k
          have hj_lt : j < coeffs.size := by
            rw [Array.size_ofFn]
            exact Nat.lt_succ_of_le hj
          dsimp only [nextCfg, newConn]
          rw [dite_eq_left hj_lt]
          dsimp only [coeffs]
          rw [Array.getElem_ofFn]
        have hnext_gen : GeneratesSeqPrefix nextCfg s (m + 1) := by
          intro k hk_ge hk_lt
          cases hbj : st.hadJump
          · obtain ⟨hcur0, _, _, _⟩ := ih.noJump hbj
            have hnew : newLen = m + 1 := by simp [newLen, hcur0]
            change newLen ≤ k at hk_ge
            omega
          · obtain ⟨hsh, hpl, hpgen, hpdisc, hsum⟩ := ih.hasJump hbj
            rw [hnext_disc k]
            have hk_ge' : newLen ≤ k := hk_ge
            have hcur_le_k : st.cur.len ≤ k := le_trans (le_max_left _ _) hk_ge'
            have hprev_le_ksub : st.prev.len ≤ k - st.shift := by omega
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk_lt) with hlt | rfl
            · have hsh_pos := st.shift_pos
              rw [ih.gen k hcur_le_k hlt,
                hpgen (k - st.shift) hprev_le_ksub (by omega), mul_zero, sub_zero]
            · rw [hpdisc]
              dsimp only [scale]
              rw [mul_assoc, inv_mul_cancel₀ ih.prevDisc_ne, mul_one, sub_self]
        by_cases hjump : 2 * st.cur.len ≤ m
        · rw [ite_eq_left hjump]
          have hnew_eq : newLen = m + 1 - st.cur.len := max_eq_right (by omega)
          refine {
            len_le := by change newLen ≤ m + 1; omega
            gen := hnext_gen
            prevDisc_ne := hd
            noJump := fun h => Bool.noConfusion h
            hasJump := fun _ => by
              refine ⟨Nat.le_add_left 1 m, ?_, ?_, ?_, ?_⟩
              · dsimp only; rw [Nat.add_sub_cancel]; exact ih.len_le
              · dsimp only; rw [Nat.add_sub_cancel]; exact ih.gen
              · dsimp only; rw [Nat.add_sub_cancel]
              · change newLen + st.cur.len = m + 1 - 1 + 1
                have hlen_le := ih.len_le
                omega
          }
        · rw [ite_eq_right hjump]
          have hnew_eq : newLen = st.cur.len := max_eq_left (by omega)
          have hhj : st.hadJump = true := by
            cases hbj : st.hadJump
            · obtain ⟨hcur0, _, _, _⟩ := ih.noJump hbj
              omega
            · rfl
          obtain ⟨hsh, hpl, hpgen, hpdisc, hsum⟩ := ih.hasJump hhj
          refine {
            len_le := by change newLen ≤ m + 1; have hlen_le := ih.len_le; omega
            gen := hnext_gen
            prevDisc_ne := ih.prevDisc_ne
            noJump := fun h => Bool.noConfusion (hhj.symm.trans h)
            hasJump := fun _ => by
              refine ⟨Nat.succ_le_succ hsh, ?_, ?_, ?_, ?_⟩
              · dsimp only; rwa [Nat.succ_sub_succ]
              · dsimp only; rwa [Nat.succ_sub_succ]
              · dsimp only; rwa [Nat.succ_sub_succ]
              · change newLen + st.prev.len = m + 1 - (st.shift + 1) + 1
                rw [hnew_eq, Nat.succ_sub_succ]
                exact hsum
          }

/-- **Berlekamp–Massey optimality theorem (1968/1969):** `berlekampMasseyLFSR s N`
generates `(s 0, …, s (N - 1))`, has length `≤ N`, and minimizes length among all LFSRs generating
`(s 0, …, s (N - 1))`. -/
theorem berlekampMasseyLFSR_generates_and_minimal {F : Type u} [Field F] [DecidableEq F]
    (s : ℕ → F) (N : ℕ) :
    (berlekampMasseyLFSR s N).len ≤ N ∧
      GeneratesSeqPrefix (berlekampMasseyLFSR s N) s N ∧
      ∀ R' : LFSRConfig F, GeneratesSeqPrefix R' s N →
        (berlekampMasseyLFSR s N).len ≤ R'.len := by
  have hinv := berlekampMasseyRun_inv s N
  refine ⟨hinv.len_le, hinv.gen, fun R' hR' => ?_⟩
  cases hbj : (berlekampMasseyRun s N).hadJump
  · obtain ⟨hcur0, _, _, _⟩ := hinv.noJump hbj
    unfold berlekampMasseyLFSR
    rw [hcur0]
    exact Nat.zero_le _
  · obtain ⟨hsh, hpl, hpgen, hpdisc, hsum⟩ := hinv.hasJump hbj
    set mp := N - (berlekampMasseyRun s N).shift
    have hpos := (berlekampMasseyRun s N).shift_pos
    have hR'_mp : GeneratesSeqPrefix R' s (mp + 1) :=
      fun k hk1 hk2 => hR' k hk1 (by omega)
    have hlb := massey_length_lower_bound (berlekampMasseyRun s N).prev R' s mp hpl hpgen
      (hpdisc.symm ▸ hinv.prevDisc_ne) hR'_mp
    unfold berlekampMasseyLFSR
    omega

private theorem bmLen_ge_sub_of_generates_prefix {F : Type u} [Field F] [DecidableEq F]
    (s : ℕ → F) (N M : ℕ) (R' : LFSRConfig F)
    (hlt : R'.len < (berlekampMasseyLFSR s N).len) (hgen : GeneratesSeqPrefix R' s M) :
    M + 1 - R'.len ≤ (berlekampMasseyLFSR s N).len := by
  have hopt := berlekampMasseyLFSR_generates_and_minimal s N
  have hnot_gen : ¬ GeneratesSeqPrefix R' s N := fun h =>
    not_le_of_gt hlt (hopt.right.right R' h)
  have hfail_ne : Set.Nonempty
      {k : ℕ | R'.len ≤ k ∧ k < N ∧ lfsrDiscrepancy R' s k ≠ 0} := by
    by_contra hempty
    apply hnot_gen
    intro k hk1 hk2
    by_contra hd0
    exact hempty ⟨k, hk1, hk2, hd0⟩
  let k₀ := WellFounded.min Nat.lt_wfRel.wf _ hfail_ne
  obtain ⟨hk₀_ge, hk₀_lt, hk₀_disc⟩ := WellFounded.min_mem Nat.lt_wfRel.wf _ hfail_ne
  have hk₀_gen : GeneratesSeqPrefix R' s k₀ := fun k hk1 hk2 => by
    by_contra hd0
    exact WellFounded.not_lt_min Nat.lt_wfRel.wf
      {u : ℕ | R'.len ≤ u ∧ u < N ∧ lfsrDiscrepancy R' s u ≠ 0}
      ⟨hk1, lt_trans hk2 hk₀_lt, hd0⟩ hk2
  have hk₀_ge_M : M ≤ k₀ := by
    by_contra hltM
    exact hk₀_disc (hgen k₀ hk₀_ge (by omega))
  have hR_gen_k₀ : GeneratesSeqPrefix (berlekampMasseyLFSR s N) s (k₀ + 1) :=
    fun k hk1 hk2 => hopt.right.left k hk1 (by omega)
  have hlb := massey_length_lower_bound R' (berlekampMasseyLFSR s N) s k₀ hk₀_ge hk₀_gen
    hk₀_disc hR_gen_k₀
  omega

/-- **Massey's uniqueness criterion (1969, complete `iff`):** the minimal-length LFSR
for `(s 0, …, s (N - 1))` has unique connection coefficients if and only if `2 * L ≤ N`. -/
theorem berlekampMasseyLFSR_unique_iff {F : Type u} [Field F] [DecidableEq F]
    (s : ℕ → F) (N : ℕ) :
    (∀ R' : LFSRConfig F, R'.len = (berlekampMasseyLFSR s N).len →
      GeneratesSeqPrefix R' s N →
      ∀ j : ℕ, R'.conn j = (berlekampMasseyLFSR s N).conn j) ↔
      2 * (berlekampMasseyLFSR s N).len ≤ N := by
  set st := berlekampMasseyRun s N
  set R := berlekampMasseyLFSR s N
  have hinv := berlekampMasseyRun_inv s N
  have hopt := berlekampMasseyLFSR_generates_and_minimal s N
  constructor
  · intro huniq
    by_contra hgt
    have hL_pos : 1 ≤ R.len := by omega
    have hhj : st.hadJump = true := by
      cases hbj : st.hadJump
      · obtain ⟨hcur0, _, _, _⟩ := hinv.noJump hbj
        have hlen0 : R.len = 0 := hcur0
        omega
      · rfl
    obtain ⟨hsh, hpl, hpgen, _, hsum⟩ := hinv.hasJump hhj
    have hsh' : st.shift ≤ N := hsh
    have hsum' : st.cur.len + st.prev.len = N - st.shift + 1 := hsum
    have hpos := st.shift_pos
    have hprev_sh : st.prev.len + st.shift ≤ R.len := by
      have hgt' : ¬ 2 * st.cur.len ≤ N := hgt
      change st.prev.len + st.shift ≤ st.cur.len
      omega
    let R' : LFSRConfig F :=
      { len := R.len
        conn := fun j =>
          if R.len < j then 0
          else R.conn j - (if st.shift ≤ j then (-1 : F) * st.prev.conn (j - st.shift) else 0)
        conn_zero := by
          rw [ite_eq_right (Nat.not_lt_zero R.len),
            ite_eq_right (Nat.not_le_of_gt st.shift_pos), R.conn_zero, sub_zero]
        conn_eq_zero_of_gt := fun _ hj => ite_eq_left hj }
    have hR'_gen : GeneratesSeqPrefix R' s N := by
      intro k hk_ge hk_lt
      have hdisc := lfsrDiscrepancy_linear_comb R st.prev R' s st.shift (-1 : F)
        (le_refl R.len) hprev_sh (fun j hj => ite_eq_right (Nat.not_lt.mpr hj)) k
      have hk_ge' : R.len ≤ k := hk_ge
      have hprev_k : st.prev.len ≤ k - st.shift := by omega
      have hk_sh_lt : k - st.shift < N - st.shift := by omega
      rw [hdisc, hopt.right.left k hk_ge' hk_lt,
        hpgen (k - st.shift) hprev_k hk_sh_lt,
        mul_zero, sub_zero]
    have heq := huniq R' rfl hR'_gen st.shift
    have hsh_le : st.shift ≤ R.len := by omega
    have hR'_sh : R'.conn st.shift = R.conn st.shift + 1 := by
      dsimp only [R']
      rw [ite_eq_right (Nat.not_lt.mpr hsh_le), ite_eq_left (le_refl st.shift),
        Nat.sub_self, st.prev.conn_zero]
      ring
    rw [hR'_sh] at heq
    have h10 : (1 : F) = 0 := by
      have := congrArg (fun x => x - R.conn st.shift) heq
      simp only [add_sub_cancel_left, sub_self] at this
      exact this
    exact one_ne_zero h10
  · intro h2L R' hlen' hgen' j
    by_contra hne
    have hne_set : Set.Nonempty {r : ℕ | R'.conn r ≠ R.conn r} := ⟨j, hne⟩
    let r := WellFounded.min Nat.lt_wfRel.wf _ hne_set
    have hr_ne : R'.conn r ≠ R.conn r := WellFounded.min_mem Nat.lt_wfRel.wf _ hne_set
    have hr_min : ∀ i < r, R'.conn i = R.conn i := fun i hi => by
      by_contra h
      exact WellFounded.not_lt_min Nat.lt_wfRel.wf {u : ℕ | R'.conn u ≠ R.conn u} h hi
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, R'.conn_zero, R.conn_zero] at hr_ne
      exact hr_ne rfl
    have hr_le : r ≤ R.len := by
      by_contra hgt
      have hgt' : R.len < r := by omega
      rw [R'.conn_eq_zero_of_gt r (hlen'.symm ▸ hgt'), R.conn_eq_zero_of_gt r hgt'] at hr_ne
      exact hr_ne rfl
    set a := R'.conn r - R.conn r
    have ha_ne : a ≠ 0 := sub_ne_zero.mpr hr_ne
    let R'' : LFSRConfig F :=
      { len := R.len - r
        conn := fun i => a⁻¹ * (R'.conn (i + r) - R.conn (i + r))
        conn_zero := by
          rw [zero_add]
          exact inv_mul_cancel₀ ha_ne
        conn_eq_zero_of_gt := fun i hi => by
          have hgt' : R.len < i + r := by omega
          rw [R'.conn_eq_zero_of_gt (i + r) (hlen'.symm ▸ hgt'),
            R.conn_eq_zero_of_gt (i + r) hgt', sub_self, mul_zero] }
    have hR''_gen : GeneratesSeqPrefix R'' s (N - r) := by
      intro k hk_ge hk_lt
      have hk_ge' : R.len - r ≤ k := hk_ge
      have hm_ge : R.len ≤ k + r := by omega
      have hm_lt : k + r < N := by omega
      have hd1 : lfsrDiscrepancy R' s (k + r) = 0 := hgen' (k + r) (hlen'.symm ▸ hm_ge) hm_lt
      have hd2 : lfsrDiscrepancy R s (k + r) = 0 := hopt.right.left (k + r) hm_ge hm_lt
      have hdiff :
          (∑ u ∈ Finset.range (R.len + 1), (R'.conn u - R.conn u) * s (k + r - u)) = 0 := by
        have h1 : lfsrDiscrepancy R' s (k + r) =
            ∑ u ∈ Finset.range (R.len + 1), R'.conn u * s (k + r - u) := by
          unfold lfsrDiscrepancy; rw [hlen']
        have h2 : lfsrDiscrepancy R s (k + r) =
            ∑ u ∈ Finset.range (R.len + 1), R.conn u * s (k + r - u) := rfl
        have hsub : (∑ u ∈ Finset.range (R.len + 1), (R'.conn u - R.conn u) * s (k + r - u)) =
            lfsrDiscrepancy R' s (k + r) - lfsrDiscrepancy R s (k + r) := by
          rw [h1, h2, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun u _ => sub_mul _ _ _
        rw [hsub, hd1, hd2, sub_self]
      have hshift :
          (∑ i ∈ Finset.range (R.len - r + 1),
              (R'.conn (i + r) - R.conn (i + r)) * s (k - i)) =
            ∑ u ∈ Finset.range (R.len + 1), (R'.conn u - R.conn u) * s (k + r - u) := by
        rw [sum_range_shift_of_zero_lt hr_le _ fun u hu => by rw [hr_min u hu, sub_self, zero_mul]]
        exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_sub_add_right]
      unfold lfsrDiscrepancy
      dsimp only [R'']
      have hfac :
          (∑ i ∈ Finset.range (R.len - r + 1),
              a⁻¹ * (R'.conn (i + r) - R.conn (i + r)) * s (k - i)) =
            a⁻¹ * ∑ i ∈ Finset.range (R.len - r + 1),
              (R'.conn (i + r) - R.conn (i + r)) * s (k - i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hfac, hshift, hdiff, mul_zero]
    have hlb := bmLen_ge_sub_of_generates_prefix s N (N - r) R''
      (by change R.len - r < R.len; omega) hR''_gen
    change N - r + 1 - (R.len - r) ≤ R.len at hlb
    omega

/-- Computable `r × c` Hankel matrix `H_{i, j} = s (i + j)` attached to a sequence `s : ℕ → F`. -/
@[expose] def seqHankelMatrix {F : Type u} (s : ℕ → F) (r c : ℕ) :
    Matrix (Fin r) (Fin c) F :=
  fun i j => s (i.val + j.val)

/-- **Kronecker–Massey Hankel rank theorem:** whenever `L = (berlekampMasseyLFSR s N).len`
satisfies `L ≤ m` and `L + m ≤ N + 1`, the `m × (N + 1 - m)` Hankel matrix on
`(s 0, …, s (N - 1))` has exact rank `L`. -/
theorem seqHankelMatrix_rank_eq_bmLen {F : Type u} [Field F] [DecidableEq F]
    (s : ℕ → F) (N m : ℕ) (hm₁ : (berlekampMasseyLFSR s N).len ≤ m)
    (hm₂ : (berlekampMasseyLFSR s N).len + m ≤ N + 1) :
    (seqHankelMatrix s m (N + 1 - m)).rank = (berlekampMasseyLFSR s N).len := by
  set R := berlekampMasseyLFSR s N
  set L := R.len
  set c := N + 1 - m
  set H := seqHankelMatrix s m c
  have hopt := berlekampMasseyLFSR_generates_and_minimal s N
  let row : Fin m → (Fin c → F) := fun i j => H i j
  let firstRows : Fin L → (Fin c → F) := fun k => row ⟨k.val, lt_of_lt_of_le k.isLt hm₁⟩
  let S : Submodule F (Fin c → F) := Submodule.span F (Set.range firstRows)
  have hrow_mem : ∀ i : Fin m, row i ∈ S := by
    intro i
    induction hval : i.val using Nat.strong_induction_on generalizing i with
    | ind d ih =>
      by_cases hd : d < L
      · exact Submodule.subset_span ⟨⟨d, hd⟩, congrArg row (Fin.ext hval.symm)⟩
      · have hd_ge : L ≤ d := Nat.le_of_not_lt hd
        have hcomb :
            row i = - ∑ r : Fin L, R.conn (r.val + 1) •
              row ⟨d - (r.val + 1), by omega⟩ := by
          ext j
          have hij_ge : L ≤ d + j.val := by omega
          have hij_lt : d + j.val < N := by omega
          have hzero := hopt.right.left (d + j.val) hij_ge hij_lt
          unfold lfsrDiscrepancy at hzero
          rw [Finset.sum_range_succ', R.conn_zero, one_mul, Nat.sub_zero] at hzero
          have hsum_eq :
              (∑ r : Fin L, R.conn (r.val + 1) * s (d - (r.val + 1) + j.val)) =
                ∑ r ∈ Finset.range L, R.conn (r + 1) * s (d + j.val - (r + 1)) := by
            rw [Fin.sum_univ_eq_sum_range (fun r => R.conn (r + 1) * s (d - (r + 1) + j.val))]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr_lt : r < L := Finset.mem_range.mp hr
            congr 2
            omega
          have hs_eq : s (d + j.val) =
              - ∑ r : Fin L, R.conn (r.val + 1) * s (d - (r.val + 1) + j.val) := by
            rw [hsum_eq]
            exact eq_neg_of_add_eq_zero_right hzero
          simp only [row, H, seqHankelMatrix, hval, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul]
          exact hs_eq
        rw [hcomb]
        refine Submodule.neg_mem S (Submodule.sum_mem S fun r _ => ?_)
        exact Submodule.smul_mem S _
          (ih (d - (r.val + 1)) (by omega) ⟨d - (r.val + 1), by omega⟩ rfl)
  have hrange_eq : LinearMap.range H.transpose.mulVecLin = S := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : H.transpose.mulVecLin v = ∑ i : Fin m, v i • row i := by
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hv]
      exact Submodule.sum_mem S fun i _ => Submodule.smul_mem S (v i) (hrow_mem i)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨Pi.single ⟨k.val, lt_of_lt_of_le k.isLt hm₁⟩ 1, ?_⟩
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        firstRows, row, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
  have hli : LinearIndependent F firstRows := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra hne
    have hex : ∃ k : Fin L, a k ≠ 0 := by
      by_contra hall
      exact hne fun k => by_contra fun hk => hall ⟨k, hk⟩
    have hfilt_ne : (Finset.univ.filter fun k : Fin L => a k ≠ 0).Nonempty := by
      rcases hex with ⟨k, hk⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let kmax := (Finset.univ.filter fun k : Fin L => a k ≠ 0).max' hfilt_ne
    have hkmax_mem := Finset.max'_mem _ hfilt_ne
    have hkmax_ne : a kmax ≠ 0 := (Finset.mem_filter.mp hkmax_mem).right
    have hkmax_top : ∀ k : Fin L, kmax < k → a k = 0 := fun k hk => by
      by_contra hne'
      have hle := Finset.le_max' (Finset.univ.filter fun u : Fin L => a u ≠ 0) k
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne'⟩)
      exact not_lt_of_ge hle hk
    set t := kmax.val
    have ht_lt_L : t < L := kmax.isLt
    set ctop := a kmax
    let R' : LFSRConfig F :=
      { len := t
        conn := fun r => if hr : r ≤ t then ctop⁻¹ * a ⟨t - r, by omega⟩ else 0
        conn_zero := by
          rw [dite_eq_left (Nat.zero_le t)]
          have hfin : (⟨t - 0, by omega⟩ : Fin L) = kmax := Fin.ext (Nat.sub_zero t)
          rw [hfin]
          exact inv_mul_cancel₀ hkmax_ne
        conn_eq_zero_of_gt := fun r hr => dite_eq_right (Nat.not_le_of_gt hr) }
    have hR'_gen : GeneratesSeqPrefix R' s (t + c) := by
      intro k hk_ge hk_lt
      have hk_ge' : t ≤ k := hk_ge
      set j : Fin c := ⟨k - t, by omega⟩
      have hj_eq : (∑ u : Fin L, a u * s (u.val + j.val)) = 0 := by
        have h0 := congrFun ha j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, firstRows, row,
          H, seqHankelMatrix] at h0
        exact h0
      have htrunc :
          (∑ u ∈ Finset.range (t + 1),
              if h : u < L then a ⟨u, h⟩ * s (u + j.val) else 0) =
            ∑ u : Fin L, a u * s (u.val + j.val) := by
        have h1 : (∑ u : Fin L, a u * s (u.val + j.val)) =
            ∑ u ∈ Finset.range L, if h : u < L then a ⟨u, h⟩ * s (u + j.val) else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun u _ => by rw [dite_eq_left u.isLt]
        rw [h1]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt ht_lt_L))
          fun u hu hnot => ?_
        have hu_lt : u < L := Finset.mem_range.mp hu
        rw [dite_eq_left hu_lt]
        have hu_gt : kmax < ⟨u, hu_lt⟩ := by
          rw [Finset.mem_range] at hnot
          change t < u
          omega
        rw [hkmax_top ⟨u, hu_lt⟩ hu_gt, zero_mul]
      unfold lfsrDiscrepancy
      dsimp only [R']
      have hrev :
          (∑ r ∈ Finset.range (t + 1),
              (if hr : r ≤ t then ctop⁻¹ * a ⟨t - r, by omega⟩ else 0) * s (k - r)) =
            ctop⁻¹ * ∑ u ∈ Finset.range (t + 1),
              if h : u < L then a ⟨u, h⟩ * s (u + j.val) else 0 := by
        rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun u =>
          ctop⁻¹ * if h : u < L then a ⟨u, h⟩ * s (u + j.val) else 0) (t + 1)]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have htr_lt : t - r < L := by omega
        rw [Nat.add_sub_cancel, dite_eq_left hr_le, dite_eq_left htr_lt,
          show k - r = t - r + j.val by dsimp only [j]; omega]
        ring
      rw [hrev, htrunc, hj_eq, mul_zero]
    have hlb := bmLen_ge_sub_of_generates_prefix s N (t + c) R' ht_lt_L hR'_gen
    change t + c + 1 - t ≤ L at hlb
    omega
  rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin, hrange_eq,
    finrank_span_eq_card hli, Fintype.card_fin]

/-! ### 2. Cyclic codes `F[X] / (X ^ n - 1)`, reciprocal duals, and separable idempotents -/

/-- Hamming weight `#{i : Fin n | x i ≠ 0}` of a length-`n` word. -/
@[expose] def cyclicWordWeight {F : Type u} [Zero F] [DecidableEq F] {n : ℕ}
    (x : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ 0).card

/-- Right cyclic shift `(x_{n-1}, x_0, …, x_{n-2})` on `Fin n → F`. -/
@[expose] def cyclicShiftWord {F : Type u} {n : ℕ} (x : Fin n → F) : Fin n → F :=
  fun i => x ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Degree-`< n` polynomial `∑_{i < n} c i * X ^ i` representing a word `c : Fin n → F`. -/
@[expose] noncomputable def wordToPolyF {F : Type u} [Semiring F] {n : ℕ}
    (c : Fin n → F) : Polynomial F :=
  ∑ i : Fin n, Polynomial.monomial i.val (c i)

/-- Word in `Fin n → F` obtained by reducing `p : Polynomial F` modulo `X ^ n - 1`. -/
@[expose] noncomputable def polyToWordF {F : Type u} [Ring F] (n : ℕ)
    (p : Polynomial F) : Fin n → F :=
  fun i => (p %ₘ (Polynomial.X ^ n - 1)).coeff i.val

/-- The cyclic linear code `{c : Fin n → F | g ∣ wordToPolyF c}` generated by `g`. -/
noncomputable def cyclicCodeOfGen {F : Type u} [Field F] (n : ℕ)
    (g : Polynomial F) : Submodule F (Fin n → F) where
  carrier := {c | g ∣ wordToPolyF c}
  zero_mem' := by simp [wordToPolyF]
  add_mem' {a b} ha hb := by
    have hadd : wordToPolyF (a + b) = wordToPolyF a + wordToPolyF b := by
      simp only [wordToPolyF, Pi.add_apply, map_add, Finset.sum_add_distrib]
    change g ∣ wordToPolyF (a + b)
    rw [hadd]
    exact dvd_add ha hb
  smul_mem' r {a} ha := by
    have hsmul : wordToPolyF (r • a) = Polynomial.C r * wordToPolyF a := by
      simp only [wordToPolyF, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        Polynomial.C_mul_monomial]
    change g ∣ wordToPolyF (r • a)
    rw [hsmul]
    exact dvd_mul_of_dvd_right ha (Polynomial.C r)

/-- Membership criterion for `cyclicCodeOfGen`. -/
@[simp] theorem mem_cyclicCodeOfGen_iff {F : Type u} [Field F] {n : ℕ}
    (g : Polynomial F) (c : Fin n → F) :
    c ∈ cyclicCodeOfGen n g ↔ g ∣ wordToPolyF c :=
  Iff.rfl

/-- Standard dot-product dual `{y | ∀ x ∈ C, ∑ i, x i * y i = 0}` of a linear code. -/
noncomputable def cyclicDualSubmodule {F : Type u} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {y | ∀ x ∈ C, ∑ i : Fin n, x i * y i = 0}
  zero_mem' _ _ := by simp
  add_mem' {y z} hy hz x hx := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy x hx, hz x hx, add_zero]
  smul_mem' r {y} hy x hx := by
    have h : (∑ i : Fin n, x i * (r * y i)) = r * ∑ i : Fin n, x i * y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    change ∑ i : Fin n, x i * (r • y) i = 0
    simp only [Pi.smul_apply, smul_eq_mul, h, hy x hx, mul_zero]

/-- Membership criterion for `cyclicDualSubmodule`. -/
@[simp] theorem mem_cyclicDualSubmodule_iff {F : Type u} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (y : Fin n → F) :
    y ∈ cyclicDualSubmodule C ↔ ∀ x ∈ C, ∑ i : Fin n, x i * y i = 0 :=
  Iff.rfl

/-- Monic reciprocal polynomial `h(0)⁻¹ * X ^ (deg h) * h(X⁻¹)` of `h : Polynomial F`. -/
@[expose] noncomputable def monicReciprocalPoly {F : Type u} [Field F]
    (h : Polynomial F) : Polynomial F :=
  Polynomial.C (h.coeff 0)⁻¹ *
    ∑ j ∈ Finset.range (h.natDegree + 1), Polynomial.monomial j (h.coeff (h.natDegree - j))

/-- A linear subspace `C ≤ (Fin n → F)` is a cyclic code if it is closed under `cyclicShiftWord`. -/
@[expose] def IsCyclicSubmodule {F : Type u} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ c ∈ C, cyclicShiftWord c ∈ C

private theorem coeff_sum_range_monomial {F : Type u} [Semiring F] (N : ℕ) (f : ℕ → F) (k : ℕ) :
    (∑ j ∈ Finset.range N, Polynomial.monomial j (f j)).coeff k = if k < N then f k else 0 := by
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < N
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
    · intro j _ hne; rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : j ≠ k := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_not_lt hk))
    rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hne.symm]

private theorem poly_coeff_mul_eq_sum_range {F : Type u} [Semiring F] (p q : Polynomial F)
    (m : ℕ) :
    (p * q).coeff m = ∑ j ∈ Finset.range (m + 1), p.coeff j * q.coeff (m - j) := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]

private theorem wordToPolyF_coeff {F : Type u} [Semiring F] {n : ℕ} (c : Fin n → F) (k : ℕ) :
    (wordToPolyF c).coeff k = if h : k < n then c ⟨k, h⟩ else 0 := by
  have heq : wordToPolyF c =
      ∑ j ∈ Finset.range n, Polynomial.monomial j (if h : j < n then c ⟨j, h⟩ else 0) := by
    unfold wordToPolyF
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.isLt]
  rw [heq, coeff_sum_range_monomial]
  split_ifs <;> rfl

private theorem wordToPolyF_degree_lt {F : Type u} [Semiring F] {n : ℕ}
    (c : Fin n → F) :
    (wordToPolyF c).degree < n := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [wordToPolyF_coeff, dite_eq_right (Nat.not_lt_of_ge hk)]

private theorem wordToPolyF_natDegree_lt {F : Type u} [Semiring F] {n : ℕ} (hn : 1 ≤ n)
    (c : Fin n → F) :
    (wordToPolyF c).natDegree < n := by
  rcases eq_or_ne (wordToPolyF c) 0 with h0 | hne
  · rw [h0, Polynomial.natDegree_zero]
    omega
  · exact (Polynomial.natDegree_lt_iff_degree_lt hne).mpr (wordToPolyF_degree_lt c)

private theorem wordToPolyF_injective {F : Type u} [Semiring F] {n : ℕ} :
    Function.Injective (@wordToPolyF F _ n) := by
  intro a b hab
  ext i
  have hc := congrArg (fun p => p.coeff i.val) hab
  rw [wordToPolyF_coeff, wordToPolyF_coeff, dite_eq_left i.isLt, dite_eq_left i.isLt] at hc
  exact hc

private theorem monic_X_pow_sub_one {F : Type u} [Ring F] {n : ℕ} (hn : 1 ≤ n) :
    ((Polynomial.X : Polynomial F) ^ n - 1).Monic := by
  simpa using Polynomial.monic_X_pow_sub_C (1 : F) (Nat.ne_of_gt hn)

private theorem natDegree_X_pow_sub_one {F : Type u} [Ring F] [Nontrivial F] {n : ℕ} :
    ((Polynomial.X : Polynomial F) ^ n - 1).natDegree = n := by
  simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : F)

private theorem degree_X_pow_sub_one {F : Type u} [Ring F] [Nontrivial F] {n : ℕ} (hn : 1 ≤ n) :
    ((Polynomial.X : Polynomial F) ^ n - 1).degree = n := by
  rw [Polynomial.degree_eq_natDegree (monic_X_pow_sub_one hn).ne_zero, natDegree_X_pow_sub_one]

/-- Reducing `wordToPolyF c` modulo `X ^ n - 1` recovers `c` whenever `1 ≤ n`. -/
theorem polyToWordF_wordToPolyF {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (c : Fin n → F) :
    polyToWordF n (wordToPolyF c) = c := by
  ext i
  unfold polyToWordF
  have hlt : (wordToPolyF c).degree < ((Polynomial.X : Polynomial F) ^ n - 1).degree := by
    rw [degree_X_pow_sub_one hn]
    exact wordToPolyF_degree_lt c
  rw [(Polynomial.modByMonic_eq_self_iff (monic_X_pow_sub_one hn)).mpr hlt,
    wordToPolyF_coeff, dite_eq_left i.isLt]

/-- Converting `polyToWordF n p` back to a polynomial yields `p %ₘ (X ^ n - 1)` whenever
`1 ≤ n`. -/
theorem wordToPolyF_polyToWordF {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (p : Polynomial F) :
    wordToPolyF (polyToWordF n p) = p %ₘ (Polynomial.X ^ n - 1) := by
  ext k
  rw [wordToPolyF_coeff]
  by_cases hk : k < n
  · rw [dite_eq_left hk]
    rfl
  · rw [dite_eq_right hk]
    have hlt : (p %ₘ (Polynomial.X ^ n - 1)).degree < n := by
      rw [← degree_X_pow_sub_one (F := F) hn]
      exact Polynomial.degree_modByMonic_lt p (monic_X_pow_sub_one hn)
    exact ((Polynomial.degree_lt_iff_coeff_zero _ _).mp hlt k (Nat.le_of_not_lt hk)).symm

private theorem poly_degree_lt_of_eq_zero_or_natDegree_lt {F : Type u} [Semiring F]
    {p : Polynomial F} {n : ℕ} (hp : p = 0 ∨ p.natDegree < n) :
    p.degree < n := by
  rcases eq_or_ne p 0 with rfl | hne
  · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
  · rw [Polynomial.degree_eq_natDegree hne]
    exact WithBot.coe_lt_coe.mpr (hp.resolve_left hne)

private theorem wordToPolyF_polyToWordF_eq_self {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {p : Polynomial F} (hp : p = 0 ∨ p.natDegree < n) :
    wordToPolyF (polyToWordF n p) = p := by
  rw [wordToPolyF_polyToWordF hn]
  exact (Polynomial.modByMonic_eq_self_iff (monic_X_pow_sub_one hn)).mpr
    (by rw [degree_X_pow_sub_one hn]; exact poly_degree_lt_of_eq_zero_or_natDegree_lt hp)

private theorem polyToWordF_zero {F : Type u} [Field F] {n : ℕ} :
    polyToWordF n (0 : Polynomial F) = 0 := by
  ext i
  simp only [polyToWordF, Polynomial.zero_modByMonic, Polynomial.coeff_zero, Pi.zero_apply]

private theorem polyToWordF_add {F : Type u} [Field F] {n : ℕ} (p q : Polynomial F) :
    polyToWordF n (p + q) = polyToWordF n p + polyToWordF n q := by
  ext i
  simp only [polyToWordF, Polynomial.add_modByMonic, Polynomial.coeff_add, Pi.add_apply]

private theorem polyToWordF_C_mul {F : Type u} [Field F] {n : ℕ} (r : F) (p : Polynomial F) :
    polyToWordF n (Polynomial.C r * p) = r • polyToWordF n p := by
  ext i
  simp only [polyToWordF, Pi.smul_apply, smul_eq_mul]
  rw [← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

private theorem wordToPolyF_cyclicShiftWord {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (c : Fin n → F) :
    wordToPolyF (cyclicShiftWord c) =
      (Polynomial.X * wordToPolyF c) %ₘ (Polynomial.X ^ n - 1) := by
  have hM := monic_X_pow_sub_one (F := F) hn
  have hdiff : Polynomial.X * wordToPolyF c - wordToPolyF (cyclicShiftWord c) =
      Polynomial.C (c ⟨n - 1, by omega⟩) * (Polynomial.X ^ n - 1) := by
    ext k
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases hk0 : k = 0
    · subst hk0
      have h0n : (0 : ℕ) ≠ n := by omega
      have h0lt : 0 < n := by omega
      have hidx : (0 + n - 1) % n = n - 1 := by
        rw [zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
        wordToPolyF_coeff, dite_eq_left h0lt, ite_eq_right h0n, ite_eq_left rfl,
        zero_sub, zero_sub, mul_neg, mul_one]
      dsimp only [cyclicShiftWord]
      congr 1
      exact congrArg c (Fin.ext hidx)
    · have hX : (Polynomial.X * wordToPolyF c).coeff k = (wordToPolyF c).coeff (k - 1) := by
        cases k with
        | zero => exact absurd rfl hk0
        | succ m => exact Polynomial.coeff_X_mul (wordToPolyF c) m
      rw [hX]
      by_cases hkn : k < n
      · have hk1 : k - 1 < n := by omega
        have hkne : k ≠ n := by omega
        have hidx : (k + n - 1) % n = k - 1 := by
          have h1 : k + n - 1 = (k - 1) + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk1]
        rw [wordToPolyF_coeff, dite_eq_left hk1, wordToPolyF_coeff, dite_eq_left hkn,
          ite_eq_right hkne, ite_eq_right hk0, sub_self, mul_zero]
        dsimp only [cyclicShiftWord]
        have heq : (⟨(k + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hkn)⟩ : Fin n) =
            ⟨k - 1, hk1⟩ := Fin.ext hidx
        rw [heq, sub_self]
      · by_cases hkeq : k = n
        · subst hkeq
          have hk1 : k - 1 < k := by omega
          rw [wordToPolyF_coeff, dite_eq_left hk1, wordToPolyF_coeff, dite_eq_right (lt_irrefl k),
            ite_eq_left rfl, ite_eq_right hk0, sub_zero, sub_zero, mul_one]
        · have hk1 : ¬ k - 1 < n := by omega
          rw [wordToPolyF_coeff, dite_eq_right hk1, wordToPolyF_coeff, dite_eq_right hkn,
            ite_eq_right hkeq, ite_eq_right hk0, sub_self, mul_zero]
  have heq : Polynomial.X * wordToPolyF c =
      wordToPolyF (cyclicShiftWord c) +
        (Polynomial.X ^ n - 1) * Polynomial.C (c ⟨n - 1, by omega⟩) := by
    have h1 := eq_add_of_sub_eq hdiff
    rw [h1]
    ring
  have hmul0 : ((Polynomial.X ^ n - 1) * Polynomial.C (c ⟨n - 1, by omega⟩)) %ₘ
      (Polynomial.X ^ n - 1) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_right _ _)
  rw [heq, Polynomial.add_modByMonic, hmul0, add_zero]
  exact ((Polynomial.modByMonic_eq_self_iff hM).mpr
    (by rw [degree_X_pow_sub_one hn]; exact wordToPolyF_degree_lt _)).symm

private theorem cyclicShiftWord_polyToWordF {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (p : Polynomial F) :
    cyclicShiftWord (polyToWordF n p) = polyToWordF n (Polynomial.X * p) := by
  apply wordToPolyF_injective
  have hM := monic_X_pow_sub_one (F := F) hn
  rw [wordToPolyF_cyclicShiftWord hn, wordToPolyF_polyToWordF hn, wordToPolyF_polyToWordF hn]
  have hdm := Polynomial.modByMonic_add_div p ((Polynomial.X : Polynomial F) ^ n - 1)
  have hmod : Polynomial.X * (p %ₘ (Polynomial.X ^ n - 1)) +
      (Polynomial.X ^ n - 1) * (Polynomial.X * (p /ₘ (Polynomial.X ^ n - 1))) =
      Polynomial.X * p := by
    calc Polynomial.X * (p %ₘ (Polynomial.X ^ n - 1)) +
          (Polynomial.X ^ n - 1) * (Polynomial.X * (p /ₘ (Polynomial.X ^ n - 1)))
        = Polynomial.X * (p %ₘ (Polynomial.X ^ n - 1) +
            (Polynomial.X ^ n - 1) * (p /ₘ (Polynomial.X ^ n - 1))) := by ring
      _ = Polynomial.X * p := by rw [hdm]
  have hmul0 : ((Polynomial.X ^ n - 1) * (Polynomial.X * (p /ₘ (Polynomial.X ^ n - 1)))) %ₘ
      (Polynomial.X ^ n - 1) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_right _ _)
  rw [← hmod, Polynomial.add_modByMonic, hmul0, add_zero]

private theorem dvd_modByMonic_iff {F : Type u} [Field F] {g M p : Polynomial F}
    (hdvd : g ∣ M) :
    g ∣ p %ₘ M ↔ g ∣ p := by
  have hdm := Polynomial.modByMonic_add_div p M
  constructor
  · intro h
    have h1 : g ∣ p %ₘ M + M * (p /ₘ M) := dvd_add h (dvd_mul_of_dvd_left hdvd _)
    rwa [hdm] at h1
  · intro h
    have h1 : p %ₘ M = p - M * (p /ₘ M) := eq_sub_of_add_eq hdm
    rw [h1]
    exact dvd_sub h (dvd_mul_of_dvd_left hdvd _)

/-- **Canonical generator theorem for cyclic codes (Prange 1957):** for `1 ≤ n`, a linear code
`C ≤ (Fin n → F)` is cyclic if and only if there exists a unique monic divisor `g` of `X ^ n - 1`
such that `C = cyclicCodeOfGen n g`. -/
theorem isCyclicSubmodule_iff_existsUnique_monic_gen {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (C : Submodule F (Fin n → F)) :
    IsCyclicSubmodule C ↔
      ∃! g : Polynomial F, g.Monic ∧ g ∣ (Polynomial.X ^ n - 1) ∧ C = cyclicCodeOfGen n g := by
  have hM := monic_X_pow_sub_one (F := F) hn
  constructor
  · intro hcyc
    let I : Ideal (Polynomial F) :=
      { carrier := {p | polyToWordF n p ∈ C}
        zero_mem' := by
          change polyToWordF n 0 ∈ C
          rw [polyToWordF_zero]
          exact C.zero_mem
        add_mem' := fun {a b} ha hb => by
          change polyToWordF n (a + b) ∈ C
          rw [polyToWordF_add]
          exact C.add_mem ha hb
        smul_mem' := fun q {p} hp => by
          change polyToWordF n (q * p) ∈ C
          induction q using Polynomial.induction_on with
          | C r =>
              rw [polyToWordF_C_mul]
              exact C.smul_mem r hp
          | add q₁ q₂ ih₁ ih₂ =>
              rw [add_mul, polyToWordF_add]
              exact C.add_mem ih₁ ih₂
          | monomial k r ih =>
              have hmul : Polynomial.C r * Polynomial.X ^ (k + 1) * p =
                  Polynomial.X * (Polynomial.C r * Polynomial.X ^ k * p) := by ring
              rw [hmul, ← cyclicShiftWord_polyToWordF hn]
              exact hcyc _ ih }
    have hM_mem : (Polynomial.X ^ n - 1 : Polynomial F) ∈ I := by
      change polyToWordF n (Polynomial.X ^ n - 1) ∈ C
      have h0 : polyToWordF n (Polynomial.X ^ n - 1 : Polynomial F) = 0 := by
        ext i
        unfold polyToWordF
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr (dvd_refl _), Polynomial.coeff_zero]
        rfl
      rw [h0]
      exact C.zero_mem
    have hne_deg : Set.Nonempty {d : ℕ | ∃ p ∈ I, p ≠ 0 ∧ p.natDegree = d} :=
      ⟨n, Polynomial.X ^ n - 1, hM_mem, hM.ne_zero, natDegree_X_pow_sub_one⟩
    let d₀ := WellFounded.min Nat.lt_wfRel.wf _ hne_deg
    obtain ⟨p₀, hp₀_mem, hp₀_ne, hp₀_deg⟩ := WellFounded.min_mem Nat.lt_wfRel.wf _ hne_deg
    have hd₀_min : ∀ p ∈ I, p ≠ 0 → d₀ ≤ p.natDegree := fun p hp hne =>
      Nat.le_of_not_lt fun hlt =>
        WellFounded.not_lt_min Nat.lt_wfRel.wf {d : ℕ | ∃ q ∈ I, q ≠ 0 ∧ q.natDegree = d}
          ⟨p, hp, hne, rfl⟩ hlt
    let g : Polynomial F := Polynomial.C p₀.leadingCoeff⁻¹ * p₀
    have hg_mon : g.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp₀_ne)
    have hg_mem : g ∈ I := I.mul_mem_left _ hp₀_mem
    have hg_deg : g.natDegree = d₀ := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp₀_ne)),
        hp₀_deg]
    have hI_iff : ∀ p : Polynomial F, p ∈ I ↔ g ∣ p := by
      intro p
      constructor
      · intro hp
        have hrem_mem : p %ₘ g ∈ I := by
          have hsub : p %ₘ g = p - g * (p /ₘ g) :=
            eq_sub_of_add_eq (Polynomial.modByMonic_add_div p g)
          rw [hsub]
          exact I.sub_mem hp (I.mul_mem_right _ hg_mem)
        by_cases hrem0 : p %ₘ g = 0
        · exact (Polynomial.modByMonic_eq_zero_iff_dvd hg_mon).mp hrem0
        · exfalso
          have hdeg_lt : (p %ₘ g).degree < g.natDegree := by
            rw [← Polynomial.degree_eq_natDegree hg_mon.ne_zero]
            exact Polynomial.degree_modByMonic_lt p hg_mon
          have hlt := (Polynomial.natDegree_lt_iff_degree_lt hrem0).mpr hdeg_lt
          have hge := hd₀_min (p %ₘ g) hrem_mem hrem0
          omega
      · rintro ⟨q, rfl⟩
        exact I.mul_mem_right q hg_mem
    have hg_dvd : g ∣ Polynomial.X ^ n - 1 := (hI_iff _).mp hM_mem
    have hC_eq : C = cyclicCodeOfGen n g := by
      ext c
      rw [mem_cyclicCodeOfGen_iff, ← hI_iff]
      change c ∈ C ↔ polyToWordF n (wordToPolyF c) ∈ C
      rw [polyToWordF_wordToPolyF hn]
    refine ⟨g, ⟨hg_mon, hg_dvd, hC_eq⟩, ?_⟩
    rintro g' ⟨hg'_mon, hg'_dvd, hC_eq'⟩
    have hdvd_iff : ∀ p : Polynomial F, g' ∣ p ↔ g ∣ p := fun p => by
      rw [← dvd_modByMonic_iff hg'_dvd, ← dvd_modByMonic_iff hg_dvd,
        ← wordToPolyF_polyToWordF hn, ← mem_cyclicCodeOfGen_iff, ← mem_cyclicCodeOfGen_iff,
        ← hC_eq', ← hC_eq]
    have h1 : g' ∣ g := (hdvd_iff g).mpr (dvd_refl g)
    have h2 : g ∣ g' := (hdvd_iff g').mp (dvd_refl g')
    exact Polynomial.eq_of_monic_of_associated hg'_mon hg_mon (associated_of_dvd_dvd h1 h2)
  · rintro ⟨g, ⟨_, hg_dvd, rfl⟩, _⟩ c hc
    rw [mem_cyclicCodeOfGen_iff] at hc ⊢
    rw [wordToPolyF_cyclicShiftWord hn, dvd_modByMonic_iff hg_dvd]
    exact dvd_mul_of_dvd_right hc Polynomial.X

/-- Exact dimension formula `finrank F (cyclicCodeOfGen n g) = n - g.natDegree` for every monic
divisor `g ∣ X ^ n - 1` (`1 ≤ n`). -/
theorem finrank_cyclicCodeOfGen {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (g : Polynomial F) (hmon : g.Monic) (hdvd : g ∣ Polynomial.X ^ n - 1) :
    Module.finrank F (cyclicCodeOfGen n g) = n - g.natDegree := by
  have hM := monic_X_pow_sub_one (F := F) hn
  have hg_le : g.natDegree ≤ n := by
    have h1 := Polynomial.natDegree_le_of_dvd hdvd hM.ne_zero
    rwa [natDegree_X_pow_sub_one] at h1
  set k := n - g.natDegree
  have hmem : ∀ a : Fin k → F, polyToWordF n (wordToPolyF a * g) ∈ cyclicCodeOfGen n g := by
    intro a
    rw [mem_cyclicCodeOfGen_iff, wordToPolyF_polyToWordF hn, dvd_modByMonic_iff hdvd]
    exact dvd_mul_left g _
  let φ : (Fin k → F) →ₗ[F] cyclicCodeOfGen n g :=
    { toFun := fun a => ⟨polyToWordF n (wordToPolyF a * g), hmem a⟩
      map_add' := fun a b => by
        apply Subtype.ext
        have hadd : wordToPolyF (a + b) = wordToPolyF a + wordToPolyF b := by
          simp only [wordToPolyF, Pi.add_apply, map_add, Finset.sum_add_distrib]
        change polyToWordF n (wordToPolyF (a + b) * g) =
          polyToWordF n (wordToPolyF a * g) + polyToWordF n (wordToPolyF b * g)
        rw [hadd, add_mul, polyToWordF_add]
      map_smul' := fun r a => by
        apply Subtype.ext
        have hsmul : wordToPolyF (r • a) = Polynomial.C r * wordToPolyF a := by
          simp only [wordToPolyF, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            Polynomial.C_mul_monomial]
        change polyToWordF n (wordToPolyF (r • a) * g) = r • polyToWordF n (wordToPolyF a * g)
        rw [hsmul, mul_assoc, polyToWordF_C_mul] }
  have hdeg_lt : ∀ a : Fin k → F,
      (wordToPolyF a * g).degree < (Polynomial.X ^ n - 1 : Polynomial F).degree := by
    intro a
    rw [degree_X_pow_sub_one hn]
    rcases eq_or_ne (wordToPolyF a) 0 with h0 | hne
    · rw [h0, zero_mul, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe n
    · have ha_lt : (wordToPolyF a).natDegree < k :=
        (Polynomial.natDegree_lt_iff_degree_lt hne).mpr (wordToPolyF_degree_lt a)
      have hmul_ne : wordToPolyF a * g ≠ 0 := mul_ne_zero hne hmon.ne_zero
      rw [Polynomial.degree_eq_natDegree hmul_ne, Polynomial.natDegree_mul hne hmon.ne_zero]
      have hlt_n : (wordToPolyF a).natDegree + g.natDegree < n := by
        have hk_eq : k = n - g.natDegree := rfl
        omega
      exact WithBot.coe_lt_coe.mpr hlt_n
  have hinj : Function.Injective φ := by
    intro a b hab
    have hval : polyToWordF n (wordToPolyF a * g) = polyToWordF n (wordToPolyF b * g) :=
      congrArg Subtype.val hab
    have hp := congrArg wordToPolyF hval
    rw [wordToPolyF_polyToWordF hn, wordToPolyF_polyToWordF hn,
      (Polynomial.modByMonic_eq_self_iff hM).mpr (hdeg_lt a),
      (Polynomial.modByMonic_eq_self_iff hM).mpr (hdeg_lt b)] at hp
    exact wordToPolyF_injective (mul_right_cancel₀ hmon.ne_zero hp)
  have hsurj : Function.Surjective φ := by
    rintro ⟨c, hc⟩
    rw [mem_cyclicCodeOfGen_iff] at hc
    rcases hc with ⟨q, hq⟩
    have hq_eq : wordToPolyF c = q * g := by rw [hq, mul_comm]
    let a : Fin k → F := fun i => q.coeff i.val
    have ha_eq : wordToPolyF a = q := by
      ext m
      rw [wordToPolyF_coeff]
      by_cases hm : m < k
      · rw [dite_eq_left hm]
      · rw [dite_eq_right hm]
        rcases eq_or_ne q 0 with rfl | hq_ne
        · simp only [Polynomial.coeff_zero]
        · have hc_lt : (wordToPolyF c).natDegree < n := wordToPolyF_natDegree_lt hn c
          rw [hq_eq, Polynomial.natDegree_mul hq_ne hmon.ne_zero] at hc_lt
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    refine ⟨a, Subtype.ext ?_⟩
    change polyToWordF n (wordToPolyF a * g) = c
    rw [ha_eq, ← hq_eq, polyToWordF_wordToPolyF hn]
  have heq := LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)
  rw [← heq, Module.finrank_fin_fun]

private theorem monicReciprocalPoly_eq_C_mul_reverse {F : Type u} [Field F]
    (h : Polynomial F) :
    monicReciprocalPoly h = Polynomial.C (h.coeff 0)⁻¹ * h.reverse := by
  unfold monicReciprocalPoly
  congr 1
  ext j
  rw [coeff_sum_range_monomial, Polynomial.coeff_reverse]
  by_cases hj : j ≤ h.natDegree
  · rw [ite_eq_left (Nat.lt_succ_of_le hj), Polynomial.revAt_le hj]
  · have hgt : h.natDegree < j := Nat.lt_of_not_ge hj
    rw [ite_eq_right (Nat.not_lt.mpr hgt), Polynomial.revAt_eq_self_of_lt hgt,
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private theorem finrank_cyclicDualSubmodule {F : Type u} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) :
    Module.finrank F C + Module.finrank F (cyclicDualSubmodule C) = n := by
  let b := Module.finBasis F C
  let d := Module.finrank F C
  let Ψ : (Fin n → F) →ₗ[F] (Fin d → F) :=
    { toFun := fun y j => ∑ i : Fin n, (b j).val i * y i
      map_add' := fun y₁ y₂ => by
        ext j
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hker : LinearMap.ker Ψ = cyclicDualSubmodule C := by
    ext y
    rw [LinearMap.mem_ker, mem_cyclicDualSubmodule_iff]
    constructor
    · intro hy x hx
      have hrepr := b.sum_repr ⟨x, hx⟩
      have hx_eq : x = ∑ j : Fin d, b.repr ⟨x, hx⟩ j • (b j).val := by
        have := congrArg Subtype.val hrepr
        simpa only [Submodule.coe_sum, SetLike.val_smul] using this.symm
      calc (∑ i : Fin n, x i * y i)
          = ∑ i : Fin n, (∑ j : Fin d, b.repr ⟨x, hx⟩ j * (b j).val i) * y i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              conv_lhs => rw [hx_eq]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        _ = ∑ j : Fin d, b.repr ⟨x, hx⟩ j * ∑ i : Fin n, (b j).val i * y i := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              have hj := congrFun hy j
              change (∑ i : Fin n, (b j).val i * y i) = 0 at hj
              rw [hj, mul_zero]
    · intro hy
      ext j
      exact hy (b j).val (b j).property
  have hsurj : Function.Surjective Ψ := by
    intro w
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl C
    let fext : (Fin n → F) →ₗ[F] F := (b.constr F w).comp (C.projectionOnto U hU)
    refine ⟨fun i => fext (Pi.single i 1), ?_⟩
    ext j
    change (∑ i : Fin n, (b j).val i * fext (Pi.single i 1)) = w j
    have hbj_sum : (b j).val = ∑ i : Fin n, (b j).val i • Pi.single i (1 : F) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hmap : fext (b j).val = ∑ i : Fin n, (b j).val i * fext (Pi.single i 1) := by
      conv_lhs => rw [hbj_sum]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [← hmap]
    have hproj : C.projectionOnto U hU (b j).val = b j :=
      Submodule.projectionOnto_apply_left hU (b j)
    change (b.constr F w) (C.projectionOnto U hU (b j).val) = w j
    rw [hproj, b.constr_basis]
  have hrange : LinearMap.range Ψ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [hrange, hker, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
  exact hrk

/-- **Reciprocal check-polynomial dual theorem:** for `1 ≤ n` and any monic divisor `g` of
`X ^ n - 1` with check polynomial `h = (X ^ n - 1) /ₘ g`, `monicReciprocalPoly h` is a monic
divisor of `X ^ n - 1` of degree `n - g.natDegree` and generates
`cyclicDualSubmodule (cyclicCodeOfGen n g)`. -/
theorem cyclicDualSubmodule_eq_reciprocal {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (g : Polynomial F) (hmon : g.Monic) (hdvd : g ∣ Polynomial.X ^ n - 1) :
    let h := (Polynomial.X ^ n - 1) /ₘ g
    (monicReciprocalPoly h).Monic ∧
      monicReciprocalPoly h ∣ (Polynomial.X ^ n - 1) ∧
      (monicReciprocalPoly h).natDegree = n - g.natDegree ∧
      cyclicDualSubmodule (cyclicCodeOfGen n g) = cyclicCodeOfGen n (monicReciprocalPoly h) := by
  have hM := monic_X_pow_sub_one (F := F) hn
  set h := (Polynomial.X ^ n - 1) /ₘ g
  have hgh : g * h = Polynomial.X ^ n - 1 := by
    have hrem : (Polynomial.X ^ n - 1) %ₘ g = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hdvd
    have hdm := Polynomial.modByMonic_add_div (Polynomial.X ^ n - 1) g
    rw [hrem, zero_add] at hdm
    exact hdm
  have hh_ne : h ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hgh
    exact hM.ne_zero hgh.symm
  have hh_deg : h.natDegree = n - g.natDegree := by
    have hsum : g.natDegree + h.natDegree = n := by
      rw [← Polynomial.natDegree_mul hmon.ne_zero hh_ne, hgh, natDegree_X_pow_sub_one]
    omega
  have hg_le : g.natDegree ≤ n := by
    have h1 := Polynomial.natDegree_le_of_dvd hdvd hM.ne_zero
    rwa [natDegree_X_pow_sub_one] at h1
  have hh0_ne : h.coeff 0 ≠ 0 := by
    have hc0 : (g * h).coeff 0 = -1 := by
      rw [hgh, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right (Nat.ne_of_lt hn), AddMonoidAlgebra.coeff_one_zero, zero_sub]
    rw [Polynomial.mul_coeff_zero] at hc0
    intro hh0
    rw [hh0, mul_zero] at hc0
    exact neg_ne_zero.mpr one_ne_zero hc0.symm
  have hrev_deg : h.reverse.natDegree = h.natDegree := by
    apply le_antisymm h.reverse_natDegree_le
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (le_refl _), Nat.sub_self]
    exact hh0_ne
  have hrev_lc : h.reverse.leadingCoeff = h.coeff 0 := by
    rw [Polynomial.leadingCoeff, hrev_deg, Polynomial.coeff_reverse,
      Polynomial.revAt_le (le_refl _), Nat.sub_self]
  have hmon_rec : (monicReciprocalPoly h).Monic := by
    rw [monicReciprocalPoly_eq_C_mul_reverse, Polynomial.Monic, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, hrev_lc]
    exact inv_mul_cancel₀ hh0_ne
  have hdeg_rec : (monicReciprocalPoly h).natDegree = n - g.natDegree := by
    rw [monicReciprocalPoly_eq_C_mul_reverse, Polynomial.natDegree_C_mul (inv_ne_zero hh0_ne),
      hrev_deg, hh_deg]
  have hrev_M : ((Polynomial.X : Polynomial F) ^ n - 1).reverse = -(Polynomial.X ^ n - 1) := by
    ext m
    rw [Polynomial.coeff_reverse, natDegree_X_pow_sub_one, Polynomial.coeff_neg,
      Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases hm : m ≤ n
    · rw [Polynomial.revAt_le hm, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_one]
      by_cases hm0 : m = 0
      · subst hm0
        rw [Nat.sub_zero, ite_eq_left rfl, ite_eq_right (Nat.ne_of_gt hn),
          ite_eq_right (Nat.ne_of_lt hn), ite_eq_left rfl]
        ring
      · by_cases hmn : m = n
        · subst hmn
          rw [Nat.sub_self, ite_eq_right (Nat.ne_of_lt hn), ite_eq_left rfl,
            ite_eq_left rfl, ite_eq_right hm0]
          ring
        · have h1 : n - m ≠ n := by omega
          have h2 : n - m ≠ 0 := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hmn, ite_eq_right hm0]
          ring
    · have hgt : n < m := Nat.lt_of_not_ge hm
      rw [Polynomial.revAt_eq_self_of_lt hgt, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_one, ite_eq_right (by omega : m ≠ n), ite_eq_right (by omega : m ≠ 0)]
      ring
  have hdvd_rec : monicReciprocalPoly h ∣ Polynomial.X ^ n - 1 := by
    refine ⟨-Polynomial.C (h.coeff 0) * g.reverse, ?_⟩
    rw [monicReciprocalPoly_eq_C_mul_reverse]
    have hprod : h.reverse * g.reverse = -(Polynomial.X ^ n - 1) := by
      rw [mul_comm, ← Polynomial.reverse_mul_of_domain, hgh, hrev_M]
    calc Polynomial.X ^ n - 1
        = -(Polynomial.C (h.coeff 0)⁻¹ * Polynomial.C (h.coeff 0)) * (-(Polynomial.X ^ n - 1)) := by
            rw [← map_mul, inv_mul_cancel₀ hh0_ne, map_one]
            ring
      _ = (Polynomial.C (h.coeff 0)⁻¹ * h.reverse) * (-Polynomial.C (h.coeff 0) * g.reverse) := by
            rw [← hprod]
            ring
  have hle : cyclicCodeOfGen n (monicReciprocalPoly h) ≤
      cyclicDualSubmodule (cyclicCodeOfGen n g) := by
    intro y hy
    rw [mem_cyclicDualSubmodule_iff]
    intro x hx
    rw [mem_cyclicCodeOfGen_iff] at hx hy
    rcases hx with ⟨a, ha⟩
    rcases hy with ⟨b, hb⟩
    have ha_eq : wordToPolyF x = a * g := by rw [ha, mul_comm]
    have hb_eq : wordToPolyF y = (b * Polynomial.C (h.coeff 0)⁻¹) * h.reverse := by
      rw [monicReciprocalPoly_eq_C_mul_reverse] at hb
      rw [hb]
      ring
    set b' := b * Polynomial.C (h.coeff 0)⁻¹
    rcases eq_or_ne a 0 with rfl | ha_ne
    · rw [zero_mul] at ha_eq
      have hx0 : x = 0 := wordToPolyF_injective (by rw [ha_eq]; simp [wordToPolyF])
      simp [hx0]
    rcases eq_or_ne b' 0 with hb'0 | hb'_ne
    · rw [hb'0, zero_mul] at hb_eq
      have hy0 : y = 0 := wordToPolyF_injective (by rw [hb_eq]; simp [wordToPolyF])
      simp [hy0]
    have hrev_ne : h.reverse ≠ 0 := fun h0 => by
      rw [h0, Polynomial.leadingCoeff_zero] at hrev_lc
      exact hh0_ne hrev_lc.symm
    have ha_deg : a.natDegree < h.natDegree := by
      have hlt := wordToPolyF_natDegree_lt hn x
      rw [ha_eq, Polynomial.natDegree_mul ha_ne hmon.ne_zero] at hlt
      omega
    have hpy_deg : (wordToPolyF y).natDegree = b'.natDegree + h.natDegree := by
      rw [hb_eq, Polynomial.natDegree_mul hb'_ne hrev_ne, hrev_deg]
    have hb'_deg : b'.natDegree < g.natDegree := by
      have hlt := wordToPolyF_natDegree_lt hn y
      rw [hpy_deg] at hlt
      omega
    have hrev_rev : h.reverse.reverse = h := by
      ext m
      rw [Polynomial.coeff_reverse, hrev_deg]
      by_cases hm : m ≤ h.natDegree
      · rw [Polynomial.revAt_le hm, Polynomial.coeff_reverse,
          Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hm]
      · have hgt : h.natDegree < m := Nat.lt_of_not_ge hm
        rw [Polynomial.revAt_eq_self_of_lt hgt, Polynomial.coeff_reverse,
          Polynomial.revAt_eq_self_of_lt hgt]
    set py := wordToPolyF y
    set d := g.natDegree - 1 - b'.natDegree
    have hd_sum : d + py.natDegree = n - 1 := by omega
    have hrev_coeff : ∀ k < n, (Polynomial.X ^ d * py.reverse).coeff k = py.coeff (n - 1 - k) := by
      intro k hk
      rw [Polynomial.coeff_X_pow_mul']
      by_cases hdk : d ≤ k
      · have hkd : k - d ≤ py.natDegree :=
          Nat.sub_le_of_le_add (by rw [Nat.add_comm, hd_sum]; exact Nat.le_sub_one_of_lt hk)
        rw [ite_eq_left hdk, Polynomial.coeff_reverse, Polynomial.revAt_le hkd]
        congr 1
        have hpy_eq : py.natDegree = n - 1 - d := Nat.eq_sub_of_add_eq' hd_sum
        rw [hpy_eq, Nat.sub_sub, Nat.add_sub_of_le hdk]
      · rw [ite_eq_right hdk]
        have hlt : py.natDegree < n - 1 - k := by
          rw [← hd_sum]
          exact Nat.lt_sub_of_add_lt
            (by rw [Nat.add_comm]; exact Nat.add_lt_add_right (Nat.lt_of_not_ge hdk) _)
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm
    have hdot : (∑ i : Fin n, x i * y i) =
        (wordToPolyF x * (Polynomial.X ^ d * py.reverse)).coeff (n - 1) := by
      rw [poly_coeff_mul_eq_sum_range, Nat.sub_add_cancel hn, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrev_coeff (n - 1 - i.val) (by omega),
        Nat.sub_sub_self (Nat.le_sub_one_of_lt i.isLt),
        wordToPolyF_coeff, wordToPolyF_coeff, dite_eq_left i.isLt, dite_eq_left i.isLt]
    have hpy_rev : py.reverse = b'.reverse * h := by
      rw [hb_eq, Polynomial.reverse_mul_of_domain, hrev_rev]
    set R : Polynomial F := Polynomial.X ^ d * a * b'.reverse
    have hprod_eq : wordToPolyF x * (Polynomial.X ^ d * py.reverse) =
        (Polynomial.X ^ n - 1) * R := by
      rw [ha_eq, hpy_rev, ← hgh]
      dsimp only [R]
      ring
    have hR_deg : R = 0 ∨ R.natDegree < n - 1 := by
      rcases eq_or_ne R 0 with h0 | hne
      · exact Or.inl h0
      · right
        have h1 : R.natDegree ≤ (Polynomial.X ^ d * a).natDegree + b'.reverse.natDegree :=
          Polynomial.natDegree_mul_le
        have h2 : (Polynomial.X ^ d * a).natDegree ≤
            (Polynomial.X ^ d : Polynomial F).natDegree + a.natDegree :=
          Polynomial.natDegree_mul_le
        have h3 : b'.reverse.natDegree ≤ b'.natDegree := b'.reverse_natDegree_le
        rw [Polynomial.natDegree_X_pow] at h2
        omega
    rw [hdot, hprod_eq, sub_mul, one_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow_mul', ite_eq_right (by omega : ¬ n ≤ n - 1)]
    rcases hR_deg with h0 | hlt
    · rw [h0, Polynomial.coeff_zero, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, sub_self]
  have hfin_eq :
      Module.finrank F (cyclicCodeOfGen n (monicReciprocalPoly h)) =
        Module.finrank F (cyclicDualSubmodule (cyclicCodeOfGen n g)) := by
    have h1 := finrank_cyclicCodeOfGen hn (monicReciprocalPoly h) hmon_rec hdvd_rec
    have h2 := finrank_cyclicCodeOfGen hn g hmon hdvd
    have h3 := finrank_cyclicDualSubmodule (cyclicCodeOfGen n g)
    rw [hdeg_rec] at h1
    omega
  exact ⟨hmon_rec, hdvd_rec, hdeg_rec, (Submodule.eq_of_le_of_finrank_eq hle hfin_eq).symm⟩

/-- `e` is the canonical degree-`< n` generating idempotent of `cyclicCodeOfGen n g` in
`F[X] / (X ^ n - 1)`. -/
@[expose] def IsCyclicGenIdempotent {F : Type u} [Field F] (n : ℕ)
    (g e : Polynomial F) : Prop :=
  (e = 0 ∨ e.natDegree < n) ∧
    (Polynomial.X ^ n - 1) ∣ (e * e - e) ∧
    ∀ c : Fin n → F, c ∈ cyclicCodeOfGen n g ↔
      ∃ q : Polynomial F, (Polynomial.X ^ n - 1) ∣ (wordToPolyF c - q * e)

/-- **Separable cyclic idempotent theorem:** for `1 ≤ n` with `(n : F) ≠ 0`, every cyclic code
`cyclicCodeOfGen n g` (`g.Monic`, `g ∣ X ^ n - 1`) possesses a unique degree-`< n` generating
idempotent `e`. -/
theorem existsUnique_cyclicGenIdempotent_of_ne_zero {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (hcop : (n : F) ≠ 0) (g : Polynomial F) (hmon : g.Monic)
    (hdvd : g ∣ Polynomial.X ^ n - 1) :
    ∃! e : Polynomial F, IsCyclicGenIdempotent n g e := by
  have hM := monic_X_pow_sub_one (F := F) hn
  set M : Polynomial F := Polynomial.X ^ n - 1
  set h := M /ₘ g
  have hgh : g * h = M := by
    have hrem : M %ₘ g = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hdvd
    have hdm := Polynomial.modByMonic_add_div M g
    rw [hrem, zero_add] at hdm
    exact hdm
  have hM_deriv : Polynomial.C (n : F)⁻¹ * Polynomial.X * M.derivative - M = 1 := by
    have hd : M.derivative = Polynomial.C (n : F) * (Polynomial.X : Polynomial F) ^ (n - 1) := by
      simp only [M, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_one, sub_zero]
    rw [hd]
    have hpow : Polynomial.X * (Polynomial.C (n : F) * (Polynomial.X : Polynomial F) ^ (n - 1)) =
        Polynomial.C (n : F) * Polynomial.X ^ n := by
      have h1 : (Polynomial.X : Polynomial F) * Polynomial.X ^ (n - 1) = Polynomial.X ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      calc Polynomial.X * (Polynomial.C (n : F) * Polynomial.X ^ (n - 1))
          = Polynomial.C (n : F) * (Polynomial.X * Polynomial.X ^ (n - 1)) := by ring
        _ = Polynomial.C (n : F) * Polynomial.X ^ n := by rw [h1]
    calc Polynomial.C (n : F)⁻¹ * Polynomial.X *
            (Polynomial.C (n : F) * Polynomial.X ^ (n - 1)) - M
        = Polynomial.C (n : F)⁻¹ *
            (Polynomial.X * (Polynomial.C (n : F) * Polynomial.X ^ (n - 1))) - M := by ring
      _ = (Polynomial.C (n : F)⁻¹ * Polynomial.C (n : F)) * Polynomial.X ^ n -
            (Polynomial.X ^ n - 1) := by rw [hpow]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hcop, map_one]; ring
  have hcop_gh : IsCoprime g h := by
    set b := Polynomial.C (n : F)⁻¹ * Polynomial.X
    refine ⟨b * h.derivative - h, b * g.derivative, ?_⟩
    have hmd : M.derivative = g.derivative * h + g * h.derivative := by
      rw [← hgh, Polynomial.derivative_mul]
    calc (b * h.derivative - h) * g + (b * g.derivative) * h
        = b * (g.derivative * h + g * h.derivative) - g * h := by ring
      _ = b * M.derivative - M := by rw [← hmd, hgh]
      _ = 1 := hM_deriv
  rcases hcop_gh with ⟨u, v, huv⟩
  set e := (u * g) %ₘ M
  have he_lt : e = 0 ∨ e.natDegree < n := by
    rcases eq_or_ne e 0 with h0 | hne
    · exact Or.inl h0
    · right
      have hlt := Polynomial.degree_modByMonic_lt (u * g) hM
      rw [degree_X_pow_sub_one hn] at hlt
      exact (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hlt
  have he_mod : M ∣ (e - u * g) := by
    have hdm := Polynomial.modByMonic_add_div (u * g) M
    refine ⟨-(u * g /ₘ M), ?_⟩
    calc e - u * g = e - (e + M * (u * g /ₘ M)) := by rw [hdm]
      _ = M * -(u * g /ₘ M) := by ring
  have he_idem : M ∣ (e * e - e) := by
    rcases he_mod with ⟨q, hq⟩
    have he_eq : e = u * g + M * q := by rw [eq_add_of_sub_eq hq, add_comm]
    have huv1 : u * g - 1 = -(v * h) := by
      calc u * g - 1 = u * g - (u * g + v * h) := by rw [huv]
        _ = -(v * h) := by ring
    refine ⟨q * (2 * (u * g) + M * q - 1) - u * v, ?_⟩
    calc e * e - e
        = (u * g) * (u * g - 1) + M * (q * (2 * (u * g) + M * q - 1)) := by
            rw [he_eq]; ring
      _ = -(u * v) * (g * h) + M * (q * (2 * (u * g) + M * q - 1)) := by
            rw [huv1]; ring
      _ = M * (q * (2 * (u * g) + M * q - 1) - u * v) := by rw [hgh]; ring
  have hg_dvd_e : g ∣ e := by
    rw [dvd_modByMonic_iff hdvd]
    exact dvd_mul_left g u
  have he_gen : IsCyclicGenIdempotent n g e := by
    refine ⟨he_lt, he_idem, fun c => ?_⟩
    rw [mem_cyclicCodeOfGen_iff]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨wordToPolyF c, ?_⟩
      rcases he_mod with ⟨q, hq⟩
      have he_eq : e = u * g + M * q := by rw [eq_add_of_sub_eq hq, add_comm]
      have h1e : 1 - e = v * h - M * q := by
        calc 1 - e = (u * g + v * h) - (u * g + M * q) := by rw [huv, he_eq]
          _ = v * h - M * q := by ring
      refine ⟨w * v - wordToPolyF c * q, ?_⟩
      calc wordToPolyF c - wordToPolyF c * e
          = wordToPolyF c * (1 - e) := by ring
        _ = (g * w) * (v * h) - wordToPolyF c * (M * q) := by
            conv_lhs => rw [h1e, mul_sub]
            rw [hw]
        _ = (g * h) * (w * v) - M * (wordToPolyF c * q) := by ring
        _ = M * (w * v - wordToPolyF c * q) := by rw [hgh]; ring
    · rintro ⟨q, hq⟩
      have h1 : g ∣ wordToPolyF c - q * e := dvd_trans hdvd hq
      have h2 : g ∣ q * e := dvd_mul_of_dvd_right hg_dvd_e q
      simpa [sub_add_cancel] using dvd_add h1 h2
  refine ⟨e, he_gen, ?_⟩
  intro e' he'
  have hcross : ∀ e₁ e₂ : Polynomial F,
      IsCyclicGenIdempotent n g e₁ → IsCyclicGenIdempotent n g e₂ → M ∣ (e₁ - e₁ * e₂) := by
    intro e₁ e₂ h₁ h₂
    have hword₁ := wordToPolyF_polyToWordF_eq_self hn h₁.left
    have hmem₁ : polyToWordF n e₁ ∈ cyclicCodeOfGen n g := by
      rw [h₁.right.right]
      refine ⟨1, ?_⟩
      rw [hword₁, one_mul, sub_self]
      exact dvd_zero M
    obtain ⟨q, hq⟩ := (h₂.right.right (polyToWordF n e₁)).mp hmem₁
    rw [hword₁] at hq
    have hmul : M ∣ (e₁ - q * e₂) * e₂ := dvd_mul_of_dvd_left hq e₂
    have hid : M ∣ q * (e₂ * e₂ - e₂) := dvd_mul_of_dvd_right h₂.right.left q
    have h1 : M ∣ e₁ - e₁ * e₂ := by
      have hcomb : e₁ - e₁ * e₂ = (e₁ - q * e₂) - (e₁ - q * e₂) * e₂ - q * (e₂ * e₂ - e₂) := by
        ring
      rw [hcomb]
      exact dvd_sub (dvd_sub hq hmul) hid
    exact h1
  have h1 := hcross e' e he' he_gen
  have h2 := hcross e e' he_gen he'
  have hdiff : M ∣ e' - e := by
    have hcomb : e' - e = (e' - e' * e) - (e - e * e') := by ring
    rw [hcomb]
    exact dvd_sub h1 h2
  have hsub_lt : (e' - e).degree < M.degree := by
    rw [degree_X_pow_sub_one hn]
    exact lt_of_le_of_lt (Polynomial.degree_sub_le e' e)
      (max_lt (poly_degree_lt_of_eq_zero_or_natDegree_lt he'.left)
        (poly_degree_lt_of_eq_zero_or_natDegree_lt he_gen.left))
  have hzero : e' - e = 0 := by
    have hrem := (Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr hdiff
    rwa [(Polynomial.modByMonic_eq_self_iff hM).mpr hsub_lt] at hrem
  exact sub_eq_zero.mp hzero

/-- **Complete all-field cyclic idempotent biconditional:** for `1 ≤ n`, every cyclic code of
length `n` over `F` admits a degree-`< n` generating idempotent if and only if `(n : F) ≠ 0`. -/
theorem forall_exists_cyclicGenIdempotent_iff {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n) :
    (∀ g : Polynomial F, g.Monic → g ∣ (Polynomial.X ^ n - 1) →
      ∃ e : Polynomial F, IsCyclicGenIdempotent n g e) ↔
      (n : F) ≠ 0 := by
  constructor
  · intro hall h0
    set p := ringChar F
    have hp_dvd : p ∣ n := (ringChar.spec F n).mp h0
    have hp_ne : p ≠ 0 := fun hp0 => by
      rw [hp0, zero_dvd_iff] at hp_dvd
      omega
    have hp_prime : p.Prime := by
      rcases CharP.char_is_prime_or_zero F p with hp | hp0
      · exact hp
      · exact absurd hp0 hp_ne
    rcases hp_dvd with ⟨m, hm⟩
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hm; omega
    have hm_lt : m < n := by
      have h1 : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp_prime.two_le
      omega
    have hfact : Fact p.Prime := ⟨hp_prime⟩
    have hcharP : CharP (Polynomial F) p :=
      ⟨fun k => by rw [← Polynomial.C_eq_natCast, Polynomial.C_eq_zero, CharP.cast_eq_zero_iff F p]⟩
    set g : Polynomial F := Polynomial.X ^ m - 1
    have hg_mon : g.Monic := monic_X_pow_sub_one hm_pos
    have hg_pow : g ^ p = Polynomial.X ^ n - 1 := by
      have hadd : (g + 1) ^ p = g ^ p + 1 ^ p := add_pow_char g 1 p
      have hg1 : g + 1 = Polynomial.X ^ m := by dsimp only [g]; ring
      rw [hg1, one_pow, ← pow_mul, mul_comm m p, ← hm] at hadd
      exact eq_sub_of_add_eq hadd.symm
    have hg_dvd : g ∣ Polynomial.X ^ n - 1 := by
      rw [← hg_pow]
      exact dvd_pow_self g hp_ne
    obtain ⟨e, he_lt, he_idem, he_iff⟩ := hall g hg_mon hg_dvd
    have hM := monic_X_pow_sub_one (F := F) hn
    have hword_e : wordToPolyF (polyToWordF n e) = e :=
      wordToPolyF_polyToWordF_eq_self hn he_lt
    have hg_dvd_e : g ∣ e := by
      have hmem : polyToWordF n e ∈ cyclicCodeOfGen n g := by
        rw [he_iff]
        refine ⟨1, ?_⟩
        rw [hword_e, one_mul, sub_self]
        exact dvd_zero _
      rw [mem_cyclicCodeOfGen_iff, hword_e] at hmem
      exact hmem
    have hcop_ge : IsCoprime g (e - 1) := by
      rcases hg_dvd_e with ⟨k, hk⟩
      refine ⟨k, -1, ?_⟩
      calc k * g + (-1) * (e - 1) = g * k - e + 1 := by ring
        _ = 1 := by rw [← hk]; ring
    have hcop_gp : IsCoprime (g ^ p) (e - 1) := hcop_ge.pow_left
    have hM_dvd_e : (Polynomial.X ^ n - 1) ∣ e := by
      rw [← hg_pow] at he_idem ⊢
      have he_fac : e * e - e = e * (e - 1) := by ring
      rw [he_fac] at he_idem
      exact hcop_gp.dvd_of_dvd_mul_right he_idem
    have he0 : e = 0 := by
      have hrem := (Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr hM_dvd_e
      have hself : e %ₘ (Polynomial.X ^ n - 1) = e := by
        rw [← wordToPolyF_polyToWordF hn, hword_e]
      exact hself.symm.trans hrem
    have hword_g : wordToPolyF (polyToWordF n g) = g :=
      wordToPolyF_polyToWordF_eq_self hn (Or.inr (by rw [natDegree_X_pow_sub_one]; exact hm_lt))
    have hmem_g : polyToWordF n g ∈ cyclicCodeOfGen n g := by
      rw [mem_cyclicCodeOfGen_iff, hword_g]
    obtain ⟨q, hq⟩ := (he_iff (polyToWordF n g)).mp hmem_g
    rw [hword_g, he0, mul_zero, sub_zero] at hq
    have hle := Polynomial.natDegree_le_of_dvd hq hg_mon.ne_zero
    rw [natDegree_X_pow_sub_one, natDegree_X_pow_sub_one] at hle
    omega
  · intro hne g hmon hdvd
    exact (existsUnique_cyclicGenIdempotent_of_ne_zero hn hne g hmon hdvd).exists

/-! ### 3. Roos, Hartmann–Tzeng, and BCH bounds + `[17, 9, 5]_2` and `[21, 7, 8]_2` gaps -/

/-- `α : E` is a primitive `n`-th root of unity (`α ^ n = 1` and `α ^ k ≠ 1` for `1 ≤ k < n`). -/
@[expose] def IsPrimitiveRootOfOrder {E : Type v} [Monoid E] (α : E) (n : ℕ) : Prop :=
  α ^ n = 1 ∧ ∀ k : ℕ, 1 ≤ k → k < n → α ^ k ≠ 1

private theorem primRoot_ne_zero {E : Type v} [Field E] {α : E} {n : ℕ} (hn : 1 ≤ n)
    (hα : IsPrimitiveRootOfOrder α n) : α ≠ 0 := by
  intro h0
  have h1 : α ^ n = 0 := by rw [h0, zero_pow (Nat.ne_of_gt hn)]
  exact one_ne_zero (hα.left.symm.trans h1)

private theorem primRoot_pow_mod {E : Type v} [Monoid E] {α : E} {n : ℕ}
    (hα : IsPrimitiveRootOfOrder α n) (a : ℕ) :
    α ^ a = α ^ (a % n) := by
  conv_lhs => rw [← Nat.div_add_mod a n]
  rw [pow_add, pow_mul, hα.left, one_pow, one_mul]

private theorem primRoot_pow_eq_iff {E : Type v} [Field E] {α : E} {n : ℕ} (hn : 1 ≤ n)
    (hα : IsPrimitiveRootOfOrder α n) (a b : ℕ) :
    α ^ a = α ^ b ↔ a % n = b % n := by
  have hne : α ≠ 0 := primRoot_ne_zero hn hα
  rw [primRoot_pow_mod hα a, primRoot_pow_mod hα b]
  refine ⟨fun heq => ?_, fun h => by rw [h]⟩
  have hcontra : ∀ x y : ℕ, x < y → y < n → α ^ x = α ^ y → False := fun x y hxy hyn h => by
    have hpow : α ^ (y - x) = 1 := mul_left_cancel₀ (pow_ne_zero x hne) <| by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hxy), mul_one, h]
    exact hα.right (y - x) (by omega) (by omega) hpow
  by_contra hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hcontra _ _ hlt (Nat.mod_lt b hn) heq
  · exact hcontra _ _ hgt (Nat.mod_lt a hn) heq.symm

private theorem primRoot_mul_fin_injective {E : Type v} [Field E] {α : E} {n c : ℕ}
    (hn : 1 ≤ n) (hα : IsPrimitiveRootOfOrder α n) (hc : Nat.Coprime c n) :
    Function.Injective fun p : Fin n => α ^ (c * p.val) := by
  intro p₁ p₂ heq
  have hmod := (primRoot_pow_eq_iff hn hα _ _).mp heq
  have hcontra : ∀ a b : Fin n, a.val < b.val → (c * a.val) % n = (c * b.val) % n → False :=
    fun a b hlt hm => by
      have hdvd : n ∣ c * (b.val - a.val) := by
        rw [Nat.mul_sub]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left c (le_of_lt hlt))).mp hm
      have hle := Nat.le_of_dvd (by omega) (hc.symm.dvd_of_dvd_mul_left hdvd)
      have := b.isLt
      omega
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcontra p₁ p₂ hlt hmod
  · exact hcontra p₂ p₁ hgt hmod.symm

private theorem vandermonde_transpose_eq_zero {E : Type v} [Field E] {w : ℕ}
    {v u : Fin w → E} (hv : Function.Injective v)
    (hsum : ∀ i : Fin w, ∑ r : Fin w, u r * v r ^ i.val = 0) :
    ∀ r : Fin w, u r = 0 := by
  have hdet : (Matrix.vandermonde v).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hv
  have hmul : (Matrix.vandermonde v).transpose.mulVec u = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have h1 : (∑ r : Fin w, v r ^ i.val * u r) = ∑ r : Fin w, u r * v r ^ i.val :=
      Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [h1, hsum i]
  have hu0 : u = 0 := Matrix.mulVec_injective_of_det_ne_zero hdet (by rw [hmul, Matrix.mulVec_zero])
  intro r
  exact congrFun hu0 r

private theorem vandermonde_eq_zero {E : Type v} [Field E] {w : ℕ}
    {v φ : Fin w → E} (hv : Function.Injective v)
    (hsum : ∀ r : Fin w, ∑ i : Fin w, φ i * v r ^ i.val = 0) :
    ∀ i : Fin w, φ i = 0 := by
  have hdet : (Matrix.vandermonde v).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hmul : (Matrix.vandermonde v).mulVec φ = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
    have h1 : (∑ i : Fin w, v r ^ i.val * φ i) = ∑ i : Fin w, φ i * v r ^ i.val :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, hsum r]
  have hφ0 : φ = 0 := Matrix.mulVec_injective_of_det_ne_zero hdet (by rw [hmul, Matrix.mulVec_zero])
  intro i
  exact congrFun hφ0 i

private theorem strictMono_fin_add_le {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f)
    {a b : Fin n} (hab : a.val ≤ b.val) :
    f a + (b.val - a.val) ≤ f b := by
  induction hd : b.val - a.val generalizing b with
  | zero =>
      have hba : a = b := Fin.ext (by omega)
      rw [hba, add_zero]
  | succ d ih =>
      have hb_pos : 0 < b.val := by omega
      let b' : Fin n := ⟨b.val - 1, by omega⟩
      have hlt : b' < b := by change b.val - 1 < b.val; omega
      have hstep : f b' + 1 ≤ f b := Nat.succ_le_of_lt (hf hlt)
      have hprev := ih (b := b') (by dsimp only [b']; omega) (by dsimp only [b']; omega)
      omega

/-- **C. Roos's generalized cyclic minimum-weight bound (1982):** if `α : E` has exact order `n`
over an extension `ι : F →+* E`, `Nat.Coprime c₁ n`, `Nat.Coprime c₂ n`, `2 ≤ δ`, and
`0 = k 0 < k 1 < ⋯ < k s ≤ s + δ - 2`, and `g` vanishes at `α ^ (b + i * c₁ + k j * c₂)` for all
`i < δ - 1` and `j : Fin (s + 1)`, then every nonzero `c ∈ cyclicCodeOfGen n g` has weight at
least `δ + s`. -/
theorem roos_cyclic_minWeight_bound {F : Type u} {E : Type v} [Field F] [DecidableEq F] [Field E]
    (ι : F →+* E) {n : ℕ} (hn : 1 ≤ n) {α : E} (hα : IsPrimitiveRootOfOrder α n)
    (g : Polynomial F) (b c₁ c₂ δ s : ℕ) (hδ : 2 ≤ δ)
    (hc₁ : Nat.Coprime c₁ n) (hc₂ : Nat.Coprime c₂ n)
    (k : Fin (s + 1) → ℕ) (hk_mono : StrictMono k) (hk₀ : k 0 = 0)
    (hks : k ⟨s, Nat.lt_succ_self s⟩ ≤ s + δ - 2)
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (s + 1),
      Polynomial.eval₂ ι (α ^ (b + i * c₁ + k j * c₂)) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n g) (hc_ne : c ≠ 0) :
    δ + s ≤ cyclicWordWeight c := by
  by_contra hlt_wt
  set supp : Finset (Fin n) := Finset.univ.filter fun i : Fin n => c i ≠ 0
  set w : ℕ := supp.card
  have hw_lt : w < δ + s := Nat.lt_of_not_ge hlt_wt
  have hw_pos : 1 ≤ w := by
    have hex : ∃ i : Fin n, c i ≠ 0 := by
      by_contra hall
      apply hc_ne
      ext i
      by_contra hi
      exact hall ⟨i, hi⟩
    rcases hex with ⟨i, hi⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let e : Fin w ≃ supp := (Fintype.equivOfCardEq (by simp [w])).symm
  let p : Fin w → Fin n := fun r => (e r).val
  have hp_inj : Function.Injective p := fun r₁ r₂ h => e.injective (Subtype.ext h)
  have hp_ne : ∀ r : Fin w, c (p r) ≠ 0 := fun r => (Finset.mem_filter.mp (e r).property).right
  have heval_c : ∀ z : E,
      Polynomial.eval₂ ι z (wordToPolyF c) = ∑ r : Fin w, ι (c (p r)) * z ^ (p r).val := by
    intro z
    unfold wordToPolyF
    rw [← Polynomial.coe_eval₂RingHom, map_sum]
    have hfilt :
        (∑ i : Fin n, Polynomial.eval₂RingHom ι z (Polynomial.monomial i.val (c i))) =
          ∑ i ∈ supp, Polynomial.eval₂RingHom ι z (Polynomial.monomial i.val (c i)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
      have h0 : c i = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [h0, Polynomial.monomial_zero_right, map_zero]
    rw [hfilt, ← Finset.sum_coe_sort supp, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact Polynomial.eval₂_monomial ι z
  let x : Fin w → E := fun r => α ^ (c₁ * (p r).val)
  let y : Fin w → E := fun r => α ^ (c₂ * (p r).val)
  let u : Fin w → E := fun r => ι (c (p r)) * α ^ (b * (p r).val)
  have hx_inj : Function.Injective x :=
    (primRoot_mul_fin_injective hn hα hc₁).comp hp_inj
  have hy_inj : Function.Injective y :=
    (primRoot_mul_fin_injective hn hα hc₂).comp hp_inj
  have hα_ne : α ≠ 0 := primRoot_ne_zero hn hα
  have hu_ne : ∀ r : Fin w, u r ≠ 0 := fun r =>
    mul_ne_zero (map_ne_zero_iff ι ι.injective |>.mpr (hp_ne r)) (pow_ne_zero _ hα_ne)
  have hvanish : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (s + 1),
      (∑ r : Fin w, u r * x r ^ i * y r ^ k j) = 0 := by
    intro i hi j
    rw [mem_cyclicCodeOfGen_iff] at hc
    rcases hc with ⟨q, hq⟩
    have hroot : Polynomial.eval₂ ι (α ^ (b + i * c₁ + k j * c₂)) (wordToPolyF c) = 0 := by
      rw [hq, Polynomial.eval₂_mul, hroots i hi j, zero_mul]
    rw [heval_c] at hroot
    rw [← hroot]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [u, x, y]
    rw [← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, mul_assoc, ← pow_add]
    congr 2
    ring
  by_cases hw_small : w ≤ δ - 1
  · have hu0 := vandermonde_transpose_eq_zero hx_inj fun i => by
      have hv := hvanish i.val (lt_of_lt_of_le i.isLt hw_small) 0
      simpa only [hk₀, pow_zero, mul_one] using hv
    exact hu_ne ⟨0, hw_pos⟩ (hu0 ⟨0, hw_pos⟩)
  · have hw_ge : δ ≤ w := by omega
    set m : ℕ := w - (δ - 1)
    have hm_pos : 1 ≤ m := by omega
    have hm_le : m ≤ s := by omega
    have hkm_le : k ⟨m, by omega⟩ ≤ w - 1 := by
      have hsm := strictMono_fin_add_le hk_mono (a := ⟨m, by omega⟩) (b := ⟨s, Nat.lt_succ_self s⟩)
        hm_le
      dsimp only at hsm
      omega
    set K : ℕ := k ⟨m, by omega⟩
    have hK_ge : m ≤ K := by
      have h0m := strictMono_fin_add_le hk_mono (a := 0) (b := ⟨m, by omega⟩) (Nat.zero_le m)
      rw [Fin.val_zero, Nat.sub_zero, hk₀, zero_add] at h0m
      exact h0m
    let Jfin : Finset (Fin (s + 1)) := Finset.univ.filter fun j : Fin (s + 1) => j.val ≤ m
    let Jimg : Finset ℕ := Jfin.image k
    have hJfin_card : Jfin.card = m + 1 := by
      have heq : Jfin = (Finset.range (m + 1)).attach.image
          (fun a => ⟨a.val, by have := Finset.mem_range.mp a.property; omega⟩) := by
        ext j
        simp only [Jfin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hj
          exact ⟨j.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
        · rintro ⟨a, ha, rfl⟩
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [heq, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
    have hJimg_card : Jimg.card = m + 1 := by
      rw [Finset.card_image_of_injective Jfin hk_mono.injective, hJfin_card]
    have hJimg_sub : Jimg ⊆ Finset.range (K + 1) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
      have hj_le : j.val ≤ m := (Finset.mem_filter.mp hj).right
      have hkj : k j ≤ K := hk_mono.monotone (show j ≤ ⟨m, by omega⟩ from hj_le)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hkj)
    let H : Finset ℕ := Finset.range (K + 1) \ Jimg
    have hH_card : H.card = K - m := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJimg_sub, Finset.card_range, hJimg_card]
      omega
    set h : ℕ := H.card
    set l : ℕ := δ - 2 - h
    have hδm1 : (δ - 2) + m + 1 = w := by
      have h1 : (δ - 2) + 1 = δ - 1 := by
        rw [show δ - 2 = δ - 1 - 1 from rfl]
        exact Nat.sub_add_cancel (Nat.le_sub_one_of_lt hδ)
      have h2 : (δ - 1) + m = w := Nat.add_sub_of_le (le_trans (Nat.sub_le δ 1) hw_ge)
      rw [Nat.add_right_comm, h1, h2]
    have hh_le : h ≤ δ - 2 := by
      rw [hH_card]
      exact Nat.sub_le_of_le_add (by rw [Nat.eq_sub_of_add_eq hδm1]; exact hkm_le)
    have hdim_sum : l + h = δ - 2 := Nat.sub_add_cancel hh_le
    have hl_add : l + (K + 1) = w := by
      rw [← Nat.add_sub_of_le hK_ge, Nat.add_comm m (K - m), ← hH_card, ← Nat.add_assoc,
        ← Nat.add_assoc, hdim_sum, hδm1]
    let T : (Fin (δ - 1) → E) →ₗ[E] ((Fin l → E) × (H → E)) :=
      { toFun := fun φ =>
          (fun a => ∑ i : Fin (δ - 1), φ i * x ⟨a.val, lt_of_lt_of_le a.isLt (by
              exact hl_add ▸ Nat.le_add_right l (K + 1))⟩ ^ i.val,
           fun t => ∑ i : Fin (δ - 1), φ i * ∑ r : Fin w, u r * x r ^ i.val * y r ^ t.val)
        map_add' := fun φ₁ φ₂ => by
          ext a
          · simp only [Prod.fst_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          · simp only [Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r φ => by
          ext a
          · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
          · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _ }
    have hlt_rank :
        Module.finrank E ((Fin l → E) × (H → E)) < Module.finrank E (Fin (δ - 1) → E) := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
        Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      change l + h < δ - 1
      rw [hdim_sum]
      exact Nat.sub_lt_sub_left hδ Nat.one_lt_two
    have hker_ne : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt_rank
    obtain ⟨φ, hφ_ker, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    rw [LinearMap.mem_ker] at hφ_ker
    let a : Fin w → E := fun r => (∑ i : Fin (δ - 1), φ i * x r ^ i.val) * u r
    have ha_left : ∀ r : Fin w, r.val < l → a r = 0 := by
      intro r hr
      have hfst := congrFun (congrArg Prod.fst hφ_ker) ⟨r.val, hr⟩
      change (∑ i : Fin (δ - 1), φ i * x r ^ i.val) = 0 at hfst
      dsimp only [a]
      rw [hfst, zero_mul]
    have ha_all_t : ∀ t : Fin (K + 1), (∑ r : Fin w, a r * y r ^ t.val) = 0 := by
      intro t
      have hswap :
          (∑ r : Fin w, a r * y r ^ t.val) =
            ∑ i : Fin (δ - 1), φ i * ∑ r : Fin w, u r * x r ^ i.val * y r ^ t.val := by
        dsimp only [a]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hswap]
      by_cases ht : t.val ∈ Jimg
      · rcases Finset.mem_image.mp ht with ⟨j, _, hkj⟩
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← hkj, hvanish i.val i.isLt j, mul_zero]
      · have htH : t.val ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr t.isLt, ht⟩
        exact congrFun (congrArg Prod.snd hφ_ker) ⟨t.val, htH⟩
    let yR : Fin (K + 1) → E := fun q => y ⟨l + q.val, hl_add ▸ Nat.add_lt_add_left q.isLt l⟩
    let aR : Fin (K + 1) → E := fun q => a ⟨l + q.val, hl_add ▸ Nat.add_lt_add_left q.isLt l⟩
    have hyR_inj : Function.Injective yR := fun q₁ q₂ heq => by
      have hfin := congrArg Fin.val (hy_inj heq)
      exact Fin.ext (Nat.add_left_cancel hfin)
    have haR_zero : ∀ q : Fin (K + 1), aR q = 0 := by
      refine vandermonde_transpose_eq_zero hyR_inj fun t => ?_
      let f : ℕ → E := fun r => if hr : r < w then a ⟨r, hr⟩ * y ⟨r, hr⟩ ^ t.val else 0
      have hfull : (∑ r ∈ Finset.range (l + (K + 1)), f r) = 0 := by
        rw [hl_add, ← Fin.sum_univ_eq_sum_range]
        simpa only [f, dite_eq_left, Fin.is_lt] using ha_all_t t
      rw [Finset.sum_range_add, Finset.sum_eq_zero fun u hu => by
        have hul : u < l := Finset.mem_range.mp hu
        have huw : u < w := lt_of_lt_of_le hul (hl_add ▸ Nat.le_add_right l (K + 1))
        simp only [f, dite_eq_left huw, ha_left ⟨u, huw⟩ hul, zero_mul], zero_add,
        ← Fin.sum_univ_eq_sum_range] at hfull
      simpa only [f, dite_eq_left, aR, yR, hl_add ▸ Nat.add_lt_add_left (Fin.is_lt _) l] using hfull
    have ha_all : ∀ r : Fin w, a r = 0 := fun r => by
      by_cases hr : r.val < l
      · exact ha_left r hr
      · have hr_ge : l ≤ r.val := Nat.le_of_not_lt hr
        have hq : r.val - l < K + 1 := Nat.sub_lt_left_of_lt_add hr_ge (hl_add.symm ▸ r.isLt)
        have hlt_w : l + (r.val - l) < w := (Nat.add_sub_of_le hr_ge).symm ▸ r.isLt
        have heq : (⟨l + (r.val - l), hlt_w⟩ : Fin w) = r := Fin.ext (Nat.add_sub_of_le hr_ge)
        simpa only [aR, heq] using haR_zero ⟨r.val - l, hq⟩
    have hδ_lt_w : δ - 1 ≤ w := le_trans (Nat.sub_le δ 1) hw_ge
    let xL : Fin (δ - 1) → E := fun r => x ⟨r.val, lt_of_lt_of_le r.isLt hδ_lt_w⟩
    have hxL_inj : Function.Injective xL := fun r₁ r₂ heq =>
      Fin.ext (congrArg (Fin.val : Fin w → ℕ) (hx_inj heq))
    have hφ0 : ∀ i : Fin (δ - 1), φ i = 0 :=
      vandermonde_eq_zero hxL_inj fun r => by
        have har := ha_all ⟨r.val, lt_of_lt_of_le r.isLt hδ_lt_w⟩
        dsimp only [a] at har
        exact (mul_eq_zero.mp har).resolve_right (hu_ne _)
    exact hφ_ne (funext hφ0)

/-- **Hartmann–Tzeng multiple-consecutive-set bound (1972):** special case `k j = j` of Roos's
bound guaranteeing minimum weight `≥ δ + s` from `s + 1` shifted runs of length `δ - 1`. -/
theorem hartmann_tzeng_cyclic_minWeight_bound {F : Type u} {E : Type v} [Field F] [DecidableEq F]
    [Field E] (ι : F →+* E) {n : ℕ} (hn : 1 ≤ n) {α : E} (hα : IsPrimitiveRootOfOrder α n)
    (g : Polynomial F) (b c₁ c₂ δ s : ℕ) (hδ : 2 ≤ δ)
    (hc₁ : Nat.Coprime c₁ n) (hc₂ : Nat.Coprime c₂ n)
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : ℕ, j ≤ s →
      Polynomial.eval₂ ι (α ^ (b + i * c₁ + j * c₂)) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n g) (hc_ne : c ≠ 0) :
    δ + s ≤ cyclicWordWeight c :=
  roos_cyclic_minWeight_bound ι hn hα g b c₁ c₂ δ s hδ hc₁ hc₂ (fun j => j.val)
    (fun _ _ h => h) rfl (by dsimp only; omega)
    (fun i hi j => hroots i hi j.val (Nat.lt_succ_iff.mp j.isLt)) hc hc_ne

/-- **Bose–Chaudhuri–Hocquenghem (BCH) bound (1959/1960):** `δ - 1` consecutive powers
`α ^ (b + i * c)` (`Nat.Coprime c n`) among the zeros of `g` force minimum weight `≥ δ`. -/
theorem bch_cyclic_minWeight_bound {F : Type u} {E : Type v} [Field F] [DecidableEq F] [Field E]
    (ι : F →+* E) {n : ℕ} (hn : 1 ≤ n) {α : E} (hα : IsPrimitiveRootOfOrder α n)
    (g : Polynomial F) (b c δ : ℕ) (hδ : 2 ≤ δ) (hcop : Nat.Coprime c n)
    (hroots : ∀ i : ℕ, i < δ - 1 → Polynomial.eval₂ ι (α ^ (b + i * c)) g = 0)
    {x : Fin n → F} (hx : x ∈ cyclicCodeOfGen n g) (hx_ne : x ≠ 0) :
    δ ≤ cyclicWordWeight x := by
  simpa only [add_zero] using
    hartmann_tzeng_cyclic_minWeight_bound ι hn hα g b c 1 δ 0 hδ hcop (Nat.coprime_one_left n)
      (fun i hi j hj => by
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        subst hj0
        simpa only [zero_mul, add_zero] using hroots i hi) hx hx_ne

/-- Generator polynomial `X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1` of the binary `[17, 9, 5]_2`
quadratic-residue cyclic code (defining zero exponents `Z₁₇ = {1, 2, 4, 8, 9, 13, 15, 16}`). -/
@[expose] noncomputable def qr17GenPoly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 8 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + 1

private theorem poly_zmod2_two_eq_zero : (2 : Polynomial (ZMod 2)) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← Polynomial.C_ofNat, h2, map_zero]

private theorem two_eq_zero_of_zmod2_hom {E : Type v} [Ring E] (ι : ZMod 2 →+* E) :
    (2 : E) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc (2 : E) = ι 2 := by rw [map_ofNat]
    _ = 0 := by rw [h2, map_zero]

private theorem zmod2_eval₂_sq {E : Type v} [Field E] (ι : ZMod 2 →+* E) (x : E)
    (p : Polynomial (ZMod 2)) :
    Polynomial.eval₂ ι (x ^ 2) p = (Polynomial.eval₂ ι x p) ^ 2 := by
  have h2E : (2 : E) = 0 := two_eq_zero_of_zmod2_hom ι
  have hadd_sq : ∀ a b : E, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + (2 : E) * (a * b) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2E, zero_mul, add_zero]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, hadd_sq, ih₁, ih₂]
  | monomial k c =>
      rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, mul_pow, ← pow_mul, mul_comm 2 k,
        pow_mul]
      have hc : ∀ u : ZMod 2, u ^ 2 = u := by decide
      rw [← map_pow, hc c]

private theorem coeff_sum_X_pow {F : Type u} [Semiring F] (S : Finset ℕ) (m : ℕ) :
    (∑ k ∈ S, (Polynomial.X : Polynomial F) ^ k).coeff m = if m ∈ S then 1 else 0 := by
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m ∈ S
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · rw [Polynomial.coeff_X_pow, ite_eq_left rfl]
    · intro k _ hne; rw [Polynomial.coeff_X_pow, ite_eq_right hne.symm]
    · intro hnot; exact absurd hm hnot
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.coeff_X_pow, ite_eq_right fun h : m = k => hm (h ▸ hk)]

private theorem monic_and_natDegree_sum_X_pow {F : Type u} [Field F] (S : Finset ℕ) (d : ℕ)
    (hd : d ∈ S) (hle : ∀ k ∈ S, k ≤ d) :
    (∑ k ∈ S, (Polynomial.X : Polynomial F) ^ k).Monic ∧
      (∑ k ∈ S, (Polynomial.X : Polynomial F) ^ k).natDegree = d := by
  have hdeg : (∑ k ∈ S, (Polynomial.X : Polynomial F) ^ k).natDegree = d := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
        rw [coeff_sum_X_pow, ite_eq_right fun h => not_le_of_gt hk (hle k h)]
    · exact Polynomial.le_natDegree_of_ne_zero (by
        rw [coeff_sum_X_pow, ite_eq_left hd]; exact one_ne_zero)
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, coeff_sum_X_pow, ite_eq_left hd],
    hdeg⟩

private theorem exists_cyclicCodeOfGen_word_of_sum_X_pow {F : Type u} [Field F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) {g : Polynomial F} (S : Finset ℕ) (hS_ne : S.Nonempty)
    (hS_lt : ∀ k ∈ S, k < n) (hdvd : g ∣ ∑ k ∈ S, (Polynomial.X : Polynomial F) ^ k) :
    ∃ c ∈ cyclicCodeOfGen n g, c ≠ 0 ∧ cyclicWordWeight c = S.card := by
  set p : Polynomial F := ∑ k ∈ S, Polynomial.X ^ k
  have hp_deg : p = 0 ∨ p.natDegree < n := by
    rcases eq_or_ne p 0 with h0 | hne
    · exact Or.inl h0
    · right
      have hlt : p.degree < n := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro k hk
        rw [coeff_sum_X_pow, ite_eq_right fun h => not_lt_of_ge hk (hS_lt k h)]
      exact (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hlt
  let c : Fin n → F := polyToWordF n p
  have hword : wordToPolyF c = p := wordToPolyF_polyToWordF_eq_self hn hp_deg
  have hci : ∀ i : Fin n, c i = if i.val ∈ S then 1 else 0 := fun i => by
    have h1 := congrArg (fun q => q.coeff i.val) hword
    rw [wordToPolyF_coeff, dite_eq_left i.isLt, coeff_sum_X_pow] at h1
    exact h1
  have hwt : cyclicWordWeight c = S.card := by
    unfold cyclicWordWeight
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      have hne : c i ≠ 0 := (Finset.mem_filter.mp hi).right
      rw [hci i] at hne
      by_contra hnot
      exact hne (ite_eq_right hnot)
    · intro i₁ _ i₂ _ heq; exact Fin.ext heq
    · intro k hk
      refine ⟨⟨k, hS_lt k hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [hci ⟨k, hS_lt k hk⟩, ite_eq_left hk]
      exact one_ne_zero
  have hne : c ≠ 0 := fun h0 => by
    rw [h0] at hwt
    have hzero : cyclicWordWeight (0 : Fin n → F) = 0 := by
      simp only [cyclicWordWeight, Pi.zero_apply, ne_eq, not_true_eq_false,
        Finset.filter_false, Finset.card_empty]
    exact (Finset.card_pos.mpr hS_ne).ne' (hwt.symm.trans hzero)
  exact ⟨c, by rw [mem_cyclicCodeOfGen_iff, hword]; exact hdvd, hne, hwt⟩

private theorem exists_zmod2_root_of_dvd_X_pow_sub_one {p : Polynomial (ZMod 2)} {n : ℕ}
    (hdeg : 1 ≤ p.natDegree) (hdvd : p ∣ Polynomial.X ^ n - 1) :
    ∃ (E : Type) (_ : Field E) (ι : ZMod 2 →+* E) (α : E),
      Polynomial.eval₂ ι α p = 0 ∧ α ^ n = 1 := by
  have hne_top : Ideal.span ({p} : Set (Polynomial (ZMod 2))) ≠ ⊤ := by
    intro htop
    have hd1 : p ∣ 1 := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top)
    have hle := Polynomial.natDegree_le_of_dvd hd1 one_ne_zero
    rw [Polynomial.natDegree_one] at hle
    omega
  obtain ⟨𝔪, h𝔪_max, hle_𝔪⟩ := Ideal.exists_le_maximal _ hne_top
  have : 𝔪.IsMaximal := h𝔪_max
  let E := Polynomial (ZMod 2) ⧸ 𝔪
  let : Field E := Ideal.Quotient.field 𝔪
  let ι : ZMod 2 →+* E := (Ideal.Quotient.mk 𝔪).comp Polynomial.C
  let α : E := Ideal.Quotient.mk 𝔪 Polynomial.X
  have hp_mem : p ∈ 𝔪 := hle_𝔪 (Ideal.subset_span (Set.mem_singleton _))
  have hroot : Polynomial.eval₂ ι α p = 0 := by
    rw [← Polynomial.hom_eval₂ p Polynomial.C (Ideal.Quotient.mk 𝔪) Polynomial.X,
      Polynomial.eval₂_C_X, Ideal.Quotient.eq_zero_iff_mem]
    exact hp_mem
  have hαn : α ^ n = 1 := by
    rcases hdvd with ⟨q, hq⟩
    have h0 : Ideal.Quotient.mk 𝔪 (Polynomial.X ^ n - 1 : Polynomial (ZMod 2)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hq ▸ 𝔪.mul_mem_right q hp_mem)
    rw [map_sub, map_pow, map_one] at h0
    exact sub_eq_zero.mp h0
  exact ⟨E, inferInstance, ι, α, hroot, hαn⟩

private theorem pow_eq_one_of_mul_mod_eq {E : Type v} [Monoid E] {α : E} {n k u r : ℕ}
    (hαn : α ^ n = 1) (hk : α ^ k = 1) (hmod : (k * u) % n = r) :
    α ^ r = 1 := by
  rw [← hmod]
  have h1 : α ^ (k * u) = α ^ ((k * u) % n) := by
    conv_lhs => rw [← Nat.div_add_mod (k * u) n, pow_add, pow_mul, hαn, one_pow, one_mul]
  rw [← h1, pow_mul, hk, one_pow]

private theorem zmod2_eval₂_pow_of_frob {E : Type v} [Field E] (ι : ZMod 2 →+* E)
    {α : E} {n e b r : ℕ} {p : Polynomial (ZMod 2)}
    (hα : IsPrimitiveRootOfOrder α n) (hb : Polynomial.eval₂ ι (α ^ b) p = 0)
    (hmod : (b * 2 ^ r) % n = e % n) :
    Polynomial.eval₂ ι (α ^ e) p = 0 := by
  have hfrob : ∀ t : ℕ, Polynomial.eval₂ ι (α ^ (b * 2 ^ t)) p = 0 := by
    intro t
    induction t with
    | zero => simpa only [pow_zero, mul_one] using hb
    | succ t ih =>
        rw [pow_succ, ← mul_assoc, pow_mul, zmod2_eval₂_sq, ih, zero_pow (by decide)]
  rw [primRoot_pow_mod hα e, ← hmod, ← primRoot_pow_mod hα]
  exact hfrob r

private theorem pred_mul_two_pow_mod {n : ℕ} (hn : 0 < n) {P : ℕ → Bool}
    (hstep : ∀ x : Fin n, P x.val = true → P ((2 * x.val) % n) = true)
    (t x : ℕ) (hx : P (x % n) = true) :
    P ((2 ^ t * x) % n) = true := by
  induction t with
  | zero => simpa only [pow_zero, one_mul] using hx
  | succ t ih =>
      have h1 := hstep ⟨(2 ^ t * x) % n, Nat.mod_lt _ hn⟩ ih
      have hmod : (2 * ((2 ^ t * x) % n)) % n = (2 ^ (t + 1) * x) % n := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ', mul_assoc]
      rwa [hmod] at h1

private theorem mul_add_mul_mod_eq {n k b i c c' : ℕ} (hc : (k * c) % n = c') :
    (k * (b + i * c)) % n = ((k * b) % n + i * c') % n := by
  have h1 : k * (b + i * c) = k * b + i * (k * c) := by ring
  rw [h1]
  have hm1 : k * b ≡ (k * b) % n [MOD n] := (Nat.mod_modEq _ n).symm
  have hm2 : i * (k * c) ≡ i * c' [MOD n] :=
    Nat.ModEq.mul_left i (by rw [Nat.ModEq, ← hc, Nat.mod_mod])
  exact hm1.add hm2

private def inZ17 (x : ℕ) : Bool :=
  Nat.testBit 0x1A316 x

private theorem inZ17_mul2 (x : Fin 17) : inZ17 x.val = true → inZ17 ((2 * x.val) % 17) = true := by
  revert x; decide

private theorem z17_coset_rep (c : Fin 17) :
    c.val ≠ 0 → ∃ r : Fin 8, (2 ^ r.val * c.val) % 17 = 1 ∨ (2 ^ r.val * c.val) % 17 = 3 := by
  revert c; decide

private theorem z17_no_ap4_base :
    ∀ b : Fin 17, ∀ c' ∈ ([1, 3] : List ℕ),
      ∃ i : Fin 4, inZ17 ((b.val + i.val * c') % 17) = false := by
  decide

/-- Exact `[17, 9, 5]_2` theorem and strict Hartmann–Tzeng > coprime BCH separation:
`qr17GenPoly` generates a `[17, 9, 5]_2` binary cyclic code (certified via Hartmann–Tzeng at
`b = 1, c₁ = 1, c₂ = 7, δ = 3, s = 2`), whereas its defining zero coset contains no arithmetic
progression of length `4` for any stride `c` coprime to `17` (all-stride coprime BCH bound
`≤ 4 < 5`). -/
theorem qr17CyclicCode_exact_params_and_bch_gap :
    qr17GenPoly.Monic ∧
      qr17GenPoly ∣ (Polynomial.X ^ 17 - 1) ∧
      Module.finrank (ZMod 2) (cyclicCodeOfGen 17 qr17GenPoly) = 9 ∧
      (∀ c ∈ cyclicCodeOfGen 17 qr17GenPoly, c ≠ 0 → 5 ≤ cyclicWordWeight c) ∧
      (∃ c ∈ cyclicCodeOfGen 17 qr17GenPoly, c ≠ 0 ∧ cyclicWordWeight c = 5) ∧
      ∀ b c : ℕ, Nat.Coprime c 17 →
        ¬ (∀ i ∈ Finset.range 4,
          (b + i * c) % 17 ∈ ({1, 2, 4, 8, 9, 13, 15, 16} : Finset ℕ)) := by
  have h2 := poly_zmod2_two_eq_zero
  have hqr_sum : qr17GenPoly =
      ∑ k ∈ ({8, 5, 4, 3, 0} : Finset ℕ), (Polynomial.X : Polynomial (ZMod 2)) ^ k := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      pow_zero, qr17GenPoly]
    simp only [add_assoc]
  have hmon_deg : qr17GenPoly.Monic ∧ qr17GenPoly.natDegree = 8 :=
    hqr_sum ▸ monic_and_natDegree_sum_X_pow {8, 5, 4, 3, 0} 8 (by decide) (by decide)
  have hdvd : qr17GenPoly ∣ (Polynomial.X ^ 17 - 1) := by
    refine ⟨Polynomial.X ^ 9 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
      Polynomial.X ^ 3 + 1, ?_⟩
    apply sub_eq_zero.mp
    set X := (Polynomial.X : Polynomial (ZMod 2))
    calc X ^ 17 - 1 - qr17GenPoly * (X ^ 9 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + 1)
        = (2 : Polynomial (ZMod 2)) *
            (-(X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + 2 * X ^ 9 + 2 * X ^ 8 +
              X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + 1)) := by
            dsimp only [qr17GenPoly, X]; ring
      _ = 0 := by rw [h2, zero_mul]
  have hfin : Module.finrank (ZMod 2) (cyclicCodeOfGen 17 qr17GenPoly) = 9 := by
    rw [finrank_cyclicCodeOfGen (by decide) qr17GenPoly hmon_deg.left hdvd, hmon_deg.right]
  have hin : ∀ x ∈ ({1, 2, 4, 8, 9, 13, 15, 16} : Finset ℕ), inZ17 x = true := by decide
  have hlb : ∀ c ∈ cyclicCodeOfGen 17 qr17GenPoly, c ≠ 0 → 5 ≤ cyclicWordWeight c := by
    obtain ⟨E, _, ι, α, hroot1, hα17⟩ :=
      exists_zmod2_root_of_dvd_X_pow_sub_one (by rw [hmon_deg.right]; decide) hdvd
    have hα_ne1 : α ≠ 1 := by
      intro h1
      have h0 := hroot1
      rw [h1] at h0
      have hev : Polynomial.eval₂ ι (1 : E) qr17GenPoly = 1 := by
        simp only [qr17GenPoly, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
          one_pow]
        calc (1 : E) + 1 + 1 + 1 + 1 = (2 : E) * 2 + 1 := by ring
          _ = 1 := by rw [two_eq_zero_of_zmod2_hom ι, zero_mul, zero_add]
      exact one_ne_zero (hev.symm.trans h0)
    have hprim : IsPrimitiveRootOfOrder α 17 := by
      refine ⟨hα17, fun k hk1 hk17 hkpow => ?_⟩
      have hinv17 : ∀ r : Fin 17, r.val ≠ 0 → ∃ u : Fin 17, (r.val * u.val) % 17 = 1 := by decide
      obtain ⟨u, hu⟩ := hinv17 ⟨k, hk17⟩ (by dsimp only; omega)
      exact hα_ne1 (by simpa only [pow_one] using pow_eq_one_of_mul_mod_eq hα17 hkpow hu)
    have hz17_frob : ∀ x : Fin 17, inZ17 x.val = true →
        ∃ r : Fin 8, (1 * 2 ^ r.val) % 17 = x.val := by decide
    have hgrid : ∀ i : Fin 2, ∀ j : Fin 3,
        (1 + i.val * 1 + j.val * 7) % 17 ∈ ({1, 2, 4, 8, 9, 13, 15, 16} : Finset ℕ) := by decide
    intro c hc hc_ne
    exact hartmann_tzeng_cyclic_minWeight_bound ι (by decide) hprim qr17GenPoly 1 1 7 3 2
      (by decide) (by decide) (by decide) (fun i hi j hj => by
        obtain ⟨r, hr⟩ := hz17_frob ⟨_, Nat.mod_lt _ (by decide)⟩
          (hin _ (hgrid ⟨i, hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩))
        exact zmod2_eval₂_pow_of_frob ι hprim (by rwa [pow_one]) hr) hc hc_ne
  have hwit : ∃ c ∈ cyclicCodeOfGen 17 qr17GenPoly, c ≠ 0 ∧ cyclicWordWeight c = 5 :=
    exists_cyclicCodeOfGen_word_of_sum_X_pow (by decide) {8, 5, 4, 3, 0} (by decide) (by decide)
      (by rw [← hqr_sum])
  have hgap : ∀ b c : ℕ, Nat.Coprime c 17 →
      ¬ (∀ i ∈ Finset.range 4,
        (b + i * c) % 17 ∈ ({1, 2, 4, 8, 9, 13, 15, 16} : Finset ℕ)) := by
    intro b c hcop hall
    have hc_ne : c % 17 ≠ 0 := fun h0 => by
      have h1 : 17 ∣ Nat.gcd c 17 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 17)
      rw [hcop.gcd_eq_one] at h1
      omega
    obtain ⟨r, hr⟩ := z17_coset_rep ⟨c % 17, Nat.mod_lt c (by decide)⟩ hc_ne
    have hcr : (2 ^ r.val * c) % 17 ∈ ([1, 3] : List ℕ) := by
      have hmod : (2 ^ r.val * (c % 17)) % 17 = (2 ^ r.val * c) % 17 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hmod] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hr
    obtain ⟨i, hi⟩ := z17_no_ap4_base ⟨(2 ^ r.val * b) % 17, Nat.mod_lt _ (by decide)⟩ _ hcr
    have htrue := pred_mul_two_pow_mod (by decide) inZ17_mul2 r.val (b + i.val * c)
      (hin _ (hall i.val (Finset.mem_range.mpr i.isLt)))
    rw [mul_add_mul_mod_eq rfl, hi] at htrue
    exact Bool.noConfusion htrue
  exact ⟨hmon_deg.left, hdvd, hfin, hlb, hwit, hgap⟩

/-- Generator polynomial `X ^ 14 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 5 + X + 1` of the
binary `[21, 7, 8]_2` cyclic code (`Z₂₁ = {1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14, 15, 16, 18}`). -/
@[expose] noncomputable def roos21GenPoly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 14 + Polynomial.X ^ 11 + Polynomial.X ^ 10 + Polynomial.X ^ 9 +
    Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X + 1

private def inZ21 (x : ℕ) : Bool :=
  Nat.testBit 0x5DBDE x

private theorem inZ21_mul2 (x : Fin 21) : inZ21 x.val = true → inZ21 ((2 * x.val) % 21) = true := by
  revert x; decide

private theorem z21_coset_rep (c : Fin 21) :
    Nat.gcd c.val 21 = 1 →
      ∃ r : Fin 6, (2 ^ r.val * c.val) % 21 = 1 ∨ (2 ^ r.val * c.val) % 21 = 20 := by
  revert c; decide

private def checkNoHT21 (r₁ r₂ : ℕ) : Bool :=
  (List.range 21).all fun b =>
    ([1, 2, 4, 5, 8, 10] : List ℕ).all fun c₂ =>
      (List.range r₁).any fun i =>
        (List.range r₂).any fun j =>
          !(inZ21 ((b + i + j * c₂) % 21))

private theorem checkNoHT21_cases :
    checkNoHT21 1 6 = true ∧ checkNoHT21 2 5 = true ∧ checkNoHT21 3 4 = true := by
  decide

private theorem roos21_ht_impossible_of_check {r₁ r₂ b c₂ : ℕ}
    (hchk : checkNoHT21 r₁ r₂ = true) (hb : b < 21)
    (hc₂ : c₂ ∈ ([1, 2, 4, 5, 8, 10] : List ℕ)) :
    ∃ i < r₁, ∃ j < r₂, inZ21 ((b + i + j * c₂) % 21) = false := by
  unfold checkNoHT21 at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk b (List.mem_range.mpr hb)
  rw [List.all_eq_true] at h1
  have h2 := h1 c₂ hc₂
  rw [List.any_eq_true] at h2
  rcases h2 with ⟨i, hi, h3⟩
  rw [List.any_eq_true] at h3
  rcases h3 with ⟨j, hj, h4⟩
  exact ⟨i, List.mem_range.mp hi, j, List.mem_range.mp hj,
    Bool.eq_false_iff.mpr (by simpa using h4)⟩

private theorem roos21_monic_and_dvd :
    roos21GenPoly.Monic ∧ roos21GenPoly.natDegree = 14 ∧
      roos21GenPoly ∣ (Polynomial.X ^ 21 - 1) := by
  have h2 := poly_zmod2_two_eq_zero
  have hsum : roos21GenPoly =
      ∑ k ∈ ({14, 11, 10, 9, 7, 6, 5, 1, 0} : Finset ℕ),
        (Polynomial.X : Polynomial (ZMod 2)) ^ k := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      pow_one, pow_zero, roos21GenPoly]
    simp only [add_assoc]
  have hmon_deg : roos21GenPoly.Monic ∧ roos21GenPoly.natDegree = 14 :=
    hsum ▸ monic_and_natDegree_sum_X_pow {14, 11, 10, 9, 7, 6, 5, 1, 0} 14 (by decide) (by decide)
  have hdvd : roos21GenPoly ∣ (Polynomial.X ^ 21 - 1) := by
    set X := (Polynomial.X : Polynomial (ZMod 2))
    refine ⟨X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1, ?_⟩
    apply sub_eq_zero.mp
    calc X ^ 21 - 1 - roos21GenPoly * (X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)
        = (2 : Polynomial (ZMod 2)) *
            (-(X ^ 18 + X ^ 17 + X ^ 16 + X ^ 15 + 2 * X ^ 14 + 2 * X ^ 13 + 2 * X ^ 12 +
              2 * X ^ 11 + 2 * X ^ 10 + 2 * X ^ 9 + 2 * X ^ 8 + 2 * X ^ 7 +
              X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) := by
            dsimp only [roos21GenPoly, X]; ring
      _ = 0 := by rw [h2, zero_mul]
  exact ⟨hmon_deg.left, hmon_deg.right, hdvd⟩

private theorem z21_gcd_mul_witness :
    ∀ d : Fin 21, 1 ≤ d.val →
      (Nat.gcd d.val 21 = 1 ∨ Nat.gcd d.val 21 = 3 ∨ Nat.gcd d.val 21 = 7) ∧
        ∃ u : Fin 21, (d.val * u.val) % 21 = Nat.gcd d.val 21 := by
  decide

private theorem kRoos_strictMono : StrictMono (![0, 1, 2, 3, 5, 6] : Fin 6 → ℕ) := by
  decide

private theorem roos21_minWeight_lb :
    ∀ c ∈ cyclicCodeOfGen 21 roos21GenPoly, c ≠ 0 → 8 ≤ cyclicWordWeight c := by
  have h2 := poly_zmod2_two_eq_zero
  have hdvd := roos21_monic_and_dvd.right.right
  set X := (Polynomial.X : Polynomial (ZMod 2))
  let M₁ : Polynomial (ZMod 2) := X ^ 6 + X ^ 4 + X ^ 2 + X + 1
  let M₃ : Polynomial (ZMod 2) := X ^ 3 + X ^ 2 + 1
  let M₇ : Polynomial (ZMod 2) := X ^ 2 + X + 1
  let M₉ : Polynomial (ZMod 2) := X ^ 3 + X + 1
  have hfac : roos21GenPoly = M₁ * M₃ * M₇ * M₉ := by
    symm
    apply sub_eq_zero.mp
    calc M₁ * M₃ * M₇ * M₉ - roos21GenPoly
        = (2 : Polynomial (ZMod 2)) *
            (X ^ 13 + 2 * X ^ 12 + 3 * X ^ 11 + 4 * X ^ 10 + 6 * X ^ 9 + 7 * X ^ 8 +
              8 * X ^ 7 + 8 * X ^ 6 + 8 * X ^ 5 + 7 * X ^ 4 + 5 * X ^ 3 + 3 * X ^ 2 + X) := by
            dsimp only [M₁, M₃, M₇, M₉, roos21GenPoly, X]; ring
      _ = 0 := by rw [h2, zero_mul]
  have hM₁_sum : M₁ =
      ∑ k ∈ ({6, 4, 2, 1, 0} : Finset ℕ), (Polynomial.X : Polynomial (ZMod 2)) ^ k := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      pow_one, pow_zero]
    dsimp only [M₁, X]
    simp only [add_assoc]
  have hM₁_deg : M₁.Monic ∧ M₁.natDegree = 6 :=
    hM₁_sum ▸ monic_and_natDegree_sum_X_pow {6, 4, 2, 1, 0} 6 (by decide) (by decide)
  have hdM₁ : M₁ ∣ (Polynomial.X ^ 21 - 1) :=
    dvd_trans (by rw [hfac]; exact ⟨M₃ * M₇ * M₉, by ring⟩) hdvd
  obtain ⟨E, _, ι, α, hM₁_root, hα21⟩ :=
    exists_zmod2_root_of_dvd_X_pow_sub_one (by rw [hM₁_deg.right]; decide) hdM₁
  have h2E : (2 : E) = 0 := two_eq_zero_of_zmod2_hom ι
  have hM₁_eval : α ^ 6 + α ^ 4 + α ^ 2 + α + 1 = 0 := by
    simpa only [M₁, X, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] using hM₁_root
  have h961 : α ^ 9 + α ^ 6 + 1 = 0 := by
    calc α ^ 9 + α ^ 6 + 1
        = (α ^ 6 + α ^ 4 + α ^ 2 + α + 1) * (α ^ 3 + α + 1) -
            (2 : E) * (α ^ 7 + α ^ 5 + α ^ 4 + α ^ 3 + α ^ 2 + α) := by ring
      _ = 0 := by rw [hM₁_eval, h2E, zero_mul, zero_mul, sub_self]
  have hα3_ne : α ^ 3 ≠ 1 := fun h3 => by
    have hα2 : α ^ 2 = 0 := by
      calc α ^ 2 = (α ^ 6 + α ^ 4 + α ^ 2 + α + 1) - (α ^ 3 - 1) * (α ^ 3 + α + 1) -
            (2 : E) * (α + 1) := by ring
        _ = 0 := by rw [hM₁_eval, h3, h2E, sub_self, zero_mul, zero_mul, sub_zero, sub_zero]
    have hα0 : α = 0 := eq_zero_of_pow_eq_zero hα2
    rw [hα0, zero_pow (by decide)] at h3
    exact zero_ne_one h3
  have hα7_ne : α ^ 7 ≠ 1 := fun h7 => by
    have hα_ne0 : α ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by decide)] at h7; exact zero_ne_one h7
    have h41 : α * (α ^ 3 - 1) = 0 := by
      calc α * (α ^ 3 - 1)
          = (α ^ 6 + α ^ 4 + α ^ 2 + α + 1) - (α ^ 9 + α ^ 6 + 1) +
              α ^ 2 * (α ^ 7 - 1) - (2 : E) * α := by ring
        _ = 0 := by rw [hM₁_eval, h961, h7, h2E, sub_self, sub_self, mul_zero, zero_mul,
            add_zero, sub_zero]
    exact hα3_ne (sub_eq_zero.mp ((mul_eq_zero.mp h41).resolve_left hα_ne0))
  have hprim : IsPrimitiveRootOfOrder α 21 := by
    refine ⟨hα21, fun k hk1 hk21 hkpow => ?_⟩
    obtain ⟨hgcd_cases, ⟨u, hu⟩⟩ := z21_gcd_mul_witness ⟨k, hk21⟩ hk1
    have hpow_gcd : α ^ Nat.gcd k 21 = 1 := pow_eq_one_of_mul_mod_eq hα21 hkpow hu
    rcases hgcd_cases with hg1 | hg3 | hg7
    · rw [hg1, pow_one] at hpow_gcd; exact hα3_ne (by rw [hpow_gcd, one_pow])
    · exact hα3_ne (hg3 ▸ hpow_gcd)
    · exact hα7_ne (hg7 ▸ hpow_gcd)
  have hM₃_root : Polynomial.eval₂ ι (α ^ 3) M₃ = 0 := by
    simpa only [M₃, X, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
      ← pow_mul] using h961
  have hM₇_root : Polynomial.eval₂ ι (α ^ 7) M₇ = 0 := by
    simp only [M₇, X, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one, ← pow_mul]
    have hprod : (α ^ 7 - 1) * (α ^ 14 + α ^ 7 + 1) = 0 := by
      calc (α ^ 7 - 1) * (α ^ 14 + α ^ 7 + 1) = α ^ 21 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hα21
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hα7_ne)
  have hM₉_root : Polynomial.eval₂ ι (α ^ 9) M₉ = 0 := by
    have h27 : α ^ 27 = α ^ 6 := by rw [primRoot_pow_mod hprim 27, primRoot_pow_mod hprim 6]
    simpa only [M₉, X, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one, ← pow_mul, h27, add_comm (α ^ 6)] using h961
  have hroot_base : ∀ e ∈ ({1, 3, 7, 9} : Finset ℕ),
      Polynomial.eval₂ ι (α ^ e) roos21GenPoly = 0 := fun e he => by
    rw [hfac]
    simp only [Polynomial.eval₂_mul, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl | rfl
    · rw [pow_one, hM₁_root, zero_mul, zero_mul, zero_mul]
    · rw [hM₃_root, mul_zero, zero_mul, zero_mul]
    · rw [hM₇_root, mul_zero, zero_mul]
    · rw [hM₉_root, mul_zero]
  have hz21_frob : ∀ x : Fin 21, inZ21 x.val = true →
      ∃ b ∈ ({1, 3, 7, 9} : Finset ℕ), ∃ r : Fin 6, (b * 2 ^ r.val) % 21 = x.val := by
    decide
  have hgrid : ∀ i : Fin 2, ∀ j : Fin 6,
      inZ21 ((3 + i.val * 1 + (![0, 1, 2, 3, 5, 6] : Fin 6 → ℕ) j * 4) % 21) = true := by
    decide
  intro c hc hc_ne
  exact roos_cyclic_minWeight_bound ι (by decide) hprim roos21GenPoly 3 1 4 3 5
    (by decide) (by decide) (by decide) ![0, 1, 2, 3, 5, 6] kRoos_strictMono rfl (by decide)
    (fun i hi j => by
      obtain ⟨b, hb, r, hr⟩ := hz21_frob ⟨_, Nat.mod_lt _ (by decide)⟩ (hgrid ⟨i, hi⟩ j)
      exact zmod2_eval₂_pow_of_frob ι hprim (hroot_base b hb) hr) hc hc_ne

private theorem roos21_weight8_witness :
    ∃ c ∈ cyclicCodeOfGen 21 roos21GenPoly, c ≠ 0 ∧ cyclicWordWeight c = 8 := by
  have h2 := poly_zmod2_two_eq_zero
  set X := (Polynomial.X : Polynomial (ZMod 2))
  let S : Finset ℕ := {15, 14, 12, 9, 8, 5, 2, 0}
  have hp8_sum : (∑ k ∈ S, X ^ k) =
      X ^ 15 + X ^ 14 + X ^ 12 + X ^ 9 + X ^ 8 + X ^ 5 + X ^ 2 + 1 := by
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, pow_zero]
    simp only [add_assoc]
  have hp8_dvd : roos21GenPoly ∣ ∑ k ∈ S, X ^ k := by
    refine ⟨X + 1, ?_⟩
    rw [hp8_sum, mul_comm]
    apply sub_eq_zero.mp
    calc X ^ 15 + X ^ 14 + X ^ 12 + X ^ 9 + X ^ 8 + X ^ 5 + X ^ 2 + 1 -
            (X + 1) * roos21GenPoly
        = (2 : Polynomial (ZMod 2)) * (-(X ^ 11 + X ^ 10 + X ^ 7 + X ^ 6 + X)) := by
            dsimp only [roos21GenPoly, X]; ring
      _ = 0 := by rw [h2, zero_mul]
  exact exists_cyclicCodeOfGen_word_of_sum_X_pow (by decide) S (by decide) (by decide) hp8_dvd

private theorem reflect_mod21_stride {b d r c i : ℕ} (hi : i < r) (hc : c < 21) :
    ((b + (r - 1) * c) % 21 + i * (21 - c) + d) % 21 = (b + (r - 1 - i) * c + d) % 21 := by
  have h1 : (r - 1) * c = (r - 1 - i) * c + i * c := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h2 : i * c + i * (21 - c) = 21 * i := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' (le_of_lt hc), Nat.mul_comm]
  rw [Nat.add_assoc, Nat.mod_add_mod, ← Nat.add_assoc,
    show b + (r - 1) * c + i * (21 - c) + d = (b + (r - 1 - i) * c + d) + 21 * i by omega,
    Nat.add_mul_mod_self_left]

private theorem roos21_ht_gap :
    ∀ b c₁ c₂ δ s : ℕ, 2 ≤ δ → 7 ≤ δ + s →
      Nat.Coprime c₁ 21 → Nat.Coprime c₂ 21 →
      ¬ (∀ i ∈ Finset.range (δ - 1), ∀ j ∈ Finset.range (s + 1),
        (b + i * c₁ + j * c₂) % 21 ∈
          ({1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14, 15, 16, 18} : Finset ℕ)) := by
  intro b c₁ c₂ δ s hδ hge hc₁ hc₂ hall
  have hin : ∀ x ∈ ({1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14, 15, 16, 18} : Finset ℕ),
      inZ21 x = true := by decide
  set a₁ := min (δ - 1) 6; set a₂ := 7 - a₁
  have ha : 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ a₁ + a₂ = 7 ∧ a₁ ≤ δ - 1 ∧ a₂ ≤ s + 1 := by
    clear hall hin hc₁ hc₂; omega
  have hsym : ∃ r₁ r₂ d₁ d₂ : ℕ, 1 ≤ r₁ ∧ r₁ ≤ r₂ ∧ r₁ + r₂ = 7 ∧
      Nat.Coprime d₁ 21 ∧ Nat.Coprime d₂ 21 ∧
      ∀ i < r₁, ∀ j < r₂, inZ21 ((b + i * d₁ + j * d₂) % 21) = true := by
    by_cases hle : a₁ ≤ a₂
    · exact ⟨a₁, a₂, c₁, c₂, ha.1, hle, ha.2.2.1, hc₁, hc₂, fun i hi j hj =>
        hin _ (hall i (Finset.mem_range.mpr (lt_of_lt_of_le hi ha.2.2.2.1))
          j (Finset.mem_range.mpr (lt_of_lt_of_le hj ha.2.2.2.2)))⟩
    · refine ⟨a₂, a₁, c₂, c₁, ha.2.1, Nat.le_of_not_le hle,
        (Nat.add_comm a₂ a₁).trans ha.2.2.1, hc₂, hc₁, fun i hi j hj => ?_⟩
      rw [Nat.add_right_comm]
      exact hin _ (hall j (Finset.mem_range.mpr (lt_of_lt_of_le hj ha.2.2.2.1))
        i (Finset.mem_range.mpr (lt_of_lt_of_le hi ha.2.2.2.2)))
  obtain ⟨r₁, r₂, d₁, d₂, hr₁, hrle, hrsum, hd₁, hd₂, hgrid0⟩ := hsym
  obtain ⟨r, hr⟩ := z21_coset_rep ⟨d₁ % 21, Nat.mod_lt d₁ (by decide)⟩
    (by rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hd₁.gcd_eq_one)
  have hd₁' : (2 ^ r.val * d₁) % 21 = 1 ∨ (2 ^ r.val * d₁) % 21 = 20 := by
    rwa [show (2 ^ r.val * (d₁ % 21)) % 21 = (2 ^ r.val * d₁) % 21 by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]] at hr
  set b₁ := (2 ^ r.val * b) % 21; set d₁' := (2 ^ r.val * d₁) % 21
  set d₂' := (2 ^ r.val * d₂) % 21
  have hgrid1 : ∀ i < r₁, ∀ j < r₂, inZ21 ((b₁ + i * d₁' + j * d₂') % 21) = true :=
    fun i hi j hj => by
      have htrue := pred_mul_two_pow_mod (by decide) inZ21_mul2 r.val
        (b + i * d₁ + j * d₂) (hgrid0 i hi j hj)
      rwa [mul_add_mul_mod_eq (c' := d₂') rfl, mul_add_mul_mod_eq (c' := d₁') rfl,
        Nat.mod_add_mod] at htrue
  have hgrid2 : ∃ b₂ < 21, ∀ i < r₁, ∀ j < r₂, inZ21 ((b₂ + i + j * d₂') % 21) = true := by
    rcases hd₁' with h1 | h20
    · exact ⟨b₁, Nat.mod_lt _ (by decide), fun i hi j hj => by
        simpa only [h1, mul_one] using hgrid1 i hi j hj⟩
    · refine ⟨(b₁ + (r₁ - 1) * 20) % 21, Nat.mod_lt _ (by decide), fun i hi j hj => ?_⟩
      rw [← Nat.mul_one i, show (1 : ℕ) = 21 - 20 from rfl, reflect_mod21_stride hi (by decide)]
      simpa only [h20] using hgrid1 (r₁ - 1 - i)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hr₁ Nat.zero_lt_one)) j hj
  obtain ⟨b₂, hb₂, hgrid2⟩ := hgrid2
  have hd₂'_cop : Nat.gcd d₂' 21 = 1 := by
    have hprod := (Nat.Coprime.pow_left r.val (by decide : Nat.Coprime 2 21)).mul_left hd₂
    dsimp only [d₂']; rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hprod.gcd_eq_one
  have hcop_mem : ∀ u : Fin 21, Nat.gcd u.val 21 = 1 →
      (if u.val ≤ 10 then u.val else 21 - u.val) ∈ ([1, 2, 4, 5, 8, 10] : List ℕ) := by decide
  have hgrid3 : ∃ b₃ < 21, ∃ d₂'' ∈ ([1, 2, 4, 5, 8, 10] : List ℕ),
      ∀ i < r₁, ∀ j < r₂, inZ21 ((b₃ + i + j * d₂'') % 21) = true := by
    have hd₂'_lt : d₂' < 21 := Nat.mod_lt _ (by decide)
    have hcm := hcop_mem ⟨d₂', hd₂'_lt⟩ hd₂'_cop
    by_cases hle10 : d₂' ≤ 10
    · rw [ite_eq_left hle10] at hcm; exact ⟨b₂, hb₂, d₂', hcm, hgrid2⟩
    · rw [ite_eq_right hle10] at hcm
      refine ⟨(b₂ + (r₂ - 1) * d₂') % 21, Nat.mod_lt _ (by decide), 21 - d₂', hcm,
        fun i hi j hj => ?_⟩
      rw [Nat.add_right_comm _ i, reflect_mod21_stride (d := i) hj hd₂'_lt, Nat.add_right_comm]
      exact hgrid2 i hi (r₂ - 1 - j)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (le_trans hr₁ hrle) Nat.zero_lt_one))
  obtain ⟨b₃, hb₃, d₂'', hd₂'', hgrid3⟩ := hgrid3
  have hchk : checkNoHT21 r₁ r₂ = true := by
    obtain ⟨h16, h25, h34⟩ := checkNoHT21_cases
    have hcases : (r₁ = 1 ∧ r₂ = 6) ∨ (r₁ = 2 ∧ r₂ = 5) ∨ (r₁ = 3 ∧ r₂ = 4) := by
      clear hall hin ha hd₁ hd₂ hgrid0 hgrid1 hgrid2 hgrid3 hcop_mem; omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h16
    · exact h25
    · exact h34
  obtain ⟨i, hi, j, hj, hfalse⟩ := roos21_ht_impossible_of_check hchk hb₃ hd₂''
  rw [hgrid3 i hi j hj] at hfalse
  exact Bool.noConfusion hfalse

/-- Exact `[21, 7, 8]_2` theorem and strict Roos > coprime Hartmann–Tzeng gap: `roos21GenPoly`
generates a `[21, 7, 8]_2` binary cyclic code (certified via Roos at `b = 3, c₁ = 1, c₂ = 4,
δ = 3, s = 5, k = ![0, 1, 2, 3, 5, 6]` and achieved by `(X + 1) * roos21GenPoly`), whereas on
`Z₂₁` no coprime-stride Hartmann–Tzeng rectangle attains `δ + s ≥ 7` (`Roos = 8 > 6 ≥`
all-stride coprime Hartmann–Tzeng). -/
theorem roos21CyclicCode_exact_params_and_ht_gap :
    roos21GenPoly.Monic ∧
      roos21GenPoly ∣ (Polynomial.X ^ 21 - 1) ∧
      Module.finrank (ZMod 2) (cyclicCodeOfGen 21 roos21GenPoly) = 7 ∧
      (∀ c ∈ cyclicCodeOfGen 21 roos21GenPoly, c ≠ 0 → 8 ≤ cyclicWordWeight c) ∧
      (∃ c ∈ cyclicCodeOfGen 21 roos21GenPoly, c ≠ 0 ∧ cyclicWordWeight c = 8) ∧
      ∀ b c₁ c₂ δ s : ℕ, 2 ≤ δ → 7 ≤ δ + s →
        Nat.Coprime c₁ 21 → Nat.Coprime c₂ 21 →
        ¬ (∀ i ∈ Finset.range (δ - 1), ∀ j ∈ Finset.range (s + 1),
          (b + i * c₁ + j * c₂) % 21 ∈
            ({1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14, 15, 16, 18} : Finset ℕ)) := by
  obtain ⟨hmon, hdeg, hdvd⟩ := roos21_monic_and_dvd
  have hfin : Module.finrank (ZMod 2) (cyclicCodeOfGen 21 roos21GenPoly) = 7 := by
    rw [finrank_cyclicCodeOfGen (by decide) roos21GenPoly hmon hdvd, hdeg]
  exact ⟨hmon, hdvd, hfin, roos21_minWeight_lb, roos21_weight8_witness, roos21_ht_gap⟩

/-! ### 4. Key equation, Sugiyama truncated Euclidean solver, and computable BM–Forney decoder -/

/-- `c : Fin n → F` satisfies the `2 * t` consecutive BCH/Reed–Solomon parity checks at nonzero
distinct error locators `loc : Fin n → F` starting at exponent `b`. -/
@[expose] def IsAlternantBCHWord {F : Type u} [Field F] {n : ℕ}
    (loc : Fin n → F) (b t : ℕ) (c : Fin n → F) : Prop :=
  ∀ j : Fin (2 * t), ∑ i : Fin n, c i * loc i ^ (b + j.val) = 0

/-- Syndrome polynomial `S(X) = ∑_{j < 2t} (∑_i r_i * loc_i ^ (b + j)) * X ^ j`. -/
@[expose] noncomputable def bchSyndromePoly {F : Type u} [Field F] {n : ℕ}
    (loc : Fin n → F) (b t : ℕ) (r : Fin n → F) : Polynomial F :=
  ∑ j ∈ Finset.range (2 * t),
    Polynomial.monomial j (∑ i : Fin n, r i * loc i ^ (b + j))

/-- Error-locator polynomial `Λ(X) = ∏_{i : e i ≠ 0} (1 - loc i * X)`. -/
@[expose] noncomputable def bchErrorLocator {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (e : Fin n → F) : Polynomial F :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n => e i ≠ 0), (1 - Polynomial.C (loc i) * Polynomial.X)

/-- Error-evaluator polynomial
`Ω(X) = ∑_{i : e i ≠ 0} e i * loc i ^ b * ∏_{k ≠ i} (1 - loc k * X)`. -/
@[expose] noncomputable def bchErrorEvaluator {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (b : ℕ) (e : Fin n → F) : Polynomial F :=
  let E := Finset.univ.filter fun i : Fin n => e i ≠ 0
  ∑ i ∈ E, Polynomial.C (e i * loc i ^ b) *
    ∏ k ∈ E.erase i, (1 - Polynomial.C (loc k) * Polynomial.X)

private theorem eval_sum_erase_linear_factors {F : Type u} [Field F] {n : ℕ}
    {loc : Fin n → F} (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (E : Finset (Fin n))
    (f : Fin n → Polynomial F) {i : Fin n} (hi : i ∈ E) :
    (∑ j ∈ E, f j * ∏ k ∈ E.erase j, (1 - Polynomial.C (loc k) * Polynomial.X)).eval (loc i)⁻¹ =
      (f i).eval (loc i)⁻¹ * ∏ k ∈ E.erase i, (1 - loc k * (loc i)⁻¹) := by
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i]
  · rw [Polynomial.eval_mul, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  · intro j _ hji
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hzero : (∏ k ∈ E.erase j,
        (1 - Polynomial.C (loc k) * Polynomial.X).eval (loc i)⁻¹) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, hi⟩) ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_inv_cancel₀ (hloc_ne i), sub_self]
    rw [hzero, mul_zero]
  · intro hnot
    exact absurd hi hnot

/-- **Key equation and Forney's formal-derivative formula (1965):** over any field `F` (including
`CharP F 2`), for distinct nonzero locators `loc`, codeword `c`, and error `e` of weight `≤ t`,
`(Λ, Ω)` is coprime with `Λ(0) = 1`, `deg Λ = wt(e) ≤ t`, `deg Ω < wt(e)`, solves
`Λ * S ≡ Ω (mod X ^ (2 * t))`, identifies error positions via `Λ(loc i⁻¹) = 0 ↔ e i ≠ 0`, and
recovers every nonzero `e i` via `-loc i * (loc i ^ b)⁻¹ * Ω(loc i⁻¹) * (Λ'(loc i⁻¹))⁻¹`. -/
theorem bch_key_equation_and_forney_formula {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) :
    let Λ := bchErrorLocator loc e
    let Ω := bchErrorEvaluator loc b e
    Λ.coeff 0 = 1 ∧
      Λ.natDegree = cyclicWordWeight e ∧
      (Ω = 0 ∨ Ω.natDegree < cyclicWordWeight e) ∧
      IsCoprime Λ Ω ∧
      Polynomial.X ^ (2 * t) ∣ (Λ * bchSyndromePoly loc b t (c + e) - Ω) ∧
      (∀ i : Fin n, Λ.eval (loc i)⁻¹ = 0 ↔ e i ≠ 0) ∧
      ∀ i : Fin n, e i ≠ 0 →
        Λ.derivative.eval (loc i)⁻¹ ≠ 0 ∧
          e i = -loc i * (loc i ^ b)⁻¹ * Ω.eval (loc i)⁻¹ *
            (Λ.derivative.eval (loc i)⁻¹)⁻¹ := by
  have _ := he
  set E : Finset (Fin n) := Finset.univ.filter fun i : Fin n => e i ≠ 0
  set Λ : Polynomial F := bchErrorLocator loc e
  set Ω : Polynomial F := bchErrorEvaluator loc b e
  have hfac_deg : ∀ i : Fin n,
      (1 - Polynomial.C (loc i) * Polynomial.X).natDegree = 1 ∧
        (1 - Polynomial.C (loc i) * Polynomial.X) ≠ 0 := by
    intro i
    have hdeg1 : (1 - Polynomial.C (loc i) * Polynomial.X).natDegree = 1 := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : 1 ≠ k), mul_zero, sub_zero]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          ite_eq_right (by decide : 1 ≠ 0), ite_eq_left rfl, mul_one, zero_sub]
        exact neg_ne_zero.mpr (hloc_ne i)
    have hne : 1 - Polynomial.C (loc i) * Polynomial.X ≠ 0 := fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hdeg1
      exact one_ne_zero hdeg1.symm
    exact ⟨hdeg1, hne⟩
  have hΛ_coeff0 : Λ.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    unfold Λ bchErrorLocator
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, sub_zero]
  have hΛ_deg : Λ.natDegree = cyclicWordWeight e := by
    unfold Λ bchErrorLocator cyclicWordWeight
    rw [Polynomial.natDegree_prod E _ fun i _ => (hfac_deg i).right]
    have hsum : (∑ i ∈ E, (1 - Polynomial.C (loc i) * Polynomial.X).natDegree) = ∑ _i ∈ E, 1 :=
      Finset.sum_congr rfl fun i _ => (hfac_deg i).left
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]
  have hΩ_deg : Ω = 0 ∨ Ω.natDegree < cyclicWordWeight e := by
    rcases E.eq_empty_or_nonempty with hE0 | hEne
    · left
      unfold Ω bchErrorEvaluator
      change (∑ i ∈ E, _) = 0
      rw [hE0, Finset.sum_empty]
    · right
      have hcard_pos : 0 < E.card := Finset.card_pos.mpr hEne
      have hterm_le : ∀ i ∈ E,
          (Polynomial.C (e i * loc i ^ b) *
            ∏ k ∈ E.erase i, (1 - Polynomial.C (loc k) * Polynomial.X)).natDegree ≤
            E.card - 1 := by
        intro i hi
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_prod (E.erase i) _ fun k _ => (hfac_deg k).right]
        have hsum : (∑ k ∈ E.erase i, (1 - Polynomial.C (loc k) * Polynomial.X).natDegree) =
            ∑ _k ∈ E.erase i, 1 :=
          Finset.sum_congr rfl fun k _ => (hfac_deg k).left
        rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hi]
      have hle := Polynomial.natDegree_sum_le_of_forall_le E
        (fun i => Polynomial.C (e i * loc i ^ b) *
          ∏ k ∈ E.erase i, (1 - Polynomial.C (loc k) * Polynomial.X)) hterm_le
      change Ω.natDegree ≤ E.card - 1 at hle
      change Ω.natDegree < E.card
      omega
  have hprod_ne : ∀ i ∈ E,
      (∏ k ∈ E.erase i, (1 - loc k * (loc i)⁻¹)) ≠ 0 := by
    intro i _
    refine Finset.prod_ne_zero_iff.mpr fun k hk h0 => (Finset.mem_erase.mp hk).left ?_
    exact hloc_inj ((mul_inv_eq_one₀ (hloc_ne i)).mp (sub_eq_zero.mp h0).symm)
  have hΩ_eval : ∀ i ∈ E,
      Ω.eval (loc i)⁻¹ = e i * loc i ^ b * ∏ k ∈ E.erase i, (1 - loc k * (loc i)⁻¹) := by
    intro i hi
    have h := eval_sum_erase_linear_factors hloc_ne E (fun j => Polynomial.C (e j * loc j ^ b)) hi
    rwa [Polynomial.eval_C] at h
  have hcop : IsCoprime Λ Ω := by
    unfold Λ bchErrorLocator
    refine IsCoprime.prod_left fun i hi => ?_
    have hev_ne : Ω.eval (loc i)⁻¹ ≠ 0 := by
      rw [hΩ_eval i hi]
      have hei : e i ≠ 0 := (Finset.mem_filter.mp hi).right
      exact mul_ne_zero (mul_ne_zero hei (pow_ne_zero b (hloc_ne i))) (hprod_ne i hi)
    set q := Ω /ₘ (Polynomial.X - Polynomial.C (loc i)⁻¹)
    set c₀ := (Ω.eval (loc i)⁻¹)⁻¹
    have hdm := Polynomial.modByMonic_add_div Ω (Polynomial.X - Polynomial.C (loc i)⁻¹)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdm
    have hlin : Polynomial.X - Polynomial.C (loc i)⁻¹ =
        Polynomial.C (-(loc i)⁻¹) * (1 - Polynomial.C (loc i) * Polynomial.X) := by
      calc Polynomial.X - Polynomial.C (loc i)⁻¹
          = -(Polynomial.C (loc i)⁻¹ * (1 - Polynomial.C (loc i) * Polynomial.X)) := by
              rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hloc_ne i), map_one,
                one_mul]
              ring
        _ = Polynomial.C (-(loc i)⁻¹) * (1 - Polynomial.C (loc i) * Polynomial.X) := by
              rw [map_neg]; ring
    refine ⟨-(Polynomial.C c₀ * Polynomial.C (-(loc i)⁻¹) * q), Polynomial.C c₀, ?_⟩
    have h1 : Polynomial.C (Ω.eval (loc i)⁻¹) = Ω - (Polynomial.X - Polynomial.C (loc i)⁻¹) * q :=
      eq_sub_of_add_eq hdm
    calc -(Polynomial.C c₀ * Polynomial.C (-(loc i)⁻¹) * q) *
            (1 - Polynomial.C (loc i) * Polynomial.X) + Polynomial.C c₀ * Ω
        = Polynomial.C c₀ *
            (Ω - (Polynomial.C (-(loc i)⁻¹) * (1 - Polynomial.C (loc i) * Polynomial.X)) * q) := by
            ring
      _ = Polynomial.C c₀ * Polynomial.C (Ω.eval (loc i)⁻¹) := by rw [← hlin, ← h1]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hev_ne, map_one]
  have hkey : Polynomial.X ^ (2 * t) ∣ (Λ * bchSyndromePoly loc b t (c + e) - Ω) := by
    have hS_eq : bchSyndromePoly loc b t (c + e) =
        ∑ i ∈ E, Polynomial.C (e i * loc i ^ b) *
          ∑ j ∈ Finset.range (2 * t), (Polynomial.C (loc i) * Polynomial.X) ^ j := by
      unfold bchSyndromePoly
      have hsyn : ∀ j ∈ Finset.range (2 * t),
          (∑ i : Fin n, (c + e) i * loc i ^ (b + j)) = ∑ i ∈ E, e i * loc i ^ (b + j) := by
        intro j hj
        have hcj : (∑ i : Fin n, c i * loc i ^ (b + j)) = 0 :=
          hc ⟨j, Finset.mem_range.mp hj⟩
        have hsplit : (∑ i : Fin n, (c + e) i * loc i ^ (b + j)) =
            (∑ i : Fin n, c i * loc i ^ (b + j)) + ∑ i : Fin n, e i * loc i ^ (b + j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Pi.add_apply, add_mul]
        rw [hsplit, hcj, zero_add]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
        have he0 : e i = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [he0, zero_mul]
      calc (∑ j ∈ Finset.range (2 * t),
              Polynomial.monomial j (∑ i : Fin n, (c + e) i * loc i ^ (b + j)))
          = ∑ j ∈ Finset.range (2 * t),
              Polynomial.monomial j (∑ i ∈ E, e i * loc i ^ (b + j)) := by
            refine Finset.sum_congr rfl fun j hj => by rw [hsyn j hj]
        _ = ∑ j ∈ Finset.range (2 * t),
              ∑ i ∈ E, Polynomial.monomial j (e i * loc i ^ (b + j)) := by
            refine Finset.sum_congr rfl fun j _ => map_sum (Polynomial.monomial j) _ _
        _ = ∑ i ∈ E, ∑ j ∈ Finset.range (2 * t),
              Polynomial.monomial j (e i * loc i ^ (b + j)) := Finset.sum_comm
        _ = ∑ i ∈ E, Polynomial.C (e i * loc i ^ b) *
              ∑ j ∈ Finset.range (2 * t), (Polynomial.C (loc i) * Polynomial.X) ^ j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
              mul_assoc, ← pow_add]
    rw [hS_eq]
    have hdiff :
        Λ * (∑ i ∈ E, Polynomial.C (e i * loc i ^ b) *
            ∑ j ∈ Finset.range (2 * t), (Polynomial.C (loc i) * Polynomial.X) ^ j) - Ω =
          ∑ i ∈ E, Polynomial.C (e i * loc i ^ b) *
            (∏ k ∈ E.erase i, (1 - Polynomial.C (loc k) * Polynomial.X)) *
            ((1 - Polynomial.C (loc i) * Polynomial.X) *
              (∑ j ∈ Finset.range (2 * t), (Polynomial.C (loc i) * Polynomial.X) ^ j) - 1) := by
      unfold Ω bchErrorEvaluator
      change Λ * _ - (∑ i ∈ E, _) = _
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hΛ_split : Λ = (1 - Polynomial.C (loc i) * Polynomial.X) *
          ∏ k ∈ E.erase i, (1 - Polynomial.C (loc k) * Polynomial.X) := by
        unfold Λ bchErrorLocator
        exact (Finset.mul_prod_erase E (fun k => 1 - Polynomial.C (loc k) * Polynomial.X) hi).symm
      rw [hΛ_split]
      ring
    rw [hdiff]
    refine Finset.dvd_sum fun i _ => ?_
    have hgeom :
        (1 - Polynomial.C (loc i) * Polynomial.X) *
          (∑ j ∈ Finset.range (2 * t), (Polynomial.C (loc i) * Polynomial.X) ^ j) - 1 =
        -(Polynomial.C (loc i) * Polynomial.X) ^ (2 * t) := by
      have h1 : (1 - Polynomial.C (loc i) * Polynomial.X) *
          (∑ j ∈ Finset.range (2 * t), (Polynomial.C (loc i) * Polynomial.X) ^ j) =
          1 - (Polynomial.C (loc i) * Polynomial.X) ^ (2 * t) := by
        calc (1 - Polynomial.C (loc i) * Polynomial.X) *
              (∑ j ∈ Finset.range (2 * t), (Polynomial.C (loc i) * Polynomial.X) ^ j)
            = -((∑ j ∈ Finset.range (2 * t), (Polynomial.C (loc i) * Polynomial.X) ^ j) *
                (Polynomial.C (loc i) * Polynomial.X - 1)) := by ring
          _ = -((Polynomial.C (loc i) * Polynomial.X) ^ (2 * t) - 1) := by rw [geom_sum_mul]
          _ = 1 - (Polynomial.C (loc i) * Polynomial.X) ^ (2 * t) := by ring
      rw [h1]
      ring
    rw [hgeom, mul_pow]
    refine dvd_mul_of_dvd_right ?_ _
    exact dvd_neg.mpr (dvd_mul_left (Polynomial.X ^ (2 * t)) _)
  have hroots_iff : ∀ i : Fin n, Λ.eval (loc i)⁻¹ = 0 ↔ e i ≠ 0 := by
    intro i
    unfold Λ bchErrorLocator
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨k, hk, h0⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at h0
      have hki : k = i := hloc_inj ((mul_inv_eq_one₀ (hloc_ne i)).mp (sub_eq_zero.mp h0).symm)
      rw [hki] at hk
      exact (Finset.mem_filter.mp hk).right
    · intro hei
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩, ?_⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_inv_cancel₀ (hloc_ne i), sub_self]
  have hforney : ∀ i : Fin n, e i ≠ 0 →
      Λ.derivative.eval (loc i)⁻¹ ≠ 0 ∧
        e i = -loc i * (loc i ^ b)⁻¹ * Ω.eval (loc i)⁻¹ *
          (Λ.derivative.eval (loc i)⁻¹)⁻¹ := by
    intro i hei
    have hi : i ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩
    have hderiv_eval :
        Λ.derivative.eval (loc i)⁻¹ = -loc i * ∏ k ∈ E.erase i, (1 - loc k * (loc i)⁻¹) := by
      have hderiv_eq : Λ.derivative =
          ∑ j ∈ E, (1 - Polynomial.C (loc j) * Polynomial.X).derivative *
            ∏ k ∈ E.erase j, (1 - Polynomial.C (loc k) * Polynomial.X) := by
        unfold Λ bchErrorLocator
        rw [Polynomial.derivative_prod_finset]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hderiv_eq, eval_sum_erase_linear_factors hloc_ne E _ hi]
      have hd : (1 - Polynomial.C (loc i) * Polynomial.X).derivative = -Polynomial.C (loc i) := by
        simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, Polynomial.derivative_X, mul_one, zero_add, zero_sub]
      rw [hd, Polynomial.eval_neg, Polynomial.eval_C]
    have hd_ne : Λ.derivative.eval (loc i)⁻¹ ≠ 0 := by
      rw [hderiv_eval]
      exact mul_ne_zero (neg_ne_zero.mpr (hloc_ne i)) (hprod_ne i hi)
    refine ⟨hd_ne, ?_⟩
    rw [hΩ_eval i hi, hderiv_eval]
    set P : F := ∏ k ∈ E.erase i, (1 - loc k * (loc i)⁻¹)
    have hli : loc i ≠ 0 := hloc_ne i
    have hlb : loc i ^ b ≠ 0 := pow_ne_zero b hli
    have hpr : P ≠ 0 := hprod_ne i hi
    calc e i = e i * (loc i * (loc i)⁻¹) * ((loc i ^ b)⁻¹ * loc i ^ b) * (P * P⁻¹) := by
            rw [mul_inv_cancel₀ hli, inv_mul_cancel₀ hlb, mul_inv_cancel₀ hpr, mul_one, mul_one,
              mul_one]
      _ = -loc i * (loc i ^ b)⁻¹ * (e i * loc i ^ b * P) * -((loc i)⁻¹ * P⁻¹) := by ring
      _ = -loc i * (loc i ^ b)⁻¹ * (e i * loc i ^ b * P) * (-loc i * P)⁻¹ := by
            rw [mul_inv, inv_neg, ← neg_mul]
  exact ⟨hΛ_coeff0, hΛ_deg, hΩ_deg, hcop, hkey, hroots_iff, hforney⟩

private theorem poly_eq_zero_of_X_pow_dvd_of_deg_lt {F : Type u} [Field F] {k : ℕ}
    {p : Polynomial F} (hdvd : Polynomial.X ^ k ∣ p) (hlt : p = 0 ∨ p.natDegree < k) :
    p = 0 := by
  rcases hlt with rfl | hdeg
  · rfl
  · by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [Polynomial.natDegree_X_pow] at hle
    omega

private theorem key_eq_cross_mul_eq {F : Type u} [Field F] {t : ℕ}
    {S Λ Ω lam omg : Polynomial F}
    (hΛ_deg : Λ.natDegree ≤ t) (hΩ_deg : Ω = 0 ∨ Ω.natDegree < t)
    (hΛ_key : Polynomial.X ^ (2 * t) ∣ (Λ * S - Ω))
    (hlam_deg : lam.natDegree ≤ t) (homg_deg : omg = 0 ∨ omg.natDegree < t)
    (hlam_key : Polynomial.X ^ (2 * t) ∣ (lam * S - omg)) :
    Λ * omg = lam * Ω := by
  have hcross_dvd : Polynomial.X ^ (2 * t) ∣ (Λ * omg - lam * Ω) := by
    have hcomb : Λ * omg - lam * Ω = lam * (Λ * S - Ω) - Λ * (lam * S - omg) := by ring
    rw [hcomb]
    exact dvd_sub (dvd_mul_of_dvd_right hΛ_key lam) (dvd_mul_of_dvd_right hlam_key Λ)
  have hmul_lt : ∀ p q : Polynomial F, p.natDegree ≤ t → (q = 0 ∨ q.natDegree < t) →
      p * q = 0 ∨ (p * q).natDegree < 2 * t := by
    intro p q hp hq
    rcases hq with rfl | hlt
    · exact Or.inl (mul_zero p)
    · rcases eq_or_ne p 0 with rfl | hp_ne
      · exact Or.inl (zero_mul q)
      · rcases eq_or_ne q 0 with rfl | hq_ne
        · exact Or.inl (mul_zero p)
        · right
          rw [Polynomial.natDegree_mul hp_ne hq_ne]
          omega
  have hcross_deg : Λ * omg - lam * Ω = 0 ∨ (Λ * omg - lam * Ω).natDegree < 2 * t := by
    rcases eq_or_ne (Λ * omg - lam * Ω) 0 with h0 | hne
    · exact Or.inl h0
    · right
      have h1 := hmul_lt Λ omg hΛ_deg homg_deg
      have h2 := hmul_lt lam Ω hlam_deg hΩ_deg
      have hsub_le := Polynomial.natDegree_sub_le (Λ * omg) (lam * Ω)
      rcases h1 with h10 | h1lt <;> rcases h2 with h20 | h2lt
      · exfalso; apply hne; rw [h10, h20, sub_self]
      · rw [h10, zero_sub, Polynomial.natDegree_neg]; exact h2lt
      · rw [h20, sub_zero]; exact h1lt
      · exact lt_of_le_of_lt hsub_le (max_lt h1lt h2lt)
  exact sub_eq_zero.mp (poly_eq_zero_of_X_pow_dvd_of_deg_lt hcross_dvd hcross_deg)

private theorem poly_eq_C_mul_of_mul_natDegree_zero {F : Type u} [Field F]
    {Λ v q : Polynomial F} (hΛ0 : Λ.coeff 0 = 1) (hq_deg : q.natDegree = 0)
    (hv : v = Λ * q) (hv_ne : v ≠ 0) :
    v.coeff 0 ≠ 0 ∧ q = Polynomial.C (v.coeff 0) ∧ v = Polynomial.C (v.coeff 0) * Λ := by
  have hq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hq0_eq : q.coeff 0 = v.coeff 0 := by
    have hc0 := congrArg (fun p : Polynomial F => p.coeff 0) hv
    rw [Polynomial.mul_coeff_zero, hΛ0, one_mul] at hc0
    exact hc0.symm
  have hq_eq : q = Polynomial.C (v.coeff 0) := hq0_eq ▸ hq_C
  have hv_eq : v = Polynomial.C (v.coeff 0) * Λ := by
    calc v = Λ * q := hv
      _ = Polynomial.C (v.coeff 0) * Λ := by rw [hq_eq, mul_comm]
  have hv0_ne : v.coeff 0 ≠ 0 := fun h0 => by
    rw [h0, map_zero, zero_mul] at hv_eq
    exact hv_ne hv_eq
  exact ⟨hv0_ne, hq_eq, hv_eq⟩

private theorem C_inv_mul_C_mul {F : Type u} [Field F] {c : F} (hc : c ≠ 0) (p : Polynomial F) :
    Polynomial.C c⁻¹ * (Polynomial.C c * p) = p := by
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

private theorem sum_range_monomial_eq_zero_or_natDegree_lt {F : Type u} [Semiring F]
    (N : ℕ) (f : ℕ → F) :
    (∑ j ∈ Finset.range N, Polynomial.monomial j (f j)) = 0 ∨
      (∑ j ∈ Finset.range N, Polynomial.monomial j (f j)).natDegree < N := by
  set p : Polynomial F := ∑ j ∈ Finset.range N, Polynomial.monomial j (f j)
  rcases eq_or_ne p 0 with h0 | hne
  · exact Or.inl h0
  · right
    have hlt : p.degree < N := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      rw [coeff_sum_range_monomial, ite_eq_right (Nat.not_lt_of_ge hk)]
    exact (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hlt

private theorem bch_key_eq_cross_and_dvd {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) {lam omg : Polynomial F}
    (hlam_deg : lam.natDegree ≤ t) (homg_deg : omg = 0 ∨ omg.natDegree < t)
    (hkey : Polynomial.X ^ (2 * t) ∣ (lam * bchSyndromePoly loc b t (c + e) - omg)) :
    let Λ := bchErrorLocator loc e
    let Ω := bchErrorEvaluator loc b e
    Λ ≠ 0 ∧ Λ.coeff 0 = 1 ∧
      Polynomial.X ^ (2 * t) ∣ (Λ * bchSyndromePoly loc b t (c + e) - Ω) ∧
      Λ * omg = lam * Ω ∧ Λ ∣ lam := by
  set Λ := bchErrorLocator loc e
  set Ω := bchErrorEvaluator loc b e
  set S := bchSyndromePoly loc b t (c + e)
  have hkey_all := bch_key_equation_and_forney_formula loc hloc_ne hloc_inj b t hc he
  change Λ.coeff 0 = 1 ∧ Λ.natDegree = cyclicWordWeight e ∧
    (Ω = 0 ∨ Ω.natDegree < cyclicWordWeight e) ∧
    IsCoprime Λ Ω ∧ Polynomial.X ^ (2 * t) ∣ (Λ * S - Ω) ∧ _ ∧ _ at hkey_all
  obtain ⟨hΛ0, hΛdeg, hΩdeg, hΛΩcop, hΛkey, _, _⟩ := hkey_all
  have hΛ_ne : Λ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hΛ0
    exact zero_ne_one hΛ0
  have hcross : Λ * omg = lam * Ω :=
    key_eq_cross_mul_eq (by omega) (hΩdeg.imp_right fun h => lt_of_lt_of_le h he) hΛkey
      hlam_deg homg_deg hkey
  exact ⟨hΛ_ne, hΛ0, hΛkey, hcross, hΛΩcop.dvd_of_dvd_mul_right ⟨omg, hcross.symm⟩⟩

/-- **Key-equation uniqueness up to nonzero scalar:** every coprime solution `(lam, omg)` of
`lam * S ≡ omg (mod X ^ (2 * t))` with `lam ≠ 0`, `deg lam ≤ t`, and `omg = 0 ∨ deg omg < t` is a
nonzero scalar multiple of `(bchErrorLocator loc e, bchErrorEvaluator loc b e)`. -/
theorem bch_key_equation_unique_up_to_unit {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) (lam omg : Polynomial F) (hlam_ne : lam ≠ 0)
    (hlam_deg : lam.natDegree ≤ t) (homg_deg : omg = 0 ∨ omg.natDegree < t)
    (hcop : IsCoprime lam omg)
    (hkey : Polynomial.X ^ (2 * t) ∣ (lam * bchSyndromePoly loc b t (c + e) - omg)) :
    lam.coeff 0 ≠ 0 ∧
      lam = Polynomial.C (lam.coeff 0) * bchErrorLocator loc e ∧
      omg = Polynomial.C (lam.coeff 0) * bchErrorEvaluator loc b e := by
  set Λ := bchErrorLocator loc e
  set Ω := bchErrorEvaluator loc b e
  obtain ⟨hΛ_ne, hΛ0, _, hcross, hΛ_dvd_lam⟩ :=
    bch_key_eq_cross_and_dvd loc hloc_ne hloc_inj b t hc he hlam_deg homg_deg hkey
  have hlam_dvd_Λ : lam ∣ Λ := hcop.dvd_of_dvd_mul_right ⟨Ω, hcross⟩
  rcases hΛ_dvd_lam with ⟨q, hq⟩
  rcases hlam_dvd_Λ with ⟨q', hq'⟩
  have hqq' : q * q' = 1 := by
    have hmul : Λ * (q * q') = Λ * 1 := by
      calc Λ * (q * q') = (Λ * q) * q' := by ring
        _ = lam * q' := by rw [← hq]
        _ = Λ := hq'.symm
        _ = Λ * 1 := (mul_one Λ).symm
    exact mul_left_cancel₀ hΛ_ne hmul
  have hq_deg : q.natDegree = 0 := by
    have hq_ne : q ≠ 0 := fun h0 => by rw [h0, zero_mul] at hqq'; exact zero_ne_one hqq'
    have hq'_ne : q' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hqq'; exact zero_ne_one hqq'
    have hsum := Polynomial.natDegree_mul hq_ne hq'_ne
    rw [hqq', Polynomial.natDegree_one] at hsum
    omega
  obtain ⟨hlam0_ne, _, hlam_eq⟩ :=
    poly_eq_C_mul_of_mul_natDegree_zero hΛ0 hq_deg hq hlam_ne
  have homg_eq : omg = Polynomial.C (lam.coeff 0) * Ω := by
    have hmul : Λ * omg = Λ * (Polynomial.C (lam.coeff 0) * Ω) := by
      calc Λ * omg = lam * Ω := hcross
        _ = (Polynomial.C (lam.coeff 0) * Λ) * Ω := congrArg (· * Ω) hlam_eq
        _ = Λ * (Polynomial.C (lam.coeff 0) * Ω) := by ring
    exact mul_left_cancel₀ hΛ_ne hmul
  exact ⟨hlam0_ne, hlam_eq, homg_eq⟩

/-- Inner loop of Sugiyama's truncated extended Euclidean algorithm on `Polynomial F` (`1 ≤ t`),
halting at the first remainder `rCur` of degree `< t`. -/
@[expose] noncomputable def sugiyamaLoop {F : Type u} [Field F] [DecidableEq F] {t : ℕ}
    (ht : 1 ≤ t) (rPrev rCur vPrev vCur : Polynomial F) : Polynomial F × Polynomial F :=
  if _h : rCur ≠ 0 ∧ t ≤ rCur.natDegree then
    let q := rPrev / rCur
    sugiyamaLoop ht rCur (rPrev % rCur) vCur (vPrev - q * vCur)
  else
    (Polynomial.C (vCur.coeff 0)⁻¹ * vCur, Polynomial.C (vCur.coeff 0)⁻¹ * rCur)
termination_by rCur.natDegree
decreasing_by
  exact Polynomial.natDegree_mod_lt rPrev
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans ht _h.right)))

/-- **Sugiyama–Kasahara–Hirasawa–Namekawa (1975) key-equation solver:** runs truncated extended
Euclidean division on `(X ^ (2 * t), S(X))` to recover `(Λ, Ω)`. -/
@[expose] noncomputable def sugiyamaKeySolve {F : Type u} [Field F] [DecidableEq F]
    (t : ℕ) (S : Polynomial F) : Polynomial F × Polynomial F :=
  if ht : 1 ≤ t then sugiyamaLoop ht (Polynomial.X ^ (2 * t)) S 0 1 else (1, 0)

private structure SugInv {F : Type u} [Field F] (t : ℕ)
    (S rPrev rCur vPrev vCur : Polynomial F) : Prop where
  exists_u : ∃ uPrev uCur : Polynomial F,
    uPrev * Polynomial.X ^ (2 * t) + vPrev * S = rPrev ∧
    uCur * Polynomial.X ^ (2 * t) + vCur * S = rCur ∧
    (uPrev * vCur - uCur * vPrev = 1 ∨ uPrev * vCur - uCur * vPrev = -1)
  rPrev_ne : rPrev ≠ 0
  rPrev_deg : t ≤ rPrev.natDegree
  vCur_ne : vCur ≠ 0
  deg_sum : vCur.natDegree + rPrev.natDegree = 2 * t
  vPrev_lt : vPrev = 0 ∨ vPrev.natDegree < vCur.natDegree
  rCur_lt : rCur = 0 ∨ rCur.natDegree < rPrev.natDegree

private theorem sugiyamaLoop_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) (ht : 1 ≤ t) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) :
    ∀ (d : ℕ) (rPrev rCur vPrev vCur : Polynomial F), rCur.natDegree ≤ d →
      SugInv t (bchSyndromePoly loc b t (c + e)) rPrev rCur vPrev vCur →
      sugiyamaLoop ht rPrev rCur vPrev vCur =
        (bchErrorLocator loc e, bchErrorEvaluator loc b e) := by
  set S := bchSyndromePoly loc b t (c + e)
  set Λ := bchErrorLocator loc e
  set Ω := bchErrorEvaluator loc b e
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro rPrev rCur vPrev vCur hd hinv
    rw [sugiyamaLoop]
    by_cases hcond : rCur ≠ 0 ∧ t ≤ rCur.natDegree
    · rw [dite_eq_left hcond]
      set q := rPrev / rCur
      set rNext := rPrev % rCur
      set vNext := vPrev - q * vCur
      have hrCur_pos : rCur.natDegree ≠ 0 := by omega
      have hmod_lt : rNext.natDegree < rCur.natDegree :=
        Polynomial.natDegree_mod_lt rPrev hrCur_pos
      have hdiv_add : rCur * q + rNext = rPrev := by
        simpa only [q, rNext] using EuclideanDomain.div_add_mod rPrev rCur
      have hrCur_lt_rPrev : rCur.natDegree < rPrev.natDegree := by
        rcases hinv.rCur_lt with h0 | hlt
        · exact absurd h0 hcond.left
        · exact hlt
      have hq_ne : q ≠ 0 := fun hq0 => by
        rw [hq0, mul_zero, zero_add] at hdiv_add
        rw [hdiv_add] at hmod_lt
        omega
      have hq_deg : q.natDegree = rPrev.natDegree - rCur.natDegree := by
        have hdeg_eq : (rCur * q + rNext).natDegree = (rCur * q).natDegree := by
          apply Polynomial.natDegree_add_eq_left_of_natDegree_lt
          rw [Polynomial.natDegree_mul hcond.left hq_ne]
          omega
        rw [hdiv_add, Polynomial.natDegree_mul hcond.left hq_ne] at hdeg_eq
        omega
      have hqv_ne : q * vCur ≠ 0 := mul_ne_zero hq_ne hinv.vCur_ne
      have hqv_deg : (q * vCur).natDegree = q.natDegree + vCur.natDegree :=
        Polynomial.natDegree_mul hq_ne hinv.vCur_ne
      have hvPrev_lt_qv : vPrev = 0 ∨ vPrev.natDegree < (q * vCur).natDegree := by
        rcases hinv.vPrev_lt with h0 | hlt
        · exact Or.inl h0
        · right; omega
      have hvNext_deg_ne : vNext ≠ 0 ∧ vNext.natDegree = (q * vCur).natDegree := by
        rcases hvPrev_lt_qv with h0 | hlt
        · have hv : vNext = -(q * vCur) := by simp only [vNext, h0, zero_sub]
          rw [hv, Polynomial.natDegree_neg]
          exact ⟨neg_ne_zero.mpr hqv_ne, rfl⟩
        · have hdeg : vNext.natDegree = (q * vCur).natDegree := by
            have hsub : vNext = vPrev + -(q * vCur) := sub_eq_add_neg _ _
            rw [hsub, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
            · exact Polynomial.natDegree_neg _
            · rw [Polynomial.natDegree_neg]; exact hlt
          have hne : vNext ≠ 0 := fun h0 => by
            rw [h0, Polynomial.natDegree_zero] at hdeg
            omega
          exact ⟨hne, hdeg⟩
      have hinv_next : SugInv t S rCur rNext vCur vNext := by
        obtain ⟨uPrev, uCur, huPrev, huCur, hdet⟩ := hinv.exists_u
        refine {
          exists_u := ⟨uCur, uPrev - q * uCur, huCur, ?_, ?_⟩
          rPrev_ne := hcond.left
          rPrev_deg := hcond.right
          vCur_ne := hvNext_deg_ne.left
          deg_sum := by rw [hvNext_deg_ne.right, hqv_deg, hq_deg]; have := hinv.deg_sum; omega
          vPrev_lt := Or.inr (by rw [hvNext_deg_ne.right, hqv_deg, hq_deg]; omega)
          rCur_lt := Or.inr hmod_lt
        }
        · calc (uPrev - q * uCur) * Polynomial.X ^ (2 * t) + vNext * S
              = (uPrev * Polynomial.X ^ (2 * t) + vPrev * S) -
                  q * (uCur * Polynomial.X ^ (2 * t) + vCur * S) := by dsimp only [vNext]; ring
            _ = rPrev - q * rCur := by rw [huPrev, huCur]
            _ = rNext := by rw [← hdiv_add]; ring
        · have hflip : uCur * vNext - (uPrev - q * uCur) * vCur =
              -(uPrev * vCur - uCur * vPrev) := by
            dsimp only [vNext]; ring
          rw [hflip]
          rcases hdet with h1 | hm1
          · exact Or.inr (by rw [h1])
          · exact Or.inl (by rw [hm1, neg_neg])
      exact ih rNext.natDegree (lt_of_lt_of_le hmod_lt hd) rCur rNext vCur vNext (le_refl _)
        hinv_next
    · rw [dite_eq_right hcond]
      obtain ⟨uPrev, uCur, _, huCur, hdet⟩ := hinv.exists_u
      have hrCur_lt : rCur = 0 ∨ rCur.natDegree < t := by
        by_cases h0 : rCur = 0
        · exact Or.inl h0
        · exact Or.inr (Nat.lt_of_not_ge fun hge => hcond ⟨h0, hge⟩)
      have hvCur_le : vCur.natDegree ≤ t := by
        have := hinv.rPrev_deg
        have := hinv.deg_sum
        omega
      have hvCur_key : Polynomial.X ^ (2 * t) ∣ (vCur * S - rCur) := by
        refine ⟨-uCur, ?_⟩
        calc vCur * S - rCur = vCur * S - (uCur * Polynomial.X ^ (2 * t) + vCur * S) := by
              rw [huCur]
          _ = Polynomial.X ^ (2 * t) * (-uCur) := by ring
      obtain ⟨hΛ_ne, hΛ0, hΛkey, hcross, q, hq_v⟩ :=
        bch_key_eq_cross_and_dvd loc hloc_ne hloc_inj b t hc he hvCur_le hrCur_lt hvCur_key
      have hq_r : rCur = Ω * q := by
        have hmul : Λ * rCur = Λ * (Ω * q) := by
          rw [hcross, hq_v]; ring
        exact mul_left_cancel₀ hΛ_ne hmul
      have hq_u : q ∣ uCur := by
        rcases hΛkey with ⟨w, hw⟩
        have hX_ne : (Polynomial.X : Polynomial F) ^ (2 * t) ≠ 0 :=
          pow_ne_zero (2 * t) Polynomial.X_ne_zero
        have hmul : uCur * Polynomial.X ^ (2 * t) = (-w * q) * Polynomial.X ^ (2 * t) := by
          calc uCur * Polynomial.X ^ (2 * t) = rCur - vCur * S := eq_sub_of_add_eq huCur
            _ = Ω * q - (Λ * q) * S := by rw [hq_r, hq_v]
            _ = -(Λ * S - Ω) * q := by ring
            _ = -(Polynomial.X ^ (2 * t) * w) * q := by rw [hw]
            _ = (-w * q) * Polynomial.X ^ (2 * t) := by ring
        exact ⟨-w, by rw [mul_right_cancel₀ hX_ne hmul]; ring⟩
      have hq_unit : q ∣ 1 := by
        have hq_v' : q ∣ vCur := ⟨Λ, by rw [hq_v, mul_comm]⟩
        have hdvd_pm : q ∣ (uPrev * vCur - uCur * vPrev) :=
          dvd_sub (dvd_mul_of_dvd_right hq_v' uPrev) (dvd_mul_of_dvd_left hq_u vPrev)
        rcases hdet with h1 | hm1
        · rwa [h1] at hdvd_pm
        · rw [hm1] at hdvd_pm
          exact dvd_neg.mp hdvd_pm
      have hq_deg : q.natDegree = 0 := by
        have hle := Polynomial.natDegree_le_of_dvd hq_unit one_ne_zero
        rw [Polynomial.natDegree_one] at hle
        omega
      obtain ⟨hv0_ne, hq_eq, hv_eq⟩ :=
        poly_eq_C_mul_of_mul_natDegree_zero hΛ0 hq_deg hq_v hinv.vCur_ne
      have hr_eq : rCur = Polynomial.C (vCur.coeff 0) * Ω := by rw [hq_r, hq_eq, mul_comm]
      refine Prod.ext ?_ ?_
      · dsimp only
        conv_lhs => arg 2; rw [hv_eq]
        exact C_inv_mul_C_mul hv0_ne Λ
      · dsimp only
        conv_lhs => arg 2; rw [hr_eq]
        exact C_inv_mul_C_mul hv0_ne Ω

/-- **Sugiyama correctness theorem (1975):** for every received word `c + e` with `wt(e) ≤ t`,
`sugiyamaKeySolve` returns the exact pair `(bchErrorLocator loc e, bchErrorEvaluator loc b e)`. -/
theorem sugiyamaKeySolve_eq_locator_evaluator {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) :
    sugiyamaKeySolve t (bchSyndromePoly loc b t (c + e)) =
      (bchErrorLocator loc e, bchErrorEvaluator loc b e) := by
  unfold sugiyamaKeySolve
  by_cases ht : 1 ≤ t
  · rw [dite_eq_left ht]
    set S := bchSyndromePoly loc b t (c + e)
    have hS_lt : S = 0 ∨ S.natDegree < 2 * t :=
      sum_range_monomial_eq_zero_or_natDegree_lt (2 * t) _
    have hinit : SugInv t S (Polynomial.X ^ (2 * t)) S 0 1 := {
      exists_u := ⟨1, 0, by ring, by ring, Or.inl (by ring)⟩
      rPrev_ne := pow_ne_zero (2 * t) Polynomial.X_ne_zero
      rPrev_deg := by rw [Polynomial.natDegree_X_pow]; omega
      vCur_ne := one_ne_zero
      deg_sum := by rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow, zero_add]
      vPrev_lt := Or.inl rfl
      rCur_lt := by rw [Polynomial.natDegree_X_pow]; exact hS_lt
    }
    exact sugiyamaLoop_spec loc hloc_ne hloc_inj b t ht hc he S.natDegree _ _ _ _ (le_refl _) hinit
  · rw [dite_eq_right ht]
    have hE0 : (Finset.univ.filter fun i : Fin n => e i ≠ 0) = ∅ :=
      Finset.card_eq_zero.mp (by unfold cyclicWordWeight at he; omega)
    refine Prod.ext ?_ ?_
    · unfold bchErrorLocator; rw [hE0, Finset.prod_empty]
    · unfold bchErrorEvaluator; dsimp only; rw [hE0, Finset.sum_empty]

/-- **Fully computable Berlekamp–Massey–Chien–Forney decoder:** synthesizes `Λ` from the `2 * t`
syndromes via `berlekampMasseyLFSR`, computes `Ω = Λ * S mod X ^ L` and the formal derivative `Λ'`
directly on coefficients, locates all roots via Chien evaluation at `(loc i)⁻¹`, and subtracts
Forney's error magnitudes over any `[Field F] [DecidableEq F]`. -/
@[expose] def bmForneyDecode {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (b t : ℕ) (r : Fin n → F) : Fin n → F :=
  let synArr : Array F := Array.ofFn (n := 2 * t) fun j => ∑ i : Fin n, r i * loc i ^ (b + j.val)
  let syn : ℕ → F := fun j => if h : j < synArr.size then synArr[j] else 0
  let R := berlekampMasseyLFSR syn (2 * t)
  let omgArr : Array F := Array.ofFn (n := R.len) fun k =>
    ∑ j ∈ Finset.range (k.val + 1), R.conn j * syn (k.val - j)
  let omg : ℕ → F := fun k => if h : k < omgArr.size then omgArr[k] else 0
  fun i =>
    let xinv := (loc i)⁻¹
    let lamVal := ∑ j ∈ Finset.range (R.len + 1), R.conn j * xinv ^ j
    if lamVal = 0 then
      let omgVal := ∑ k ∈ Finset.range R.len, omg k * xinv ^ k
      let dlamVal := ∑ k ∈ Finset.range R.len, ((k + 1 : ℕ) : F) * R.conn (k + 1) * xinv ^ k
      r i - (-loc i * (loc i ^ b)⁻¹ * omgVal * dlamVal⁻¹)
    else
      r i

/-- **Unconditional all-field Berlekamp–Massey–Chien–Forney unique-decoding theorem (1965/1969):**
over every field `F` (including characteristic `2`) and every starting exponent `b : ℕ`,
`bmForneyDecode` recovers every codeword `c` corrupted by any error vector `e` of Hamming weight
`≤ t`. -/
theorem bmForneyDecode_eq_of_weight_le {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) :
    bmForneyDecode loc b t (c + e) = c := by
  set synArr : Array F :=
    Array.ofFn (n := 2 * t) fun j => ∑ i : Fin n, (c + e) i * loc i ^ (b + j.val)
  set syn : ℕ → F := fun j => if h : j < synArr.size then synArr[j] else 0
  have hsyn_lt : ∀ j : ℕ, j < 2 * t → syn j = ∑ i : Fin n, (c + e) i * loc i ^ (b + j) := by
    intro j hj
    have hj_lt : j < synArr.size := by
      rw [Array.size_ofFn]
      exact hj
    dsimp only [syn]
    rw [dite_eq_left hj_lt]
    dsimp only [synArr]
    rw [Array.getElem_ofFn]
  set S : Polynomial F := bchSyndromePoly loc b t (c + e)
  set Λ : Polynomial F := bchErrorLocator loc e
  set Ω : Polynomial F := bchErrorEvaluator loc b e
  set R : LFSRConfig F := berlekampMasseyLFSR syn (2 * t)
  have hkey_all := bch_key_equation_and_forney_formula loc hloc_ne hloc_inj b t hc he
  change Λ.coeff 0 = 1 ∧ Λ.natDegree = cyclicWordWeight e ∧
    (Ω = 0 ∨ Ω.natDegree < cyclicWordWeight e) ∧
    IsCoprime Λ Ω ∧ Polynomial.X ^ (2 * t) ∣ (Λ * S - Ω) ∧
    (∀ i : Fin n, Λ.eval (loc i)⁻¹ = 0 ↔ e i ≠ 0) ∧
    (∀ i : Fin n, e i ≠ 0 → Λ.derivative.eval (loc i)⁻¹ ≠ 0 ∧
      e i = -loc i * (loc i ^ b)⁻¹ * Ω.eval (loc i)⁻¹ * (Λ.derivative.eval (loc i)⁻¹)⁻¹) at hkey_all
  obtain ⟨hΛ0, hΛdeg, hΩdeg, _, hΛkey, hΛroots, hForney⟩ := hkey_all
  have hS_coeff : ∀ j : ℕ, S.coeff j = if j < 2 * t then syn j else 0 := fun j => by
    unfold S bchSyndromePoly
    rw [coeff_sum_range_monomial]
    by_cases hj : j < 2 * t
    · rw [ite_eq_left hj, ite_eq_left hj, hsyn_lt j hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
  let Rtrue : LFSRConfig F :=
    { len := cyclicWordWeight e
      conn := fun j => Λ.coeff j
      conn_zero := hΛ0
      conn_eq_zero_of_gt := fun j hj =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (hΛdeg.symm ▸ hj) }
  have hRtrue_gen : GeneratesSeqPrefix Rtrue syn (2 * t) := by
    intro m hm_ge hm_lt
    have hcoeff_mul : (Λ * S).coeff m = lfsrDiscrepancy Rtrue syn m := by
      rw [poly_coeff_mul_eq_sum_range]
      unfold lfsrDiscrepancy
      dsimp only [Rtrue]
      symm
      have hsub :
          (∑ j ∈ Finset.range (cyclicWordWeight e + 1), Λ.coeff j * syn (m - j)) =
            ∑ j ∈ Finset.range (m + 1), Λ.coeff j * syn (m - j) := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm_ge)) fun j _ hnot => ?_
        have hgt : Λ.natDegree < j := by rw [Finset.mem_range] at hnot; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      rw [hsub]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hS_coeff (m - j), ite_eq_left (by omega)]
    have hkey_m : (Λ * S - Ω).coeff m = 0 := Polynomial.X_pow_dvd_iff.mp hΛkey m hm_lt
    rw [Polynomial.coeff_sub, hcoeff_mul] at hkey_m
    have hΩ_m : Ω.coeff m = 0 := by
      rcases hΩdeg with h0 | hlt
      · rw [h0, Polynomial.coeff_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hm_ge)
    rw [hΩ_m, sub_zero] at hkey_m
    exact hkey_m
  have hopt := berlekampMasseyLFSR_generates_and_minimal syn (2 * t)
  have hR_le : R.len ≤ cyclicWordWeight e := hopt.right.right Rtrue hRtrue_gen
  let lamR : Polynomial F := ∑ j ∈ Finset.range (R.len + 1), Polynomial.monomial j (R.conn j)
  let omgFun : ℕ → F := fun k => ∑ j ∈ Finset.range (k + 1), R.conn j * syn (k - j)
  let omgR : Polynomial F := ∑ k ∈ Finset.range R.len, Polynomial.monomial k (omgFun k)
  have hlamR_coeff : ∀ j : ℕ, lamR.coeff j = R.conn j := fun j => by
    rw [coeff_sum_range_monomial]
    by_cases hj : j < R.len + 1
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, R.conn_eq_zero_of_gt j (by omega)]
  have homgR_coeff : ∀ k : ℕ, omgR.coeff k = if k < R.len then omgFun k else 0 :=
    coeff_sum_range_monomial R.len omgFun
  have hlamR_key : Polynomial.X ^ (2 * t) ∣ (lamR * S - omgR) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro m hm
    rw [Polynomial.coeff_sub, poly_coeff_mul_eq_sum_range, homgR_coeff]
    have hmul_eq : (∑ j ∈ Finset.range (m + 1), lamR.coeff j * S.coeff (m - j)) =
        ∑ j ∈ Finset.range (m + 1), R.conn j * syn (m - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hlamR_coeff j, hS_coeff (m - j), ite_eq_left (by omega)]
    rw [hmul_eq]
    by_cases hmlt : m < R.len
    · rw [ite_eq_left hmlt]; dsimp only [omgFun]; exact sub_self _
    · rw [ite_eq_right hmlt, sub_zero]
      have hm_ge : R.len ≤ m := Nat.le_of_not_lt hmlt
      rw [← lfsrDiscrepancy_eq_sum_of_le R syn m m hm_ge]
      exact hopt.right.left m hm_ge hm
  have hlamR_ne : lamR ≠ 0 := fun h0 => by
    have := hlamR_coeff 0
    rw [h0, Polynomial.coeff_zero, R.conn_zero] at this
    exact zero_ne_one this
  have hlamR_deg : lamR.natDegree ≤ R.len := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hlamR_coeff j, R.conn_eq_zero_of_gt j hj]
  have homgR_deg : omgR = 0 ∨ omgR.natDegree < R.len :=
    sum_range_monomial_eq_zero_or_natDegree_lt R.len omgFun
  obtain ⟨hΛ_ne, _, _, hcross, hΛ_dvd_lamR⟩ :=
    bch_key_eq_cross_and_dvd loc hloc_ne hloc_inj b t hc he (by omega)
      (homgR_deg.imp_right fun h => lt_of_lt_of_le h (le_trans hR_le he)) hlamR_key
  have hwt_le_R : cyclicWordWeight e ≤ R.len := by
    have hle := Polynomial.natDegree_le_of_dvd hΛ_dvd_lamR hlamR_ne
    rw [hΛdeg] at hle
    omega
  have hR_len_eq : R.len = cyclicWordWeight e := le_antisymm hR_le hwt_le_R
  have hconn_eq : ∀ j : ℕ, R.conn j = Λ.coeff j := by
    have h2R : 2 * (berlekampMasseyLFSR syn (2 * t)).len ≤ 2 * t := by
      have hlen_def : (berlekampMasseyLFSR syn (2 * t)).len = R.len := rfl
      omega
    have huniq := (berlekampMasseyLFSR_unique_iff syn (2 * t)).mpr h2R
    intro j
    exact (huniq Rtrue hR_len_eq.symm hRtrue_gen j).symm
  have hlamR_eq : lamR = Λ := by
    ext j
    rw [hlamR_coeff j, hconn_eq j]
  have homgR_eq : omgR = Ω := by
    rw [hlamR_eq] at hcross
    exact mul_left_cancel₀ hΛ_ne hcross
  set omgArr : Array F := Array.ofFn (n := R.len) fun k =>
    ∑ j ∈ Finset.range (k.val + 1), R.conn j * syn (k.val - j)
  ext i
  unfold bmForneyDecode
  dsimp only
  change (if (∑ j ∈ Finset.range (R.len + 1), R.conn j * (loc i)⁻¹ ^ j) = 0 then
    (c + e) i - (-loc i * (loc i ^ b)⁻¹ *
      (∑ k ∈ Finset.range R.len,
        (if h : k < omgArr.size then omgArr[k] else 0) * (loc i)⁻¹ ^ k) *
      (∑ k ∈ Finset.range R.len, ((k + 1 : ℕ) : F) * R.conn (k + 1) * (loc i)⁻¹ ^ k)⁻¹)
    else (c + e) i) = c i
  have hlamVal : (∑ j ∈ Finset.range (R.len + 1), R.conn j * (loc i)⁻¹ ^ j) = Λ.eval (loc i)⁻¹ := by
    rw [← hlamR_eq]
    dsimp only [lamR]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => Polynomial.eval_monomial.symm
  have homgVal :
      (∑ k ∈ Finset.range R.len,
        (if h : k < omgArr.size then omgArr[k] else 0) * (loc i)⁻¹ ^ k) = Ω.eval (loc i)⁻¹ := by
    rw [← homgR_eq]
    dsimp only [omgR]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < omgArr.size := by
      rw [Array.size_ofFn]
      exact Finset.mem_range.mp hk
    rw [dite_eq_left hk_lt]
    dsimp only [omgArr]
    rw [Array.getElem_ofFn]
    exact Polynomial.eval_monomial.symm
  have hdlamVal :
      (∑ k ∈ Finset.range R.len, ((k + 1 : ℕ) : F) * R.conn (k + 1) * (loc i)⁻¹ ^ k) =
        Λ.derivative.eval (loc i)⁻¹ := by
    rw [← hlamR_eq]
    dsimp only [lamR]
    rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum, Finset.sum_range_succ']
    simp only [Polynomial.monomial_zero_left, Polynomial.derivative_C, Polynomial.eval_zero,
      add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.derivative_monomial, Polynomial.eval_monomial, Nat.add_sub_cancel]
    ring
  rw [hlamVal, homgVal, hdlamVal]
  by_cases hei : e i = 0
  · have hne0 : Λ.eval (loc i)⁻¹ ≠ 0 := fun h0 => (hΛroots i).mp h0 hei
    rw [ite_eq_right hne0, Pi.add_apply, hei, add_zero]
  · have h0 : Λ.eval (loc i)⁻¹ = 0 := (hΛroots i).mpr hei
    rw [ite_eq_left h0, ← (hForney i hei).right, Pi.add_apply, add_sub_cancel_right]

end Cslib.Code.BerlekampMasseyBCHForney
