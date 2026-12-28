/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Circuit.Boolean.Razborov.RankProperty
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Computability.Circuit.Boolean.CarryLookahead
import CslibFrontier.Computability.Circuit.Boolean.GF2Rank
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BerkowitzDeterminant
import CslibFrontier.Computability.Circuit.Boolean.WordConstant
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# The rank property is `NC²`-natural

The rank test of `Cslib.Circuits.Boolean.Razborov.rankTest` is decided from truth tables of length
`N = 2 ^ n` in two ways:

1. **Parallel `NC²` circuits (`rankTestCircuit`)**: for symmetric matrices over `ZMod 2`, Mulmuley's
   principal-minor characterization (`le_rank_iff_exists_principalMinorSum_ne_zero`) identifies the
   rank as the largest `k` for which some weighted `k × k` principal-minor sum is odd, encoded via
   a single weight `w i = m² + 1 + i`. Evaluating each entry of `zeroSumMatrix` by a balanced XOR
   tree, forming `I + diag(2 ^ (w i * B)) · A` over `ZMod (2 ^ W)` and running `Berkowitz.berkCore`,
   adding a fixed offset via `carryLookaheadAdd` and `wordConstCircuit`, and OR-ing the target
   parity bits via `Formula.orList` decides `truthTableTest (rankTest n a)` in depth
   `O((n + 1)²)` = `O(log² N)` and size `O(N ^ 16)` (`computes_rankTestCircuit`,
   `depth_rankTestCircuit_le`, `size_rankTestCircuit_le`). Hence along any level function `a`,
   `truthTableLanguage (rankProperty a) ∈ NC 2` and `IsNatural (NC 2) (rankProperty a)`.
2. **Cubic-size sequential Gauss-Jordan synthesis (`synthesis_truthTableTest_rankTest`)**: each
   entry of the zero-sum matrix is an exclusive or of truth-table bits, and
   `Cslib.Circuits.Boolean.synthesis_le_rank_of_synthesis` gives a De Morgan circuit of size
   `173 · 8 ^ n`, yielding `truthTableLanguage_rankProperty_mem_PPoly` and
   `isNatural_PPoly_rankProperty`.

This is the constructive and large half of a natural proof. Usefulness against `AC⁰[2]` along the
middle level is `Cslib.Circuits.Boolean.Razborov.isUseful_AC0Mod_two_rankProperty`, in
`CslibFrontier.Computability.Circuit.Boolean.Razborov.Useful`.

## Main definitions

* `Cslib.Circuits.Boolean.Razborov.rankProperty a`: the rank test at level `a n` on `n` inputs
  (`rankProperty_apply`).
* `Cslib.Circuits.Boolean.Razborov.mulmuleyRankCircuit m t`: Mulmuley's `NC²` De Morgan circuit
  deciding `t ≤ A.rank` for symmetric `m × m` matrices over `ZMod 2`.
* `Cslib.Circuits.Boolean.Razborov.rankTestCircuit n a`: explicit `NC²` De Morgan circuit deciding
  `truthTableTest (rankTest n a)` on truth tables of length `2 ^ n`.

## Main results

* `Cslib.Circuits.Boolean.Razborov.le_rank_iff_exists_principalMinorSum_ne_zero`: Mulmuley's
  symmetric-matrix rank characterization over `ZMod 2` via weighted principal-minor sums.
* `Cslib.Circuits.Boolean.Razborov.eval_mulmuleyRankCircuit`,
  `Cslib.Circuits.Boolean.Razborov.depth_mulmuleyRankCircuit_le`,
  `Cslib.Circuits.Boolean.Razborov.size_mulmuleyRankCircuit_le`: correctness, `O(log² m)` depth,
  and polynomial size of `mulmuleyRankCircuit`.
* `Cslib.Circuits.Boolean.Razborov.computes_rankTestCircuit`,
  `Cslib.Circuits.Boolean.Razborov.depth_rankTestCircuit_le`,
  `Cslib.Circuits.Boolean.Razborov.size_rankTestCircuit_le`: correctness, `O((n + 1)²)` depth, and
  polynomial `O((2 ^ n) ^ 16)` size of `rankTestCircuit`.
* `Cslib.Circuits.Boolean.Razborov.truthTableLanguage_rankProperty_mem_NC_two`: `NC²`
  constructivity.
* `Cslib.Circuits.Boolean.Razborov.isNatural_NC_two_rankProperty`: the rank property is
  `NC²`-natural.
* `Cslib.Circuits.Boolean.Razborov.synthesis_truthTableTest_rankTest`: the rank test from truth
  tables within `173 · 8 ^ n` gates.
* `Cslib.Circuits.Boolean.Razborov.truthTableLanguage_rankProperty_mem_PPoly`: `P/poly`
  constructivity.
* `Cslib.Circuits.Boolean.Razborov.isLarge_rankProperty`: largeness (from the exact `≥ 1/2`
  density `two_pow_two_pow_le_two_mul_ncard_rankTest`).
* `Cslib.Circuits.Boolean.Razborov.isNatural_PPoly_rankProperty`: the rank property is
  `P/poly`-natural.

## References

* [A. A. Razborov, S. Rudich, *Natural proofs*, §3.2, p. 27][RazborovRudich1997]
* [M. L. Carmosino, R. Impagliazzo, V. Kabanets, A. Kolokolova, *Learning algorithms from natural
  proofs*, Theorem 5.3, pp. 10:19-10:20][CarmosinoImpagliazzoKabanetsKolokolova2016]
* K. Mulmuley, *A fast parallel algorithm to compute the rank of a matrix over an arbitrary
  field*, Combinatorica 7(1):101-104, 1987
* [S. J. Berkowitz, *On computing the determinant in small parallel time using a small number of
  processors*][Berkowitz1984]
-/

public section

namespace Cslib.Circuits.Boolean.Razborov

open Finset Matrix BitString MCSP NaturalProof Filter

variable {n : ℕ}

/-! ### The zero-sum matrix of a truth table -/

/-- The `a`-subsets of `Fin n`, numbered. -/
private noncomputable def subsetEquiv (n a : ℕ) :
    {I : Finset (Fin n) // #I = a} ≃ Fin (n.choose a) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

/-- The zero-sum matrix of the function with truth table `T`, with numbered rows and columns. -/
private noncomputable def truthTableMatrix (n a : ℕ) (T : BitString (2 ^ n)) :
    Matrix (Fin (n.choose a)) (Fin (n.choose a)) (ZMod 2) :=
  (zeroSumMatrix a fun x => bitVal (ZMod 2) ((truthTable n).symm T x)).reindex
    (subsetEquiv n a) (subsetEquiv n a)

private theorem rank_truthTableMatrix (n a : ℕ) (T : BitString (2 ^ n)) :
    (truthTableMatrix n a T).rank =
      (zeroSumMatrix a fun x => bitVal (ZMod 2) ((truthTable n).symm T x)).rank :=
  rank_reindex _ _ _

/-- An entry of the matrix is an exclusive or of truth-table bits. -/
private theorem bitEquiv_truthTableMatrix (n a : ℕ) (T : BitString (2 ^ n))
    (i j : Fin (n.choose a)) :
    bitEquiv (truthTableMatrix n a T i j) =
      ∑ x with ∀ k ∈ ((subsetEquiv n a).symm i).val ∪ ((subsetEquiv n a).symm j).val, x k = false,
        T (BitString.equivFin n x) := by
  simp only [truthTableMatrix, reindex_apply, submatrix_apply, zeroSumMatrix_apply, map_sum,
    ← bitEquiv_symm_apply, RingEquiv.apply_symm_apply, truthTable_symm_apply]
  exact sum_congr (by ext; simp) fun _ _ => rfl

/-- The entries cost `4 · 2 ^ n + 1` gates each. -/
private theorem synthesis_entryBits_truthTableMatrix (n a : ℕ) :
    Synthesis interpretation (inputs (2 ^ n)) (entryBits (truthTableMatrix n a))
      (n.choose a * n.choose a * (4 * 2 ^ n + 1)) := by
  set e := subsetEquiv n a
  let S : Fin (n.choose a) × Fin (n.choose a) → Finset (BitString n) := fun p =>
    univ.filter fun x => ∀ k ∈ (e.symm p.1).val ∪ (e.symm p.2).val, x k = false
  have h := Synthesis.family (I := interpretation) (s := inputs (2 ^ n))
    (fun p (T : BitString (2 ^ n)) => ∑ x ∈ S p, T (BitString.equivFin n x))
    (fun _ => 4 * 2 ^ n + 1) fun p => by
      refine (Synthesis.sum (S p) (fun x (T : BitString (2 ^ n)) => T (BitString.equivFin n x))
        (fun _ => 0) fun x _ =>
          Synthesis.of_mem (s := inputs (2 ^ n)) ⟨BitString.equivFin n x, rfl⟩).mono
        Set.Subset.rfl Set.Subset.rfl ?_
      have hS : (S p).card ≤ 2 ^ n := (card_filter_le _ _).trans (by simp [BitString])
      simp only [zero_add, sum_const, smul_eq_mul]
      omega
  refine h.mono Set.Subset.rfl ?_ (by simp [mul_comm])
  intro f hf
  obtain ⟨i, j, rfl⟩ := mem_entryBits.mp hf
  exact ⟨(i, j), funext fun T => (bitEquiv_truthTableMatrix n a T i j).symm⟩

/-! ### Constructivity -/

/-- **The rank test from truth tables**: De Morgan circuits with `173 · 8 ^ n` gates decide the rank
test at any level from the truth table, of length `2 ^ n`. Only the number of gates is bounded;
depth is not certified. -/
theorem synthesis_truthTableTest_rankTest (n a : ℕ) :
    Synthesis interpretation (inputs (2 ^ n)) {truthTableTest (rankTest n a)} (173 * 8 ^ n) := by
  set N := n.choose a
  have h := synthesis_le_rank_of_synthesis (truthTableMatrix n a)
    (synthesis_entryBits_truthTableMatrix n a) ((N + 1) / 2)
  refine (Synthesis.congr_iff h fun T => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
  · rw [truthTableTest_eq_true_iff, mem_rankTest, decide_eq_true_iff, rank_truthTableMatrix]
    omega
  · have hN : N ≤ 2 ^ n := Nat.choose_le_two_pow n a
    have hM : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h8 : 8 ^ n = 2 ^ n * 2 ^ n * 2 ^ n := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    rw [h8]
    calc N * N * (4 * 2 ^ n + 1) + 14 * (N + 1) * (N + 1) * (N + N + 1)
        ≤ 2 ^ n * 2 ^ n * (4 * 2 ^ n + 1) +
            14 * (2 ^ n + 2 ^ n) * (2 ^ n + 2 ^ n) * (2 ^ n + 2 ^ n + 2 ^ n) := by
          gcongr
      _ ≤ 173 * (2 ^ n * 2 ^ n * 2 ^ n) := by
          have hsq : 2 ^ n * 2 ^ n ≤ 2 ^ n * 2 ^ n * 2 ^ n := Nat.le_mul_of_pos_right _ hM
          nlinarith

/-- The circuit complexity of the rank test from truth tables is at most `173 · 8 ^ n`. -/
theorem complexity_truthTableTest_rankTest_le (n a : ℕ) :
    complexity interpretation (single (truthTableTest (rankTest n a))) ≤ 173 * 8 ^ n :=
  (synthesis_truthTableTest_rankTest n a).complexity_le

/-- The **rank property** along a level function `a`: on `n` inputs, the rank test at level
`a n`. -/
def rankProperty (a : ℕ → ℕ) : ∀ n, Set (BooleanFunction n) := fun n => rankTest n (a n)

/-- On `n` inputs, the rank property is the rank test at level `a n`. -/
@[simp] theorem rankProperty_apply (a : ℕ → ℕ) (n : ℕ) : rankProperty a n = rankTest n (a n) :=
  (rfl)

/-- **Constructivity**: along any level function, the truth tables of the rank property form a
language in `P/poly`, decided with at most `173 N ^ 3` gates at length `N = 2 ^ n`. -/
theorem truthTableLanguage_rankProperty_mem_PPoly (a : ℕ → ℕ) :
    truthTableLanguage (rankProperty a) ∈ PPoly :=
  truthTableLanguage_mem_PPoly_of_synthesis _ (cost := fun N => 173 * N ^ 3)
    ((PolynomiallyBounded.const 173).mul (PolynomiallyBounded.id.pow 3)) fun n =>
      (synthesis_truthTableTest_rankTest n (a n)).mono Set.Subset.rfl Set.Subset.rfl
        (le_of_eq (by rw [← pow_mul, mul_comm n 3, pow_mul]; norm_num))

/-- **Largeness**: along any level function, at least half of the Boolean functions on `n` inputs
have the rank property, so it is large with `c = 1`. -/
theorem isLarge_rankProperty (a : ℕ → ℕ) : IsLarge (rankProperty a) := by
  refine ⟨1, (eventually_ge_atTop 1).mono fun n hn => ?_⟩
  have h2 : 2 ≤ 2 ^ (1 * n) := by
    rw [one_mul]
    exact Nat.le_self_pow (by omega) 2
  exact (two_pow_two_pow_le_two_mul_ncard_rankTest n (a n)).trans (Nat.mul_le_mul_right _ h2)

/-- **The rank property is `P/poly`-natural** along any level function: it is large, and its truth
tables are decided by polynomial-size circuits. Along the middle level it is also useful against
`AC⁰[2]`
(`Cslib.Circuits.Boolean.Razborov.isNatural_PPoly_and_isUseful_AC0Mod_two_rankProperty`). -/
theorem isNatural_PPoly_rankProperty (a : ℕ → ℕ) : IsNatural PPoly (rankProperty a) :=
  ⟨rankProperty a, fun _ => le_rfl, isLarge_rankProperty a,
    truthTableLanguage_rankProperty_mem_PPoly a⟩

/-! ### Mulmuley's symmetric-matrix rank characterization over `ZMod 2` -/

private theorem truthTableMatrix_transpose (n a : ℕ) (T : BitString (2 ^ n)) :
    (truthTableMatrix n a T)ᵀ = truthTableMatrix n a T := by
  ext i j
  simp only [truthTableMatrix, transpose_apply, reindex_apply, submatrix_apply]
  exact congrFun (congrFun (zeroSumMatrix_transpose a _) _) _

/-- Prefix row span of the first `k` rows of `A`. -/
private def prefSpan {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (k : ℕ) :
    Submodule (ZMod 2) (Fin m → ZMod 2) :=
  Submodule.span (ZMod 2) {v | ∃ j : Fin m, j.val < k ∧ A.row j = v}

open Classical in
/-- Lexicographically first row basis of `A`: rows not spanned by earlier rows. -/
private noncomputable def jumpSet {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    Finset (Fin m) :=
  univ.filter fun i : Fin m => A.row i ∉ prefSpan A i.val

private theorem sum_val_finset_le {m : ℕ} (S : Finset (Fin m)) : ∑ i ∈ S, i.val ≤ m * m := by
  have h1 : ∑ i ∈ S, i.val ≤ #S * m :=
    (Finset.sum_le_card_nsmul _ _ m fun i _ => i.isLt.le).trans_eq (smul_eq_mul #S m)
  exact h1.trans (Nat.mul_le_mul_right m (by simpa using card_le_univ S))

private theorem card_filter_lt_succ {m : ℕ} (U : Finset (Fin m)) (i : Fin m) :
    #{j ∈ U | j.val < i.val + 1} = #{j ∈ U | j.val < i.val} + if i ∈ U then 1 else 0 := by
  classical
  by_cases hi : i ∈ U
  · have h : {j ∈ U | j.val < i.val + 1} = insert i {j ∈ U | j.val < i.val} := by
      ext j
      simp only [mem_filter, mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hj, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
        · exact Or.inr ⟨hj, h1⟩
        · exact Or.inl h2
      · rintro (heq | ⟨hj, hlt⟩)
        · exact ⟨Fin.ext heq ▸ hi, by omega⟩
        · exact ⟨hj, Nat.lt_succ_of_lt hlt⟩
    rw [h, card_insert_of_notMem (by simp), ite_eq_left hi]
  · have h : {j ∈ U | j.val < i.val + 1} = {j ∈ U | j.val < i.val} := by
      ext j
      simp only [mem_filter]
      exact ⟨fun ⟨hj, hlt⟩ => ⟨hj, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
        fun heq => hi (Fin.ext heq ▸ hj)⟩, fun ⟨hj, hlt⟩ => ⟨hj, Nat.lt_succ_of_lt hlt⟩⟩
    rw [h, ite_eq_right hi, add_zero]

private theorem card_jumpSet_filter {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    ∀ k ≤ m, #{i ∈ jumpSet A | i.val < k} = Module.finrank (ZMod 2) (prefSpan A k) := by
  classical
  intro k hk
  induction k with
  | zero =>
    have h0 : prefSpan A 0 = ⊥ := by simp [prefSpan]
    rw [h0, finrank_bot]
    simp
  | succ k ih =>
    let i : Fin m := ⟨k, by omega⟩
    have hps : prefSpan A (k + 1) = prefSpan A k ⊔ Submodule.span (ZMod 2) {A.row i} := by
      rw [prefSpan, prefSpan, ← Submodule.span_union]
      congr 1
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | h2
        · exact Or.inl ⟨j, h1, rfl⟩
        · exact Or.inr (congrArg A.row (Fin.ext h2))
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        · exact ⟨i, Nat.lt_succ_self k, rfl⟩
    rw [show k + 1 = i.val + 1 from rfl, card_filter_lt_succ, hps]
    by_cases hmem : A.row i ∈ prefSpan A k
    · have hi : i ∉ jumpSet A := by simp [jumpSet, i, hmem]
      rw [ite_eq_right hi, add_zero, ih (by omega),
        sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))]
    · have hi : i ∈ jumpSet A := by simp [jumpSet, i, hmem]
      have hne : A.row i ≠ 0 := fun hz => hmem (hz ▸ Submodule.zero_mem _)
      have hinf : prefSpan A k ⊓ Submodule.span (ZMod 2) {A.row i} = ⊥ := by
        rw [eq_bot_iff]
        intro v ⟨hv1, hv2⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv2
        by_cases hc : c = 0
        · simp [hc]
        · exact False.elim (hmem (by simpa [hc] using (prefSpan A k).smul_mem c⁻¹ hv1))
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (prefSpan A k)
        (Submodule.span (ZMod 2) {A.row i})
      rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne] at hsum
      rw [ite_eq_left hi, ih (by omega), ← hsum]

private theorem card_jumpSet {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    #(jumpSet A) = A.rank := by
  have hprefm : prefSpan A m = Submodule.span (ZMod 2) (Set.range A.row) := by
    dsimp only [prefSpan]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨j, _, hj⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, j.isLt, hj⟩⟩
  have hfilt : jumpSet A = {i ∈ jumpSet A | i.val < m} := by ext i; simp
  rw [hfilt, card_jumpSet_filter A m le_rfl, hprefm, A.finrank_span_range_row]

private theorem det_submatrix_jumpSet_ne_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hA : Aᵀ = A) :
    (A.submatrix (Subtype.val : jumpSet A → Fin m) Subtype.val).det ≠ 0 := by
  classical
  have hspan : ∀ i : Fin m,
      A.row i ∈ Submodule.span (ZMod 2) (Set.range fun s : jumpSet A => A.row s.val) := fun i => by
    induction h : i.val using Nat.strong_induction_on generalizing i with
    | _ k ih =>
      by_cases hi : i ∈ jumpSet A
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      · exact Submodule.span_le.mpr (fun _ hv => by
          obtain ⟨j, hj, rfl⟩ := hv
          exact ih j.val (h ▸ hj) j rfl)
          (by simpa [jumpSet] using hi : A.row i ∈ prefSpan A i.val)
  choose c hc using fun i => (Finsupp.mem_span_range_iff_exists_finsupp (R := ZMod 2)).mp (hspan i)
  let P : Matrix (Fin m) (jumpSet A) (ZMod 2) := of fun i s => c i s
  have hP (i j : Fin m) : A i j = ∑ s : jumpSet A, P i s * A s.val j := by
    simpa [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, of_apply, Matrix.row_apply] using
      (congrFun ((Finsupp.sum_fintype (c i) (fun s a => a • A.row s.val)
        fun _ => zero_smul _ _).symm.trans (hc i)) j).symm
  have hPAP : A = P * A.submatrix (Subtype.val : jumpSet A → Fin m) Subtype.val * Pᵀ :=
    Matrix.ext fun i j => by
      simp only [Matrix.mul_apply, submatrix_apply, transpose_apply, sum_mul]
      rw [hP i j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show A s.val j = A j s.val from congrFun (congrFun hA j) s.val, hP j s.val, mul_sum]
      exact Finset.sum_congr rfl fun t _ => by
        rw [show A t.val s.val = A s.val t.val from congrFun (congrFun hA s.val) t.val,
          mul_comm (P j t), mul_assoc]
  obtain ⟨B, hB⟩ := exists_mul_eq_one_of_rank_eq_card
    (A := A.submatrix (Subtype.val : jumpSet A → Fin m) Subtype.val) <|
    le_antisymm (rank_le_card_width _) <| by
      rw [Fintype.card_coe, card_jumpSet]
      conv_lhs => rw [hPAP]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  exact fun h0 => zero_ne_one (α := ZMod 2) (by simpa [det_mul, h0] using congrArg det hB)

private theorem sum_jumpSet_lt_of_ne {m : ℕ} {A : Matrix (Fin m) (Fin m) (ZMod 2)}
    {S : Finset (Fin m)} (hcard : #S = #(jumpSet A))
    (hdet : (A.submatrix (Subtype.val : S → Fin m) Subtype.val).det ≠ 0) (hne : S ≠ jumpSet A) :
    ∑ i ∈ jumpSet A, i.val < ∑ i ∈ S, i.val := by
  classical
  have hli : LinearIndependent (ZMod 2) (fun s : S => A.row s.val) :=
    LinearIndependent.of_comp (LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : S → Fin m)) <|
      Matrix.linearIndependent_row_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hle (k : ℕ) (hk : k ≤ m) : #{j ∈ S | j.val < k} ≤ #{i ∈ jumpSet A | i.val < k} := by
    rw [card_jumpSet_filter A k hk, ← Fintype.card_coe {j ∈ S | j.val < k},
      ← finrank_span_eq_card (hli.comp
        (fun u : {j ∈ S | j.val < k} => ⟨u.val, (mem_filter.mp u.property).1⟩)
        fun _ _ h => Subtype.ext (congrArg (Subtype.val : S → Fin m) h))]
    exact Submodule.finrank_mono (Submodule.span_le.mpr fun _ ⟨u, hu⟩ =>
      Submodule.subset_span ⟨u.val, (mem_filter.mp u.property).2, hu⟩)
  have hcomp (U : Finset (Fin m)) :
      (∑ k ∈ Icc 1 m, #{j ∈ U | j.val < k}) + (∑ j ∈ U, j.val) = #U * m := by
    simp_rw [card_filter]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl (g := fun _ => m) fun j _ => ?_).trans (by simp)
    rw [Finset.sum_boole, Nat.cast_id,
      show (Icc 1 m).filter (fun k => j.val < k) = Icc (j.val + 1) m from
        Finset.ext fun k => by simp only [mem_filter, mem_Icc]; omega,
      Nat.card_Icc]
    omega
  have hstrict : ∑ k ∈ Icc 1 m, #{j ∈ S | j.val < k} <
      ∑ k ∈ Icc 1 m, #{i ∈ jumpSet A | i.val < k} := by
    refine lt_of_le_of_ne (Finset.sum_le_sum fun k hk => hle k (mem_Icc.mp hk).2) fun heq => hne ?_
    have hall := (Finset.sum_eq_sum_iff_of_le fun k hk => hle k (mem_Icc.mp hk).2).mp heq
    have hall0 : ∀ k ≤ m, #{j ∈ S | j.val < k} = #{i ∈ jumpSet A | i.val < k}
      | 0, _ => by simp
      | k + 1, hk => hall (k + 1) (mem_Icc.mpr ⟨Nat.succ_pos _, hk⟩)
    ext x
    have h1 := hall0 (x.val + 1) x.isLt
    rw [card_filter_lt_succ S x, card_filter_lt_succ (jumpSet A) x, hall0 x.val x.isLt.le] at h1
    split_ifs at h1 <;> simp_all
  linarith [hcomp S, hcomp (jumpSet A), congrArg (· * m) hcard]

/-- **Mulmuley's symmetric-matrix rank characterization over `ZMod 2`**, following Mulmuley (1987):
with row weights `w i = (m² + 1) + i`, a symmetric `m × m` matrix `A` over `ZMod 2` satisfies
`t ≤ A.rank` if and only if there exists a total weight `j ≥ t * (m² + 1)` below
`(m + 1) * (m² + 1)` for which the sum of all principal minors of weight `j` is nonzero in
`ZMod 2`. -/
theorem le_rank_iff_exists_principalMinorSum_ne_zero {m : ℕ}
    {A : Matrix (Fin m) (Fin m) (ZMod 2)} (hA : Aᵀ = A) (t : ℕ) :
    t ≤ A.rank ↔ ∃ j : Fin ((m + 1) * (m * m + 1)), t * (m * m + 1) ≤ j.val ∧
      (∑ S : Finset (Fin m) with ∑ i ∈ S, (m * m + 1 + i.val) = j.val,
        (A.submatrix (Subtype.val : S → Fin m) Subtype.val).det) ≠ 0 := by
  classical
  set D := m * m + 1
  have hcardT : #(jumpSet A) = A.rank := card_jumpSet A
  have hsum_lt (S : Finset (Fin m)) : ∑ i ∈ S, i.val < D := Nat.lt_succ_of_le (sum_val_finset_le S)
  have hw (S : Finset (Fin m)) : ∑ i ∈ S, (D + i.val) = #S * D + ∑ i ∈ S, i.val := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  constructor
  · intro ht
    have hT : ∑ i ∈ jumpSet A, (D + i.val) = A.rank * D + ∑ i ∈ jumpSet A, i.val := hcardT ▸ hw _
    refine ⟨⟨∑ i ∈ jumpSet A, (D + i.val), by
        nlinarith [hT, hsum_lt (jumpSet A), (rank_le_card_width A).trans_eq (Fintype.card_fin m)]⟩,
      hT ▸ (Nat.mul_le_mul_right D ht).trans (Nat.le_add_right _ _), ?_⟩
    rw [Finset.sum_eq_single (jumpSet A)]
    · exact det_submatrix_jumpSet_ne_zero hA
    · intro S hS hne
      by_contra hdet
      have heq : ∑ i ∈ S, i.val + #S * D = ∑ i ∈ jumpSet A, i.val + #(jumpSet A) * D := by
        linarith [hw S, hw (jumpSet A),
          show ∑ i ∈ S, (D + i.val) = ∑ i ∈ jumpSet A, (D + i.val) from (mem_filter.mp hS).2]
      have hq := congrArg (· / D) heq
      simp only [Nat.add_mul_div_right _ _ (by dsimp [D]; omega : 0 < D),
        Nat.div_eq_of_lt (hsum_lt S), Nat.div_eq_of_lt (hsum_lt (jumpSet A)), zero_add] at hq
      exact (sum_jumpSet_lt_of_ne hq hdet hne).ne (by rw [hq] at heq; omega)
    · exact fun h => False.elim (h (mem_filter.mpr ⟨mem_univ _, rfl⟩))
  · rintro ⟨j, htj, hne⟩
    by_contra hlt
    refine hne (Finset.sum_eq_zero fun S hS => by_contra fun hdet => ?_)
    have heq : #S * D + ∑ i ∈ S, i.val = j.val := by simpa only [hw] using (mem_filter.mp hS).2
    have hle : #S ≤ A.rank := (Fintype.card_coe S ▸ rank_of_det_ne_zero hdet) ▸
      rank_submatrix_le_of_finite_width A (Subtype.val : S → Fin m) _
    nlinarith [hsum_lt S, Nat.mul_le_mul_right D (show #S + 1 ≤ t by omega)]

/-! ### Kronecker principal-minor packing and shifted base-`2 ^ B` parity extraction -/

private theorem det_one_add_diag_pow_mul {m B L : ℕ} (w : Fin m → ℕ)
    (hw : ∑ i : Fin m, w i < L) (A : Matrix (Fin m) (Fin m) ℤ) :
    ((1 : Matrix (Fin m) (Fin m) ℤ) +
      Matrix.of fun i j => (2 : ℤ) ^ (w i * B) * A i j).det =
    ∑ j : Fin L,
      (∑ S : Finset (Fin m) with ∑ i ∈ S, w i = j.val,
        (A.submatrix (Subtype.val : S → Fin m) Subtype.val).det) *
        (2 : ℤ) ^ (j.val * B) := by
  let E : Matrix (Fin m) (Fin m) ℤ := of fun i j => (2 : ℤ) ^ (w i * B) * A i j
  rw [add_comm, show (E + 1).det = detRowAlternating (E.row + (1 : Matrix _ _ ℤ).row) from rfl,
    detRowAlternating.map_add_univ,
    Finset.sum_congr rfl fun (S : Finset (Fin m)) _ =>
      show detRowAlternating (S.piecewise E.row _) = _ from det_piecewise_one_eq_submatrix_det E S,
    ← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin m) =>
      (⟨∑ i ∈ S, w i, (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans_lt hw⟩ : Fin L))
      (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ ((2 : ℤ) ^ (j.val * B))).symm ▸
    Finset.sum_congr (Finset.ext fun _ => by simp [Fin.ext_iff]) fun S hS => ?_
  rw [show E.submatrix (Subtype.val : S → Fin m) Subtype.val =
      of fun i l => (2 : ℤ) ^ (w i.val * B) * A.submatrix Subtype.val Subtype.val i l from rfl,
    det_mul_column, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, Finset.sum_coe_sort S w,
    (mem_filter.mp hS).2, mul_comm]

private theorem val_equivFin_blocksEquiv_symm {L B : ℕ} (g : Fin L → BitString B) :
    (BitString.equivFin (L * B) (BitString.blocksEquiv.symm g) : ℕ) =
      ∑ r : Fin L, (BitString.equivFin B (g r) : ℕ) * 2 ^ (r.val * B) := by
  rw [BitString.val_equivFin_eq_sum, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [BitString.val_equivFin_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply, finProdFinEquiv_apply_val,
    pow_add, mul_assoc, mul_comm B]

private theorem block_zero_of_shiftedBaseSum {L B : ℕ} (hB : 2 ≤ B) (a : Fin L → ℤ)
    (ha : ∀ j, |a j| < (2 ^ (B - 1) : ℤ)) (v : BitString (L * B))
    (hmod : ((BitString.equivFin (L * B) v : ℕ) : ZMod (2 ^ (L * B))) =
      ∑ r : Fin L, ((a r + (2 ^ (B - 1) : ℤ) : ℤ) : ZMod (2 ^ (L * B))) * 2 ^ (r.val * B))
    (j : Fin L) :
    v (finProdFinEquiv (j, ⟨0, by omega⟩)) = true ↔ (a j : ZMod 2) ≠ 0 := by
  let f (r : Fin L) : ℕ := (a r + (2 ^ (B - 1) : ℤ)).toNat
  have hf (r : Fin L) : (f r : ℤ) = a r + (2 ^ (B - 1) : ℤ) :=
    Int.toNat_of_nonneg (by linarith [neg_abs_le (a r), ha r])
  have hlt (r : Fin L) : f r < 2 ^ B := Int.ofNat_lt.mp <| by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Nat.sub_add_cancel (by omega : 1 ≤ B), pow_succ, hf r]
    linarith [le_abs_self (a r), ha r]
  let w := BitString.blocksEquiv.symm fun r => (BitString.equivFin B).symm ⟨f r, hlt r⟩
  have hvw : v = w := (BitString.equivFin (L * B)).injective <| Fin.ext <| by
    have hz := hmod.trans <| show _ = ((BitString.equivFin (L * B) w : ℕ) : ZMod (2 ^ (L * B))) by
      rw [val_equivFin_blocksEquiv_symm, Nat.cast_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [Nat.cast_mul, Equiv.apply_symm_apply,
        Nat.cast_pow, Nat.cast_ofNat, Fin.val_mk, ← Int.cast_natCast (f r), hf r]
    simpa [ZMod.val_natCast_of_lt (BitString.equivFin _ _).isLt] using congrArg ZMod.val hz
  simp only [hvw, w, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  rw [← BitString.testBit_equivFin ((BitString.equivFin B).symm ⟨f j, hlt j⟩),
    Equiv.apply_symm_apply, Nat.testBit_zero, decide_eq_true_eq, ← Nat.odd_iff,
    ← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff,
    ← Int.cast_natCast (f j), hf j]
  simp [show (2 : ZMod 2) = 0 by decide, zero_pow (by omega : B - 1 ≠ 0)]

/-! ### Mulmuley's `NC²` circuit for symmetric GF(2) matrix rank -/

/-- Block bit-width `B = Berkowitz.detWordWidth m 0 + m` separating principal-minor sums. -/
private abbrev blkBits (m : ℕ) : ℕ := Berkowitz.detWordWidth m 0 + m

/-- Strict upper bound `D = m * m + 1` on index sums `∑ i ∈ S, i.val`. -/
private abbrev degBound (m : ℕ) : ℕ := m * m + 1

/-- Total word width `W = (m + 1) * D * B` for the Kronecker Berkowitz determinant. -/
private abbrev wordW (m : ℕ) : ℕ := (m + 1) * degBound m * blkBits m

/-- Integer lift of a `ZMod 2` matrix to `{0, 1}` entries. -/
private def liftMatInt {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => ((bitEquiv (A i j)).toNat : ℤ)

/-- Kronecker-scaled integer matrix `1 + diag(2 ^ ((D + i) * B)) · liftMatInt A`. -/
private abbrev scaledMatInt {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    Matrix (Fin m) (Fin m) ℤ :=
  1 + Matrix.of fun i j => (2 : ℤ) ^ ((degBound m + i.val) * blkBits m) * liftMatInt A i j

/-- Sum of integer principal minors of `liftMatInt A` having Kronecker weight `j`. -/
private abbrev minorSumInt {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (j : Fin ((m + 1) * degBound m)) : ℤ :=
  ∑ S : Finset (Fin m) with ∑ i ∈ S, (degBound m + i.val) = j.val,
    ((liftMatInt A).submatrix (Subtype.val : S → Fin m) Subtype.val).det

/-- Constant offset bitstring placing `2 ^ (B - 1)` in every `B`-bit block. -/
private def mulmuleyOffsetBits (m : ℕ) : BitString (wordW m) :=
  BitString.blocksEquiv.symm fun _ => (BitString.equivFin (blkBits m)).symm
    ⟨2 ^ (blkBits m - 1),
      Nat.pow_lt_pow_right one_lt_two (by
        have := Berkowitz.two_le_detWordWidth m 0
        dsimp only [blkBits]
        omega)⟩

/-- Two-input XOR circuit over the De Morgan basis (`5` gates, depth `≤ 3`). -/
private def xor2Circuit : Circuit signature (1 + 1) 1 :=
  (Formula.xor (Formula.input 0) (Formula.input 1)).toCircuit

/-- Wiring embedding `m * m` Boolean entries into `m * m` `W`-bit words for
`1 + diag(2 ^ ((D + i) * B)) · A`. -/
private def scaledMatWireSel (m : ℕ) : Fin (m * m * wordW m) → Fin (m * m + 2) := fun idx =>
  let ijl := finProdFinEquiv.symm idx
  let ij := finProdFinEquiv.symm ijl.1
  if ijl.2.val = (degBound m + ij.1.val) * blkBits m then Fin.castAdd 2 ijl.1
  else if ij.1 = ij.2 ∧ ijl.2.val = 0 then Fin.natAdd (m * m) 1
  else Fin.natAdd (m * m) 0

private def scaledMatCircuit (m : ℕ) : Circuit signature (m * m) (m * m * wordW m) :=
  (Circuit.wiring signature (scaledMatWireSel m)).comp
    ((Circuit.id signature (m * m)).append (wordConstCircuit (m * m) ![false, true]))

private theorem eval_scaledMatCircuit {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (bits : BitString (m * m))
    (hbits : ∀ u v : Fin m, bits (finProdFinEquiv (u, v)) = bitEquiv (A u v)) (u v : Fin m) :
    ((BitString.equivFin (wordW m) (BitString.block ((scaledMatCircuit m).eval interpretation bits)
        (finProdFinEquiv (u, v))) : ℕ) : ZMod (2 ^ wordW m)) =
      ((scaledMatInt A u v : ℤ) : ZMod (2 ^ wordW m)) := by
  have hB : 2 ≤ blkBits m := (Berkowitz.two_le_detWordWidth m 0).trans (Nat.le_add_right _ _)
  have hpos : 0 < (degBound m + u.val) * blkBits m := Nat.mul_pos (by positivity) (by omega)
  have hlt : (degBound m + u.val) * blkBits m < wordW m :=
    Nat.mul_lt_mul_of_pos_right (by nlinarith [u.isLt, Nat.le_mul_self m]) (by omega)
  have hblk (l : Fin (wordW m)) : BitString.block ((scaledMatCircuit m).eval interpretation bits)
      (finProdFinEquiv (u, v)) l = if l.val = (degBound m + u.val) * blkBits m then bitEquiv (A u v)
      else if u = v ∧ l.val = 0 then true else false := by
    simp only [BitString.block_apply, scaledMatCircuit, Circuit.eval_comp, Circuit.eval_wiring,
      Function.comp_apply, scaledMatWireSel, Equiv.symm_apply_apply, Circuit.eval_append,
      Circuit.id, Function.comp_id, eval_wordConstCircuit]
    split_ifs <;> simp [Fin.append_left, Fin.append_right, hbits]
  rw [BitString.val_equivFin_eq_sum,
    ← Finset.sum_subset (s₁ := {⟨(degBound m + u.val) * blkBits m, hlt⟩, ⟨0, hpos.trans hlt⟩})
      (subset_univ _) fun l _ hl => by simp_all [Fin.ext_iff],
    Finset.sum_pair (Fin.ne_of_val_ne hpos.ne'), hblk, hblk, ite_eq_left rfl, ite_eq_right hpos.ne]
  by_cases huv : u = v <;> simp [scaledMatInt, liftMatInt, huv, mul_comm, add_comm]

/-- Target output bit indices (bit `0` of block `j`) for all `t * D ≤ j < (m + 1) * D`. -/
private def targetParityBits (m t : ℕ) : List (Fin (wordW m)) :=
  ((List.finRange ((m + 1) * degBound m)).filter fun j =>
    decide (t * degBound m ≤ j.val)).map fun j =>
      finProdFinEquiv (j, ⟨0, lt_of_lt_of_le (by decide)
        (Nat.le_trans (Berkowitz.two_le_detWordWidth m 0) (Nat.le_add_right _ _))⟩)

private theorem length_targetParityBits_le (m t : ℕ) :
    (targetParityBits m t).length ≤ (m + 1) * degBound m := by
  dsimp only [targetParityBits]
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- Offset-addition stage shifting signed base-`2 ^ B` digits into `[1, 2 ^ B)`. -/
private def mulmuleyAddStage (m : ℕ) : Circuit signature (wordW m) (wordW m) :=
  (carryLookaheadAdd (wordW m)).comp
    ((Circuit.id signature (wordW m)).append (wordConstCircuit (wordW m) (mulmuleyOffsetBits m)))

/-- Balanced OR stage testing whether any target parity bit (`t * D ≤ j`) is set. -/
private def mulmuleyOrStage (m t : ℕ) : Circuit signature (wordW m) 1 :=
  (Formula.orList ((targetParityBits m t).map Formula.input)).toCircuit

/-- **Mulmuley's `NC²` circuit for symmetric GF(2) matrix rank**, following Mulmuley (1987) and
[Berkowitz1984]: given the `m * m` entry bits of a symmetric `m × m` matrix `A` over `ZMod 2`,
decides `t ≤ A.rank` in depth `O(log² m)` and size `O(m ^ 16)`. -/
def mulmuleyRankCircuit (m t : ℕ) : Circuit signature (m * m) 1 :=
  if m = 0 then
    Circuit.oneGate (Op.const (decide (t = 0))) Fin.elim0
  else
    ((mulmuleyOrStage m t).comp (mulmuleyAddStage m)).comp
      ((Berkowitz.berkCore m (wordW m)).comp (scaledMatCircuit m))

private theorem abs_minorSum_lift_lt {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (j : Fin ((m + 1) * degBound m)) :
    |minorSumInt A j| < (2 ^ (blkBits m - 1) : ℤ) := by
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)).trans_lt <|
    (Finset.sum_lt_sum_of_nonempty univ_nonempty fun S _ =>
      det_piecewise_one_eq_submatrix_det (liftMatInt A) S ▸
        Berkowitz.abs_det_lt_two_pow_detWordWidth (b := 0) fun u v => by
          simp only [of_apply, Finset.piecewise, apply_ite (fun r : Fin m → ℤ => r v),
            row_apply, liftMatInt, Matrix.one_apply]
          split_ifs <;> cases bitEquiv (A u v) <;> decide).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  rw [add_comm m, ← Nat.sub_add_comm (Nat.le_of_succ_le (Berkowitz.two_le_detWordWidth m 0))]

/-- **Correctness of `mulmuleyRankCircuit`**: on the entry bits of any symmetric `m × m` matrix `A`
over `ZMod 2`, `mulmuleyRankCircuit m t` outputs `decide (t ≤ A.rank)`. -/
theorem eval_mulmuleyRankCircuit {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (hA : Aᵀ = A)
    (t : ℕ) (bits : BitString (m * m))
    (hbits : ∀ u v : Fin m, bits (finProdFinEquiv (u, v)) = bitEquiv (A u v)) :
    (mulmuleyRankCircuit m t).eval interpretation bits 0 = decide (t ≤ A.rank) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [mulmuleyRankCircuit, Nat.le_zero.mp (by simpa using rank_le_card_width A), interpretation]
  have hB2 : 2 ≤ blkBits m := (Berkowitz.two_le_detWordWidth m 0).trans (Nat.le_add_right _ _)
  let addOut := (mulmuleyAddStage m).eval interpretation ((Berkowitz.berkCore m (wordW m)).eval
    interpretation ((scaledMatCircuit m).eval interpretation bits))
  have hmod : ((BitString.equivFin (wordW m) addOut : ℕ) : ZMod (2 ^ wordW m)) =
      ∑ j, ((minorSumInt A j + (2 ^ (blkBits m - 1) : ℤ) : ℤ) : ZMod (2 ^ wordW m)) *
        2 ^ (j.val * blkBits m) := by
    simp only [addOut, mulmuleyAddStage, Circuit.eval_comp, Circuit.eval_append, Circuit.id,
      Circuit.eval_wiring, Function.comp_id, eval_wordConstCircuit, val_eval_carryLookaheadAdd,
      ZMod.natCast_mod, Nat.cast_add, mulmuleyOffsetBits, val_equivFin_blocksEquiv_symm]
    rw [Berkowitz.eval_berkCore_eq_toeplitz (Nat.mul_pos (by positivity) (by omega)) _
        ((Int.castRingHom _).mapMatrix (scaledMatInt A)) (eval_scaledMatCircuit A bits hbits),
      Berkowitz.berkowitz_prod_eq_charpoly, ← mul_assoc, ← mul_pow]
    simp only [Equiv.apply_symm_apply, mul_neg, mul_one, neg_neg, one_pow, one_mul]
    rw [← RingHom.map_det,
      det_one_add_diag_pow_mul (L := (m + 1) * degBound m) (fun i : Fin m => degBound m + i.val)
        (by simpa [Finset.sum_add_distrib, add_mul] using
          Nat.add_lt_add_left (Nat.lt_succ_of_le (sum_val_finset_le univ)) (m * degBound m)) _]
    simp [add_mul, Finset.sum_add_distrib]
  simp only [mulmuleyRankCircuit, ite_eq_right hm0, Circuit.eval_comp, mulmuleyOrStage,
    Formula.eval_toCircuit, Formula.eval_orList, List.any_eq_true, List.mem_map, targetParityBits,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, exists_exists_and_eq_and,
    Formula.eval_input]
  rw [le_rank_iff_exists_principalMinorSum_ne_zero hA]
  refine exists_congr fun j => and_congr_right fun _ =>
    (block_zero_of_shiftedBaseSum hB2 _ (abs_minorSum_lift_lt A) _ hmod j).trans <|
      iff_of_eq <| congrArg (· ≠ 0) <| (Int.cast_sum _ _).trans <| Finset.sum_congr rfl fun S _ =>
        (RingHom.map_det (Int.castRingHom (ZMod 2)) _).trans <| congrArg det <|
          Matrix.ext fun x y =>
            (by decide : ∀ z : ZMod 2, (((bitEquiv z).toNat : ℤ) : ZMod 2) = z) _

private theorem wordW_le {m : ℕ} (hm : 1 ≤ m) : wordW m ≤ 20 * m ^ 5 := by
  have hB : blkBits m ≤ 5 * m ^ 2 := by
    have := Nat.size_le_self (m + 1)
    dsimp [blkBits, Berkowitz.detWordWidth]
    nlinarith
  have hD : degBound m ≤ 2 * m ^ 2 := by
    dsimp [degBound]
    nlinarith
  have h1 := Nat.mul_le_mul (show m + 1 ≤ 2 * m by omega) hD
  have h2 := Nat.mul_le_mul h1 hB
  dsimp [wordW]
  nlinarith

private theorem clog_two_le_of_le_pow {x k : ℕ} (h : x ≤ 2 ^ k) : Nat.clog 2 x ≤ k :=
  (Nat.clog_mono_right 2 h).trans (by rw [Nat.clog_pow _ _ one_lt_two])

/-- **Quadratic-logarithmic depth bound for `mulmuleyRankCircuit`**:
`(mulmuleyRankCircuit m t).depth ≤ 270 * (Nat.clog 2 m + 1) ^ 2`. -/
theorem depth_mulmuleyRankCircuit_le (m t : ℕ) :
    (mulmuleyRankCircuit m t).depth ≤ 270 * (Nat.clog 2 m + 1) ^ 2 := by
  dsimp only [mulmuleyRankCircuit]
  by_cases hm0 : m = 0
  · subst hm0
    simp [Circuit.depth_oneGate]
  · rw [ite_eq_right hm0]
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    set n := Nat.clog 2 m
    have hm_le : m ≤ 2 ^ n := Nat.le_pow_clog one_lt_two m
    have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    set W := wordW m
    have hW_le : W ≤ 2 ^ (5 * n + 5) :=
      ((wordW_le hm).trans (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hm_le 5))).trans <| by
        rw [pow_add, mul_comm 5 n, pow_mul]
        norm_num
        omega
    have hsz_m : Nat.size m ≤ n + 1 :=
      Nat.size_le.mpr (hm_le.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self n)))
    have hsz_W : Nat.size W ≤ 5 * n + 6 :=
      Nat.size_le.mpr (hW_le.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega)))
    have hclog_W1 : Nat.clog 2 (W + 1) ≤ 5 * n + 6 := clog_two_le_of_le_pow <| by
      rw [pow_succ]
      linarith [Nat.one_le_two_pow (n := 5 * n + 5)]
    have hclog_mW : Nat.clog 2 ((m + 1) * W) ≤ 6 * n + 6 := clog_two_le_of_le_pow <|
      (Nat.mul_le_mul (show m + 1 ≤ 2 ^ (n + 1) by rw [pow_succ]; linarith) hW_le).trans_eq <| by
        rw [← pow_add]
        ring_nf
    have hcl_or : Nat.clog 2 (targetParityBits m t).length ≤ 3 * n + 2 :=
      clog_two_le_of_le_pow <| (length_targetParityBits_le m t).trans <|
        (Nat.mul_le_mul (show m + 1 ≤ 2 * 2 ^ n by omega)
          (show degBound m ≤ 2 * (2 ^ n) ^ 2 by
            have : m * m ≤ (2 ^ n) ^ 2 := sq (2 ^ n) ▸ Nat.mul_le_mul hm_le hm_le
            nlinarith)).trans <| by
          rw [pow_add, mul_comm 3 n, pow_mul]
          norm_num
          nlinarith
    have hd_or : (mulmuleyOrStage m t).depth ≤ 3 * n + 3 := by
      have h := Formula.depthWith_orList_le (cost := 1) (d := 1)
        (l := (targetParityBits m t).map Formula.input) (by simp) (fun _ => le_rfl)
      simp only [Formula.depthWith_one, Pi.one_apply, one_mul, List.length_map] at h
      exact (Formula.depth_toCircuit_le _).trans (by omega)
    have hd_add : (mulmuleyAddStage m).depth ≤ 10 * n + 21 := by
      circuit_bound [mulmuleyAddStage, Circuit.id]
    have hd_berk : (Berkowitz.berkCore m W).depth ≤ 230 * (n + 1) ^ 2 := by
      have := Berkowitz.depth_berkCore_le m W
      have := Nat.mul_le_mul (show Nat.size m + Nat.clog 2 m + 1 ≤ 2 * n + 2 by omega)
        (show 12 * Nat.clog 2 ((m + 1) * W) + 2 * Nat.size W + 8 ≤ 82 * n + 92 by omega)
      nlinarith
    have hd_sc : (scaledMatCircuit m).depth ≤ 1 := by
      circuit_bound [scaledMatCircuit, Circuit.id]
    have := Circuit.depth_comp_le ((mulmuleyOrStage m t).comp (mulmuleyAddStage m))
      ((Berkowitz.berkCore m W).comp (scaledMatCircuit m))
    have := Circuit.depth_comp_le (mulmuleyOrStage m t) (mulmuleyAddStage m)
    have := Circuit.depth_comp_le (Berkowitz.berkCore m W) (scaledMatCircuit m)
    nlinarith

/-- **Polynomial size bound for `mulmuleyRankCircuit`**:
`(mulmuleyRankCircuit m t).size ≤ 13000000 * m ^ 16 + 1`. -/
theorem size_mulmuleyRankCircuit_le (m t : ℕ) :
    (mulmuleyRankCircuit m t).size ≤ 13000000 * m ^ 16 + 1 := by
  dsimp only [mulmuleyRankCircuit]
  by_cases hm0 : m = 0
  · rw [ite_eq_left hm0, Circuit.size_oneGate]
    omega
  · rw [ite_eq_right hm0]
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    set W := wordW m
    have hB2 : 2 ≤ blkBits m := (Berkowitz.two_le_detWordWidth m 0).trans (Nat.le_add_right _ _)
    have hW1 : 1 ≤ W := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m)
      (by dsimp [degBound]; omega)) (by omega)
    have hW_le : W ≤ 20 * m ^ 5 := wordW_le hm
    have hberk : (Berkowitz.berkCore m W).size ≤ 12800000 * m ^ 16 := by
      have hm1 : (m + 1) ^ 6 ≤ 64 * m ^ 6 :=
        (Nat.pow_le_pow_left (show m + 1 ≤ 2 * m by omega) 6).trans_eq (by rw [mul_pow]; norm_num)
      have hW2 : W ^ 2 ≤ 400 * m ^ 10 :=
        (Nat.pow_le_pow_left hW_le 2).trans_eq (by rw [mul_pow, ← pow_mul]; norm_num)
      exact (Berkowitz.size_berkCore_le hm hW1).trans
        ((Nat.mul_le_mul (Nat.mul_le_mul_left 500 hm1) hW2).trans_eq (by ring))
    have hadd : (carryLookaheadAdd W).size ≤ 10000 * m ^ 10 := by
      have hW' : W + 1 ≤ 21 * m ^ 5 := by
        have : 1 ≤ m ^ 5 := Nat.one_le_pow 5 _ hm
        omega
      have h1 := (size_carryLookaheadAdd_le W).trans
        (Nat.mul_le_mul_left 21 (Nat.pow_le_pow_left hW' 2))
      have h2 : 21 * (21 * m ^ 5) ^ 2 = 9261 * m ^ 10 := by ring
      omega
    have hor : (mulmuleyOrStage m t).size ≤ 4 * m ^ 3 + 1 := by
      dsimp only [mulmuleyOrStage]
      rw [Formula.size_toCircuit]
      have hlen : (targetParityBits m t).length ≤ 4 * m ^ 3 :=
        (length_targetParityBits_le m t).trans <|
          (Nat.mul_le_mul (show m + 1 ≤ 2 * m by omega)
            (show degBound m ≤ 2 * m ^ 2 by dsimp [degBound]; nlinarith)).trans_eq (by ring)
      by_cases hl : (targetParityBits m t).map (Formula.input (σ := signature)) = []
      · simp [hl]
      · have hs := Formula.size_orList_add_one hl
        have hsum : (((targetParityBits m t).map (Formula.input (σ := signature))).map
            Formula.size).sum = 0 := by
          simp [List.map_map, Function.comp_def]
        rw [hsum, zero_add, List.length_map] at hs
        omega
    have hpow10 : m ^ 10 ≤ m ^ 16 := Nat.pow_le_pow_right hm (by decide)
    have hpow3 : m ^ 3 ≤ m ^ 16 := Nat.pow_le_pow_right hm (by decide)
    have hpow1 : 1 ≤ m ^ 16 := Nat.one_le_pow 16 _ hm
    simp only [Circuit.size_comp, mulmuleyAddStage, Circuit.size_append, Circuit.id,
      Circuit.size_wiring, scaledMatCircuit, size_wordConstCircuit]
    change (Berkowitz.berkCore m (wordW m)).size ≤ 12800000 * m ^ 16 at hberk
    change (carryLookaheadAdd (wordW m)).size ≤ 10000 * m ^ 10 at hadd
    omega

/-! ### Explicit `NC²` circuit for the rank test from truth tables -/

/-- Truth-table indices summed for entry `p` of `truthTableMatrix n a`. -/
private noncomputable def entryIdxs (n a : ℕ) (p : Fin (n.choose a * n.choose a)) :
    List (Fin (2 ^ n)) :=
  (List.finRange (2 ^ n)).filter fun idx =>
    decide (∀ k ∈ ((subsetEquiv n a).symm (finProdFinEquiv.symm p).1).val ∪
      ((subsetEquiv n a).symm (finProdFinEquiv.symm p).2).val,
      (BitString.equivFin n).symm idx k = false)

/-- Stage 1: balanced XOR trees computing all `m * m` entries of `truthTableMatrix n a T`. -/
private noncomputable def entryCircuit (n a : ℕ) :
    Circuit signature (2 ^ n) (n.choose a * n.choose a) :=
  Circuit.pi fun p : Fin (n.choose a * n.choose a) =>
    Circuit.balanced xor2Circuit (Circuit.oneGate (Op.const false) Fin.elim0)
      ((entryIdxs n a p).map fun idx => Circuit.wiring signature fun _ : Fin 1 => idx)

private theorem eval_entryCircuit (n a : ℕ) (T : BitString (2 ^ n))
    (i j : Fin (n.choose a)) :
    (entryCircuit n a).eval interpretation T (finProdFinEquiv (i, j)) =
      bitEquiv (truthTableMatrix n a T i j) := by
  simp only [entryCircuit, entryIdxs, Circuit.eval_pi, Equiv.symm_apply_apply,
    Circuit.eval_balanced]
  let P : Fin (2 ^ n) → Bool := fun idx =>
    decide (∀ k ∈ ((subsetEquiv n a).symm i).val ∪ ((subsetEquiv n a).symm j).val,
      (BitString.equivFin n).symm idx k = false)
  let idxs := (List.finRange (2 ^ n)).filter P
  have hfold (l : List (Fin (2 ^ n))) :
      (l.map fun idx => Circuit.wiring signature fun _ : Fin 1 => idx).balancedFold
        (fun u v => xor2Circuit.eval interpretation (Fin.append u v))
        ((Circuit.oneGate (Op.const false) Fin.elim0).eval interpretation T)
        (fun C => C.eval interpretation T) 0 = (l.map T).sum := by
    rw [List.balancedFold_hom (fun w : BitString 1 => w 0) (op' := xor) (fun u v => by
      simp only [xor2Circuit, circuit_simps]
      exact congrArg₂ xor (Fin.append_left u v 0) (Fin.append_right u v 0))]
    have : Std.Associative xor := ⟨Bool.xor_assoc⟩
    have : Std.LawfulIdentity xor false := ⟨⟩
    rw [show (Circuit.oneGate (Op.const false) Fin.elim0).eval interpretation T 0 = false from rfl,
      List.balancedFold_eq_foldr, List.map_map]
    induction l with
    | nil => rfl
    | cons h t ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons, Bool.add_eq_xor] at ih ⊢
      rw [ih]
      rfl
  rw [hfold idxs, bitEquiv_truthTableMatrix,
    ← List.sum_toFinset _ ((List.nodup_finRange (2 ^ n)).filter P)]
  refine Finset.sum_bij (fun idx _ => (BitString.equivFin n).symm idx)
    (fun idx hidx => by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, P,
        decide_eq_true_eq] at hidx
      exact mem_filter.mpr ⟨mem_univ _, hidx⟩)
    (fun _ _ _ _ h => (BitString.equivFin n).symm.injective h)
    (fun x hx => ⟨BitString.equivFin n x, by
      simp only [mem_filter, mem_univ, true_and] at hx
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, P,
        Equiv.symm_apply_apply, decide_eq_true_eq]
      exact hx, (BitString.equivFin n).symm_apply_apply x⟩)
    (fun idx _ => by simp)

private theorem size_entryCircuit_le (n a : ℕ) :
    (entryCircuit n a).size ≤ n.choose a * n.choose a * (5 * 2 ^ n + 1) := by
  simp only [entryCircuit, Circuit.size_pi]
  refine (Finset.sum_le_card_nsmul _ _ (5 * 2 ^ n + 1) fun p _ => ?_).trans (by simp)
  have hbal := Circuit.size_balanced_le (n := 2 ^ n) xor2Circuit
    (Circuit.oneGate (Op.const false) Fin.elim0)
    ((entryIdxs n a p).map fun idx => Circuit.wiring signature fun _ : Fin 1 => idx)
  have hlen : (entryIdxs n a p).length ≤ 2 ^ n :=
    (List.length_filter_le _ _).trans (by simp)
  have hmap : (((entryIdxs n a p).map fun idx => Circuit.wiring signature fun _ : Fin 1 => idx).map
      Circuit.size).sum = 0 := by
    simp [List.map_map, Function.comp_def]
  have hxor : xor2Circuit.size = 5 := by simp [xor2Circuit, circuit_simps]
  simp only [Circuit.size_oneGate, List.length_map, hmap, hxor, add_zero] at hbal
  exact hbal.trans (by omega)

private theorem depth_entryCircuit_le (n a : ℕ) :
    (entryCircuit n a).depth ≤ 3 * n + 1 := by
  refine Circuit.depth_pi_le _ fun p => ?_
  have hbal := Circuit.depth_balanced_le (n := 2 ^ n) xor2Circuit
    (Circuit.oneGate (Op.const false) Fin.elim0)
    (l := (entryIdxs n a p).map fun idx => Circuit.wiring signature fun _ : Fin 1 => idx)
    (D := 1) (fun C hC => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hC; simp) (fun _ => by simp)
  have hclog : Nat.clog 2
      ((entryIdxs n a p).map fun idx => Circuit.wiring signature fun _ : Fin 1 => idx).length ≤ n :=
    clog_two_le_of_le_pow ((List.length_map ..).symm ▸ (List.length_filter_le _ _).trans (by simp))
  have hxor : xor2Circuit.depth ≤ 3 := (Formula.depth_toCircuit_le _).trans (by circuit_bound)
  have := Nat.mul_le_mul hxor hclog
  exact hbal.trans (by omega)

/-- **Explicit `NC²` De Morgan circuit for `truthTableTest (rankTest n a)`**:
computes the `C(n, a) × C(n, a)` entries of `truthTableMatrix n a` by balanced XOR trees and feeds
them to `mulmuleyRankCircuit (n.choose a) ((n.choose a + 1) / 2)`. -/
noncomputable def rankTestCircuit (n a : ℕ) : Circuit signature (2 ^ n) 1 :=
  (mulmuleyRankCircuit (n.choose a) ((n.choose a + 1) / 2)).comp (entryCircuit n a)

/-- **Correctness of `rankTestCircuit`**: for every `n` and `a`, `rankTestCircuit n a` computes
`truthTableTest (rankTest n a)`. -/
theorem computes_rankTestCircuit (n a : ℕ) :
    (rankTestCircuit n a).Computes interpretation (single (truthTableTest (rankTest n a))) := by
  intro T
  ext o
  have ho : o = 0 := Fin.eq_zero o
  subst ho
  simp only [rankTestCircuit, Circuit.eval_comp, single]
  rw [eval_mulmuleyRankCircuit (truthTableMatrix n a T) (truthTableMatrix_transpose n a T)
    ((n.choose a + 1) / 2) _ (eval_entryCircuit n a T), Bool.eq_iff_iff, decide_eq_true_eq,
    truthTableTest_eq_true_iff, mem_rankTest, rank_truthTableMatrix]
  omega

/-- **Quadratic-logarithmic depth bound for `rankTestCircuit`**: on truth tables of length
`N = 2 ^ n`, `(rankTestCircuit n a).depth ≤ 280 * (n + 1) ^ 2`. -/
theorem depth_rankTestCircuit_le (n a : ℕ) :
    (rankTestCircuit n a).depth ≤ 280 * (n + 1) ^ 2 := by
  have h1 : (rankTestCircuit n a).depth ≤
      (mulmuleyRankCircuit (n.choose a) ((n.choose a + 1) / 2)).depth + (entryCircuit n a).depth :=
    by circuit_bound [rankTestCircuit]
  have hcl : Nat.clog 2 (n.choose a) ≤ n := clog_two_le_of_le_pow (Nat.choose_le_two_pow n a)
  have h2 := (depth_mulmuleyRankCircuit_le (n.choose a) ((n.choose a + 1) / 2)).trans
    (Nat.mul_le_mul_left 270
      (Nat.pow_le_pow_left (show Nat.clog 2 (n.choose a) + 1 ≤ n + 1 by omega) 2))
  have h3 := depth_entryCircuit_le n a
  nlinarith

/-- **Polynomial gate-count bound for `rankTestCircuit`**: on truth tables of length `N = 2 ^ n`,
`(rankTestCircuit n a).size ≤ 14000000 * (2 ^ n) ^ 16`. -/
theorem size_rankTestCircuit_le (n a : ℕ) :
    (rankTestCircuit n a).size ≤ 14000000 * (2 ^ n) ^ 16 := by
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hm : n.choose a ≤ 2 ^ n := Nat.choose_le_two_pow n a
  have h1 := (size_mulmuleyRankCircuit_le (n.choose a) ((n.choose a + 1) / 2)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 13000000 (Nat.pow_le_pow_left hm 16)) 1)
  have h2 : (entryCircuit n a).size ≤ 6 * (2 ^ n) ^ 3 := by
    have he := size_entryCircuit_le n a
    have hsq : n.choose a * n.choose a ≤ (2 ^ n) ^ 2 :=
      sq (2 ^ n) ▸ Nat.mul_le_mul hm hm
    have := Nat.mul_le_mul hsq (le_refl (5 * 2 ^ n + 1))
    nlinarith
  have hpow3 : (2 ^ n) ^ 3 ≤ (2 ^ n) ^ 16 := Nat.pow_le_pow_right hN (by decide)
  have hpow1 : 1 ≤ (2 ^ n) ^ 16 := Nat.one_le_pow 16 _ hN
  rw [rankTestCircuit, Circuit.size_comp]
  omega

/-- **`NC²` constructivity**: along any level function `a`, the truth-table language of the GF(2)
rank property lies in `NC 2`, decided on truth tables of length `N = 2 ^ n` by De Morgan circuits
of depth `O(log² N)` and polynomial size `O(N ^ 16)`. -/
theorem truthTableLanguage_rankProperty_mem_NC_two (a : ℕ → ℕ) :
    truthTableLanguage (rankProperty a) ∈ NC 2 := by
  refine ⟨280, fun N => 14000000 * N ^ 16 + 1,
    ((PolynomiallyBounded.const 14000000).mul (PolynomiallyBounded.id.pow 16)).add (.const 1),
    fun N => ?_⟩
  rcases Classical.em (∃ n, N = 2 ^ n) with ⟨n, rfl⟩ | hN
  · refine ⟨rankTestCircuit n (a n), ?_, ?_, ?_⟩
    · rw [slice_truthTableLanguage, rankProperty_apply]
      exact computes_rankTestCircuit n (a n)
    · dsimp only
      rw [Nat.log_pow one_lt_two n]
      exact (depth_rankTestCircuit_le n (a n)).trans (Nat.le_add_right _ _)
    · exact (size_rankTestCircuit_le n (a n)).trans (Nat.le_add_right _ _)
  · refine ⟨Circuit.oneGate (Op.const false) Fin.elim0, fun x => ?_, by simp, by simp⟩
    ext o
    fin_cases o
    simp only [Circuit.eval_oneGate, interpretation, single, Bool.false_eq]
    rw [Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff]
    rintro ⟨m, hm, -⟩
    exact hN ⟨m, by simpa using hm⟩

/-- **The rank property is `NC²`-natural** along any level function: it has density at least `1/2`
(`two_pow_two_pow_le_two_mul_ncard_rankTest`, hence `isLarge_rankProperty`), and its truth tables
are decided in `NC 2`. Along the middle level it is also useful against `AC⁰[2]`
(`Cslib.Circuits.Boolean.Razborov.isNatural_NC_two_and_isUseful_AC0Mod_two_rankProperty`). -/
theorem isNatural_NC_two_rankProperty (a : ℕ → ℕ) : IsNatural (NC 2) (rankProperty a) :=
  ⟨rankProperty a, fun _ => le_rfl, isLarge_rankProperty a,
    truthTableLanguage_rankProperty_mem_NC_two a⟩

/-! ### Concrete regression witnesses -/

-- Non-vacuous `NC²` circuit witness on `n = 3, a = 1`: accepts the identity witness `exactWeight 2`
-- and rejects the constant-false function within the certified depth and size bounds.
private example :
    (rankTestCircuit 3 1).eval interpretation (truthTable 3 (exactWeight 2)) 0 = true := by
  have h := congrFun (computes_rankTestCircuit 3 1 (truthTable 3 (exactWeight 2))) 0
  simpa [single, truthTableTest_truthTable_eq_true_iff] using h.trans
    (truthTableTest_truthTable_eq_true_iff.mpr (exactWeight_mem_rankTest 1))

private example :
    (rankTestCircuit 3 1).eval interpretation (truthTable 3 fun _ => false) 0 = false := by
  have h := congrFun (computes_rankTestCircuit 3 1 (truthTable 3 fun _ => false)) 0
  rw [h, single, Bool.eq_false_iff, ne_eq, truthTableTest_truthTable_eq_true_iff, mem_rankTest]
  have hz : (zeroSumMatrix 1 fun x => bitVal (ZMod 2) ((fun _ => false : BooleanFunction 3) x)) =
      0 := by
    ext I J
    simp only [zeroSumMatrix_apply, bitVal_false, Finset.sum_const_zero, Matrix.zero_apply]
  rw [hz, Matrix.rank_zero]
  decide

-- Concrete depth and size witness for `rankTestCircuit 3 1`.
private example :
    (rankTestCircuit 3 1).depth ≤ 280 * (3 + 1) ^ 2 ∧
    (rankTestCircuit 3 1).size ≤ 14000000 * (2 ^ 3) ^ 16 :=
  ⟨depth_rankTestCircuit_le 3 1, size_rankTestCircuit_le 3 1⟩

-- Concrete symmetric-matrix witness for `le_rank_iff_exists_principalMinorSum_ne_zero` and
-- `mulmuleyRankCircuit` on the rank-1 nilpotent matrix `![![1, 1], ![1, 1]]` over `ZMod 2`.
private example :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![1, 1], ![1, 1]]
    1 ≤ A.rank ↔ ∃ j : Fin 15, 5 ≤ j.val ∧
      (∑ S : Finset (Fin 2) with ∑ i ∈ S, (5 + i.val) = j.val,
        (A.submatrix (Subtype.val : S → Fin 2) Subtype.val).det) ≠ 0 :=
  le_rank_iff_exists_principalMinorSum_ne_zero
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) 1

private example :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![1, 1], ![1, 1]]
    A * A = 0 ∧
    (mulmuleyRankCircuit 2 1).eval interpretation (fun _ => true) 0 = true ∧
    (mulmuleyRankCircuit 2 2).eval interpretation (fun _ => true) 0 = false := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![1, 1], ![1, 1]]
  have hsym : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hbits : ∀ u v : Fin 2, (fun _ => true) (finProdFinEquiv (u, v)) = bitEquiv (A u v) :=
    fun u v => by fin_cases u <;> fin_cases v <;> rfl
  have hge : 1 ≤ A.rank := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h := congrFun (congrFun (Matrix.rank_eq_zero_iff.mp h0) 0) 0
    simp [A] at h
  have hle : A.rank ≤ 1 := by
    let B : Matrix (Fin 2) (Fin 1) (ZMod 2) := ![![1], ![1]]
    let C : Matrix (Fin 1) (Fin 2) (ZMod 2) := ![![1, 1]]
    have hfac : A = B * C := by ext i j; fin_cases i <;> fin_cases j <;> decide
    exact hfac ▸ (Matrix.rank_mul_le_left B C).trans
      ((rank_le_card_width B).trans_eq (Fintype.card_fin 1))
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> decide, ?_, ?_⟩
  · rw [eval_mulmuleyRankCircuit A hsym 1 _ hbits, decide_eq_true_eq]
    exact hge
  · rw [eval_mulmuleyRankCircuit A hsym 2 _ hbits, decide_eq_false_iff_not]
    omega

-- Concrete symmetry-necessity witness: `![![0, 1], ![0, 0]]` over `ZMod 2` has rank 1,
-- yet every nonempty principal minor is zero.
private example :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![0, 1], ![0, 0]]
    A.rank = 1 ∧ ∀ S : Finset (Fin 2), S.Nonempty →
      (A.submatrix (Subtype.val : S → Fin 2) Subtype.val).det = 0 := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![0, 1], ![0, 0]]
  refine ⟨?_, fun S hS => ?_⟩
  · have hge : 1 ≤ A.rank := by
      by_contra h0
      have hz := Matrix.rank_eq_zero_iff.mp (show A.rank = 0 by omega)
      have := congrFun (congrFun hz 0) 1
      simp [A] at this
    have hle : A.rank ≤ 1 := by
      have hdet : A.det = 0 := by decide
      by_contra hgt
      have h2 : A.rank = Fintype.card (Fin 2) :=
        le_antisymm (rank_le_card_width A) (by rw [Fintype.card_fin]; omega)
      obtain ⟨B, hB⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card h2
      have := congrArg Matrix.det hB
      simp [Matrix.det_mul, hdet] at this
    exact le_antisymm hle hge
  · revert S hS
    decide

end Cslib.Circuits.Boolean.Razborov
