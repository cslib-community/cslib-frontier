/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# White-box local-consistency estimation for read-once branching programs from hitting sets

Formalizes the mathematical core of Cheng and Hoza's conversion of hitting sets for standard-order
read-once branching programs (`Cslib.BranchingPrograms.ReadOnceProgram`) into two-sided acceptance
probability estimators [ChengHoza2020], [ChengHoza2022]:

1. **Acceptance probabilities, padding, and sequential-OR error reduction**:
   `ReadOnceProgram.acceptProb` measures the uniform acceptance probability of a binary read-once
   branching program; `ReadOnceProgram.pad` embeds any length-`L`, width-`w` program into a
   length-`n`, width-`n` program (`L ≤ n`, `w ≤ n`) with identical acceptance probability; and
   `ReadOnceProgram.repeatOr` executes `k` independent copies sequentially using `w + 1` states,
   amplifying acceptance probability from `p` to `1 - (1 - p) ^ k` and giving HSG error reduction
   (`hittingSet_error_reduction`).
2. **Layered directed Laplacian and exact walk probabilities**:
   For `P : ReadOnceProgram L S Bool`, the layered transition matrix `P.layeredTransMatrix` on
   `LayeredVertex L S := Fin (L + 1) × S` is nilpotent (`(P.layeredTransMatrix) ^ (L + 1) = 0`),
   and the directed Laplacian `P.layeredLaplacian := 1 - P.layeredTransMatrix` has exact inverse
   `P.walkProbMatrix` (`P.layeredLaplacian_mul_walkProbMatrix`), whose entry `((i, s), (j, t))` is
   the uniform walk probability from `(i, s)` to `(j, t)` (`P.walkProb`).
3. **Local consistency ↔ accuracy equivalence and Richardson boosting** [ChengHoza2020, Section 2],
   [ChengHoza2022]:
   For every candidate matrix `A`, the residual `1 - P.layeredLaplacian * A` and the global error
   `P.walkProbMatrix - A` satisfy the two-sided norm bounds
   `matrixMaxNorm (1 - L * A) ≤ 2 * matrixMaxNorm (L⁻¹ - A)` and
   `matrixMaxNorm (L⁻¹ - A) ≤ (L + 1) * matrixMaxNorm (1 - L * A)` (and the row-`ℓ¹` form
   `matrixRowL1Norm (1 - L * A) ≤ 2 * N * matrixMaxNorm (L⁻¹ - A)` and
   `matrixMaxNorm (L⁻¹ - A) ≤ (L + 1) * matrixRowL1Norm (1 - L * A)`).
   Richardson iteration `richardsonApprox L A k := A * ∑ j < k, (1 - L * A) ^ j` satisfies the
   exact residual-power identity `1 - L * richardsonApprox L A k = (1 - L * A) ^ k` and geometric
   row-`ℓ¹` error decay.
4. **Empirical walk matrix, Chebyshev completeness, and the accuracy-verifier ROBP**:
   Partitioning `N² · m · L` bits into `N²` disjoint blocks of `m` length-`L` samples yields the
   empirical inverse-Laplacian approximation `empiricalWalkMatrix P eV m x`. By finite-sum
   Chebyshev's inequality, a uniform input `x` achieves `matrixMaxNorm (L⁻¹ - A(x)) ≤ γ` with
   probability at least `1 - N² / (4 * m * γ²)` (`chebyshev_empiricalWalkMatrix_good_ge`).
   Because disjoint `(u, v)` blocks are read sequentially, the non-uniform accuracy predicate
   `matrixMaxNorm (L⁻¹ - A(x)) ≤ γ` is decided by a standard-order read-once branching program
   `accuracyVerifierROBP P eV m γ` of width `(m + 1) * |S| + 1`
   (`eval_accuracyVerifierROBP_iff`). Combining these yields `chengHoza_estimate_of_hittingSet`:
   any hitting set for width-`((m + 1) * |S| + 1)` ROBPs contains a locally consistent witness `x`,
   and every locally consistent `x` estimates `P.acceptProb` within `± δ`.

## Main definitions

* `Cslib.BranchingPrograms.ReadOnceProgram.acceptCount`,
  `Cslib.BranchingPrograms.ReadOnceProgram.acceptProb`: uniform acceptance count and probability.
* `Cslib.BranchingPrograms.ReadOnceProgram.pad`: embedding into a square width-`n`, length-`n`
  program.
* `Cslib.BranchingPrograms.ReadOnceProgram.repeatOr`: width-`(w + 1)` sequential `k`-fold OR.
* `Cslib.BranchingPrograms.LayeredVertex`, `Cslib.BranchingPrograms.ReadOnceProgram.walkProb`,
  `Cslib.BranchingPrograms.ReadOnceProgram.layeredTransMatrix`,
  `Cslib.BranchingPrograms.ReadOnceProgram.layeredLaplacian`,
  `Cslib.BranchingPrograms.ReadOnceProgram.walkProbMatrix`: layered Markov walk and directed
  Laplacian.
* `Cslib.BranchingPrograms.matrixMaxNorm`, `Cslib.BranchingPrograms.matrixRowL1Norm`,
  `Cslib.BranchingPrograms.richardsonApprox`: entrywise max norm, row-`ℓ¹` operator norm, and
  Richardson approximate inverse.
* `Cslib.BranchingPrograms.blockIndex`,
  `Cslib.BranchingPrograms.ReadOnceProgram.empiricalWalkCount`,
  `Cslib.BranchingPrograms.ReadOnceProgram.empiricalWalkMatrix`,
  `Cslib.BranchingPrograms.ReadOnceProgram.empiricalAcceptProb`,
  `Cslib.BranchingPrograms.ReadOnceProgram.accuracyVerifierROBP`: empirical inverse-Laplacian
  candidate and its width-`((m + 1) * w + 1)` accuracy-testing ROBP.

## Main results

* `Cslib.BranchingPrograms.ReadOnceProgram.acceptProb_pad`: padding preserves acceptance
  probability.
* `Cslib.BranchingPrograms.ReadOnceProgram.acceptProb_repeatOr`,
  `Cslib.BranchingPrograms.hittingSet_error_reduction`: sequential-OR amplification and HSG error
  reduction.
* `Cslib.BranchingPrograms.ReadOnceProgram.layeredLaplacian_mul_walkProbMatrix`,
  `Cslib.BranchingPrograms.ReadOnceProgram.layeredTransMatrix_pow_eq_zero`: exact inverse-Laplacian
  identity and nilpotency.
* `Cslib.BranchingPrograms.ReadOnceProgram.chengHoza_maxNorm_sandwich`,
  `Cslib.BranchingPrograms.ReadOnceProgram.chengHoza_rowL1Norm_sandwich`: local-consistency ↔
  accuracy norm equivalences.
* `Cslib.BranchingPrograms.one_sub_mul_richardsonApprox`,
  `Cslib.BranchingPrograms.matrixRowL1Norm_one_sub_mul_richardsonApprox_le`: Richardson residual
  powering and geometric decay.
* `Cslib.BranchingPrograms.ReadOnceProgram.chebyshev_empiricalWalkMatrix_good_ge`: Chebyshev
  completeness bound `1 - N² / (4 * m * γ²)`.
* `Cslib.BranchingPrograms.ReadOnceProgram.eval_accuracyVerifierROBP_iff`: exact equivalence of
  `accuracyVerifierROBP` with `matrixMaxNorm (L⁻¹ - A(x)) ≤ γ`.
* `Cslib.BranchingPrograms.ReadOnceProgram.chengHoza_estimate_of_hittingSet`: white-box
  hitting-set-to-expectation-estimation theorem.

## References

* [K. Cheng, W. M. Hoza, *Hitting Sets Give Two-Sided Derandomization of Small Space*]
  [ChengHoza2020]
* [K. Cheng, W. M. Hoza, *Hitting Sets Give Two-Sided Derandomization of Small Space*]
  [ChengHoza2022]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Matrix
open scoped BigOperators

private theorem nat_mul_add_div_right {a b c : ℕ} (hc : c < b) : (a * b + c) / b = a := by
  have hb : 0 < b := Nat.zero_lt_of_lt hc
  rw [Nat.mul_comm a b, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, Nat.add_zero]

private theorem nat_mul_add_mod_right {a b c : ℕ} (hc : c < b) : (a * b + c) % b = c := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]

private theorem nat_mul_div_add_mod (a b : ℕ) : a / b * b + a % b = a := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod a b

private theorem card_sub_filter {T : Type*} [Fintype T] (p : T → Prop) [DecidablePred p] :
    Fintype.card T - (Finset.univ.filter p).card = (Finset.univ.filter fun a => ¬ p a).card := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset T)) p
  rw [Finset.card_univ] at h
  omega

/-! ### 1. Acceptance probability, padding, and sequential-OR error reduction -/

namespace ReadOnceProgram

variable {L : ℕ} {S : Type*}

/-- State reached by `P` after reading the first `t` letters of `x`, remaining unchanged after
step `L`. -/
@[expose] def prefixState {X : Type*} (P : ReadOnceProgram L S X) : ℕ → (Fin L → X) → S
  | 0, _ => P.start
  | t + 1, x => if h : t < L then P.step ⟨t, h⟩ (P.prefixState t x) (x ⟨t, h⟩)
      else P.prefixState t x

@[simp] theorem prefixState_zero {X : Type*} (P : ReadOnceProgram L S X) (x : Fin L → X) :
    P.prefixState 0 x = P.start := rfl

theorem prefixState_succ {X : Type*} (P : ReadOnceProgram L S X) (t : ℕ) (x : Fin L → X) :
    P.prefixState (t + 1) x =
      if h : t < L then P.step ⟨t, h⟩ (P.prefixState t x) (x ⟨t, h⟩) else P.prefixState t x :=
  rfl

theorem prefixState_length {X : Type*} (P : ReadOnceProgram L S X) (x : Fin L → X) :
    P.prefixState L x = P.finalState x := by
  have h : ∀ t (ht : t ≤ L),
      P.prefixState t x =
        Fin.foldl t
          (fun s i => P.step ⟨i.val, i.isLt.trans_le ht⟩ s (x ⟨i.val, i.isLt.trans_le ht⟩))
          P.start := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [prefixState_succ, dite_eq_left (Nat.lt_of_succ_le ht), ih (Nat.le_of_succ_le ht),
        Fin.foldl_succ_last]
      rfl
  exact h L le_rfl

/-- The number of binary inputs of length `L` accepted by `P`. -/
@[expose] def acceptCount (P : ReadOnceProgram L S Bool) : ℕ :=
  (Finset.univ.filter fun x : Fin L → Bool => P.eval x = true).card

/-- The uniform acceptance probability of `P` over `{0, 1} ^ L`. -/
@[expose] noncomputable def acceptProb (P : ReadOnceProgram L S Bool) : ℝ :=
  (P.acceptCount : ℝ) / 2 ^ L

theorem acceptCount_le (P : ReadOnceProgram L S Bool) : P.acceptCount ≤ 2 ^ L := by
  unfold acceptCount
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem acceptProb_nonneg (P : ReadOnceProgram L S Bool) : 0 ≤ P.acceptProb := by
  unfold acceptProb
  positivity

theorem acceptProb_le_one (P : ReadOnceProgram L S Bool) : P.acceptProb ≤ 1 := by
  unfold acceptProb
  rw [div_le_one (by positivity : (0 : ℝ) < 2 ^ L)]
  exact_mod_cast P.acceptCount_le

theorem acceptProb_pos_iff (P : ReadOnceProgram L S Bool) :
    0 < P.acceptProb ↔ ∃ x : Fin L → Bool, P.eval x = true := by
  unfold acceptProb
  rw [div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ L), Nat.cast_pos, acceptCount,
    Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Padding a read-once program**: embeds a length-`L`, width-`|S|` program `P` into a standard
length-`n`, width-`n` program on `Fin n` whenever `L ≤ n` and `Fintype.card S ≤ n`, preserving
outputs on the prefix of length `L` and leaving unused states and trailing steps inert. -/
noncomputable def pad [Fintype S] (P : ReadOnceProgram L S Bool) {n : ℕ}
    (_hL : L ≤ n) (hw : Fintype.card S ≤ n) : ReadOnceProgram n (Fin n) Bool :=
  let e := Fintype.equivFin S
  { start := ⟨(e P.start).val, (e P.start).isLt.trans_le hw⟩
    step := fun i q b =>
      if hi : i.val < L then
        if hq : q.val < Fintype.card S then
          let s' := P.step ⟨i.val, hi⟩ (e.symm ⟨q.val, hq⟩) b
          ⟨(e s').val, (e s').isLt.trans_le hw⟩
        else q
      else q
    accept := fun q =>
      if hq : q.val < Fintype.card S then P.accept (e.symm ⟨q.val, hq⟩) else false }

/-- Evaluating a padded program depends only on the first `L` bits and agrees with `P`. -/
theorem eval_pad [Fintype S] (P : ReadOnceProgram L S Bool) {n : ℕ}
    (hL : L ≤ n) (hw : Fintype.card S ≤ n) (x : Fin n → Bool) :
    (P.pad hL hw).eval x = P.eval (fun j : Fin L => x ⟨j.val, j.isLt.trans_le hL⟩) := by
  let e := Fintype.equivFin S
  let xL : Fin L → Bool := fun j => x ⟨j.val, j.isLt.trans_le hL⟩
  have hpref : ∀ t ≤ n, (P.pad hL hw).prefixState t x =
      ⟨(e (P.prefixState (min t L) xL)).val,
        (e (P.prefixState (min t L) xL)).isLt.trans_le hw⟩ := by
    intro t ht
    induction t with
    | zero =>
      simp only [prefixState_zero, Nat.zero_min, pad, e]
    | succ t ih =>
      have htn : t < n := Nat.lt_of_succ_le ht
      rw [prefixState_succ, dite_eq_left htn, ih htn.le]
      by_cases htL : t < L
      · have hmin1 : min t L = t := Nat.min_eq_left htL.le
        have hmin2 : min (t + 1) L = t + 1 := Nat.min_eq_left htL
        rw [hmin1, hmin2, prefixState_succ, dite_eq_left htL]
        dsimp only [pad, e]
        rw [dite_eq_left htL, dite_eq_left (Fintype.equivFin S (P.prefixState t xL)).isLt]
        simp only [Fin.eta, Equiv.symm_apply_apply, xL]
      · have hmin1 : min t L = L := Nat.min_eq_right (Nat.le_of_not_lt htL)
        have hmin2 : min (t + 1) L = L := Nat.min_eq_right (by omega)
        rw [hmin1, hmin2]
        dsimp only [pad, e]
        rw [dite_eq_right htL]
  have hfin := hpref n le_rfl
  rw [prefixState_length, Nat.min_eq_right hL, prefixState_length] at hfin
  rw [eval, hfin]
  dsimp only [pad, e]
  rw [dite_eq_left (Fintype.equivFin S (P.finalState xL)).isLt]
  simp only [Fin.eta, Equiv.symm_apply_apply, eval, xL]

/-- Padding preserves the uniform acceptance probability. -/
theorem acceptProb_pad [Fintype S] (P : ReadOnceProgram L S Bool) {n : ℕ}
    (hL : L ≤ n) (hw : Fintype.card S ≤ n) :
    (P.pad hL hw).acceptProb = P.acceptProb := by
  let hsplit : (Fin n → Bool) ≃ (Fin L → Bool) × (Fin (n - L) → Bool) :=
    { toFun := fun x => (fun j => x ⟨j.val, j.isLt.trans_le hL⟩,
        fun j => x ⟨L + j.val, by omega⟩)
      invFun := fun p i =>
        if hi : i.val < L then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - L, by omega⟩
      left_inv := fun x => by
        funext i
        by_cases hi : i.val < L
        · simp only [dite_eq_left hi]
        · simp only [dite_eq_right hi, Nat.add_sub_cancel' (Nat.le_of_not_lt hi)]
      right_inv := fun p => by
        ext j
        · simp only [j.isLt, ↓reduceDIte]
        · have hnot : ¬ (L + j.val < L) := by omega
          simp only [dite_eq_right hnot, Nat.add_sub_cancel_left] }
  have hcard : (P.pad hL hw).acceptCount = P.acceptCount * 2 ^ (n - L) := by
    unfold acceptCount
    have hmap : (Finset.univ.filter fun x : Fin n → Bool => (P.pad hL hw).eval x = true).map
        hsplit.toEmbedding =
        (Finset.univ.filter fun y : Fin L → Bool => P.eval y = true) ×ˢ
          (Finset.univ : Finset (Fin (n - L) → Bool)) := by
      ext ⟨y, z⟩
      simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_true, eval_pad]
      have harg : (fun j : Fin L => hsplit.symm (y, z) ⟨j.val, j.isLt.trans_le hL⟩) = y := by
        funext j
        exact congrFun (congrArg Prod.fst (hsplit.apply_symm_apply (y, z))) j
      rw [harg]
    rw [← Finset.card_map hsplit.toEmbedding, hmap, Finset.card_product, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  unfold acceptProb
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ n = 2 ^ L * 2 ^ (n - L) := by
    rw [← pow_add, Nat.add_sub_cancel' hL]
  rw [hpow, mul_div_mul_right _ _ (by positivity)]

/-- **Sequential `k`-fold OR of a read-once program**: reads `k` contiguous blocks of length `L`
(`0 < L`) using `Option S` states (`none` = absorbing accept), accepting iff at least one block is
accepted by `P`. Its width is `|S| + 1`. -/
def repeatOr (P : ReadOnceProgram L S Bool) (hL : 0 < L) (k : ℕ) :
    ReadOnceProgram (k * L) (Option S) Bool where
  start := some P.start
  step := fun t st b =>
    match st with
    | none => none
    | some s =>
      let s' := P.step ⟨t.val % L, Nat.mod_lt _ hL⟩ s b
      if t.val % L + 1 = L then
        if P.accept s' then none else some P.start
      else
        some s'
  accept := Option.isNone

private theorem prefixState_repeatOr_none (P : ReadOnceProgram L S Bool) (hL : 0 < L) (k : ℕ)
    (x : Fin (k * L) → Bool) {a b : ℕ} (hab : a ≤ b)
    (ha : (P.repeatOr hL k).prefixState a x = none) :
    (P.repeatOr hL k).prefixState b x = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simpa only [Nat.add_zero] using ha
  | succ d ih =>
    rw [← Nat.add_assoc, prefixState_succ]
    split_ifs with hlt
    · rw [ih]
      rfl
    · exact ih

/-- Evaluating `P.repeatOr hL k` accepts iff some block of length `L` is accepted by `P`. -/
theorem eval_repeatOr_iff (P : ReadOnceProgram L S Bool) (hL : 0 < L) (k : ℕ)
    (x : Fin (k * L) → Bool) :
    (P.repeatOr hL k).eval x = true ↔
      ∃ r : Fin k, P.eval (fun j : Fin L => x ⟨r.val * L + j.val, by
        have hr := r.isLt
        have hj := j.isLt
        nlinarith⟩) = true := by
  let blk (r : Fin k) : Fin L → Bool := fun j => x ⟨r.val * L + j.val, by
    have hr := r.isLt
    have hj := j.isLt
    nlinarith⟩
  have hblk_step : ∀ (r : Fin k) (t : ℕ) (ht : t < L),
      (P.repeatOr hL k).prefixState (r.val * L) x = some P.start →
      (P.repeatOr hL k).prefixState (r.val * L + t) x = some (P.prefixState t (blk r)) := by
    intro r t ht hstart
    induction t with
    | zero => simpa only [Nat.add_zero, prefixState_zero] using hstart
    | succ t ih =>
      have htL : t < L := Nat.lt_of_succ_le ht.le
      have hidx : r.val * L + t < k * L := by
        have hr := r.isLt
        nlinarith
      rw [← Nat.add_assoc, prefixState_succ, dite_eq_left hidx, ih htL,
        prefixState_succ, dite_eq_left htL]
      dsimp only [repeatOr]
      have hmod : (r.val * L + t) % L = t := nat_mul_add_mod_right htL
      have hne : t + 1 ≠ L := by omega
      simp only [hmod, ite_eq_right hne, blk]
  have hblk_end : ∀ (r : Fin k),
      (P.repeatOr hL k).prefixState (r.val * L) x = some P.start →
      (P.repeatOr hL k).prefixState ((r.val + 1) * L) x =
        if P.eval (blk r) = true then none else some P.start := by
    intro r hstart
    have heq : (r.val + 1) * L = r.val * L + (L - 1) + 1 := by
      have : L - 1 + 1 = L := Nat.sub_add_cancel hL
      nlinarith
    have hlt1 : L - 1 < L := by omega
    have hidx : r.val * L + (L - 1) < k * L := by
      have hr := r.isLt
      nlinarith
    rw [heq, prefixState_succ, dite_eq_left hidx, hblk_step r (L - 1) hlt1 hstart]
    dsimp only [repeatOr]
    have hmod : (r.val * L + (L - 1)) % L = L - 1 := nat_mul_add_mod_right hlt1
    have hlast : L - 1 + 1 = L := Nat.sub_add_cancel hL
    have hfin : P.step ⟨L - 1, hlt1⟩ (P.prefixState (L - 1) (blk r)) (blk r ⟨L - 1, hlt1⟩) =
        P.finalState (blk r) := by
      have hs := P.prefixState_succ (L - 1) (blk r)
      rw [hlast, prefixState_length, dite_eq_left hlt1] at hs
      exact hs.symm
    simp only [hmod, hlast, ↓reduceIte, eval, blk] at hfin ⊢
    rw [hfin]
    rfl
  have houter : ∀ m ≤ k, (P.repeatOr hL k).prefixState (m * L) x =
      if ∃ r : Fin k, r.val < m ∧ P.eval (blk r) = true then none else some P.start := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.zero_mul, prefixState_zero, repeatOr, Nat.not_lt_zero, false_and,
        exists_false, ↓reduceIte]
    | succ m ih =>
      have hmk : m < k := Nat.lt_of_succ_le hm
      have hih := ih hmk.le
      by_cases hex : ∃ r : Fin k, r.val < m ∧ P.eval (blk r) = true
      · have hex' : ∃ r : Fin k, r.val < m + 1 ∧ P.eval (blk r) = true := by
          obtain ⟨r, hrm, hr⟩ := hex
          exact ⟨r, Nat.lt_succ_of_lt hrm, hr⟩
        rw [ite_eq_left hex']
        rw [ite_eq_left hex] at hih
        exact prefixState_repeatOr_none P hL k x (Nat.mul_le_mul_right L (Nat.le_succ m)) hih
      · rw [ite_eq_right hex] at hih
        have hend := hblk_end ⟨m, hmk⟩ hih
        rw [hend]
        by_cases hm_ev : P.eval (blk ⟨m, hmk⟩) = true
        · have hex' : ∃ r : Fin k, r.val < m + 1 ∧ P.eval (blk r) = true :=
            ⟨⟨m, hmk⟩, Nat.lt_succ_self m, hm_ev⟩
          rw [ite_eq_left hm_ev, ite_eq_left hex']
        · have hex' : ¬ ∃ r : Fin k, r.val < m + 1 ∧ P.eval (blk r) = true := by
            rintro ⟨r, hrm, hr⟩
            by_cases hlt : r.val < m
            · exact hex ⟨r, hlt, hr⟩
            · have hreq : r = ⟨m, hmk⟩ :=
                Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hrm) (not_lt.mp hlt))
              exact hm_ev (hreq ▸ hr)
          rw [ite_eq_right hm_ev, ite_eq_right hex']
  rw [eval, ← prefixState_length, houter k le_rfl]
  simp only [repeatOr]
  split_ifs with h
  · constructor
    · intro _
      obtain ⟨r, _, hr⟩ := h
      exact ⟨r, hr⟩
    · intro _
      rfl
  · constructor
    · intro hfalse
      simp at hfalse
    · rintro ⟨r, hr⟩
      exact absurd ⟨r, r.isLt, hr⟩ h

/-- The acceptance probability of the sequential `k`-fold OR is `1 - (1 - P.acceptProb) ^ k`. -/
theorem acceptProb_repeatOr (P : ReadOnceProgram L S Bool) (hL : 0 < L) (k : ℕ) :
    (P.repeatOr hL k).acceptProb = 1 - (1 - P.acceptProb) ^ k := by
  let e : (Fin (k * L) → Bool) ≃ (Fin k → Fin L → Bool) :=
    { toFun := fun x r j => x ⟨r.val * L + j.val, by
        have hr := r.isLt
        have hj := j.isLt
        nlinarith⟩
      invFun := fun y t =>
        y ⟨t.val / L, Nat.div_lt_of_lt_mul (Nat.mul_comm k L ▸ t.isLt)⟩
          ⟨t.val % L, Nat.mod_lt _ hL⟩
      left_inv := fun x => by
        funext t
        exact congrArg x (Fin.ext (nat_mul_div_add_mod t.val L))
      right_inv := fun y => by
        funext r j
        have hdiv : (r.val * L + j.val) / L = r.val := nat_mul_add_div_right j.isLt
        have hmod : (r.val * L + j.val) % L = j.val := nat_mul_add_mod_right j.isLt
        simp only [hdiv, hmod, Fin.eta] }
  have hrej : 2 ^ (k * L) - (P.repeatOr hL k).acceptCount = (2 ^ L - P.acceptCount) ^ k := by
    have h1 : 2 ^ (k * L) - (P.repeatOr hL k).acceptCount =
        (Finset.univ.filter fun x : Fin (k * L) → Bool =>
          ¬ (P.repeatOr hL k).eval x = true).card := by
      have hc := card_sub_filter (T := Fin (k * L) → Bool)
        (fun x => (P.repeatOr hL k).eval x = true)
      simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, acceptCount] using hc
    have h2 : 2 ^ L - P.acceptCount =
        (Finset.univ.filter fun y : Fin L → Bool => ¬ P.eval y = true).card := by
      have hc := card_sub_filter (T := Fin L → Bool) (fun y => P.eval y = true)
      simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, acceptCount] using hc
    rw [h1, h2]
    let R : Finset (Fin L → Bool) := Finset.univ.filter fun y => ¬ P.eval y = true
    have hmap : (Finset.univ.filter fun x : Fin (k * L) → Bool =>
        ¬ (P.repeatOr hL k).eval x = true).map e.toEmbedding =
        Fintype.piFinset (fun _ : Fin k => R) := by
      ext y
      simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, R, eval_repeatOr_iff, not_exists]
      have heq (r : Fin k) :
          (fun j : Fin L => e.symm y ⟨r.val * L + j.val, by
            have := r.isLt
            have := j.isLt
            nlinarith⟩) = y r := by
        funext j
        exact congrFun (congrFun (e.apply_symm_apply y) r) j
      exact ⟨fun h r => heq r ▸ h r, fun h r => by rw [heq r]; exact h r⟩
    rw [← Finset.card_map e.toEmbedding, hmap, Fintype.card_piFinset_const]
  have hcast : ((2 ^ (k * L) - (P.repeatOr hL k).acceptCount : ℕ) : ℝ) =
      ((2 ^ L - P.acceptCount : ℕ) : ℝ) ^ k := by exact_mod_cast hrej
  rw [Nat.cast_sub (P.repeatOr hL k).acceptCount_le, Nat.cast_sub P.acceptCount_le] at hcast
  push_cast at hcast
  unfold acceptProb
  have hpos1 : (0 : ℝ) < 2 ^ L := by positivity
  have hpos2 : (0 : ℝ) < 2 ^ (k * L) := by positivity
  rw [one_sub_div hpos1.ne', div_pow, ← pow_mul, mul_comm L k, ← hcast, sub_div,
    div_self hpos2.ne']
  ring

end ReadOnceProgram

/-- **Hitting-set error reduction for read-once branching programs** [ChengHoza2020]:
if `H` is a `δ`-hitting set for length-`(k * L)`, width-`(w + 1)` ROBPs and `δ < 1 - (1 - ε) ^ k`,
then slicing each element of `H` into its `k` contiguous blocks of length `L` yields an
`ε`-hitting set for length-`L`, width-`w` ROBPs. -/
theorem hittingSet_error_reduction {L k : ℕ} (hL : 0 < L) {S : Type*}
    {δ ε : ℝ} (hamp : δ < 1 - (1 - ε) ^ k)
    {H : Finset (Fin (k * L) → Bool)}
    (hH : ∀ Q : ReadOnceProgram (k * L) (Option S) Bool,
      δ < Q.acceptProb → ∃ x ∈ H, Q.eval x = true)
    (P : ReadOnceProgram L S Bool) (hP : ε ≤ P.acceptProb) :
    ∃ x ∈ H, ∃ r : Fin k,
      P.eval (fun j : Fin L => x ⟨r.val * L + j.val, by
        have hr := r.isLt; have hj := j.isLt; nlinarith⟩) = true := by
  have hprob : δ < (P.repeatOr hL k).acceptProb := by
    rw [P.acceptProb_repeatOr hL k]
    have h1 : 1 - P.acceptProb ≤ 1 - ε := by linarith
    have h0 : 0 ≤ 1 - P.acceptProb := by linarith [P.acceptProb_le_one]
    have hpow : (1 - P.acceptProb) ^ k ≤ (1 - ε) ^ k := pow_le_pow_left₀ h0 h1 k
    linarith
  obtain ⟨x, hxH, hxeval⟩ := hH (P.repeatOr hL k) hprob
  obtain ⟨r, hr⟩ := (P.eval_repeatOr_iff hL k x).mp hxeval
  exact ⟨x, hxH, r, hr⟩

/-! ### 2. Layered directed Laplacian and exact walk probabilities -/

/-- A layered vertex `(layer, state)` of a length-`L` read-once branching program with
states `S`. -/
abbrev LayeredVertex (L : ℕ) (S : Type*) := Fin (L + 1) × S

namespace ReadOnceProgram

variable {L : ℕ} {S : Type*}

/-- Running `P` from state `s` at layer `i` to layer `j` along the bits of `x` (returning `s` when
`j ≤ i`). -/
@[expose] def runBetween (P : ReadOnceProgram L S Bool) (i j : Fin (L + 1)) (s : S)
    (x : Fin L → Bool) : S :=
  Fin.foldl (j.val - i.val)
    (fun q t => if h : i.val + t.val < L then P.step ⟨i.val + t.val, h⟩ q (x ⟨i.val + t.val, h⟩)
      else q) s

theorem runBetween_self (P : ReadOnceProgram L S Bool) (i : Fin (L + 1)) (s : S)
    (x : Fin L → Bool) : P.runBetween i i s x = s := by
  simp only [runBetween, Nat.sub_self, Fin.foldl_zero]

theorem runBetween_zero_last (P : ReadOnceProgram L S Bool) (x : Fin L → Bool) :
    P.runBetween 0 (Fin.last L) P.start x = P.finalState x := by
  simp only [runBetween, Fin.val_zero, Fin.val_last, Nat.sub_zero, Nat.zero_add, Fin.is_lt,
    ↓reduceDIte, Fin.eta, finalState]

theorem runBetween_step (P : ReadOnceProgram L S Bool) {i j : Fin (L + 1)} (hij : i.val < j.val)
    (s : S) (x : Fin L → Bool) :
    P.runBetween i j s x =
      P.runBetween ⟨i.val + 1, by omega⟩ j
        (P.step ⟨i.val, by omega⟩ s (x ⟨i.val, by omega⟩)) x := by
  have hsub : j.val - i.val = (j.val - (i.val + 1)) + 1 := by omega
  have hiL : i.val < L := by omega
  unfold runBetween
  rw [hsub, Fin.foldl_succ]
  have h0 : (if h : i.val + (0 : Fin ((j.val - (i.val + 1)) + 1)).val < L then
      P.step ⟨i.val + (0 : Fin ((j.val - (i.val + 1)) + 1)).val, h⟩ s
        (x ⟨i.val + (0 : Fin ((j.val - (i.val + 1)) + 1)).val, h⟩) else s) =
      P.step ⟨i.val, hiL⟩ s (x ⟨i.val, hiL⟩) := by
    rw [dite_eq_left (by simp only [Fin.val_zero, Nat.add_zero]; exact hiL)]
    simp only [Fin.val_zero, Nat.add_zero]
  rw [h0]
  congr 1
  funext q t
  have heq : i.val + t.succ.val = i.val + 1 + t.val := by
    simp only [Fin.val_succ]; omega
  simp only [heq]

theorem runBetween_congr (P : ReadOnceProgram L S Bool) (i j : Fin (L + 1)) (s : S)
    {x y : Fin L → Bool}
    (hxy : ∀ k : Fin L, i.val ≤ k.val → k.val < j.val → x k = y k) :
    P.runBetween i j s x = P.runBetween i j s y := by
  unfold runBetween
  by_cases hij : i.val ≤ j.val
  · have hgen : ∀ (n : ℕ), i.val + n ≤ j.val →
        Fin.foldl n (fun q t =>
          if h : i.val + t.val < L then P.step ⟨i.val + t.val, h⟩ q (x ⟨i.val + t.val, h⟩)
          else q) s =
        Fin.foldl n (fun q t =>
          if h : i.val + t.val < L then P.step ⟨i.val + t.val, h⟩ q (y ⟨i.val + t.val, h⟩)
          else q) s := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
        simp only [Fin.val_last, Fin.val_castSucc]
        rw [ih (by omega)]
        split_ifs with hlt
        · rw [hxy ⟨i.val + n, hlt⟩ (Nat.le_add_right _ _) (by dsimp only; omega)]
        · rfl
    exact hgen (j.val - i.val) (Nat.add_sub_cancel' hij).le
  · have hzero : j.val - i.val = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hij)
    rw [hzero, Fin.foldl_zero, Fin.foldl_zero]

/-- Indicator that the walk of `P` on `x` starting from layered vertex `u` reaches `v`. -/
@[expose] def reaches [DecidableEq S] (P : ReadOnceProgram L S Bool)
    (u v : LayeredVertex L S) (x : Fin L → Bool) : Bool :=
  decide (u.1 ≤ v.1 ∧ P.runBetween u.1 v.1 u.2 x = v.2)

theorem reaches_of_gt [DecidableEq S] (P : ReadOnceProgram L S Bool)
    {u v : LayeredVertex L S} (h : v.1.val < u.1.val) (x : Fin L → Bool) :
    P.reaches u v x = false := by
  simp only [reaches, decide_eq_false_iff_not]
  intro hle
  exact absurd hle.1 (not_le.mpr h)

theorem reaches_same_layer [DecidableEq S] (P : ReadOnceProgram L S Bool)
    (i : Fin (L + 1)) (s t : S) (x : Fin L → Bool) :
    P.reaches (i, s) (i, t) x = decide (s = t) := by
  simp only [reaches, le_refl, true_and, runBetween_self]

theorem reaches_step [DecidableEq S] (P : ReadOnceProgram L S Bool)
    {u v : LayeredVertex L S} (huv : u.1.val < v.1.val) (x : Fin L → Bool) :
    P.reaches u v x =
      P.reaches (⟨u.1.val + 1, by omega⟩, P.step ⟨u.1.val, by omega⟩ u.2 (x ⟨u.1.val, by omega⟩))
        v x := by
  unfold reaches
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  have hle1 : u.1 ≤ v.1 := Fin.le_def.mpr huv.le
  have hle2 : (⟨u.1.val + 1, by omega⟩ : Fin (L + 1)) ≤ v.1 := Fin.le_def.mpr huv
  rw [runBetween_step P huv]
  simp only [hle1, hle2, true_and]

/-- The uniform walk probability from layered vertex `u` to layered vertex `v`. -/
@[expose] noncomputable def walkProb [DecidableEq S] (P : ReadOnceProgram L S Bool)
    (u v : LayeredVertex L S) : ℝ :=
  ((Finset.univ.filter fun x : Fin L → Bool => P.reaches u v x = true).card : ℝ) / 2 ^ L

theorem walkProb_nonneg [DecidableEq S] (P : ReadOnceProgram L S Bool)
    (u v : LayeredVertex L S) : 0 ≤ P.walkProb u v := by
  unfold walkProb; positivity

theorem walkProb_of_gt [DecidableEq S] (P : ReadOnceProgram L S Bool)
    {u v : LayeredVertex L S} (h : v.1.val < u.1.val) : P.walkProb u v = 0 := by
  unfold walkProb
  have hfilt : (Finset.univ.filter fun x : Fin L → Bool => P.reaches u v x = true) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, reaches_of_gt P h,
      Bool.false_eq_true, Finset.notMem_empty]
  rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]

theorem walkProb_same_layer [DecidableEq S] (P : ReadOnceProgram L S Bool)
    (i : Fin (L + 1)) (s t : S) :
    P.walkProb (i, s) (i, t) = if s = t then 1 else 0 := by
  unfold walkProb
  by_cases h : s = t
  · subst h
    have hfilt : (Finset.univ.filter fun x : Fin L → Bool => P.reaches (i, s) (i, s) x = true) =
        Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, reaches_same_layer, decide_true]
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ite_eq_left rfl, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  · have hfilt : (Finset.univ.filter fun x : Fin L → Bool => P.reaches (i, s) (i, t) x = true) =
        ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, reaches_same_layer,
        decide_eq_true_eq, h, Finset.notMem_empty]
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div, ite_eq_right h]

private theorem card_filter_coord_eq_half {n : ℕ} (i₀ : Fin n) (b : Bool)
    (q : (Fin n → Bool) → Prop) [DecidablePred q]
    (hind : ∀ x : Fin n → Bool, q (Function.update x i₀ (!x i₀)) ↔ q x) :
    2 * (Finset.univ.filter fun x : Fin n → Bool => x i₀ = b ∧ q x).card =
      (Finset.univ.filter q).card := by
  let S_b := Finset.univ.filter fun x : Fin n → Bool => x i₀ = b ∧ q x
  let S_nb := Finset.univ.filter fun x : Fin n → Bool => x i₀ = !b ∧ q x
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => Function.update x i₀ (!x i₀)
      invFun := fun x => Function.update x i₀ (!x i₀)
      left_inv := fun x => by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp only [Function.update_self, Bool.not_not]
        · simp only [Function.update_of_ne hj]
      right_inv := fun x => by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp only [Function.update_self, Bool.not_not]
        · simp only [Function.update_of_ne hj] }
  have hcard_eq : S_b.card = S_nb.card := by
    have hmap : S_b.map flip.toEmbedding = S_nb := by
      ext x
      simp only [Finset.mem_map_equiv, S_b, S_nb, Finset.mem_filter, Finset.mem_univ, true_and,
        flip, Equiv.coe_fn_symm_mk, Function.update_self, hind]
      cases hx : x i₀ <;> cases b <;> simp
    rw [← Finset.card_map flip.toEmbedding, hmap]
  have hunion : S_b ∪ S_nb = Finset.univ.filter q := by
    ext x
    simp only [Finset.mem_union, S_b, S_nb, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hx : x i₀ <;> cases b <;> simp
  have hdisj : Disjoint S_b S_nb := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S_b, S_nb, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    rw [hx1.1] at hx2
    cases b <;> simp at hx2
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq, two_mul]

/-- One-step Markov recurrence for `walkProb` whenever `u.1 < v.1`. -/
theorem walkProb_step [DecidableEq S] (P : ReadOnceProgram L S Bool)
    {u v : LayeredVertex L S} (huv : u.1.val < v.1.val) :
    P.walkProb u v =
      (P.walkProb (⟨u.1.val + 1, by omega⟩, P.step ⟨u.1.val, by omega⟩ u.2 false) v +
       P.walkProb (⟨u.1.val + 1, by omega⟩, P.step ⟨u.1.val, by omega⟩ u.2 true) v) / 2 := by
  have hiL : u.1.val < L := by omega
  let i₀ : Fin L := ⟨u.1.val, hiL⟩
  let uNext (b : Bool) : LayeredVertex L S :=
    (⟨u.1.val + 1, by omega⟩, P.step i₀ u.2 b)
  have hsplit : (Finset.univ.filter fun x : Fin L → Bool => P.reaches u v x = true).card =
      (Finset.univ.filter fun x : Fin L → Bool =>
        x i₀ = false ∧ P.reaches (uNext false) v x = true).card +
      (Finset.univ.filter fun x : Fin L → Bool =>
        x i₀ = true ∧ P.reaches (uNext true) v x = true).card := by
    let A := Finset.univ.filter fun x : Fin L → Bool =>
      x i₀ = false ∧ P.reaches (uNext false) v x = true
    let B := Finset.univ.filter fun x : Fin L → Bool =>
      x i₀ = true ∧ P.reaches (uNext true) v x = true
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
      rw [hxA.1] at hxB
      exact Bool.false_ne_true hxB.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B,
      reaches_step P huv]
    cases x i₀ <;> simp [uNext, i₀]
  have hind (b : Bool) (x : Fin L → Bool) :
      (P.reaches (uNext b) v (Function.update x i₀ (!x i₀)) = true) ↔
        (P.reaches (uNext b) v x = true) := by
    simp only [reaches, decide_eq_true_eq]
    have hcongr : P.runBetween (uNext b).1 v.1 (uNext b).2 (Function.update x i₀ (!x i₀)) =
        P.runBetween (uNext b).1 v.1 (uNext b).2 x :=
      P.runBetween_congr _ _ _ fun k hk _ => by
        have hne : k ≠ i₀ := fun heq => by
          subst heq
          dsimp only [uNext, i₀] at hk
          omega
        exact Function.update_of_ne hne _ _
    rw [hcongr]
  have hf := card_filter_coord_eq_half i₀ false
    (fun x => P.reaches (uNext false) v x = true) (hind false)
  have ht := card_filter_coord_eq_half i₀ true
    (fun x => P.reaches (uNext true) v x = true) (hind true)
  have h2 : 2 * (Finset.univ.filter fun x : Fin L → Bool => P.reaches u v x = true).card =
      (Finset.univ.filter fun x : Fin L → Bool => P.reaches (uNext false) v x = true).card +
      (Finset.univ.filter fun x : Fin L → Bool => P.reaches (uNext true) v x = true).card := by
    omega
  have h2R :
      (2 : ℝ) *
        ((Finset.univ.filter fun x : Fin L → Bool => P.reaches u v x = true).card : ℝ) =
      ((Finset.univ.filter fun x : Fin L → Bool => P.reaches (uNext false) v x = true).card : ℝ) +
      ((Finset.univ.filter fun x : Fin L → Bool =>
        P.reaches (uNext true) v x = true).card : ℝ) := by
    exact_mod_cast h2
  unfold walkProb
  have hpos : (0 : ℝ) < 2 ^ L := by positivity
  field_simp [hpos.ne']
  linarith

/-- The uniform walk probabilities from `u` to a fixed layer `j ≥ u.1` sum to `1`. -/
theorem sum_walkProb_layer [Fintype S] [DecidableEq S] (P : ReadOnceProgram L S Bool)
    (u : LayeredVertex L S) (j : Fin (L + 1)) (huj : u.1 ≤ j) :
    ∑ t : S, P.walkProb u (j, t) = 1 := by
  unfold walkProb
  rw [← Finset.sum_div]
  have hpart : ∑ t : S,
      (Finset.univ.filter fun x : Fin L → Bool => P.reaches u (j, t) x = true).card = 2 ^ L := by
    have hbiU : (Finset.univ.biUnion fun t : S =>
        Finset.univ.filter fun x : Fin L → Bool => P.reaches u (j, t) x = true) = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, reaches,
        decide_eq_true_eq, huj, iff_true]
      exact ⟨P.runBetween u.1 j u.2 x, rfl⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset S) fun t =>
        Finset.univ.filter fun x : Fin L → Bool => P.reaches u (j, t) x = true := by
      intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, reaches,
        decide_eq_true_eq] at hx1 hx2
      exact hne (hx1.2.symm.trans hx2.2)
    rw [← Finset.card_biUnion hdisj, hbiU, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  rw [← Nat.cast_sum, hpart, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

/-- The sum of all walk probabilities leaving layered vertex `u` is at most `L + 1`. -/
theorem sum_walkProb_le [Fintype S] [DecidableEq S] (P : ReadOnceProgram L S Bool)
    (u : LayeredVertex L S) :
    ∑ v : LayeredVertex L S, P.walkProb u v ≤ L + 1 := by
  rw [Fintype.sum_prod_type]
  calc ∑ j : Fin (L + 1), ∑ t : S, P.walkProb u (j, t)
      ≤ ∑ _j : Fin (L + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : u.1 ≤ j
        · rw [P.sum_walkProb_layer u j hj]
        · have hgt : j.val < u.1.val := not_le.mp hj
          have h0 : ∑ t : S, P.walkProb u (j, t) = 0 :=
            Finset.sum_eq_zero fun t _ => P.walkProb_of_gt hgt
          rw [h0]
          norm_num
    _ = L + 1 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one]

/-- The acceptance probability of `P` equals the sum of `walkProb` from `(0, P.start)` to all
accepting final vertices `(Fin.last L, t)`. -/
theorem acceptProb_eq_sum_walkProb [Fintype S] [DecidableEq S] (P : ReadOnceProgram L S Bool) :
    P.acceptProb = ∑ t : S, if P.accept t then P.walkProb (0, P.start) (Fin.last L, t) else 0 := by
  unfold acceptProb walkProb acceptCount
  have hsum : (∑ t : S, if P.accept t then
      ((Finset.univ.filter fun x : Fin L → Bool =>
        P.reaches (0, P.start) (Fin.last L, t) x = true).card : ℝ) / 2 ^ L else 0) =
      (∑ t ∈ Finset.univ.filter fun t : S => P.accept t = true,
        ((Finset.univ.filter fun x : Fin L → Bool =>
          P.reaches (0, P.start) (Fin.last L, t) x = true).card : ℝ)) / 2 ^ L := by
    rw [Finset.sum_div, Finset.sum_filter]
  rw [hsum]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  have hbiU : ((Finset.univ.filter fun t : S => P.accept t = true).biUnion fun t =>
      Finset.univ.filter fun x : Fin L → Bool =>
        P.reaches (0, P.start) (Fin.last L, t) x = true) =
      Finset.univ.filter fun x : Fin L → Bool => P.eval x = true := by
    ext x
    rw [Finset.mem_biUnion, Finset.mem_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, reaches, decide_eq_true_eq,
      runBetween_zero_last, eval]
    constructor
    · rintro ⟨t, ht, -, hreq⟩
      rw [hreq]
      exact ht
    · intro hx
      exact ⟨P.finalState x, hx, Fin.zero_le _, rfl⟩
  have hdisj : Set.PairwiseDisjoint
      (Finset.univ.filter fun t : S => P.accept t = true : Finset S) fun t =>
      Finset.univ.filter fun x : Fin L → Bool =>
        P.reaches (0, P.start) (Fin.last L, t) x = true := by
    intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, reaches, decide_eq_true_eq] at hx1 hx2
    exact hne (hx1.2.symm.trans hx2.2)
  rw [← Finset.card_biUnion hdisj, hbiU]

/-- The layered Markov transition matrix `W` of `P` on `LayeredVertex L S`. -/
@[expose] noncomputable def layeredTransMatrix [DecidableEq S] (P : ReadOnceProgram L S Bool) :
    Matrix (LayeredVertex L S) (LayeredVertex L S) ℝ :=
  fun u v =>
    if h : u.1.val < L then
      if v.1.val = u.1.val + 1 then
        ((if P.step ⟨u.1.val, h⟩ u.2 false = v.2 then (1 : ℝ) else 0) +
         (if P.step ⟨u.1.val, h⟩ u.2 true = v.2 then 1 else 0)) / 2
      else 0
    else 0

/-- The directed Laplacian `L_P = I - W` of `P`. -/
@[expose] noncomputable def layeredLaplacian [DecidableEq S] (P : ReadOnceProgram L S Bool) :
    Matrix (LayeredVertex L S) (LayeredVertex L S) ℝ :=
  1 - P.layeredTransMatrix

/-- The matrix of exact uniform walk probabilities `(L_P)⁻¹` of `P`. -/
@[expose] noncomputable def walkProbMatrix [DecidableEq S] (P : ReadOnceProgram L S Bool) :
    Matrix (LayeredVertex L S) (LayeredVertex L S) ℝ :=
  fun u v => P.walkProb u v

theorem layeredTransMatrix_mul_apply [Fintype S] [DecidableEq S]
    (P : ReadOnceProgram L S Bool) (A : Matrix (LayeredVertex L S) (LayeredVertex L S) ℝ)
    (u v : LayeredVertex L S) :
    (P.layeredTransMatrix * A) u v =
      if h : u.1.val < L then
        (A (⟨u.1.val + 1, by omega⟩, P.step ⟨u.1.val, h⟩ u.2 false) v +
         A (⟨u.1.val + 1, by omega⟩, P.step ⟨u.1.val, h⟩ u.2 true) v) / 2
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hu : u.1.val < L
  · rw [dite_eq_left hu]
    let j₁ : Fin (L + 1) := ⟨u.1.val + 1, by omega⟩
    have hlayer : ∀ j : Fin (L + 1), j ≠ j₁ →
        ∑ t : S, P.layeredTransMatrix u (j, t) * A (j, t) v = 0 := by
      intro j hj
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne : j.val ≠ u.1.val + 1 := fun heq => hj (Fin.ext heq)
      simp only [layeredTransMatrix, dite_eq_left hu, ite_eq_right hne, zero_mul]
    rw [Finset.sum_eq_single j₁ (fun j _ hj => hlayer j hj) (fun h => absurd (Finset.mem_univ _) h)]
    have hrow : ∑ t : S, P.layeredTransMatrix u (j₁, t) * A (j₁, t) v =
        (∑ t : S, (if P.step ⟨u.1.val, hu⟩ u.2 false = t then A (j₁, t) v else 0)) / 2 +
        (∑ t : S, (if P.step ⟨u.1.val, hu⟩ u.2 true = t then A (j₁, t) v else 0)) / 2 := by
      rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [layeredTransMatrix, dite_eq_left hu, j₁, ↓reduceIte]
      split_ifs <;> ring
    rw [hrow, Finset.sum_ite_eq, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
      ite_eq_left (Finset.mem_univ _), add_div]
  · rw [dite_eq_right hu]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
    simp only [layeredTransMatrix, dite_eq_right hu, zero_mul]

/-- Explicit entry formula for the local-consistency residual `I - L_P * A`. -/
theorem one_sub_layeredLaplacian_mul_apply [Fintype S] [DecidableEq S]
    (P : ReadOnceProgram L S Bool) (A : Matrix (LayeredVertex L S) (LayeredVertex L S) ℝ)
    (u v : LayeredVertex L S) :
    (1 - P.layeredLaplacian * A) u v =
      (if u = v then 1 else 0) - A u v +
        if h : u.1.val < L then
          (A (⟨u.1.val + 1, by omega⟩, P.step ⟨u.1.val, h⟩ u.2 false) v +
           A (⟨u.1.val + 1, by omega⟩, P.step ⟨u.1.val, h⟩ u.2 true) v) / 2
        else 0 := by
  have h1 : (1 - P.layeredLaplacian * A) u v =
      (1 : Matrix (LayeredVertex L S) (LayeredVertex L S) ℝ) u v -
        (A u v - (P.layeredTransMatrix * A) u v) := by
    simp only [layeredLaplacian, sub_mul, one_mul, Matrix.sub_apply]
  rw [h1, Matrix.one_apply, P.layeredTransMatrix_mul_apply A u v]
  ring

/-- **Exact inverse-Laplacian identity**: `L_P * walkProbMatrix = 1`. -/
theorem layeredLaplacian_mul_walkProbMatrix [Fintype S] [DecidableEq S]
    (P : ReadOnceProgram L S Bool) :
    P.layeredLaplacian * P.walkProbMatrix = 1 := by
  ext u v
  rw [layeredLaplacian, sub_mul, one_mul, Matrix.sub_apply, P.layeredTransMatrix_mul_apply,
    Matrix.one_apply]
  rcases u with ⟨i, s⟩
  rcases v with ⟨j, t⟩
  by_cases hi : i.val < L
  · rw [dite_eq_left hi]
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · have hne : ((i, s) : LayeredVertex L S) ≠ (j, t) := fun h => by
        have h1 : i.val = j.val := congrArg (fun p : LayeredVertex L S => p.1.val) h
        omega
      rw [ite_eq_right hne]
      change P.walkProb (i, s) (j, t) -
          (P.walkProb (⟨i.val + 1, by omega⟩, P.step ⟨i.val, hi⟩ s false) (j, t) +
           P.walkProb (⟨i.val + 1, by omega⟩, P.step ⟨i.val, hi⟩ s true) (j, t)) / 2 = 0
      rw [P.walkProb_step (u := (i, s)) (v := (j, t)) hij]
      ring
    · have hjeq : i = j := Fin.ext hij
      rcases hjeq with rfl
      have hgt : i.val < i.val + 1 := Nat.lt_succ_self _
      change P.walkProb (i, s) (i, t) -
          (P.walkProb (⟨i.val + 1, by omega⟩, _) (i, t) +
           P.walkProb (⟨i.val + 1, by omega⟩, _) (i, t)) / 2 = _
      rw [P.walkProb_same_layer i s t, P.walkProb_of_gt hgt, P.walkProb_of_gt hgt]
      by_cases hst : s = t
      · subst hst; simp
      · have hne : ((i, s) : LayeredVertex L S) ≠ (i, t) := fun h => hst (Prod.mk.inj h).2
        simp [hst, hne]
    · have hne : ((i, s) : LayeredVertex L S) ≠ (j, t) := fun h => by
        have h1 : i.val = j.val := congrArg (fun p : LayeredVertex L S => p.1.val) h
        omega
      have hgt2 : j.val < i.val + 1 := by omega
      change P.walkProb (i, s) (j, t) -
          (P.walkProb (⟨i.val + 1, by omega⟩, _) (j, t) +
           P.walkProb (⟨i.val + 1, by omega⟩, _) (j, t)) / 2 = _
      rw [ite_eq_right hne, P.walkProb_of_gt hij, P.walkProb_of_gt hgt2, P.walkProb_of_gt hgt2]
      ring
  · rw [dite_eq_right hi, sub_zero]
    have hiL : i.val = L := by omega
    by_cases hji : i = j
    · rcases hji with rfl
      change P.walkProb (i, s) (i, t) = _
      rw [P.walkProb_same_layer i s t]
      by_cases hst : s = t
      · subst hst; simp
      · have hne : ((i, s) : LayeredVertex L S) ≠ (i, t) := fun h => hst (Prod.mk.inj h).2
        simp [hst, hne]
    · have hjlt : j.val < i.val := by
        have := j.isLt
        have hne : i.val ≠ j.val := fun h => hji (Fin.ext h)
        omega
      have hne : ((i, s) : LayeredVertex L S) ≠ (j, t) := fun h => hji (Prod.mk.inj h).1
      change P.walkProb (i, s) (j, t) = _
      rw [P.walkProb_of_gt hjlt, ite_eq_right hne]

/-- Every step of `layeredTransMatrix ^ k` advances the layer by exactly `k`. -/
theorem layeredTransMatrix_pow_eq_zero_of_ne [Fintype S] [DecidableEq S]
    (P : ReadOnceProgram L S Bool) (k : ℕ) (u v : LayeredVertex L S)
    (h : v.1.val ≠ u.1.val + k) :
    (P.layeredTransMatrix ^ k) u v = 0 := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    have hne : u ≠ v := fun heq => h (by subst heq; omega)
    rw [ite_eq_right hne]
  | succ k ih =>
    rw [pow_succ', P.layeredTransMatrix_mul_apply]
    split_ifs with hu
    · have h1 : v.1.val ≠ (u.1.val + 1) + k := by omega
      rw [ih _ h1, ih _ h1]
      ring
    · rfl

/-- The layered transition matrix is nilpotent of index `L + 1`. -/
theorem layeredTransMatrix_pow_eq_zero [Fintype S] [DecidableEq S]
    (P : ReadOnceProgram L S Bool) :
    P.layeredTransMatrix ^ (L + 1) = 0 := by
  ext u v
  rw [Matrix.zero_apply]
  exact P.layeredTransMatrix_pow_eq_zero_of_ne (L + 1) u v (by have := v.1.isLt; omega)

/-- **Neumann series for the inverse directed Laplacian**:
`walkProbMatrix = ∑ k ∈ Finset.range (L + 1), layeredTransMatrix ^ k`. -/
theorem walkProbMatrix_eq_sum_pow [Fintype S] [DecidableEq S]
    (P : ReadOnceProgram L S Bool) :
    P.walkProbMatrix = ∑ k ∈ Finset.range (L + 1), P.layeredTransMatrix ^ k := by
  let S_sum := ∑ k ∈ Finset.range (L + 1), P.layeredTransMatrix ^ k
  have hmul : S_sum * P.layeredLaplacian = 1 := by
    have hgeom : ∀ n, (∑ k ∈ Finset.range n, P.layeredTransMatrix ^ k) *
        (1 - P.layeredTransMatrix) = 1 - P.layeredTransMatrix ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
        abel
    rw [layeredLaplacian, hgeom, P.layeredTransMatrix_pow_eq_zero, sub_zero]
  calc P.walkProbMatrix = 1 * P.walkProbMatrix := (one_mul _).symm
    _ = (S_sum * P.layeredLaplacian) * P.walkProbMatrix := by rw [hmul]
    _ = S_sum * (P.layeredLaplacian * P.walkProbMatrix) := Matrix.mul_assoc _ _ _
    _ = S_sum := by rw [P.layeredLaplacian_mul_walkProbMatrix, mul_one]

/-- Right inverse equality: `walkProbMatrix * L_P = 1`. -/
theorem walkProbMatrix_mul_layeredLaplacian [Fintype S] [DecidableEq S]
    (P : ReadOnceProgram L S Bool) :
    P.walkProbMatrix * P.layeredLaplacian = 1 := by
  rw [P.walkProbMatrix_eq_sum_pow]
  have hgeom : ∀ n, (∑ k ∈ Finset.range n, P.layeredTransMatrix ^ k) *
      (1 - P.layeredTransMatrix) = 1 - P.layeredTransMatrix ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
      abel
  rw [layeredLaplacian, hgeom, P.layeredTransMatrix_pow_eq_zero, sub_zero]

/-- The row `ℓ¹` sum of the directed Laplacian `L_P = I - W` is at most `2` at every vertex. -/
theorem row_l1_layeredLaplacian_le [Fintype S] [DecidableEq S]
    (P : ReadOnceProgram L S Bool) (u : LayeredVertex L S) :
    ∑ v : LayeredVertex L S, |P.layeredLaplacian u v| ≤ 2 := by
  have hW_nonneg (v : LayeredVertex L S) : 0 ≤ P.layeredTransMatrix u v := by
    unfold layeredTransMatrix
    split_ifs <;> positivity
  have hW_sum : ∑ v : LayeredVertex L S, P.layeredTransMatrix u v ≤ 1 := by
    let ones : Matrix (LayeredVertex L S) (LayeredVertex L S) ℝ := Matrix.of fun _ _ => 1
    have hmul := P.layeredTransMatrix_mul_apply ones u u
    have hrow : ∑ v : LayeredVertex L S, P.layeredTransMatrix u v =
        (P.layeredTransMatrix * ones) u u := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      change P.layeredTransMatrix u v = P.layeredTransMatrix u v * 1
      ring
    rw [hrow, hmul]
    change (if u.1.val < L then ((1 : ℝ) + 1) / 2 else 0) ≤ 1
    split_ifs <;> norm_num
  have hle (v : LayeredVertex L S) :
      |P.layeredLaplacian u v| ≤
        (if u = v then (1 : ℝ) else 0) + P.layeredTransMatrix u v := by
    rw [layeredLaplacian, Matrix.sub_apply, Matrix.one_apply]
    calc |(if u = v then (1 : ℝ) else 0) - P.layeredTransMatrix u v|
        ≤ |if u = v then (1 : ℝ) else 0| + |P.layeredTransMatrix u v| := abs_sub _ _
      _ = (if u = v then (1 : ℝ) else 0) + P.layeredTransMatrix u v := by
          rw [abs_of_nonneg (by split_ifs <;> norm_num), abs_of_nonneg (hW_nonneg v)]
  calc ∑ v : LayeredVertex L S, |P.layeredLaplacian u v|
      ≤ ∑ v : LayeredVertex L S, ((if u = v then (1 : ℝ) else 0) + P.layeredTransMatrix u v) :=
        Finset.sum_le_sum fun v _ => hle v
    _ = (∑ v : LayeredVertex L S, if u = v then (1 : ℝ) else 0) +
          ∑ v : LayeredVertex L S, P.layeredTransMatrix u v := Finset.sum_add_distrib
    _ = 1 + ∑ v : LayeredVertex L S, P.layeredTransMatrix u v := by
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    _ ≤ 2 := by linarith

end ReadOnceProgram

/-! ### 3. Matrix norms, local-consistency ↔ accuracy equivalence, and Richardson iteration -/

/-- Entrywise max norm `‖M‖_max = max_{u, v} |M u v|` on a nonempty finite index type. -/
@[expose] noncomputable def matrixMaxNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : ι × ι => |M p.1 p.2|

/-- Row-`ℓ¹` (`ℓ_∞`-operator) norm `‖M‖_∞ = max_u ∑_v |M u v|` on a nonempty finite index type. -/
@[expose] noncomputable def matrixRowL1Norm {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun u : ι => ∑ v : ι, |M u v|

theorem abs_apply_le_matrixMaxNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (u v : ι) : |M u v| ≤ matrixMaxNorm M :=
  Finset.le_sup' (f := fun p : ι × ι => |M p.1 p.2|) (Finset.mem_univ (u, v))

theorem matrixMaxNorm_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (M : Matrix ι ι ℝ) :
    0 ≤ matrixMaxNorm M := by
  obtain ⟨u⟩ := ‹Nonempty ι›
  exact (abs_nonneg _).trans (abs_apply_le_matrixMaxNorm M u u)

theorem matrixMaxNorm_le_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (c : ℝ) :
    matrixMaxNorm M ≤ c ↔ ∀ u v : ι, |M u v| ≤ c := by
  unfold matrixMaxNorm
  rw [Finset.sup'_le_iff]
  constructor
  · intro h u v; exact h (u, v) (Finset.mem_univ _)
  · rintro h ⟨u, v⟩ _; exact h u v

theorem row_sum_abs_le_matrixRowL1Norm {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (u : ι) : ∑ v : ι, |M u v| ≤ matrixRowL1Norm M :=
  Finset.le_sup' (f := fun x : ι => ∑ v : ι, |M x v|) (Finset.mem_univ u)

theorem matrixRowL1Norm_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (M : Matrix ι ι ℝ) :
    0 ≤ matrixRowL1Norm M := by
  obtain ⟨u⟩ := ‹Nonempty ι›
  exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (row_sum_abs_le_matrixRowL1Norm M u)

theorem matrixMaxNorm_le_matrixRowL1Norm {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) : matrixMaxNorm M ≤ matrixRowL1Norm M := by
  rw [matrixMaxNorm_le_iff]
  intro u v
  exact (Finset.single_le_sum (f := fun z => |M u z|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ v)).trans (row_sum_abs_le_matrixRowL1Norm M u)

theorem matrixRowL1Norm_le_card_mul_matrixMaxNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    matrixRowL1Norm M ≤ Fintype.card ι * matrixMaxNorm M := by
  unfold matrixRowL1Norm
  rw [Finset.sup'_le_iff]
  intro u _
  calc ∑ v : ι, |M u v|
      ≤ ∑ _v : ι, matrixMaxNorm M := Finset.sum_le_sum fun v _ => abs_apply_le_matrixMaxNorm M u v
    _ = Fintype.card ι * matrixMaxNorm M := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Submultiplicativity of the row-`ℓ¹` norm. -/
theorem matrixRowL1Norm_mul_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (A B : Matrix ι ι ℝ) :
    matrixRowL1Norm (A * B) ≤ matrixRowL1Norm A * matrixRowL1Norm B := by
  unfold matrixRowL1Norm
  rw [Finset.sup'_le_iff]
  intro u _
  calc ∑ v : ι, |(A * B) u v|
      ≤ ∑ v : ι, ∑ z : ι, |A u z| * |B z v| := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [abs_mul]
    _ = ∑ z : ι, |A u z| * ∑ v : ι, |B z v| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ z : ι, |A u z| * matrixRowL1Norm B := by
        refine Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (row_sum_abs_le_matrixRowL1Norm B z) (abs_nonneg _)
    _ = (∑ z : ι, |A u z|) * matrixRowL1Norm B := (Finset.sum_mul _ _ _).symm
    _ ≤ matrixRowL1Norm A * matrixRowL1Norm B :=
        mul_le_mul_of_nonneg_right (row_sum_abs_le_matrixRowL1Norm A u) (matrixRowL1Norm_nonneg B)

theorem matrixRowL1Norm_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : Matrix ι ι ℝ) (k : ℕ) :
    matrixRowL1Norm (E ^ k) ≤ (matrixRowL1Norm E) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    unfold matrixRowL1Norm
    rw [Finset.sup'_le_iff]
    intro u _
    have h1 : ∑ v : ι, |(1 : Matrix ι ι ℝ) u v| = 1 := by
      have : ∀ v : ι, |(1 : Matrix ι ι ℝ) u v| = if u = v then 1 else 0 := fun v => by
        rw [Matrix.one_apply]
        split_ifs <;> norm_num
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h1]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (matrixRowL1Norm_mul_le (E ^ k) E).trans
      (mul_le_mul_of_nonneg_right ih (matrixRowL1Norm_nonneg E))

/-- **Richardson iteration approximate inverse** of order `k`:
`R_k(L, A) = A * ∑ j < k, (I - L * A) ^ j`. -/
@[expose] noncomputable def richardsonApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Lmat A : Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  A * ∑ j ∈ Finset.range k, (1 - Lmat * A) ^ j

/-- **Richardson residual powering identity**: `I - L * R_k(L, A) = (I - L * A) ^ k`. -/
theorem one_sub_mul_richardsonApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Lmat A : Matrix ι ι ℝ) (k : ℕ) :
    1 - Lmat * richardsonApprox Lmat A k = (1 - Lmat * A) ^ k := by
  set E := 1 - Lmat * A with hE
  have hLA : Lmat * A = 1 - E := by rw [hE, sub_sub_cancel]
  have hsum : (1 - E) * ∑ j ∈ Finset.range k, E ^ j = 1 - E ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  rw [richardsonApprox, ← Matrix.mul_assoc, ← hE, hLA, hsum, sub_sub_cancel]

/-- **Geometric local-consistency decay under Richardson iteration**:
`‖I - L * R_k(L, A)‖_∞ ≤ ‖I - L * A‖_∞ ^ k`. -/
theorem matrixRowL1Norm_one_sub_mul_richardsonApprox_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (Lmat A : Matrix ι ι ℝ) (k : ℕ) :
    matrixRowL1Norm (1 - Lmat * richardsonApprox Lmat A k) ≤
      (matrixRowL1Norm (1 - Lmat * A)) ^ k := by
  rw [one_sub_mul_richardsonApprox]
  exact matrixRowL1Norm_pow_le _ k

namespace ReadOnceProgram

variable {L : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- **Cheng–Hoza accuracy ↔ local-consistency equivalence (max-norm form)** [ChengHoza2020],
[ChengHoza2022]: for any candidate matrix `A`,
`‖I - L_P A‖_max ≤ 2 ‖L_P⁻¹ - A‖_max` and `‖L_P⁻¹ - A‖_max ≤ (L + 1) ‖I - L_P A‖_max`. -/
theorem chengHoza_maxNorm_sandwich (P : ReadOnceProgram L S Bool)
    (A : Matrix (LayeredVertex L S) (LayeredVertex L S) ℝ) :
    letI : Nonempty (LayeredVertex L S) := ⟨(0, P.start)⟩
    matrixMaxNorm (1 - P.layeredLaplacian * A) ≤
        2 * matrixMaxNorm (P.walkProbMatrix - A) ∧
      matrixMaxNorm (P.walkProbMatrix - A) ≤
        (L + 1) * matrixMaxNorm (1 - P.layeredLaplacian * A) := by
  let _ : Nonempty (LayeredVertex L S) := ⟨(0, P.start)⟩
  constructor
  · rw [matrixMaxNorm_le_iff]
    intro u v
    have hfac : 1 - P.layeredLaplacian * A = P.layeredLaplacian * (P.walkProbMatrix - A) := by
      rw [mul_sub, P.layeredLaplacian_mul_walkProbMatrix]
    rw [hfac, Matrix.mul_apply]
    calc |∑ z, P.layeredLaplacian u z * (P.walkProbMatrix - A) z v|
        ≤ ∑ z, |P.layeredLaplacian u z| * |(P.walkProbMatrix - A) z v| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
          rw [abs_mul]
      _ ≤ ∑ z, |P.layeredLaplacian u z| * matrixMaxNorm (P.walkProbMatrix - A) :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (abs_apply_le_matrixMaxNorm _ z v) (abs_nonneg _)
      _ = (∑ z, |P.layeredLaplacian u z|) * matrixMaxNorm (P.walkProbMatrix - A) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * matrixMaxNorm (P.walkProbMatrix - A) :=
          mul_le_mul_of_nonneg_right (P.row_l1_layeredLaplacian_le u) (matrixMaxNorm_nonneg _)
  · rw [matrixMaxNorm_le_iff]
    intro u v
    have hfac : P.walkProbMatrix - A = P.walkProbMatrix * (1 - P.layeredLaplacian * A) := by
      rw [mul_sub, mul_one, ← Matrix.mul_assoc, P.walkProbMatrix_mul_layeredLaplacian, one_mul]
    rw [hfac, Matrix.mul_apply]
    calc |∑ z, P.walkProbMatrix u z * (1 - P.layeredLaplacian * A) z v|
        ≤ ∑ z, |P.walkProbMatrix u z| * |(1 - P.layeredLaplacian * A) z v| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
          rw [abs_mul]
      _ = ∑ z, P.walkProb u z * |(1 - P.layeredLaplacian * A) z v| := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [walkProbMatrix, abs_of_nonneg (P.walkProb_nonneg u z)]
      _ ≤ ∑ z, P.walkProb u z * matrixMaxNorm (1 - P.layeredLaplacian * A) :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (abs_apply_le_matrixMaxNorm _ z v) (P.walkProb_nonneg u z)
      _ = (∑ z, P.walkProb u z) * matrixMaxNorm (1 - P.layeredLaplacian * A) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (L + 1) * matrixMaxNorm (1 - P.layeredLaplacian * A) :=
          mul_le_mul_of_nonneg_right (P.sum_walkProb_le u) (matrixMaxNorm_nonneg _)

/-- **Cheng–Hoza accuracy ↔ local-consistency equivalence (row-`ℓ¹` form)** [ChengHoza2020],
[ChengHoza2022]: for any candidate matrix `A`, with `N = |LayeredVertex L S| = (L + 1) * |S|`,
`‖I - L_P A‖_∞ ≤ 2 N ‖L_P⁻¹ - A‖_max` and `‖L_P⁻¹ - A‖_max ≤ (L + 1) ‖I - L_P A‖_∞`. -/
theorem chengHoza_rowL1Norm_sandwich (P : ReadOnceProgram L S Bool)
    (A : Matrix (LayeredVertex L S) (LayeredVertex L S) ℝ) :
    letI : Nonempty (LayeredVertex L S) := ⟨(0, P.start)⟩
    matrixRowL1Norm (1 - P.layeredLaplacian * A) ≤
        2 * Fintype.card (LayeredVertex L S) * matrixMaxNorm (P.walkProbMatrix - A) ∧
      matrixMaxNorm (P.walkProbMatrix - A) ≤
        (L + 1) * matrixRowL1Norm (1 - P.layeredLaplacian * A) := by
  let _ : Nonempty (LayeredVertex L S) := ⟨(0, P.start)⟩
  obtain ⟨h1, h2⟩ := P.chengHoza_maxNorm_sandwich A
  refine ⟨?_, h2.trans
    (mul_le_mul_of_nonneg_left (matrixMaxNorm_le_matrixRowL1Norm _) (by positivity))⟩
  calc matrixRowL1Norm (1 - P.layeredLaplacian * A)
      ≤ Fintype.card (LayeredVertex L S) * matrixMaxNorm (1 - P.layeredLaplacian * A) :=
        matrixRowL1Norm_le_card_mul_matrixMaxNorm _
    _ ≤ Fintype.card (LayeredVertex L S) * (2 * matrixMaxNorm (P.walkProbMatrix - A)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = 2 * Fintype.card (LayeredVertex L S) * matrixMaxNorm (P.walkProbMatrix - A) := by ring

/-- **Richardson accuracy boosting for ROBP inverse Laplacians**:
`‖L_P⁻¹ - R_k(L_P, A)‖_max ≤ (L + 1) * ‖I - L_P A‖_∞ ^ k`. -/
theorem matrixMaxNorm_walkProbMatrix_sub_richardsonApprox_le (P : ReadOnceProgram L S Bool)
    (A : Matrix (LayeredVertex L S) (LayeredVertex L S) ℝ) (k : ℕ) :
    letI : Nonempty (LayeredVertex L S) := ⟨(0, P.start)⟩
    matrixMaxNorm (P.walkProbMatrix - richardsonApprox P.layeredLaplacian A k) ≤
      (L + 1) * (matrixRowL1Norm (1 - P.layeredLaplacian * A)) ^ k := by
  let _ : Nonempty (LayeredVertex L S) := ⟨(0, P.start)⟩
  exact (P.chengHoza_rowL1Norm_sandwich (richardsonApprox P.layeredLaplacian A k)).2.trans
    (mul_le_mul_of_nonneg_left
      (matrixRowL1Norm_one_sub_mul_richardsonApprox_le P.layeredLaplacian A k) (by positivity))

/-- Any matrix `A` with small local-consistency residual `‖I - L_P A‖_max` yields an accurate
estimate of `P.acceptProb`. -/
theorem abs_acceptEstimate_sub_acceptProb_le (P : ReadOnceProgram L S Bool)
    (A : Matrix (LayeredVertex L S) (LayeredVertex L S) ℝ) :
    letI : Nonempty (LayeredVertex L S) := ⟨(0, P.start)⟩
    |(∑ t : S, if P.accept t then A (0, P.start) (Fin.last L, t) else 0) - P.acceptProb| ≤
      Fintype.card S * (L + 1) * matrixMaxNorm (1 - P.layeredLaplacian * A) := by
  let _ : Nonempty (LayeredVertex L S) := ⟨(0, P.start)⟩
  rw [P.acceptProb_eq_sum_walkProb, ← Finset.sum_sub_distrib]
  have hmax := (P.chengHoza_maxNorm_sandwich A).2
  calc |∑ t : S, ((if P.accept t then A (0, P.start) (Fin.last L, t) else 0) -
          (if P.accept t then P.walkProb (0, P.start) (Fin.last L, t) else 0))|
      ≤ ∑ t : S, |(if P.accept t then A (0, P.start) (Fin.last L, t) else 0) -
          (if P.accept t then P.walkProb (0, P.start) (Fin.last L, t) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : S, matrixMaxNorm (P.walkProbMatrix - A) := by
        refine Finset.sum_le_sum fun t _ => ?_
        cases ht : P.accept t
        · simp only [Bool.false_eq_true, ↓reduceIte, sub_self, abs_zero]
          exact matrixMaxNorm_nonneg _
        · simp only [↓reduceIte]
          rw [abs_sub_comm]
          have h := abs_apply_le_matrixMaxNorm (P.walkProbMatrix - A) (0, P.start) (Fin.last L, t)
          simpa only [Matrix.sub_apply, walkProbMatrix] using h
    _ = Fintype.card S * matrixMaxNorm (P.walkProbMatrix - A) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ Fintype.card S * ((L + 1) * matrixMaxNorm (1 - P.layeredLaplacian * A)) :=
        mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg _)
    _ = Fintype.card S * (L + 1) * matrixMaxNorm (1 - P.layeredLaplacian * A) := by ring

end ReadOnceProgram

/-! ### 4. Empirical walk matrix, Chebyshev completeness, and accuracy-verifier ROBP -/

/-- Mixed-radix bit index `(((u * N + v) * m + r) * L + k)` into a block-structured string of
length `N * N * m * L`. -/
@[expose] def blockIndex (N m L : ℕ) (u v : Fin N) (r : Fin m) (k : Fin L) :
    Fin (N * N * m * L) :=
  ⟨(((u.val * N + v.val) * m + r.val) * L + k.val), by
    have hu := u.isLt; have hv := v.isLt; have hr := r.isLt; have hk := k.isLt
    have h1 : u.val * N + v.val < N * N := by nlinarith
    have h2 : (u.val * N + v.val) * m + r.val < N * N * m := by nlinarith
    nlinarith⟩

/-- Bijection between `(u, v, r, k)` and flat indices `Fin (N * N * m * L)`. -/
private def blockIndexEquiv {N m L : ℕ} (hN : 0 < N) (hm : 0 < m) (hL : 0 < L) :
    ((Fin N × Fin N) × (Fin m × Fin L)) ≃ Fin (N * N * m * L) where
  toFun | ((u, v), (r, k)) => blockIndex N m L u v r k
  invFun idx :=
    let k : Fin L := ⟨idx.val % L, Nat.mod_lt _ hL⟩
    let q1 := idx.val / L
    let r : Fin m := ⟨q1 % m, Nat.mod_lt _ hm⟩
    let q2 := q1 / m
    let v : Fin N := ⟨q2 % N, Nat.mod_lt _ hN⟩
    let u : Fin N := ⟨q2 / N, by
      have hidx := idx.isLt
      have hq1 : q1 < N * N * m := Nat.div_lt_of_lt_mul (by linarith)
      have hq2 : q2 < N * N := Nat.div_lt_of_lt_mul (by linarith)
      exact Nat.div_lt_of_lt_mul hq2⟩
    ((u, v), (r, k))
  left_inv q := by
    rcases q with ⟨⟨u, v⟩, ⟨r, k⟩⟩
    have hmodL := nat_mul_add_mod_right (a := (u.val * N + v.val) * m + r.val) k.isLt
    have hdivL := nat_mul_add_div_right (a := (u.val * N + v.val) * m + r.val) k.isLt
    have hmodm := nat_mul_add_mod_right (a := u.val * N + v.val) r.isLt
    have hdivm := nat_mul_add_div_right (a := u.val * N + v.val) r.isLt
    have hmodN := nat_mul_add_mod_right (a := u.val) v.isLt
    have hdivN := nat_mul_add_div_right (a := u.val) v.isLt
    simp only [blockIndex, hmodL, hdivL, hmodm, hdivm, hmodN, hdivN, Fin.eta]
  right_inv idx := by
    apply Fin.ext
    dsimp only [blockIndex]
    rw [nat_mul_div_add_mod (idx.val / L / m) N, nat_mul_div_add_mod (idx.val / L) m,
      nat_mul_div_add_mod idx.val L]

/-- Finite-sum Chebyshev inequality for the average of `m` independent uniform Bernoulli trials
on `{0, 1} ^ L`. -/
theorem chebyshev_bernoulli_avg {L m : ℕ} (hm : 0 < m) (q : (Fin L → Bool) → Bool)
    {γ : ℝ} (hγ : 0 < γ) :
    let p : ℝ := ((Finset.univ.filter fun y : Fin L → Bool => q y = true).card : ℝ) / 2 ^ L
    ((Finset.univ.filter fun Y : Fin m → Fin L → Bool =>
        γ < |((Finset.univ.filter fun r : Fin m => q (Y r) = true).card : ℝ) / m - p|).card : ℝ) /
      (2 ^ L : ℝ) ^ m ≤ 1 / (4 * m * γ ^ 2) := by
  intro p
  let f : (Fin L → Bool) → ℝ := fun y => (if q y = true then (1 : ℝ) else 0) - p
  have hcardU : (Fintype.card (Fin L → Bool) : ℝ) = 2 ^ L := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hp_nonneg : 0 ≤ p := by dsimp only [p]; positivity
  have hp_le_one : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity : (0 : ℝ) < 2 ^ L)]
    have hc : (Finset.univ.filter fun y : Fin L → Bool => q y = true).card ≤ 2 ^ L :=
      (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast hc
  have hsum_f : ∑ y : Fin L → Bool, f y = 0 := by
    dsimp only [f]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcardU]
    dsimp only [p]
    have hpos : (2 : ℝ) ^ L ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hsum_sq : ∑ y : Fin L → Bool, (f y) ^ 2 = 2 ^ L * (p * (1 - p)) := by
    have hterm : ∀ y : Fin L → Bool,
        (f y) ^ 2 = (if q y = true then (1 : ℝ) else 0) * (1 - 2 * p) + p ^ 2 := by
      intro y
      dsimp only [f]
      split_ifs <;> ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcardU]
    have hcount : ((Finset.univ.filter fun y : Fin L → Bool => q y = true).card : ℝ) =
        2 ^ L * p := by
      dsimp only [p]
      have hpos : (2 : ℝ) ^ L ≠ 0 := by positivity
      field_simp [hpos]
    rw [hcount]
    ring
  have hcoord_sum : ∀ (r₁ r₂ : Fin m),
      ∑ Y : Fin m → Fin L → Bool, f (Y r₁) * f (Y r₂) =
        if r₁ = r₂ then (2 ^ L : ℝ) ^ m * (p * (1 - p)) else 0 := by
    intro r₁ r₂
    by_cases h : r₁ = r₂
    · subst h
      rw [ite_eq_left rfl]
      let e1 : (Fin m → Fin L → Bool) ≃
          (Fin L → Bool) × ({r : Fin m // r ≠ r₁} → Fin L → Bool) :=
        { toFun := fun Y => (Y r₁, fun r => Y r.val)
          invFun := fun pair r => if hr : r = r₁ then pair.1 else pair.2 ⟨r, hr⟩
          left_inv := fun Y => by
            funext r
            by_cases hr : r = r₁
            · subst hr; simp
            · simp [hr]
          right_inv := fun pair => by
            rcases pair with ⟨y, rest⟩
            refine Prod.ext ?_ ?_
            · simp
            · funext r
              simp [r.property] }
      rw [← Equiv.sum_comp e1.symm]
      rw [Fintype.sum_prod_type]
      simp only [e1, Equiv.coe_fn_symm_mk, ↓reduceDIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← sq]
      rw [← Finset.mul_sum, hsum_sq]
      have hcard_sub : Fintype.card {r : Fin m // r ≠ r₁} = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have hu : Fintype.card {r : Fin m // r = r₁} = 1 := Fintype.card_unique
        rw [hu]
      have hcard_rest : (Fintype.card ({r : Fin m // r ≠ r₁} → Fin L → Bool) : ℝ) =
          (2 ^ L : ℝ) ^ (m - 1) := by
        rw [Fintype.card_fun, hcard_sub, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        rfl
      rw [hcard_rest]
      have hpow : (2 ^ L : ℝ) * (2 ^ L : ℝ) ^ (m - 1) = (2 ^ L : ℝ) ^ m := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      calc (2 ^ L : ℝ) ^ (m - 1) * ((2 ^ L : ℝ) * (p * (1 - p)))
          = ((2 ^ L : ℝ) * (2 ^ L : ℝ) ^ (m - 1)) * (p * (1 - p)) := by ring
        _ = (2 ^ L : ℝ) ^ m * (p * (1 - p)) := by rw [hpow]
    · rw [ite_eq_right h]
      let e2 : (Fin m → Fin L → Bool) ≃
          ((Fin L → Bool) × (Fin L → Bool)) ×
            ({r : Fin m // r ≠ r₁ ∧ r ≠ r₂} → Fin L → Bool) :=
        { toFun := fun Y => ((Y r₁, Y r₂), fun r => Y r.val)
          invFun := fun ((y₁, y₂), rest) r =>
            if h1 : r = r₁ then y₁
            else if h2 : r = r₂ then y₂
            else rest ⟨r, h1, h2⟩
          left_inv := fun Y => by
            funext r
            by_cases h1 : r = r₁
            · subst h1; simp
            · by_cases h2 : r = r₂
              · subst h2; simp [h1]
              · simp [h1, h2]
          right_inv := fun pair => by
            rcases pair with ⟨⟨y₁, y₂⟩, rest⟩
            refine Prod.ext (Prod.ext ?_ ?_) ?_
            · simp
            · simp [Ne.symm h]
            · funext r
              simp [r.property.1, r.property.2] }
      rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
      simp only [e2, Equiv.coe_fn_symm_mk, ↓reduceDIte, dite_eq_right (Ne.symm h), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [Fintype.sum_prod_type]
      have hzero : ∑ y₁ : Fin L → Bool, ∑ y₂ : Fin L → Bool,
          (Fintype.card ({r : Fin m // r ≠ r₁ ∧ r ≠ r₂} → Fin L → Bool) : ℝ) *
            (f y₁ * f y₂) = 0 := by
        refine Finset.sum_eq_zero fun y₁ _ => ?_
        have : ∀ y₂ : Fin L → Bool,
            (Fintype.card ({r : Fin m // r ≠ r₁ ∧ r ≠ r₂} → Fin L → Bool) : ℝ) *
              (f y₁ * f y₂) =
            ((Fintype.card ({r : Fin m // r ≠ r₁ ∧ r ≠ r₂} → Fin L → Bool) : ℝ) * f y₁) *
              f y₂ := fun _ => by ring
        simp only [this, ← Finset.mul_sum, hsum_f, mul_zero]
      exact hzero
  have hvar_sum : ∑ Y : Fin m → Fin L → Bool, (∑ r : Fin m, f (Y r)) ^ 2 =
      m * (2 ^ L : ℝ) ^ m * (p * (1 - p)) := by
    have hexp : ∀ Y : Fin m → Fin L → Bool,
        (∑ r : Fin m, f (Y r)) ^ 2 = ∑ r₁ : Fin m, ∑ r₂ : Fin m, f (Y r₁) * f (Y r₂) := by
      intro Y
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum _ _ _
    simp only [hexp]
    rw [Finset.sum_comm]
    calc ∑ r₁ : Fin m, ∑ Y : Fin m → Fin L → Bool, ∑ r₂ : Fin m, f (Y r₁) * f (Y r₂)
        = ∑ r₁ : Fin m, ∑ r₂ : Fin m, ∑ Y : Fin m → Fin L → Bool, f (Y r₁) * f (Y r₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r₁ : Fin m, ∑ r₂ : Fin m,
            if r₁ = r₂ then (2 ^ L : ℝ) ^ m * (p * (1 - p)) else 0 :=
          Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => hcoord_sum r₁ r₂
      _ = ∑ _r₁ : Fin m, (2 ^ L : ℝ) ^ m * (p * (1 - p)) := by
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
      _ = m * (2 ^ L : ℝ) ^ m * (p * (1 - p)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  let B := Finset.univ.filter fun Y : Fin m → Fin L → Bool =>
    γ < |((Finset.univ.filter fun r : Fin m => q (Y r) = true).card : ℝ) / m - p|
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hB_le : (B.card : ℝ) * (m * γ) ^ 2 ≤ m * (2 ^ L : ℝ) ^ m * (p * (1 - p)) := by
    calc (B.card : ℝ) * (m * γ) ^ 2
        = ∑ _Y ∈ B, (m * γ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ Y ∈ B, (∑ r : Fin m, f (Y r)) ^ 2 := by
          refine Finset.sum_le_sum fun Y hY => ?_
          have hgt :
              γ < |((Finset.univ.filter fun r : Fin m => q (Y r) = true).card : ℝ) / m - p| :=
            (Finset.mem_filter.mp hY).2
          have hsumY : ∑ r : Fin m, f (Y r) =
              ((Finset.univ.filter fun r : Fin m => q (Y r) = true).card : ℝ) - m * p := by
            dsimp only [f]
            rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
          have habs : m * γ < |∑ r : Fin m, f (Y r)| := by
            rw [hsumY]
            have heq : |((Finset.univ.filter fun r : Fin m => q (Y r) = true).card : ℝ) - m * p| =
                m * |((Finset.univ.filter fun r : Fin m => q (Y r) = true).card : ℝ) / m - p| := by
              have hmul : ((Finset.univ.filter fun r : Fin m => q (Y r) = true).card : ℝ) - m * p =
                  m * (((Finset.univ.filter fun r : Fin m =>
                    q (Y r) = true).card : ℝ) / m - p) := by
                field_simp [hm_pos.ne']
              rw [hmul, abs_mul, abs_of_pos hm_pos]
            rw [heq]
            exact mul_lt_mul_of_pos_left hgt hm_pos
          have hsq : (m * γ) ^ 2 ≤ |∑ r : Fin m, f (Y r)| ^ 2 :=
            pow_le_pow_left₀ (by positivity) habs.le 2
          rwa [sq_abs] at hsq
      _ ≤ ∑ Y : Fin m → Fin L → Bool, (∑ r : Fin m, f (Y r)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = m * (2 ^ L : ℝ) ^ m * (p * (1 - p)) := hvar_sum
  have hp_quarter : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hB_le' : (B.card : ℝ) * (m * γ) ^ 2 ≤ m * (2 ^ L : ℝ) ^ m * (1 / 4) :=
    hB_le.trans (mul_le_mul_of_nonneg_left hp_quarter (by positivity))
  have hden1 : (0 : ℝ) < (2 ^ L : ℝ) ^ m := by positivity
  have hden2 : (0 : ℝ) < 4 * m * γ ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hmul : (B.card : ℝ) * (4 * m * γ ^ 2) * m ≤ (2 ^ L : ℝ) ^ m * m := by linarith
  exact le_of_mul_le_mul_right (by linarith) hm_pos

namespace ReadOnceProgram

variable {L : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- Empirical walk count from layered vertex `u` to `v` across the `m` samples in block `(u, v)`
of `x : Fin (N * N * m * L) → Bool`. -/
@[expose] def empiricalWalkCount (P : ReadOnceProgram L S Bool)
    (eV : LayeredVertex L S ≃ Fin ((L + 1) * Fintype.card S)) (m : ℕ)
    (x : Fin (((L + 1) * Fintype.card S) *
      ((L + 1) * Fintype.card S) * m * L) → Bool)
    (u v : LayeredVertex L S) : ℕ :=
  (Finset.univ.filter fun r : Fin m =>
    P.reaches u v (fun k : Fin L =>
      x (blockIndex ((L + 1) * Fintype.card S) m L (eV u) (eV v) r k)) = true).card

/-- Empirical inverse-Laplacian approximation matrix `A(x)` with entries in `[0, 1]`. -/
@[expose] noncomputable def empiricalWalkMatrix (P : ReadOnceProgram L S Bool)
    (eV : LayeredVertex L S ≃ Fin ((L + 1) * Fintype.card S)) (m : ℕ)
    (x : Fin (((L + 1) * Fintype.card S) *
      ((L + 1) * Fintype.card S) * m * L) → Bool) :
    Matrix (LayeredVertex L S) (LayeredVertex L S) ℝ :=
  fun u v => (P.empiricalWalkCount eV m x u v : ℝ) / m

/-- Empirical acceptance probability estimate from `(0, P.start)` to accepting final states. -/
@[expose] noncomputable def empiricalAcceptProb (P : ReadOnceProgram L S Bool)
    (eV : LayeredVertex L S ≃ Fin ((L + 1) * Fintype.card S)) (m : ℕ)
    (x : Fin (((L + 1) * Fintype.card S) *
      ((L + 1) * Fintype.card S) * m * L) → Bool) : ℝ :=
  ∑ t : S, if P.accept t then P.empiricalWalkMatrix eV m x (0, P.start) (Fin.last L, t) else 0

/-- **Chebyshev completeness for the empirical inverse-Laplacian matrix** [ChengHoza2020],
[ChengHoza2022]: for a uniformly random `x`, the probability that
`‖L_P⁻¹ - A(x)‖_max ≤ γ` is at least `1 - N² / (4 * m * γ²)`, where `N = (L + 1) * |S|`. -/
theorem chebyshev_empiricalWalkMatrix_good_ge (P : ReadOnceProgram L S Bool)
    (eV : LayeredVertex L S ≃ Fin ((L + 1) * Fintype.card S))
    {m : ℕ} (hm : 0 < m) (hL : 0 < L) {γ : ℝ} (hγ : 0 < γ) :
    letI : Nonempty (LayeredVertex L S) := ⟨(0, P.start)⟩
    let N := (L + 1) * Fintype.card S
    1 - (N : ℝ) ^ 2 / (4 * m * γ ^ 2) ≤
      ((Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
          matrixMaxNorm (P.walkProbMatrix - P.empiricalWalkMatrix eV m x) ≤ γ).card : ℝ) /
        2 ^ (N * N * m * L) := by
  let _ : Nonempty (LayeredVertex L S) := ⟨(0, P.start)⟩
  intro N
  have hN : 0 < N := by
    have hS : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨P.start⟩
    exact Nat.mul_pos (Nat.succ_pos L) hS
  let eB := blockIndexEquiv hN hm hL
  have hbad_pair (u v : LayeredVertex L S) :
      ((Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
          γ < |P.walkProb u v - P.empiricalWalkMatrix eV m x u v|).card : ℝ) /
        2 ^ (N * N * m * L) ≤ 1 / (4 * m * γ ^ 2) := by
    let p₀ : Fin N × Fin N := (eV u, eV v)
    let splitX : (Fin (N * N * m * L) → Bool) ≃
        (Fin m → Fin L → Bool) × ({p : Fin N × Fin N // p ≠ p₀} → Fin m → Fin L → Bool) :=
      { toFun := fun x =>
          (fun r k => x (eB (p₀, (r, k))),
           fun p r k => x (eB (p.val, (r, k))))
        invFun := fun (Y, rest) idx =>
          let (uv, (r, k)) := eB.symm idx
          if hd : uv = p₀ then Y r k
          else rest ⟨uv, hd⟩ r k
        left_inv := fun x => by
          funext idx
          dsimp only
          split_ifs with hd
          · have h1 : (p₀, (eB.symm idx).2) = eB.symm idx := by
              ext <;> simp [hd]
            rw [h1, eB.apply_symm_apply]
          · simp only [eB.apply_symm_apply]
        right_inv := fun pair => by
          rcases pair with ⟨Y, rest⟩
          refine Prod.ext ?_ ?_
          · funext r k
            simp only [Equiv.symm_apply_apply, ↓reduceDIte]
          · funext p r k
            simp only [Equiv.symm_apply_apply, dite_eq_right p.property] }
    let badY : Finset (Fin m → Fin L → Bool) :=
      Finset.univ.filter fun Y =>
        γ < |((Finset.univ.filter fun r : Fin m => P.reaches u v (Y r) = true).card : ℝ) / m -
          P.walkProb u v|
    have hmap : (Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
        γ < |P.walkProb u v - P.empiricalWalkMatrix eV m x u v|).map splitX.toEmbedding =
        badY ×ˢ (Finset.univ : Finset ({p : Fin N × Fin N // p ≠ p₀} → Fin m → Fin L → Bool)) := by
      ext ⟨Y, rest⟩
      simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_true, badY]
      have harg : ∀ r k, splitX.symm (Y, rest) (blockIndex N m L (eV u) (eV v) r k) = Y r k := by
        intro r k
        exact congrFun (congrFun (congrArg Prod.fst (splitX.apply_symm_apply (Y, rest))) r) k
      have heq : P.empiricalWalkMatrix eV m (splitX.symm (Y, rest)) u v =
          ((Finset.univ.filter fun r : Fin m => P.reaches u v (Y r) = true).card : ℝ) / m := by
        unfold empiricalWalkMatrix empiricalWalkCount
        congr 2
        congr 1
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hf : (fun k : Fin L =>
            splitX.symm (Y, rest) (blockIndex N m L (eV u) (eV v) r k)) = Y r :=
          funext fun k => harg r k
        rw [hf]
      rw [heq, abs_sub_comm]
    have hcard_sub : Fintype.card {p : Fin N × Fin N // p ≠ p₀} = N * N - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin]
      have hu : Fintype.card {p : Fin N × Fin N // p = p₀} = 1 := Fintype.card_unique
      rw [hu]
    have hcard_rest :
        Fintype.card ({p : Fin N × Fin N // p ≠ p₀} → Fin m → Fin L → Bool) =
          2 ^ ((N * N - 1) * m * L) := by
      rw [Fintype.card_fun, hcard_sub, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]
      congr 1
      ring
    have hcard : (Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
        γ < |P.walkProb u v - P.empiricalWalkMatrix eV m x u v|).card =
        badY.card * 2 ^ ((N * N - 1) * m * L) := by
      rw [← Finset.card_map splitX.toEmbedding, hmap, Finset.card_product, Finset.card_univ,
        hcard_rest]
    have hpow : (2 : ℝ) ^ (N * N * m * L) = (2 ^ L : ℝ) ^ m * 2 ^ ((N * N - 1) * m * L) := by
      rw [← pow_mul, ← pow_add]
      have hge : 1 ≤ N * N := Nat.mul_pos hN hN
      have hexp : L * m + (N * N - 1) * m * L = N * N * m * L := by
        have hsub : (N * N - 1) + 1 = N * N := Nat.sub_add_cancel hge
        calc L * m + (N * N - 1) * m * L
            = ((N * N - 1) + 1) * m * L := by ring
          _ = N * N * m * L := by rw [hsub]
      rw [hexp]
    rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow,
      mul_div_mul_right _ _ (by positivity)]
    exact chebyshev_bernoulli_avg hm (fun y => P.reaches u v y) hγ
  have hunion : (Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
      ¬ matrixMaxNorm (P.walkProbMatrix - P.empiricalWalkMatrix eV m x) ≤ γ) ⊆
      (Finset.univ : Finset (LayeredVertex L S × LayeredVertex L S)).biUnion fun p =>
        Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
          γ < |P.walkProb p.1 p.2 - P.empiricalWalkMatrix eV m x p.1 p.2| := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, matrixMaxNorm_le_iff, not_forall,
      not_le] at hx
    obtain ⟨u, v, huv⟩ := hx
    exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
  have hbad_tot : ((Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
      ¬ matrixMaxNorm (P.walkProbMatrix - P.empiricalWalkMatrix eV m x) ≤ γ).card : ℝ) /
      2 ^ (N * N * m * L) ≤ (N : ℝ) ^ 2 / (4 * m * γ ^ 2) := by
    have hcard_le : ((Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
        ¬ matrixMaxNorm (P.walkProbMatrix - P.empiricalWalkMatrix eV m x) ≤ γ).card : ℝ) ≤
        ∑ p : LayeredVertex L S × LayeredVertex L S,
          ((Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
            γ < |P.walkProb p.1 p.2 - P.empiricalWalkMatrix eV m x p.1 p.2|).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hunion).trans Finset.card_biUnion_le
    calc ((Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
            ¬ matrixMaxNorm (P.walkProbMatrix - P.empiricalWalkMatrix eV m x) ≤ γ).card : ℝ) /
          2 ^ (N * N * m * L)
        ≤ (∑ p : LayeredVertex L S × LayeredVertex L S,
            ((Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
              γ < |P.walkProb p.1 p.2 - P.empiricalWalkMatrix eV m x p.1 p.2|).card : ℝ)) /
          2 ^ (N * N * m * L) :=
          div_le_div_of_nonneg_right hcard_le (by positivity)
      _ = ∑ p : LayeredVertex L S × LayeredVertex L S,
            ((Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
              γ < |P.walkProb p.1 p.2 - P.empiricalWalkMatrix eV m x p.1 p.2|).card : ℝ) /
            2 ^ (N * N * m * L) := Finset.sum_div _ _ _
      _ ≤ ∑ _p : LayeredVertex L S × LayeredVertex L S, 1 / (4 * m * γ ^ 2) :=
          Finset.sum_le_sum fun p _ => hbad_pair p.1 p.2
      _ = (N : ℝ) ^ 2 / (4 * m * γ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, nsmul_eq_mul]
          dsimp only [N]
          push_cast
          ring
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (N * N * m * L) → Bool)))
    (fun x => matrixMaxNorm (P.walkProbMatrix - P.empiricalWalkMatrix eV m x) ≤ γ)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcompl
  have hcomplR : ((Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
      matrixMaxNorm (P.walkProbMatrix - P.empiricalWalkMatrix eV m x) ≤ γ).card : ℝ) +
      ((Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
        ¬ matrixMaxNorm (P.walkProbMatrix - P.empiricalWalkMatrix eV m x) ≤ γ).card : ℝ) =
      2 ^ (N * N * m * L) := by exact_mod_cast hcompl
  have hpos : (0 : ℝ) < 2 ^ (N * N * m * L) := by positivity
  have hsum1 : ((Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
      matrixMaxNorm (P.walkProbMatrix - P.empiricalWalkMatrix eV m x) ≤ γ).card : ℝ) /
        2 ^ (N * N * m * L) +
      ((Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
        ¬ matrixMaxNorm (P.walkProbMatrix - P.empiricalWalkMatrix eV m x) ≤ γ).card : ℝ) /
        2 ^ (N * N * m * L) = 1 := by
    rw [← add_div, hcomplR, div_self hpos.ne']
  linarith

/-- **Accuracy-verifier read-once branching program** [ChengHoza2020], [ChengHoza2022]:
a standard-order ROBP of length `N² * m * L` and width `(m + 1) * |S| + 1` (states
`Option (Fin (m + 1) × S)`) that accepts `x` iff `‖L_P⁻¹ - A(x)‖_max ≤ γ`. -/
noncomputable def accuracyVerifierROBP (P : ReadOnceProgram L S Bool)
    (eV : LayeredVertex L S ≃ Fin ((L + 1) * Fintype.card S))
    {m : ℕ} (hm : 0 < m) (hL : 0 < L) (γ : ℝ) :
    ReadOnceProgram (((L + 1) * Fintype.card S) * ((L + 1) * Fintype.card S) * m * L)
      (Option (Fin (m + 1) × S)) Bool :=
  let N := (L + 1) * Fintype.card S
  have hN : 0 < N := Nat.mul_pos (Nat.succ_pos L) (Fintype.card_pos_iff.mpr ⟨P.start⟩)
  let eB := blockIndexEquiv hN hm hL
  { start := some (⟨0, Nat.zero_lt_succ m⟩, P.start)
    step := fun idx st b =>
      match st with
      | none => none
      | some (c, q) =>
        let ((uI, vI), (r, k)) := eB.symm idx
        let u := eV.symm uI
        let v := eV.symm vI
        let qIn := if k.val = 0 then u.2 else q
        let qNext := if u.1.val ≤ k.val ∧ k.val < v.1.val then P.step k qIn b else qIn
        if k.val + 1 = L then
          let hit := decide (u.1 ≤ v.1 ∧ qNext = v.2)
          let cNext := c.val + if hit then 1 else 0
          if r.val + 1 = m then
            if |P.walkProb u v - (cNext : ℝ) / m| ≤ γ then
              some (⟨0, Nat.zero_lt_succ m⟩, P.start)
            else none
          else
            some (⟨min cNext m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, P.start)
        else
          some (c, qNext)
    accept := Option.isSome }

/-- Width of `accuracyVerifierROBP`: exactly `(m + 1) * Fintype.card S + 1`. -/
theorem card_state_accuracyVerifierROBP (m : ℕ) (S : Type*) [Fintype S] :
    Fintype.card (Option (Fin (m + 1) × S)) = (m + 1) * Fintype.card S + 1 := by
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]

private def partialWalk (P : ReadOnceProgram L S Bool) (u v : LayeredVertex L S)
    (y : Fin L → Bool) : ℕ → S
  | 0 => u.2
  | t + 1 =>
    if h : t < L then
      let q := partialWalk P u v y t
      if u.1.val ≤ t ∧ t < v.1.val then P.step ⟨t, h⟩ q (y ⟨t, h⟩) else q
    else partialWalk P u v y t

omit [Fintype S] [DecidableEq S] in
private theorem partialWalk_eq_runBetween (P : ReadOnceProgram L S Bool)
    (u v : LayeredVertex L S) (huv : u.1 ≤ v.1) (y : Fin L → Bool) :
    partialWalk P u v y L = P.runBetween u.1 v.1 u.2 y := by
  have h1 : ∀ t ≤ u.1.val, partialWalk P u v y t = u.2 := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have htL : t < L := by have := u.1.isLt; omega
      have hnot : ¬ (u.1.val ≤ t ∧ t < v.1.val) := by omega
      simp only [partialWalk, dite_eq_left htL, ite_eq_right hnot, ih (by omega)]
  have huv' : u.1.val ≤ v.1.val := huv
  have h2 : ∀ d (hd : d ≤ v.1.val - u.1.val),
      partialWalk P u v y (u.1.val + d) =
        P.runBetween u.1 ⟨u.1.val + d, by have := v.1.isLt; omega⟩ u.2 y := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.add_zero, h1 u.1.val le_rfl, Fin.eta, runBetween_self]
    | succ d ih =>
      have htL : u.1.val + d < L := by have := v.1.isLt; omega
      have hin : u.1.val ≤ u.1.val + d ∧ u.1.val + d < v.1.val := by omega
      have hstep : partialWalk P u v y (u.1.val + (d + 1)) =
          P.step ⟨u.1.val + d, htL⟩ (partialWalk P u v y (u.1.val + d)) (y ⟨u.1.val + d, htL⟩) := by
        rw [← Nat.add_assoc]
        simp only [partialWalk, dite_eq_left htL, ite_eq_left hin]
      rw [hstep, ih (by omega)]
      unfold runBetween
      have hsub1 : (u.1.val + (d + 1)) - u.1.val = d + 1 := by omega
      have hsub2 : (u.1.val + d) - u.1.val = d := by omega
      rw [hsub1, hsub2, Fin.foldl_succ_last]
      simp only [Fin.val_last, Fin.val_castSucc, dite_eq_left htL]
  have h3 : ∀ t, v.1.val ≤ t → t ≤ L → partialWalk P u v y t = partialWalk P u v y v.1.val := by
    intro t hvt htL
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hvt
    clear hvt
    induction d with
    | zero => simp only [Nat.add_zero]
    | succ d ih =>
      have hlt : v.1.val + d < L := by omega
      have hnot : ¬ (u.1.val ≤ v.1.val + d ∧ v.1.val + d < v.1.val) := by omega
      rw [← Nat.add_assoc]
      simp only [partialWalk, dite_eq_left hlt, ite_eq_right hnot, ih (by omega)]
  have hvL : v.1.val ≤ L := Nat.lt_succ_iff.mp v.1.isLt
  rw [h3 L hvL le_rfl]
  have h2v := h2 (v.1.val - u.1.val) le_rfl
  have hadd : u.1.val + (v.1.val - u.1.val) = v.1.val := Nat.add_sub_cancel' huv
  simp only [hadd, Fin.eta] at h2v
  exact h2v

private theorem prefixState_accuracyVerifier_none (P : ReadOnceProgram L S Bool)
    (eV : LayeredVertex L S ≃ Fin ((L + 1) * Fintype.card S))
    {m : ℕ} (hm : 0 < m) (hL : 0 < L) (γ : ℝ)
    (x : Fin (((L + 1) * Fintype.card S) *
      ((L + 1) * Fintype.card S) * m * L) → Bool)
    {a b : ℕ} (hab : a ≤ b)
    (ha : (P.accuracyVerifierROBP eV hm hL γ).prefixState a x = none) :
    (P.accuracyVerifierROBP eV hm hL γ).prefixState b x = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simpa only [Nat.add_zero] using ha
  | succ d ih =>
    rw [← Nat.add_assoc, prefixState_succ]
    split_ifs with hlt
    · rw [ih]; rfl
    · exact ih

private theorem blockIndexEquiv_symm_flat {N m L : ℕ} (hN : 0 < N) (hm : 0 < m) (hL : 0 < L)
    (pIdx : Fin (N * N)) (r : Fin m) (k : Fin L) :
    (blockIndexEquiv hN hm hL).symm ⟨(pIdx.val * m + r.val) * L + k.val, by
      have hp := pIdx.isLt; have hr := r.isLt; have hk := k.isLt
      have h2 : pIdx.val * m + r.val < N * N * m := by nlinarith
      nlinarith⟩ =
      ((⟨pIdx.val / N, Nat.div_lt_of_lt_mul pIdx.isLt⟩,
        ⟨pIdx.val % N, Nat.mod_lt _ hN⟩), (r, k)) := by
  have hflat : (⟨(pIdx.val * m + r.val) * L + k.val, by
      have hp := pIdx.isLt; have hr := r.isLt; have hk := k.isLt
      have h2 : pIdx.val * m + r.val < N * N * m := by nlinarith
      nlinarith⟩ : Fin (N * N * m * L)) =
      blockIndexEquiv hN hm hL
        ((⟨pIdx.val / N, Nat.div_lt_of_lt_mul pIdx.isLt⟩, ⟨pIdx.val % N, Nat.mod_lt _ hN⟩),
          (r, k)) := by
    apply Fin.ext
    simp only [blockIndexEquiv, blockIndex, Equiv.coe_fn_mk]
    rw [nat_mul_div_add_mod pIdx.val N]
  rw [hflat, Equiv.symm_apply_apply]

/-- Inner sample invariant for `accuracyVerifierROBP`: after `0 < t < L` steps of sample `r`
for vertex pair `pIdx`, the verifier holds `(c, partialWalk ... t)`. -/
private theorem prefixState_accuracyVerifier_sample_mid (P : ReadOnceProgram L S Bool)
    (eV : LayeredVertex L S ≃ Fin ((L + 1) * Fintype.card S))
    {m : ℕ} (hm : 0 < m) (hL : 0 < L) (γ : ℝ)
    (x : Fin (((L + 1) * Fintype.card S) * ((L + 1) * Fintype.card S) * m * L) → Bool)
    (pIdx : Fin (((L + 1) * Fintype.card S) * ((L + 1) * Fintype.card S)))
    (r : Fin m) (c : Fin (m + 1)) (q₀ : S) {t : ℕ} (ht : 0 < t) (htL : t < L)
    (hstart : (P.accuracyVerifierROBP eV hm hL γ).prefixState ((pIdx.val * m + r.val) * L) x =
      some (c, q₀)) :
    let N := (L + 1) * Fintype.card S
    have hN : 0 < N := Nat.mul_pos (Nat.succ_pos L) (Fintype.card_pos_iff.mpr ⟨P.start⟩)
    let u := eV.symm ⟨pIdx.val / N, Nat.div_lt_of_lt_mul pIdx.isLt⟩
    let v := eV.symm ⟨pIdx.val % N, Nat.mod_lt _ hN⟩
    (P.accuracyVerifierROBP eV hm hL γ).prefixState ((pIdx.val * m + r.val) * L + t) x =
      some (c, partialWalk P u v (fun k => x (blockIndex N m L (eV u) (eV v) r k)) t) := by
  intro N hN u v
  induction t with
  | zero => omega
  | succ t ih =>
    have hidx : (pIdx.val * m + r.val) * L + t < N * N * m * L := by
      have hp : pIdx.val < N * N := pIdx.isLt
      have hr : r.val < m := r.isLt
      have h2 : pIdx.val * m + r.val < N * N * m := by nlinarith
      nlinarith
    rw [← Nat.add_assoc, prefixState_succ, dite_eq_left hidx]
    have hd := blockIndexEquiv_symm_flat hN hm hL pIdx r ⟨t, Nat.lt_of_succ_lt htL⟩
    have hxb : x ⟨(pIdx.val * m + r.val) * L + t, hidx⟩ =
        x (blockIndex N m L (eV u) (eV v) r ⟨t, Nat.lt_of_succ_lt htL⟩) := by
      congr 1; apply Fin.ext
      simp only [blockIndex, u, v, Equiv.apply_symm_apply]
      rw [nat_mul_div_add_mod pIdx.val N]
    have htneL : t + 1 ≠ L := Nat.ne_of_lt htL
    by_cases ht0 : t = 0
    · have hstart' : (P.accuracyVerifierROBP eV hm hL γ).prefixState
          ((pIdx.val * m + r.val) * L + t) x = some (c, q₀) := by
        have hadd0 : (pIdx.val * m + r.val) * L + t = (pIdx.val * m + r.val) * L := by omega
        rwa [hadd0]
      rw [hstart']
      dsimp only [accuracyVerifierROBP]
      rw [hd]
      have hq0 : partialWalk P u v (fun k => x (blockIndex N m L (eV u) (eV v) r k)) t = u.2 := by
        rw [ht0]; rfl
      simp only [ite_eq_left ht0, ite_eq_right htneL, hxb, partialWalk,
        dite_eq_left (Nat.lt_of_succ_lt htL), hq0, u, v]
    · rw [ih (Nat.pos_of_ne_zero ht0) (Nat.lt_of_succ_lt htL)]
      dsimp only [accuracyVerifierROBP]
      rw [hd]
      simp only [ite_eq_right ht0, ite_eq_right htneL, hxb, partialWalk,
        dite_eq_left (Nat.lt_of_succ_lt htL), u, v]

/-- End-of-sample transition for `accuracyVerifierROBP`: after all `L` bits of sample `r` for
vertex pair `pIdx`, the hit counter increments and, when `r + 1 = m`, the pair's accuracy bound is
checked against `γ`. -/
private theorem prefixState_accuracyVerifier_sample_end (P : ReadOnceProgram L S Bool)
    (eV : LayeredVertex L S ≃ Fin ((L + 1) * Fintype.card S))
    {m : ℕ} (hm : 0 < m) (hL : 0 < L) (γ : ℝ)
    (x : Fin (((L + 1) * Fintype.card S) * ((L + 1) * Fintype.card S) * m * L) → Bool)
    (pIdx : Fin (((L + 1) * Fintype.card S) * ((L + 1) * Fintype.card S)))
    (r : Fin m) (c : Fin (m + 1)) (q₀ : S) (hc : c.val ≤ r.val)
    (hstart : (P.accuracyVerifierROBP eV hm hL γ).prefixState ((pIdx.val * m + r.val) * L) x =
      some (c, q₀)) :
    let N := (L + 1) * Fintype.card S
    have hN : 0 < N := Nat.mul_pos (Nat.succ_pos L) (Fintype.card_pos_iff.mpr ⟨P.start⟩)
    let u := eV.symm ⟨pIdx.val / N, Nat.div_lt_of_lt_mul pIdx.isLt⟩
    let v := eV.symm ⟨pIdx.val % N, Nat.mod_lt _ hN⟩
    let sampleWord : Fin L → Bool := fun k => x (blockIndex N m L (eV u) (eV v) r k)
    (P.accuracyVerifierROBP eV hm hL γ).prefixState ((pIdx.val * m + (r.val + 1)) * L) x =
      if r.val + 1 = m then
        if |P.walkProb u v -
            ((c.val + if P.reaches u v sampleWord = true then 1 else 0 : ℕ) : ℝ) / m| ≤ γ then
          some (⟨0, Nat.zero_lt_succ m⟩, P.start)
        else none
      else
        some (⟨c.val + if P.reaches u v sampleWord = true then 1 else 0, by
          have := r.isLt; split_ifs <;> omega⟩, P.start) := by
  intro N hN u v sampleWord
  have heq : (pIdx.val * m + (r.val + 1)) * L = (pIdx.val * m + r.val) * L + (L - 1) + 1 := by
    have : L - 1 + 1 = L := Nat.sub_add_cancel hL
    nlinarith
  have hlt1 : L - 1 < L := by omega
  have hidx : (pIdx.val * m + r.val) * L + (L - 1) < N * N * m * L := by
    have hp : pIdx.val < N * N := pIdx.isLt
    have hr : r.val < m := r.isLt
    have h2 : pIdx.val * m + r.val < N * N * m := by nlinarith
    nlinarith
  rw [heq, prefixState_succ, dite_eq_left hidx]
  have hd := blockIndexEquiv_symm_flat hN hm hL pIdx r ⟨L - 1, hlt1⟩
  have hxb : x ⟨(pIdx.val * m + r.val) * L + (L - 1), hidx⟩ = sampleWord ⟨L - 1, hlt1⟩ := by
    dsimp only [sampleWord, blockIndex, u, v]
    congr 1; apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    rw [nat_mul_div_add_mod pIdx.val N]
  have hqNext :
      (let qIn := if L - 1 = 0 then u.2 else partialWalk P u v sampleWord (L - 1)
       if u.1.val ≤ L - 1 ∧ L - 1 < v.1.val then
         P.step ⟨L - 1, hlt1⟩ qIn (sampleWord ⟨L - 1, hlt1⟩)
       else qIn) = partialWalk P u v sampleWord L := by
    have hstepL : partialWalk P u v sampleWord ((L - 1) + 1) =
        if u.1.val ≤ L - 1 ∧ L - 1 < v.1.val then
          P.step ⟨L - 1, hlt1⟩ (partialWalk P u v sampleWord (L - 1)) (sampleWord ⟨L - 1, hlt1⟩)
        else partialWalk P u v sampleWord (L - 1) := by
      simp only [partialWalk, dite_eq_left hlt1]
    rw [Nat.sub_add_cancel hL] at hstepL
    rw [hstepL]
    by_cases h0 : L - 1 = 0
    · have hpw0 : partialWalk P u v sampleWord (L - 1) = u.2 := by rw [h0]; rfl
      simp only [ite_eq_left h0, hpw0]
    · simp only [ite_eq_right h0]
  have hhit : decide (u.1 ≤ v.1 ∧ partialWalk P u v sampleWord L = v.2) =
      P.reaches u v sampleWord := by
    rw [reaches, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact ⟨fun ⟨huv, hpw⟩ => ⟨huv, (partialWalk_eq_runBetween P u v huv _).symm.trans hpw⟩,
      fun ⟨huv, hrb⟩ => ⟨huv, (partialWalk_eq_runBetween P u v huv _).trans hrb⟩⟩
  have hprev : (P.accuracyVerifierROBP eV hm hL γ).prefixState
      ((pIdx.val * m + r.val) * L + (L - 1)) x =
      some (c, if L - 1 = 0 then q₀ else partialWalk P u v sampleWord (L - 1)) := by
    by_cases h0 : L - 1 = 0
    · rw [ite_eq_left h0]
      have hadd0 : (pIdx.val * m + r.val) * L + (L - 1) = (pIdx.val * m + r.val) * L := by omega
      rwa [hadd0]
    · rw [ite_eq_right h0]
      exact prefixState_accuracyVerifier_sample_mid P eV hm hL γ x pIdx r c q₀
        (Nat.pos_of_ne_zero h0) hlt1 hstart
  rw [hprev]
  dsimp only [accuracyVerifierROBP]
  rw [hd, hxb]
  have hlast : L - 1 + 1 = L := Nat.sub_add_cancel hL
  have hqIn_eq : (if L - 1 = 0 then u.2
      else if L - 1 = 0 then q₀ else partialWalk P u v sampleWord (L - 1)) =
      (if L - 1 = 0 then u.2 else partialWalk P u v sampleWord (L - 1)) := by
    by_cases h0 : L - 1 = 0 <;> simp [h0]
  have hmin : min (c.val + if P.reaches u v sampleWord = true then 1 else 0) m =
      c.val + if P.reaches u v sampleWord = true then 1 else 0 := by
    have hr := r.isLt; split_ifs <;> omega
  dsimp only [u, v] at hmin
  simp only [hqIn_eq, hqNext, hlast, ↓reduceIte, hhit, u, v]
  by_cases hrm : r.val + 1 = m
  · simp only [ite_eq_left hrm]
  · simp only [ite_eq_right hrm, hmin]

/-- Full-block transition for `accuracyVerifierROBP`: processing all `m` samples of pair `pIdx`
preserves `some (0, P.start)` if and only if the empirical walk estimate for `(u, v)` is within
`γ` of `P.walkProb u v`. -/
private theorem prefixState_accuracyVerifier_pair (P : ReadOnceProgram L S Bool)
    (eV : LayeredVertex L S ≃ Fin ((L + 1) * Fintype.card S))
    {m : ℕ} (hm : 0 < m) (hL : 0 < L) (γ : ℝ)
    (x : Fin (((L + 1) * Fintype.card S) * ((L + 1) * Fintype.card S) * m * L) → Bool)
    (pIdx : Fin (((L + 1) * Fintype.card S) * ((L + 1) * Fintype.card S)))
    (hstart : (P.accuracyVerifierROBP eV hm hL γ).prefixState (pIdx.val * m * L) x =
      some (⟨0, Nat.zero_lt_succ m⟩, P.start)) :
    let N := (L + 1) * Fintype.card S
    have hN : 0 < N := Nat.mul_pos (Nat.succ_pos L) (Fintype.card_pos_iff.mpr ⟨P.start⟩)
    let u := eV.symm ⟨pIdx.val / N, Nat.div_lt_of_lt_mul pIdx.isLt⟩
    let v := eV.symm ⟨pIdx.val % N, Nat.mod_lt _ hN⟩
    (P.accuracyVerifierROBP eV hm hL γ).prefixState ((pIdx.val + 1) * m * L) x =
      if |P.walkProb u v - P.empiricalWalkMatrix eV m x u v| ≤ γ then
        some (⟨0, Nat.zero_lt_succ m⟩, P.start)
      else none := by
  intro N hN u v
  let sampleWord (r : Fin m) : Fin L → Bool := fun k => x (blockIndex N m L (eV u) (eV v) r k)
  let prefCnt (t : ℕ) : ℕ :=
    (Finset.univ.filter fun r : Fin m => r.val < t ∧ P.reaches u v (sampleWord r) = true).card
  have hprefCnt_le (t : ℕ) : prefCnt t ≤ t := by
    have hsub : (Finset.univ.filter fun r : Fin m =>
        r.val < t ∧ P.reaches u v (sampleWord r) = true).map
        ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range t := by
      intro a ha
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at ha
      obtain ⟨r, ⟨hrt, _⟩, rfl⟩ := ha
      exact Finset.mem_range.mpr hrt
    exact (Finset.card_map _).symm.trans_le
      ((Finset.card_le_card hsub).trans_eq (Finset.card_range t))
  have hprefCnt_succ (t : ℕ) (ht : t < m) :
      prefCnt (t + 1) = prefCnt t +
        if P.reaches u v (sampleWord ⟨t, ht⟩) = true then 1 else 0 := by
    let S1 := Finset.univ.filter fun r : Fin m => r.val < t ∧ P.reaches u v (sampleWord r) = true
    let S2 := Finset.univ.filter fun r : Fin m =>
      r.val < t + 1 ∧ P.reaches u v (sampleWord r) = true
    by_cases hhit : P.reaches u v (sampleWord ⟨t, ht⟩) = true
    · rw [ite_eq_left hhit]
      have hins : S2 = insert ⟨t, ht⟩ S1 := by
        ext r
        simp only [S1, S2, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hr⟩
          by_cases heq : r = ⟨t, ht⟩
          · exact Or.inl heq
          · exact Or.inr ⟨by have : r.val ≠ t := fun h => heq (Fin.ext h); omega, hr⟩
        · rintro (rfl | ⟨hlt, hr⟩)
          · exact ⟨Nat.lt_succ_self t, hhit⟩
          · exact ⟨Nat.lt_succ_of_lt hlt, hr⟩
      have hnot : (⟨t, ht⟩ : Fin m) ∉ S1 := by
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_irrefl, false_and,
          not_false_eq_true]
      change S2.card = S1.card + 1
      rw [hins, Finset.card_insert_of_notMem hnot]
    · rw [ite_eq_right hhit, Nat.add_zero]
      have heq : S2 = S1 := by
        ext r
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hlt, hr⟩ =>
            ⟨by have : r.val ≠ t := fun h => hhit (by exact (Fin.ext h : r = ⟨t, ht⟩) ▸ hr); omega,
              hr⟩,
          fun ⟨hlt, hr⟩ => ⟨Nat.lt_succ_of_lt hlt, hr⟩⟩
      exact congrArg Finset.card heq
  have hloop : ∀ (t : ℕ) (ht : t < m),
      (P.accuracyVerifierROBP eV hm hL γ).prefixState ((pIdx.val * m + t) * L) x =
        some (⟨prefCnt t, Nat.lt_succ_of_le ((hprefCnt_le t).trans ht.le)⟩, P.start) := by
    intro t ht
    induction t with
    | zero =>
      have h0 : prefCnt 0 = 0 := by
        simp only [prefCnt, Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty]
      simpa only [Nat.add_zero, h0] using hstart
    | succ t ih =>
      have htm : t < m := Nat.lt_of_succ_lt ht
      have hend := prefixState_accuracyVerifier_sample_end P eV hm hL γ x pIdx ⟨t, htm⟩
        ⟨prefCnt t, Nat.lt_succ_of_le ((hprefCnt_le t).trans htm.le)⟩ P.start (hprefCnt_le t)
        (ih htm)
      dsimp only at hend
      rw [ite_eq_right (Nat.ne_of_lt ht)] at hend
      simpa only [hprefCnt_succ t htm] using hend
  have hm1 : m - 1 < m := Nat.sub_lt hm Nat.one_pos
  have hend := prefixState_accuracyVerifier_sample_end P eV hm hL γ x pIdx ⟨m - 1, hm1⟩
    ⟨prefCnt (m - 1), Nat.lt_succ_of_le ((hprefCnt_le (m - 1)).trans hm1.le)⟩ P.start
    (hprefCnt_le (m - 1)) (hloop (m - 1) hm1)
  have hmsub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hidx_eq : (pIdx.val * m + (m - 1 + 1)) * L = (pIdx.val + 1) * m * L := by
    rw [hmsub]; ring
  dsimp only at hend
  rw [hidx_eq, ite_eq_left hmsub] at hend
  have hcnt_eq : prefCnt (m - 1) +
      (if P.reaches u v (sampleWord ⟨m - 1, hm1⟩) = true then 1 else 0) =
      P.empiricalWalkCount eV m x u v := by
    rw [← hprefCnt_succ (m - 1) hm1, hmsub]
    dsimp only [prefCnt, empiricalWalkCount, sampleWord, N]
    congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, r.isLt]
  rw [hcnt_eq] at hend
  exact hend

/-- **Exact accuracy verification by `accuracyVerifierROBP`** [ChengHoza2020], [ChengHoza2022]:
`(P.accuracyVerifierROBP eV hm hL γ).eval x = true ↔ ‖L_P⁻¹ - A(x)‖_max ≤ γ`. -/
theorem eval_accuracyVerifierROBP_iff (P : ReadOnceProgram L S Bool)
    (eV : LayeredVertex L S ≃ Fin ((L + 1) * Fintype.card S))
    {m : ℕ} (hm : 0 < m) (hL : 0 < L) (γ : ℝ)
    (x : Fin (((L + 1) * Fintype.card S) *
      ((L + 1) * Fintype.card S) * m * L) → Bool) :
    letI : Nonempty (LayeredVertex L S) := ⟨(0, P.start)⟩
    (P.accuracyVerifierROBP eV hm hL γ).eval x = true ↔
      matrixMaxNorm (P.walkProbMatrix - P.empiricalWalkMatrix eV m x) ≤ γ := by
  let _ : Nonempty (LayeredVertex L S) := ⟨(0, P.start)⟩
  let N := (L + 1) * Fintype.card S
  have hN : 0 < N := Nat.mul_pos (Nat.succ_pos L) (Fintype.card_pos_iff.mpr ⟨P.start⟩)
  let pairOK (pIdx : Fin (N * N)) : Prop :=
    |P.walkProb (eV.symm ⟨pIdx.val / N, Nat.div_lt_of_lt_mul pIdx.isLt⟩)
      (eV.symm ⟨pIdx.val % N, Nat.mod_lt _ hN⟩) -
     P.empiricalWalkMatrix eV m x
      (eV.symm ⟨pIdx.val / N, Nat.div_lt_of_lt_mul pIdx.isLt⟩)
      (eV.symm ⟨pIdx.val % N, Nat.mod_lt _ hN⟩)| ≤ γ
  have houter : ∀ t ≤ N * N,
      (P.accuracyVerifierROBP eV hm hL γ).prefixState (t * m * L) x =
        if ∀ pIdx : Fin (N * N), pIdx.val < t → pairOK pIdx
        then some (⟨0, Nat.zero_lt_succ m⟩, P.start) else none := by
    intro t ht
    induction t with
    | zero =>
      simp only [Nat.zero_mul, prefixState_zero, accuracyVerifierROBP, Nat.not_lt_zero,
        IsEmpty.forall_iff, implies_true, ↓reduceIte]
    | succ t ih =>
      have htNN : t < N * N := Nat.lt_of_succ_le ht
      have hih := ih htNN.le
      by_cases hall : ∀ pIdx : Fin (N * N), pIdx.val < t → pairOK pIdx
      · rw [ite_eq_left hall] at hih
        rw [prefixState_accuracyVerifier_pair P eV hm hL γ x ⟨t, htNN⟩ hih]
        by_cases hcur : pairOK ⟨t, htNN⟩
        · rw [ite_eq_left hcur, ite_eq_left]
          intro pIdx hpIdx
          by_cases hlt : pIdx.val < t
          · exact hall pIdx hlt
          · exact (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hpIdx) (not_lt.mp hlt)) :
              pIdx = ⟨t, htNN⟩) ▸ hcur
        · rw [ite_eq_right hcur, ite_eq_right]
          exact fun h' => hcur (h' ⟨t, htNN⟩ (Nat.lt_succ_self t))
      · rw [ite_eq_right hall] at hih
        rw [ite_eq_right fun h' => hall fun pIdx hp => h' pIdx (Nat.lt_succ_of_lt hp)]
        exact prefixState_accuracyVerifier_none P eV hm hL γ x
          (Nat.mul_le_mul_right L (Nat.mul_le_mul_right m (Nat.le_succ t))) hih
  rw [eval, ← prefixState_length, houter (N * N) le_rfl]
  simp only [accuracyVerifierROBP, matrixMaxNorm_le_iff]
  split_ifs with h
  · constructor
    · intro _ u v
      let pIdx : Fin (N * N) := ⟨(eV u).val * N + (eV v).val, by
        have hu : (eV u).val + 1 ≤ N := (eV u).isLt
        have hv : (eV v).val < N := (eV v).isLt
        nlinarith⟩
      have hp := h pIdx pIdx.isLt
      have hv_lt : (eV v).val < N := (eV v).isLt
      have hu : eV.symm ⟨pIdx.val / N, Nat.div_lt_of_lt_mul pIdx.isLt⟩ = u := by
        have hq : pIdx.val / N = (eV u).val := nat_mul_add_div_right hv_lt
        simp only [hq, Fin.eta, Equiv.symm_apply_apply]
      have hv : eV.symm ⟨pIdx.val % N, Nat.mod_lt _ hN⟩ = v := by
        have hr : pIdx.val % N = (eV v).val := nat_mul_add_mod_right hv_lt
        simp only [hr, Fin.eta, Equiv.symm_apply_apply]
      dsimp only [pairOK] at hp
      rwa [hu, hv] at hp
    · intro _; rfl
  · constructor
    · intro hfalse; simp at hfalse
    · intro hall
      exact absurd (fun pIdx _ => hall _ _) h

/-- **Cheng–Hoza white-box hitting-set-to-expectation-estimation theorem** [ChengHoza2020],
[ChengHoza2022]:
for any standard-order ROBP `P : ReadOnceProgram L S Bool` (`0 < L`), error tolerance `δ > 0`,
HSG threshold `ε < 1`, and sample count `m` satisfying `N² / (4 * m * γ²) < 1 - ε` where
`N = (L + 1) * |S|` and `γ = δ / (2 * N)`:
if `H` is an `ε`-hitting set for length-`(N² * m * L)`, width-`((m + 1) * |S| + 1)` ROBPs, then:
1. *(Completeness)* `H` contains a locally consistent string `x` with `‖I - L_P A(x)‖_max ≤ 2 * γ`;
2. *(Soundness)* **every** string `x` satisfying `‖I - L_P A(x)‖_max ≤ 2 * γ` estimates
   `P.acceptProb` within `± δ`. -/
theorem chengHoza_estimate_of_hittingSet (P : ReadOnceProgram L S Bool)
    (eV : LayeredVertex L S ≃ Fin ((L + 1) * Fintype.card S))
    {m : ℕ} (hm : 0 < m) (hL : 0 < L) {δ ε : ℝ} (hδ : 0 < δ)
    (hm_large :
      let N := (L + 1) * Fintype.card S
      let γ := δ / (2 * N)
      (N : ℝ) ^ 2 / (4 * m * γ ^ 2) < 1 - ε)
    {H : Finset (Fin (((L + 1) * Fintype.card S) * ((L + 1) * Fintype.card S) * m * L) → Bool)}
    (hH : ∀ Q : ReadOnceProgram (((L + 1) * Fintype.card S) * ((L + 1) * Fintype.card S) * m * L)
        (Option (Fin (m + 1) × S)) Bool,
      ε < Q.acceptProb → ∃ x ∈ H, Q.eval x = true) :
    letI : Nonempty (LayeredVertex L S) := ⟨(0, P.start)⟩
    let N := (L + 1) * Fintype.card S
    let γ := δ / (2 * N)
    (∃ x ∈ H, matrixMaxNorm (1 - P.layeredLaplacian * P.empiricalWalkMatrix eV m x) ≤ 2 * γ) ∧
    (∀ x, matrixMaxNorm (1 - P.layeredLaplacian * P.empiricalWalkMatrix eV m x) ≤ 2 * γ →
      |P.empiricalAcceptProb eV m x - P.acceptProb| ≤ δ) := by
  let _ : Nonempty (LayeredVertex L S) := ⟨(0, P.start)⟩
  intro N γ
  have hS_pos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨P.start⟩
  have hN_pos : (0 : ℝ) < N := by
    dsimp only [N]
    exact_mod_cast Nat.mul_pos (Nat.succ_pos L) hS_pos
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  constructor
  · have hcheb := P.chebyshev_empiricalWalkMatrix_good_ge eV hm hL hγ_pos
    have hprob : ε < (P.accuracyVerifierROBP eV hm hL γ).acceptProb := by
      have hfilt : (P.accuracyVerifierROBP eV hm hL γ).acceptCount =
          (Finset.univ.filter fun x : Fin (N * N * m * L) → Bool =>
            matrixMaxNorm (P.walkProbMatrix - P.empiricalWalkMatrix eV m x) ≤ γ).card := by
        unfold acceptCount
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          P.eval_accuracyVerifierROBP_iff eV hm hL γ x]
      unfold acceptProb
      rw [hfilt]
      linarith
    obtain ⟨x, hxH, hxeval⟩ := hH (P.accuracyVerifierROBP eV hm hL γ) hprob
    have hacc := (P.eval_accuracyVerifierROBP_iff eV hm hL γ x).mp hxeval
    have hlc := (P.chengHoza_maxNorm_sandwich (P.empiricalWalkMatrix eV m x)).1
    exact ⟨x, hxH, hlc.trans (by linarith)⟩
  · intro x hlc
    have hest := P.abs_acceptEstimate_sub_acceptProb_le (P.empiricalWalkMatrix eV m x)
    have hbound : (Fintype.card S : ℝ) * (L + 1) * (2 * γ) = δ := by
      dsimp only [γ, N]
      push_cast
      have hSL : ((L : ℝ) + 1) * (Fintype.card S : ℝ) ≠ 0 := by positivity
      field_simp [hSL]
    exact hest.trans ((mul_le_mul_of_nonneg_left hlc (by positivity)).trans_eq hbound)

end ReadOnceProgram

end Cslib.BranchingPrograms
