/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.Signature
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.IID
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.PCP.Encoded.Decode
import CslibFrontier.Computability.Probabilistic.Oracle.Repeat
import CslibFrontier.Crypto.Computational.Rompel
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.List.SumBounds
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Computational Hardness of Differentially Private Synthetic Data

This module formalizes **Theorem 6.12** of [Vadhan2016, §6.2, pp. 56–58]: assuming the existence of
uniform one-way functions (`Cslib.Crypto.OneWay`), there is no polynomial-time
`(1, 1 / (10 * n))`-differentially private mechanism that outputs a synthetic dataset accurately
answering all `2`-way marginals (`Q_2^{conj}(d)`)—or even all `3`-way conjunctions
(`Q_3^{conj}(d)`)—to within a small constant additive error on `n(d)`-row datasets of `d`-bit
strings, for any polynomial dataset size `n(d)`.

## Proof Structure (following [Vadhan2016, §6.2, pp. 56–58])

1. **DP Anti-Copying Bound (`prob_extract_mem_dataset_le`):** Given `n` i.i.d. uniform `κ`-bit
   messages `m₁, ..., mₙ` paired with independent rows `x_i ← rowDist m_i`, any `(ε, δ)`-DP
   mechanism `M` under `HammingAdjacent` and any deterministic single-candidate extractor
   `extract : R → Option (List Bool)` satisfy
   `Pr[∃ i, extract (M x) = some m_i] ≤ n * (exp ε / 2 ^ κ + δ)`.
2. **Warm-Up: Hard Single Query (`not_syntheticMechanism_singleQuery_of_eufCMA` / `_of_oneWay`,
   [Vadhan2016, §6.2, p. 57]):** Given an `EUFCMA` digital signature scheme `(Gen, Sign, Ver)`
   (obtained from any `OneWay` function via `Cslib.Crypto.OneWay.exists_eufCMA`), a dataset of `n`
   randomly signed messages has empirical average `1` on the single verification query `q_{pk}`. Any
   nonempty synthetic dataset approximating `q_{pk}` within `α < 1` must contain a valid
   `(m̂, σ̂)` pair, which is either a fresh EUF-CMA forgery (`m̂ ∉ {m_1, ..., m_n}`) or a copied
   message violating the DP anti-copying bound.
3. **PCP Upgrade to 3-Way Conjunctions (`not_syntheticMechanism_threeWayConjunctions_of_eufCMA` /
   `_of_oneWay`, [Vadhan2016, §6.2, pp. 57–58]):** Applying the polynomial-time Levin Gap-3SAT PCP
   reduction (`Cslib.PCP.Encoded.exists_levinGapThreeSAT`) to the signature-verification NP relation
   encodes each `(m_i, σ_i)` into a bitstring satisfying every clause of a `3`-CNF `φ = Red(κ, pk)`.
   Because each `≤ 3`-literal clause is `1` minus a sum of at most `4` disjoint exact `3`-way
   conjunctions, accuracy `α = 1 / 2 ^ 81` on `Q_3^{conj}(d)` guarantees by row averaging that some
   synthetic row falsifies fewer than `(1 / (3 * 2 ^ 77)) * |φ|` clauses and therefore decodes to a
   valid `(m̂, σ̂)`.
4. **Full Theorem 6.12 for 2-Way Marginals (`not_syntheticMechanism_twoWayMarginals_of_eufCMA` /
   `_of_oneWay` / `_vadhan612`, [Vadhan2016, §6.2, p. 56]):** Applying the Levin Gap-MAX-2SAT PCP
   reduction (`Cslib.PCP.Encoded.exists_levinGapMaxTwoSAT`, via the 10-clause
   Garey–Johnson–Stockmeyer gadget) encodes each `(m_i, σ_i)` to satisfy exactly `7 / 10` of the
   clauses of a `2`-CNF `φ = Red(κ, pk)`. Each `≤ 2`-literal clause is `1` minus a sum of at most
   `2` disjoint exact `2`-way conjunctions, so accuracy `α = 1 / 2 ^ 83` on `Q_2^{conj}(d)` forces
   some synthetic row to satisfy more than `(7 / 10 - 1 / (30 * 2 ^ 77)) * |φ|` clauses and decode
   to a valid `(m̂, σ̂)`.

## Modeling Notes and Source Discrepancy

* **Uniform strict PPT model:** Mechanisms are modeled as uniform strict PPT programs
  `IsPPTOn encDatasetInput (encList encBits) M` taking `(d, rows)` (so
  runtime is polynomial in `d` and the encoded dataset size `O(n(d) · d)`), with `n : ℕ → ℕ`
  computable in polynomial time in unary (`ComputableInPolyTime n encUnary encUnary`) and
  `∀ d, 1 ≤ n d` so input empirical averages are non-degenerate. Synthetic outputs must be nonempty
  (`zHat ≠ []`).
* **Exact `t`-way conjunctions:** `tWayConjunctions d t` matches [Vadhan2016, §1.3, p. 5]:
  conjunctions of `t` distinct-variable literals, parameterized by
  `Cslib.BitString.PartialAssignment (Fin d)` with `ρ.support.card = t`.
* **Printed arithmetic typo in [Vadhan2016, §6.2, p. 57]:** On printed p. 57 (PDF p. 58), Vadhan
  writes `n · (e^ε / 2^d + δ) < 1/20 for ε = 1 and δ = 1/(10 n)`, whereas `n · (1 / (10 n)) = 1/10`
  exceeds `1/20`. The actual bound is `1/10 + n · e / 2^κ`, which approaches `1/10 < 1/2` for any
  polynomial `n(d)` and still contradicts accuracy probability `1/2` (indeed any constant
  `p_acc > 1/10`). Our theorems state the exact bound `n · δ ≤ c_δ < p_acc` and specialize to
  `ε = 1, δ = 1 / (10 * n), p_acc = 1 / 2`.

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §1.3 (printed p. 5 / PDF p. 6)
  and §6.2 Theorem 6.12 (printed pp. 56–58 / PDF pp. 57–59) of the August 9, 2016 tutorial
  manuscript.
-/

open scoped ENNReal NNReal

public section

namespace Cslib.Privacy

open Cslib.Crypto Cslib.Probability Cslib.Logic.PL Cslib.Complexity Cslib.PCP.Encoded
open Turing.MultiTapeTM

/-! ### Section 1: Datasets, Synthetic Averages, and Exact `t`-Way Conjunctions -/

/-- Encoding for a synthetic-data mechanism input `(d, rows)`: unary dimension `d` paired with
the encoded list of bitstring rows. -/
abbrev encDatasetInput : (ℕ × List (List Bool)) ↪ List Bool :=
  encProd encUnary (encList encBits)

/-- Interpret a bit-list `w` as a `d`-bit row by reading coordinate `i` with default `false`. -/
@[expose] def rowOfBits (d : ℕ) (w : List Bool) : BitString d :=
  fun i => w.getD i.val false

/-- Encode a finite dataset `x : Fin n → BitString d` as its list of `d`-bit row words. -/
@[expose] def datasetRows {n d : ℕ} (x : Fin n → BitString d) : List (List Bool) :=
  List.ofFn fun i => List.ofFn (x i)

/-- Empirical average of a Boolean query `q : BitString d → Bool` on a synthetic row list `rows`. -/
@[expose] noncomputable def syntheticQueryAvg {d : ℕ} (q : BitString d → Bool)
    (rows : List (List Bool)) : ℝ :=
  (rows.length : ℝ)⁻¹ * (rows.countP (fun w => q (rowOfBits d w)) : ℝ)

/-- Conjunction counting query specified by a partial assignment `ρ : PartialAssignment (Fin d)`:
returns `true` on `x` iff `x` agrees with `ρ` at every fixed coordinate. -/
@[expose] def conjunctionQuery {d : ℕ} (ρ : BitString.PartialAssignment (Fin d))
    (x : BitString d) : Bool :=
  decide (ρ.Agrees x)

/-- The class `Q_t^{conj}(d)` of exact `t`-way conjunctions on `d`-bit strings
([Vadhan2016, §1.3, p. 5]): conjunctions of `t` literals over `t` distinct coordinates. -/
@[expose] def tWayConjunctions (d t : ℕ) : Set (BitString d → Bool) :=
  {q | ∃ ρ : BitString.PartialAssignment (Fin d), ρ.support.card = t ∧ q = conjunctionQuery ρ}

/-- A synthetic dataset `zHat` is `α`-accurate for a query class `Q` on dataset `x` if `zHat` is
nonempty and approximates every query `q ∈ Q` within additive error `α`. -/
@[expose] def IsAccurateFor {n d : ℕ} (Q : Set (BitString d → Bool)) (α : ℝ)
    (x : Fin n → BitString d) (zHat : List (List Bool)) : Prop :=
  zHat ≠ [] ∧ ∀ q ∈ Q, |syntheticQueryAvg q zHat - syntheticQueryAvg q (datasetRows x)| ≤ α

private theorem rowOfBits_ofFn {d : ℕ} (r : BitString d) : rowOfBits d (List.ofFn r) = r := by
  funext i
  simp [rowOfBits, List.getD_eq_getElem?_getD, i.isLt]

/-- On `datasetRows x`, `syntheticQueryAvg q` agrees with `queryAvg` on the `{0, 1}`-indicator of
`q`. -/
theorem syntheticQueryAvg_datasetRows {n d : ℕ} (q : BitString d → Bool)
    (x : Fin n → BitString d) :
    syntheticQueryAvg q (datasetRows x) =
      queryAvg (fun r => if q r then (1 : ℝ) else 0) x := by
  unfold syntheticQueryAvg datasetRows queryAvg
  rw [List.length_ofFn, Fintype.card_fin]
  congr 1
  rw [List.countP_ofFn]
  simp only [rowOfBits_ofFn]
  rw [Finset.sum_boole]

private theorem syntheticQueryAvg_eq_one_of_forall {d : ℕ} {q : BitString d → Bool}
    {rows : List (List Bool)} (hne : rows ≠ []) (hall : ∀ w ∈ rows, q (rowOfBits d w) = true) :
    syntheticQueryAvg q rows = 1 := by
  unfold syntheticQueryAvg
  rw [List.countP_eq_length.mpr hall]
  have hpos : (rows.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hne).ne'
  exact inv_mul_cancel₀ hpos

private theorem syntheticQueryAvg_eq_zero_of_forall {d : ℕ} {q : BitString d → Bool}
    {rows : List (List Bool)} (hall : ∀ w ∈ rows, q (rowOfBits d w) = false) :
    syntheticQueryAvg q rows = 0 := by
  unfold syntheticQueryAvg
  have h0 : rows.countP (fun w => q (rowOfBits d w)) = 0 :=
    List.countP_eq_zero.mpr fun w hw => by simp [hall w hw]
  simp [h0]

private theorem exists_mem_of_syntheticQueryAvg_pos {d : ℕ} {q : BitString d → Bool}
    {rows : List (List Bool)} (hpos : 0 < syntheticQueryAvg q rows) :
    ∃ w ∈ rows, q (rowOfBits d w) = true := by
  unfold syntheticQueryAvg at hpos
  have hcpos : 0 < rows.countP (fun w => q (rowOfBits d w)) := by
    by_contra h0
    have hzero : rows.countP (fun w => q (rowOfBits d w)) = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
    simp [hzero] at hpos
  exact List.countP_pos_iff.mp hcpos

private theorem datasetRows_ne_nil {n d : ℕ} (hn : 1 ≤ n) (x : Fin n → BitString d) :
    datasetRows x ≠ [] := by
  simp only [datasetRows, ne_eq, List.ofFn_eq_nil_iff]
  omega

private theorem list_sum_map_sub_const {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun a => f a - c).sum = (l.map f).sum - c * l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

private theorem ofFn_rowOfBits_of_length_eq {d : ℕ} {w : List Bool} (h : w.length = d) :
    List.ofFn (rowOfBits d w) = w := by
  refine List.ext_getElem (by simp [h]) fun i _ hi' => ?_
  simp [rowOfBits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

private theorem pmf_bind_map_toOuterMeasure_le_add {α β : Type*} (p : PMF α) (K : α → PMF β)
    (P Q₁ Q₂ : α → β → Bool) (himp : ∀ a b, P a b = true → Q₁ a b = true ∨ Q₂ a b = true) :
    (p.bind fun a => (K a).map (P a)).toOuterMeasure {true} ≤
      (p.bind fun a => (K a).map (Q₁ a)).toOuterMeasure {true} +
        (p.bind fun a => (K a).map (Q₂ a)).toOuterMeasure {true} := by
  simp only [PMF.toOuterMeasure_apply_singleton, PMF.bind_apply, PMF.map_apply]
  rw [← tsum_add]
  refine tsum_le_tsum fun a => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  rw [← tsum_add]
  refine tsum_le_tsum fun b => ?_
  by_cases hP : P a b = true
  · rcases himp a b hP with h1 | h2
    · simp only [hP, h1, ↓reduceIte]
      exact le_self_add
    · simp only [hP, h2, ↓reduceIte]
      exact le_add_self
  · simp [hP]

/-! ### Section 2: DP Anti-Copying Bound ([Vadhan2016, §6.2, p. 57]) -/

private theorem iid_bind_swap {α : Type*} (μ : PMF α) :
    ∀ {n : ℕ} (j : Fin n),
      ((PMF.iid μ n).bind fun v => μ.map fun y => (Function.update v j y, v j)) =
        (PMF.iid μ n).bind fun v => μ.map fun y => (v, y)
  | 0, j => j.elim0
  | k + 1, j => by
    simp only [PMF.iid, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.update_cons_zero, Fin.cons_zero, PMF.map]
      conv_lhs =>
        arg 2
        ext a
        rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      congr 1 with y
      rw [PMF.bind_comm]
      rfl
    | succ j' =>
      refine congrArg (μ.bind ·) (funext fun a => ?_)
      simp only [Fin.cons_succ]
      have hih := iid_bind_swap μ j'
      have hmap := congrArg
        (PMF.map fun p : (Fin k → α) × α => (Fin.cons (α := fun _ => α) a p.1, p.2)) hih
      simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.cons_update] using hmap

private theorem toOuterMeasure_extract_eq_uniform_le {R : Type*} (κ : ℕ)
    (extract : R → Option (List Bool)) (ν : PMF R) :
    ((BitString.uniformList κ).bind fun m =>
        ν.map fun r => decide (extract r = some m)).toOuterMeasure {true} ≤
      (1 : ℝ≥0∞) / 2 ^ κ := by
  rw [PMF.toOuterMeasure_apply_singleton, PMF.bind_apply]
  have hswap : ∑' m : List Bool, BitString.uniformList κ m *
        (ν.map fun r => decide (extract r = some m)) true =
      ∑' r : R, ν r * ∑' m : List Bool,
        BitString.uniformList κ m * (if extract r = some m then (1 : ℝ≥0∞) else 0) := by
    simp only [PMF.map_apply, decide_eq_true_eq, eq_comm (a := true)]
    trans ∑' m : List Bool, ∑' r : R,
        BitString.uniformList κ m * (ν r * (if extract r = some m then (1 : ℝ≥0∞) else 0))
    · refine tsum_congr fun m => ?_
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun r => by by_cases h : extract r = some m <;> simp [h]
    · rw [tsum_comm]
      refine tsum_congr fun r => ?_
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun m => by ring
  rw [hswap]
  have hinner (r : R) : ∑' m : List Bool,
      BitString.uniformList κ m * (if extract r = some m then (1 : ℝ≥0∞) else 0) ≤
      (1 : ℝ≥0∞) / 2 ^ κ := by
    cases h : extract r with
    | none => simp
    | some w =>
      rw [tsum_eq_single w]
      · simpa only [↓reduceIte, mul_one, one_div] using BitString.uniformList_apply_le κ w
      · intro m hm
        simp [hm.symm]
  calc ∑' r : R, ν r * ∑' m : List Bool,
          BitString.uniformList κ m * (if extract r = some m then (1 : ℝ≥0∞) else 0)
      ≤ ∑' r : R, ν r * ((1 : ℝ≥0∞) / 2 ^ κ) :=
        tsum_le_tsum fun r => mul_le_mul_right (hinner r) _
    _ = (∑' r : R, ν r) * ((1 : ℝ≥0∞) / 2 ^ κ) := ENNReal.tsum_mul_right
    _ = (1 : ℝ≥0∞) / 2 ^ κ := by rw [ν.tsum_coe, one_mul]

private theorem prob_extract_eq_coord_le {X R : Type*} {n : ℕ} {ε : ℝ} {δ : ℝ≥0∞}
    {M : (Fin n → X) → PMF R} (hdp : DifferentiallyPrivate HammingAdjacent M ε δ)
    (κ : ℕ) (rowDist : List Bool → PMF X) (extract : R → Option (List Bool)) (j : Fin n) :
    let pairDist : PMF (List Bool × X) :=
      (BitString.uniformList κ).bind fun m => (rowDist m).map fun x => (m, x)
    ((PMF.iid pairDist n).bind fun v =>
        (M fun i => (v i).2).map fun r => decide (extract r = some (v j).1)).toOuterMeasure {true} ≤
      ENNReal.ofReal (Real.exp ε) / 2 ^ κ + δ := by
  intro pairDist
  let joint := (PMF.iid pairDist n).bind fun v => pairDist.map fun y => (v, y)
  let ev (v : Fin n → List Bool × X) (m : List Bool) : ℝ≥0∞ :=
    (M fun i => (v i).2).toOuterMeasure {r | extract r = some m}
  have hconst (v : Fin n → List Bool × X) (m : List Bool) :
      ev v m = ((M fun i => (v i).2).map fun r => decide (extract r = some m)) true := by
    simp only [ev, PMF.toOuterMeasure_apply, PMF.map_apply]
    exact tsum_congr fun r => by by_cases h : extract r = some m <;> simp [h]
  have hL : ((PMF.iid pairDist n).bind fun v =>
      (M fun i => (v i).2).map fun r => decide (extract r = some (v j).1)).toOuterMeasure {true} =
      ∑' p : (Fin n → List Bool × X) × (List Bool × X), joint p * ev p.1 (p.1 j).1 := by
    rw [PMF.toOuterMeasure_apply_singleton, PMF.bind_apply, PMF.tsum_bind_mul]
    refine tsum_congr fun v => ?_
    rw [PMF.tsum_map_mul]
    dsimp only
    rw [ENNReal.tsum_mul_right, pairDist.tsum_coe, one_mul, hconst]
  have hdp_step (p : (Fin n → List Bool × X) × (List Bool × X)) :
      ev p.1 (p.1 j).1 ≤
        ENNReal.ofReal (Real.exp ε) * ev (Function.update p.1 j p.2) (p.1 j).1 + δ := by
    have heq : (fun i => (Function.update p.1 j p.2 i).2) =
        Function.update (fun i => (p.1 i).2) j p.2.2 :=
      funext fun i => by by_cases hij : i = j <;> simp [hij]
    exact hdp (heq ▸ hammingAdjacent_update _ j p.2.2) _
  have hswap_sum :
      ∑' p : (Fin n → List Bool × X) × (List Bool × X),
        joint p * ev (Function.update p.1 j p.2) (p.1 j).1 =
      ∑' p : (Fin n → List Bool × X) × (List Bool × X), joint p * ev p.1 p.2.1 := by
    have hmap : joint.map (fun p => (Function.update p.1 j p.2, p.1 j)) = joint := by
      simpa only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def] using
        iid_bind_swap pairDist j
    simpa only [hmap] using
      (PMF.tsum_map_mul joint (fun p => (Function.update p.1 j p.2, p.1 j))
        (fun p => ev p.1 p.2.1)).symm
  have hindep :
      ∑' p : (Fin n → List Bool × X) × (List Bool × X), joint p * ev p.1 p.2.1 ≤
        (1 : ℝ≥0∞) / 2 ^ κ := by
    rw [PMF.tsum_bind_mul]
    refine (tsum_le_tsum fun v => mul_le_mul_right ?_ _).trans_eq
      (by rw [ENNReal.tsum_mul_right, (PMF.iid pairDist n).tsum_coe, one_mul])
    rw [PMF.tsum_map_mul, PMF.tsum_bind_mul]
    refine le_trans (le_of_eq (tsum_congr fun m =>
      congrArg (BitString.uniformList κ m * ·) ?_))
      (by simpa only [PMF.toOuterMeasure_apply_singleton, PMF.bind_apply] using
        toOuterMeasure_extract_eq_uniform_le κ extract (M fun i => (v i).2))
    rw [PMF.tsum_map_mul]
    dsimp only
    rw [ENNReal.tsum_mul_right, (rowDist m).tsum_coe, one_mul, hconst]
  rw [hL]
  refine (tsum_le_tsum fun p => mul_le_mul_right (hdp_step p) _).trans ?_
  have hsplit : ∑' p, joint p * (ENNReal.ofReal (Real.exp ε) *
        ev (Function.update p.1 j p.2) (p.1 j).1 + δ) =
      ENNReal.ofReal (Real.exp ε) *
        (∑' p, joint p * ev (Function.update p.1 j p.2) (p.1 j).1) + δ := by
    simp only [mul_add, ENNReal.tsum_mul_right, joint.tsum_coe, one_mul, tsum_add]
    rw [← ENNReal.tsum_mul_left]
    exact congrArg (· + δ) (tsum_congr fun p => by ring)
  rw [hsplit, hswap_sum, ← mul_one_div]
  gcongr

/-- **Differentially Private Anti-Copying Bound** ([Vadhan2016, §6.2, p. 57, Case 2]):
if `n` independent rows are formed by drawing uniform `κ`-bit messages `m_i` and independently
sampling `x_i ← rowDist m_i`, then for any `(ε, δ)`-DP mechanism `M` under `HammingAdjacent` and
any deterministic single-candidate extractor `extract : R → Option (List Bool)`, the probability
that `extract (M x)` outputs any input message `m_i` is at most
`n * (exp ε / 2 ^ κ + δ)`. -/
theorem prob_extract_mem_dataset_le {X R : Type*} {n : ℕ} {ε : ℝ} {δ : ℝ≥0∞}
    {M : (Fin n → X) → PMF R} (hdp : DifferentiallyPrivate HammingAdjacent M ε δ)
    (κ : ℕ) (rowDist : List Bool → PMF X) (extract : R → Option (List Bool)) :
    let pairDist : PMF (List Bool × X) :=
      (BitString.uniformList κ).bind fun m => (rowDist m).map fun x => (m, x)
    ((PMF.iid pairDist n).bind fun v =>
        (M fun i => (v i).2).map fun r =>
          decide (∃ i : Fin n, extract r = some (v i).1)).toOuterMeasure {true} ≤
      (n : ℝ≥0∞) * (ENNReal.ofReal (Real.exp ε) / 2 ^ κ + δ) := by
  intro pairDist
  classical
  have hsub : ((PMF.iid pairDist n).bind fun v =>
        (M fun i => (v i).2).map fun r =>
          decide (∃ i : Fin n, extract r = some (v i).1)).toOuterMeasure {true} ≤
      ∑ j : Fin n, ((PMF.iid pairDist n).bind fun v =>
        (M fun i => (v i).2).map fun r =>
          decide (extract r = some (v j).1)).toOuterMeasure {true} := by
    simp only [PMF.toOuterMeasure_apply_singleton, PMF.bind_apply, PMF.map_apply]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_le_tsum fun v => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ _
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_le_tsum fun r => ?_
    by_cases hex : ∃ j : Fin n, extract r = some (v j).1
    · obtain ⟨j₀, hj₀⟩ := hex
      have h1 : (M fun i => (v i).2) r ≤ ∑ j : Fin n,
          (if true = decide (extract r = some (v j).1) then (M fun i => (v i).2) r else 0) := by
        have hle := Finset.single_le_sum
          (f := fun j : Fin n =>
            if true = decide (extract r = some (v j).1) then (M fun i => (v i).2) r else 0)
          (fun _ _ => zero_le) (Finset.mem_univ j₀)
        simpa [hj₀] using hle
      have hex' : ∃ j : Fin n, extract r = some (v j).1 := ⟨j₀, hj₀⟩
      simpa [hex'] using h1
    · simp [hex]
  calc _ ≤ ∑ _j : Fin n, (ENNReal.ofReal (Real.exp ε) / 2 ^ κ + δ) :=
        hsub.trans (Finset.sum_le_sum fun j _ => prob_extract_eq_coord_le hdp κ rowDist extract j)
    _ = (n : ℝ≥0∞) * (ENNReal.ofReal (Real.exp ε) / 2 ^ κ + δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Section 3: Conjunction-to-Clause Approximation and Row Averaging -/

/-- Evaluate a CNF clause `c` on a `d`-bit row. -/
private def clausePred (d : ℕ) (c : Clause ℕ) (x : BitString d) : Bool :=
  Clause.eval (fun v => if h : v < d then x ⟨v, h⟩ else false) c

private theorem clausePred_rowOfBits {d : ℕ} {c : Clause ℕ} (hvars : ∀ l ∈ c, l.1 < d)
    (w : List Bool) :
    clausePred d c (rowOfBits d w) = Clause.eval (fun v => w.getD v false) c := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    simp only [clausePred, Clause.eval_cons, Literal.eval]
    have hl : l.1 < d := hvars l (List.mem_cons_self ..)
    simp only [hl, ↓reduceDIte, rowOfBits]
    congr 1
    exact ih fun l' hl' => hvars l' (List.mem_cons_of_mem _ hl')

private theorem sum_syntheticQueryAvg_clausePred {d : ℕ} (φ : CNF ℕ)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < d) (rows : List (List Bool)) :
    (φ.map fun c => syntheticQueryAvg (clausePred d c) rows).sum =
      (rows.length : ℝ)⁻¹ *
        (rows.map fun w => (φ.countP (Clause.eval fun v => w.getD v false) : ℝ)).sum := by
  have hfactor : (φ.map fun c => syntheticQueryAvg (clausePred d c) rows).sum =
      (rows.length : ℝ)⁻¹ *
        (φ.map fun c => (rows.countP (fun w => clausePred d c (rowOfBits d w)) : ℝ)).sum := by
    unfold syntheticQueryAvg
    rw [List.sum_map_mul_left]
  rw [hfactor]
  clear hfactor
  congr 1
  induction φ with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    have hc : ∀ w, clausePred d c (rowOfBits d w) = Clause.eval (fun v => w.getD v false) c :=
      clausePred_rowOfBits (hvars c (List.mem_cons_self ..))
    rw [ih fun c' hc' => hvars c' (List.mem_cons_of_mem _ hc')]
    clear ih
    induction rows with
    | nil => simp
    | cons w ws ihw =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, hc w]
      cases Clause.eval (fun v => w.getD v false) c <;> push_cast at ihw ⊢ <;> linarith

private theorem exists_row_countP_ge_of_sum_avg {d : ℕ} {φ : CNF ℕ}
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < d) {rows : List (List Bool)} (hne : rows ≠ []) {θ : ℝ}
    (hsum : θ * φ.length ≤ (φ.map fun c => syntheticQueryAvg (clausePred d c) rows).sum) :
    ∃ w ∈ rows, θ * φ.length ≤ (φ.countP (Clause.eval fun v => w.getD v false) : ℝ) := by
  rw [sum_syntheticQueryAvg_clausePred φ hvars rows] at hsum
  have hlen_pos : (0 : ℝ) < rows.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
  have hmul : (rows.length : ℝ) * (θ * φ.length) ≤
      (rows.map fun w => (φ.countP (Clause.eval fun v => w.getD v false) : ℝ)).sum := by
    rwa [inv_mul_eq_div, le_div_iff₀' hlen_pos] at hsum
  by_contra hlt
  push Not at hlt
  have hlt_sum : (rows.map fun w => (φ.countP (Clause.eval fun v => w.getD v false) : ℝ)).sum <
      (rows.length : ℝ) * (θ * φ.length) := by
    clear hsum hmul hlen_pos
    induction rows with
    | nil => exact (hne rfl).elim
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hw := hlt w (List.mem_cons_self ..)
      cases ws with
      | nil => simpa using hw
      | cons w' ws' =>
        have hws := ih (by simp) fun u hu => hlt u (List.mem_cons_of_mem _ hu)
        linarith
  linarith

private theorem syntheticQueryAvg_conjunction_split_free {d : ℕ}
    (ρ : BitString.PartialAssignment (Fin d)) {i : Fin d} (hnone : ρ i = none)
    (rows : List (List Bool)) :
    syntheticQueryAvg (conjunctionQuery ρ) rows =
      syntheticQueryAvg (conjunctionQuery (Function.update ρ i (some false))) rows +
        syntheticQueryAvg (conjunctionQuery (Function.update ρ i (some true))) rows := by
  let ρ₀ : BitString.PartialAssignment (Fin d) := Function.update ρ i (some false)
  let ρ₁ : BitString.PartialAssignment (Fin d) := Function.update ρ i (some true)
  unfold syntheticQueryAvg
  rw [← mul_add]
  congr 1
  norm_cast
  induction rows with
  | nil => rfl
  | cons w ws ihw =>
    simp only [List.countP_cons, ihw]
    have hagree (b : Bool) :
        ρ₀.Agrees (rowOfBits d w) ↔ ρ.Agrees (rowOfBits d w) ∧ rowOfBits d w i = false := by
      constructor
      · intro h
        refine ⟨fun j c hj => h j c ?_, h i false (by simp [ρ₀])⟩
        rcases eq_or_ne j i with rfl | hji
        · simp [hnone] at hj
        · simpa [ρ₀, hji] using hj
      · rintro ⟨hρ, hx⟩ j c hj
        rcases eq_or_ne j i with rfl | hji
        · simp only [ρ₀, Function.update_self, Option.some.injEq] at hj
          exact hj ▸ hx
        · exact hρ j c (by simpa [ρ₀, hji] using hj)
    have hagree1 :
        ρ₁.Agrees (rowOfBits d w) ↔ ρ.Agrees (rowOfBits d w) ∧ rowOfBits d w i = true := by
      constructor
      · intro h
        refine ⟨fun j c hj => h j c ?_, h i true (by simp [ρ₁])⟩
        rcases eq_or_ne j i with rfl | hji
        · simp [hnone] at hj
        · simpa [ρ₁, hji] using hj
      · rintro ⟨hρ, hx⟩ j c hj
        rcases eq_or_ne j i with rfl | hji
        · simp only [ρ₁, Function.update_self, Option.some.injEq] at hj
          exact hj ▸ hx
        · exact hρ j c (by simpa [ρ₁, hji] using hj)
    have h0 : conjunctionQuery ρ₀ (rowOfBits d w) =
        (conjunctionQuery ρ (rowOfBits d w) && !rowOfBits d w i) := by
      rw [Bool.eq_iff_iff]
      simp [conjunctionQuery, hagree false]
    have h1 : conjunctionQuery ρ₁ (rowOfBits d w) =
        (conjunctionQuery ρ (rowOfBits d w) && rowOfBits d w i) := by
      rw [Bool.eq_iff_iff]
      simp [conjunctionQuery, hagree1]
    rw [h0, h1]
    cases conjunctionQuery ρ (rowOfBits d w) <;> cases rowOfBits d w i <;> simp <;> omega

private theorem abs_sub_syntheticQueryAvg_conjunction_le {d t : ℕ} (htd : t ≤ d)
    {rows₁ rows₂ : List (List Bool)} {α : ℝ}
    (hacc : ∀ ρ : BitString.PartialAssignment (Fin d), ρ.support.card = t →
      |syntheticQueryAvg (conjunctionQuery ρ) rows₁ -
        syntheticQueryAvg (conjunctionQuery ρ) rows₂| ≤ α)
    (ρ : BitString.PartialAssignment (Fin d)) (hcard : ρ.support.card ≤ t) :
    |syntheticQueryAvg (conjunctionQuery ρ) rows₁ -
      syntheticQueryAvg (conjunctionQuery ρ) rows₂| ≤ (2 : ℝ) ^ (t - ρ.support.card) * α := by
  generalize hk : t - ρ.support.card = k
  induction k generalizing ρ with
  | zero =>
    have heq : ρ.support.card = t := by omega
    simpa using hacc ρ heq
  | succ k ih =>
    have hlt : ρ.support.card < d := by omega
    have hne : ρ.free.Nonempty := by
      have hcard_free : ρ.free.card = d - ρ.support.card := by
        rw [← BitString.PartialAssignment.compl_support, Finset.card_compl, Fintype.card_fin]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    have hnone : ρ i = none := BitString.PartialAssignment.mem_free.mp hi
    let ρ₀ : BitString.PartialAssignment (Fin d) := Function.update ρ i (some false)
    let ρ₁ : BitString.PartialAssignment (Fin d) := Function.update ρ i (some true)
    have hcard_upd (b : Bool) :
        BitString.PartialAssignment.support (Function.update ρ i (some b)) =
          insert i ρ.support := by
      ext j
      simp only [BitString.PartialAssignment.mem_support, Finset.mem_insert]
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [hji]
    have hcard0 : ρ₀.support.card = ρ.support.card + 1 := by
      rw [hcard_upd false, Finset.card_insert_of_notMem (by simp [hnone])]
    have hcard1 : ρ₁.support.card = ρ.support.card + 1 := by
      rw [hcard_upd true, Finset.card_insert_of_notMem (by simp [hnone])]
    have h0 := ih ρ₀ (by omega) (by omega)
    have h1 := ih ρ₁ (by omega) (by omega)
    rw [syntheticQueryAvg_conjunction_split_free ρ hnone rows₁,
      syntheticQueryAvg_conjunction_split_free ρ hnone rows₂]
    have hrearr :
        syntheticQueryAvg (conjunctionQuery ρ₀) rows₁ +
            syntheticQueryAvg (conjunctionQuery ρ₁) rows₁ -
          (syntheticQueryAvg (conjunctionQuery ρ₀) rows₂ +
            syntheticQueryAvg (conjunctionQuery ρ₁) rows₂) =
        (syntheticQueryAvg (conjunctionQuery ρ₀) rows₁ -
            syntheticQueryAvg (conjunctionQuery ρ₀) rows₂) +
          (syntheticQueryAvg (conjunctionQuery ρ₁) rows₁ -
            syntheticQueryAvg (conjunctionQuery ρ₁) rows₂) := by ring
    rw [hrearr]
    have htri := abs_add_le
      (syntheticQueryAvg (conjunctionQuery ρ₀) rows₁ -
        syntheticQueryAvg (conjunctionQuery ρ₀) rows₂)
      (syntheticQueryAvg (conjunctionQuery ρ₁) rows₁ -
        syntheticQueryAvg (conjunctionQuery ρ₁) rows₂)
    have hpow : (2 : ℝ) ^ (k + 1) * α = (2 : ℝ) ^ k * α + (2 : ℝ) ^ k * α := by ring
    linarith

private theorem clause_falsified_iff_agrees_or_taut {d : ℕ} (c : Clause ℕ)
    (hvars : ∀ l ∈ c, l.1 < d) :
    (∀ x : BitString d, clausePred d c x = true) ∨
      ∃ ρ : BitString.PartialAssignment (Fin d),
        ρ.support.card ≤ c.length ∧ (c ≠ [] → 1 ≤ ρ.support.card) ∧
        ∀ x : BitString d, clausePred d c x = !conjunctionQuery ρ x := by
  by_cases htaut : ∃ l₁ ∈ c, ∃ l₂ ∈ c, l₁.1 = l₂.1 ∧ l₁.2 ≠ l₂.2
  · left
    intro x
    obtain ⟨l₁, hl₁, l₂, hl₂, hv, hp⟩ := htaut
    simp only [clausePred, Clause.eval, List.any_eq_true]
    by_cases hval : x ⟨l₁.1, hvars l₁ hl₁⟩ = l₁.2
    · exact ⟨l₁, hl₁, by simp [Literal.eval, hvars l₁ hl₁, hval]⟩
    · refine ⟨l₂, hl₂, ?_⟩
      have hx : x ⟨l₂.1, hvars l₂ hl₂⟩ = x ⟨l₁.1, hvars l₁ hl₁⟩ := congrArg x (Fin.ext hv.symm)
      have hval2 : x ⟨l₂.1, hvars l₂ hl₂⟩ = l₂.2 := by
        rw [hx]
        cases h1 : x ⟨l₁.1, hvars l₁ hl₁⟩ <;> cases h2 : l₁.2 <;> cases h3 : l₂.2 <;> simp_all
      simp [Literal.eval, hvars l₂ hl₂, hval2]
  · right
    push Not at htaut
    let ρ : BitString.PartialAssignment (Fin d) := fun i =>
      (c.find? fun l => l.1 == i.val).map fun l => !l.2
    refine ⟨ρ, ?_, ?_, ?_⟩
    · have hcard_le : ρ.support.card ≤ (c.map Prod.fst).toFinset.card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun i hi => ?_) (fun _ _ _ _ h => Fin.ext h)
        simp only [Finset.mem_coe, BitString.PartialAssignment.mem_support,
          Option.isSome_iff_exists, ρ, Option.map_eq_some_iff] at hi
        obtain ⟨_, l, hl, -⟩ := hi
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
        exact ⟨l, List.mem_of_find?_eq_some hl,
          beq_iff_eq.mp (List.find?_some (p := fun l : Literal ℕ => l.1 == i.val) hl)⟩
      exact hcard_le.trans ((List.toFinset_card_le _).trans (List.length_map _).le)
    · intro hne
      cases c with
      | nil => exact (hne rfl).elim
      | cons l rest =>
        exact Finset.card_pos.mpr ⟨⟨l.1, hvars l (List.mem_cons_self ..)⟩, by simp [ρ]⟩
    · intro x
      rw [Bool.eq_iff_iff, Bool.not_eq_true', conjunctionQuery, decide_eq_false_iff_not]
      simp only [clausePred, Clause.eval, List.any_eq_true, BitString.PartialAssignment.Agrees]
      constructor
      · rintro ⟨l, hl, hlit⟩ hAg
        have hsome : (c.find? fun l' => l'.1 == l.1).isSome :=
          List.find?_isSome.mpr ⟨l, hl, by simp⟩
        obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp hsome
        have hρ_eq : ρ ⟨l.1, hvars l hl⟩ = some (!l.2) := by
          simp only [ρ, Option.map_eq_some_iff]
          exact ⟨l', hl', congrArg (!·) (htaut l' (List.mem_of_find?_eq_some hl') l hl
            (beq_iff_eq.mp (List.find?_some (p := fun l' : Literal ℕ => l'.1 == l.1) hl')))⟩
        have hxe := hAg ⟨l.1, hvars l hl⟩ (!l.2) hρ_eq
        simp only [Literal.eval, hvars l hl, ↓reduceDIte, beq_iff_eq] at hlit
        simp [hlit] at hxe
      · intro hnot
        push Not at hnot
        obtain ⟨i, b, hi, hne⟩ := hnot
        simp only [ρ, Option.map_eq_some_iff] at hi
        obtain ⟨l, hl, rfl⟩ := hi
        have hl_mem := List.mem_of_find?_eq_some hl
        have hxi : x ⟨l.1, hvars l hl_mem⟩ = x i :=
          congrArg x (Fin.ext (beq_iff_eq.mp
            (List.find?_some (p := fun l : Literal ℕ => l.1 == i.val) hl)))
        refine ⟨l, hl_mem, ?_⟩
        simp only [Literal.eval, hvars l hl_mem, ↓reduceDIte, beq_iff_eq, hxi]
        cases hx : x i <;> cases hl2 : l.2 <;> simp_all

private theorem abs_sub_syntheticQueryAvg_clause_le {d t : ℕ} (_ht : 1 ≤ t) (htd : t ≤ d)
    {rows₁ rows₂ : List (List Bool)} (hne₁ : rows₁ ≠ []) (hne₂ : rows₂ ≠ [])
    {α : ℝ} (hα : 0 ≤ α)
    (hacc : ∀ ρ : BitString.PartialAssignment (Fin d), ρ.support.card = t →
      |syntheticQueryAvg (conjunctionQuery ρ) rows₁ -
        syntheticQueryAvg (conjunctionQuery ρ) rows₂| ≤ α)
    (c : Clause ℕ) (hclen : c.length ≤ t) (hvars : ∀ l ∈ c, l.1 < d) :
    |syntheticQueryAvg (clausePred d c) rows₁ - syntheticQueryAvg (clausePred d c) rows₂| ≤
      (2 : ℝ) ^ (t - 1) * α := by
  rcases eq_or_ne c [] with rfl | hcne
  · have h0 (rows : List (List Bool)) : syntheticQueryAvg (clausePred d []) rows = 0 :=
      syntheticQueryAvg_eq_zero_of_forall fun _ _ => rfl
    rw [h0 rows₁, h0 rows₂, sub_self, abs_zero]
    positivity
  rcases clause_falsified_iff_agrees_or_taut c hvars with htaut | ⟨ρ, hcard, hpos, hiff⟩
  · rw [syntheticQueryAvg_eq_one_of_forall hne₁ fun w _ => htaut _,
      syntheticQueryAvg_eq_one_of_forall hne₂ fun w _ => htaut _, sub_self, abs_zero]
    positivity
  · have hcompl (rows : List (List Bool)) (hne : rows ≠ []) :
        syntheticQueryAvg (clausePred d c) rows =
          1 - syntheticQueryAvg (conjunctionQuery ρ) rows := by
      unfold syntheticQueryAvg
      have hsum : (rows.countP fun w => clausePred d c (rowOfBits d w)) +
          (rows.countP fun w => conjunctionQuery ρ (rowOfBits d w)) = rows.length := by
        have hlen := (List.length_eq_countP_add_countP (fun w => conjunctionQuery ρ (rowOfBits d w))
          (l := rows)).symm
        rw [add_comm] at hlen
        have hcongr : rows.countP (fun w => clausePred d c (rowOfBits d w)) =
            rows.countP (fun a => decide ¬conjunctionQuery ρ (rowOfBits d a) = true) :=
          List.countP_congr fun w _ => by simp [hiff]
        rwa [hcongr]
      have hlen_ne : (rows.length : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hne).ne'
      have hsumR : (rows.countP (fun w => clausePred d c (rowOfBits d w)) : ℝ) +
          (rows.countP (fun w => conjunctionQuery ρ (rowOfBits d w)) : ℝ) = rows.length := by
        exact_mod_cast hsum
      field_simp [hlen_ne]
      linarith
    rw [hcompl rows₁ hne₁, hcompl rows₂ hne₂,
      show 1 - syntheticQueryAvg (conjunctionQuery ρ) rows₁ -
        (1 - syntheticQueryAvg (conjunctionQuery ρ) rows₂) =
        -(syntheticQueryAvg (conjunctionQuery ρ) rows₁ -
          syntheticQueryAvg (conjunctionQuery ρ) rows₂) by ring, abs_neg]
    refine (abs_sub_syntheticQueryAvg_conjunction_le htd hacc ρ (hcard.trans hclen)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_left (hpos hcne) t)) hα

/-! ### Section 4: Signature Witness Encoding and Forger Reduction Engine -/

/-- Pad a bitstring `w` on the right with `false` to length `max d w.length`. -/
private def padBits (d : ℕ) (w : List Bool) : List Bool :=
  w ++ List.replicate (d - w.length) false

private theorem getD_padBits (d : ℕ) (w : List Bool) (i : ℕ) :
    (padBits d w).getD i false = w.getD i false := by
  unfold padBits
  by_cases hi : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hi),
      List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    by_cases h2 : i - w.length < d - w.length
    · simp [h2]
    · simp [h2]

private theorem length_padBits_of_le {d : ℕ} {w : List Bool} (h : w.length ≤ d) :
    (padBits d w).length = d := by
  simp [padBits]
  omega

private theorem isPolyTime_padBits {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {w : α → List Bool}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => padBits (d a) (w a)) encIn encBits := by
  unfold padBits
  polytime

/-- Unary-length-prefixed signature witness encoding padded to length `L`:
`m ++ replicate σ.length true ++ [false] ++ σ ++ replicate (L - _) false`. -/
private def encSigWitness (L : ℕ) (m σ : List Bool) : List Bool :=
  padBits L (m ++ List.replicate σ.length true ++ [false] ++ σ)

/-- Decode a candidate `(m, σ)` pair from a witness bitstring `w` at security parameter `κ`. -/
private def decSigWitness (κ : ℕ) (w : List Bool) : List Bool × List Bool :=
  let m := w.take κ
  let rest := w.drop κ
  let sigLen := rest.idxOf false
  let σ := (rest.drop (sigLen + 1)).take sigLen
  (m, σ)

private theorem idxOf_false_replicate_true_cons (k : ℕ) (tail : List Bool) :
    (List.replicate k true ++ false :: tail).idxOf false = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

private theorem decSigWitness_encSigWitness {κ L : ℕ} {m σ : List Bool}
    (hm : m.length = κ) (_hL : κ + 2 * σ.length + 1 ≤ L) :
    decSigWitness κ (encSigWitness L m σ) = (m, σ) := by
  have htake : (encSigWitness L m σ).take κ = m := by
    unfold encSigWitness padBits
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.take_left' hm]
  have hdrop : (encSigWitness L m σ).drop κ =
      List.replicate σ.length true ++
        false :: (σ ++ List.replicate
          (L - (m ++ List.replicate σ.length true ++ [false] ++ σ).length) false) := by
    unfold encSigWitness padBits
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.drop_left' hm]
    simp [List.append_assoc]
  dsimp only [decSigWitness]
  rw [htake, hdrop, idxOf_false_replicate_true_cons]
  have heq : List.replicate σ.length true ++
      false :: (σ ++ List.replicate
        (L - (m ++ List.replicate σ.length true ++ [false] ++ σ).length) false) =
      (List.replicate σ.length true ++ [false]) ++
      (σ ++ List.replicate
        (L - (m ++ List.replicate σ.length true ++ [false] ++ σ).length) false) := by
    simp [List.append_assoc]
  rw [heq, List.drop_left' (by simp), List.take_left' rfl]

private theorem length_encSigWitness {κ L : ℕ} {m σ : List Bool}
    (hm : m.length = κ) (hL : κ + 2 * σ.length + 1 ≤ L) :
    (encSigWitness L m σ).length = L := by
  refine length_padBits_of_le ?_
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, hm]
  omega

private theorem isPolyTime_decSigWitness_pair {α : Type} {encIn : α ↪ List Bool}
    {κ : α → ℕ} {w : α → List Bool}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => decSigWitness (κ a) (w a)) encIn (encProd encBits encBits) := by
  have hrest : ComputableInPolyTime (fun a => (w a).drop (κ a)) encIn encBits := by polytime
  have hlen : ComputableInPolyTime (fun a => ((w a).drop (κ a)).idxOf false) encIn encUnary :=
    ComputableInPolyTime.idxOfWithInput_beq
      (ComputableInPolyTime.bitsToList.comp hrest) (ComputableInPolyTime.const false)
  have hm : ComputableInPolyTime (fun a => (w a).take (κ a)) encIn encBits := by polytime
  have hσ : ComputableInPolyTime
      (fun a => (((w a).drop (κ a)).drop (((w a).drop (κ a)).idxOf false + 1)).take
        (((w a).drop (κ a)).idxOf false)) encIn encBits := by polytime
  exact hm.prod hσ

private theorem isPolyTime_verify_decSigWitness (S : SignatureScheme)
    {α : Type} {encIn : α ↪ List Bool} {κ : α → ℕ} {pk w : α → List Bool}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime
      (fun a =>
        let pair := decSigWitness (κ a) (w a)
        (pair.1.length == κ a) && S.verify (pk a) pair.1 pair.2) encIn encBool := by
  have hpair := isPolyTime_decSigWitness_pair hκ hw
  have hm := (ComputableInPolyTime.fst encBits encBits).comp hpair
  have hσ := (ComputableInPolyTime.snd encBits encBits).comp hpair
  exact ComputableInPolyTime.bool_and' (by polytime)
    (S.computableInPolyTime_verify_comp hpk hm hσ)

/-- Build the `NPRelation` for verifying signatures of `S` on `κ`-bit messages under `pk`. -/
private theorem exists_sigNPRelation (S : SignatureScheme) :
    ∃ (sigBound : ℕ → ℕ) (R : NPRelation (encProd encUnary encBits)),
      ComputableInPolyTime sigBound encUnary encUnary ∧
      (∀ κ, ∀ keys ∈ (ProbComp.eval (S.keyGen κ)).support, ∀ m, m.length = κ →
        ∀ σ ∈ (ProbComp.eval (S.sign keys.2 m)).support, σ.length ≤ sigBound κ) ∧
      (∀ κ pk m σ, m.length = κ → σ.length ≤ sigBound κ → S.verify pk m σ = true →
        R.IsWitness (κ, pk)
          (encSigWitness (R.certLength.eval (encProd encUnary encBits (κ, pk)).length) m σ)) ∧
      (∀ κ pk w, R.IsWitness (κ, pk) w →
        (decSigWitness κ w).1.length = κ ∧
        S.verify pk (decSigWitness κ w).1 (decSigWitness κ w).2 = true) := by
  obtain ⟨sigBound, hsigPoly, hsigLe⟩ := S.exists_sign_length_bound_of_length_eq
  obtain ⟨P, hP⟩ := hsigPoly.exists_polynomial_eval_length_le (2 * Polynomial.X + 1)
  let certPoly : Polynomial ℕ := Polynomial.X + P + 1
  let ver : (ℕ × List Bool) × List Bool → Bool := fun p =>
    let pair := decSigWitness p.1.1 p.2
    (pair.1.length == p.1.1) && S.verify p.1.2 pair.1 pair.2
  have hver : ComputableInPolyTime ver (encProd (encProd encUnary encBits) encBits) encBool :=
    isPolyTime_verify_decSigWitness S (by polytime) (by polytime) (by polytime)
  refine ⟨sigBound, ⟨certPoly, ver, hver⟩, hsigPoly, hsigLe, ?_, ?_⟩
  · intro κ pk m σ hm hσ hverify
    have hκ_le : κ ≤ (encProd encUnary encBits (κ, pk)).length := by
      have h1 := length_le_encProd_left encUnary encBits (κ, pk)
      simpa only [encUnary_apply, List.length_replicate] using h1
    have hPκ : 2 * sigBound κ + 1 ≤ P.eval κ := by
      simpa only [encUnary_apply, List.length_replicate, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] using hP κ
    have hPmono : P.eval κ ≤ P.eval (encProd encUnary encBits (κ, pk)).length :=
      P.eval_mono hκ_le
    have hL : κ + 2 * σ.length + 1 ≤ certPoly.eval (encProd encUnary encBits (κ, pk)).length := by
      simp only [certPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      omega
    refine ⟨length_encSigWitness hm hL, ?_⟩
    simp only [ver, decSigWitness_encSigWitness hm hL, hm, beq_self_eq_true, Bool.true_and, hverify]
  · intro κ pk w hw
    have hv := hw.2
    simp only [ver, Bool.and_eq_true, beq_iff_eq] at hv
    exact hv

/-- The EUF-CMA forger constructed from a synthetic-data mechanism `M`, row encoder `encodeRow`,
and candidate extractor `extract`. -/
private noncomputable def forgerOfMechanism (sigBound dim n : ℕ → ℕ)
    (encodeRow : ℕ → List Bool → List Bool → List Bool → List Bool)
    (extract : ℕ → List Bool → List (List Bool) → Option (List Bool × List Bool))
    (M : ℕ × List Bool × List (List Bool) → ProbComp (List (List Bool))) : Forger :=
  fun κ pk => do
    let rows ← OracleComp.replicate (n (dim κ)) do
      let m ← ProbOracleComp.sample (BitString.sampleList κ)
      let σ ← List.take (sigBound κ) <$> ProbOracleComp.query ((), m)
      pure (encodeRow κ pk m σ)
    (fun zHat => (extract κ pk zHat).getD ([], [])) <$> ProbOracleComp.sample (M (κ, pk, rows))

private theorem eval_interpret_replicate_signedRow (S : SignatureScheme)
    (sigBound : ℕ → ℕ) (encodeRow : ℕ → List Bool → List Bool → List Bool → List Bool)
    (κ : ℕ) (pk sk : List Bool)
    (hbound : ∀ m, m.length = κ → ∀ σ ∈ (ProbComp.eval (S.sign sk m)).support,
      σ.length ≤ sigBound κ)
    (k : ℕ) (acc : List (List Bool)) :
    let step : FunctionOracleComp Unit (List Bool) := do
      let m ← ProbOracleComp.sample (BitString.sampleList κ)
      let σ ← List.take (sigBound κ) <$> ProbOracleComp.query ((), m)
      pure (encodeRow κ pk m σ)
    let pairDist : PMF (List Bool × List Bool) :=
      (BitString.uniformList κ).bind fun m =>
        (ProbComp.eval (S.sign sk m)).map fun σ => (m, encodeRow κ pk m σ)
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        (S.signingOracle κ sk)) (OracleComp.replicate k step)).run acc) =
      (PMF.iid pairDist k).map fun v =>
        (List.ofFn fun i => (v i).2, (List.ofFn fun i => (v i).1).reverse ++ acc) := by
  intro step pairDist
  induction k generalizing acc with
  | zero =>
    simp [PMF.iid, runWith_norm]
  | succ k ih =>
    simp only [OracleComp.replicate_succ, OracleComp.interpret_bind, OracleComp.interpret_map,
      StateT.run_bind, StateT.run_map, ProbComp.eval_bind, ProbComp.eval_map, PMF.iid,
      PMF.monad_bind_eq_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hstep : ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
          (S.signingOracle κ sk)) step).run acc) =
        pairDist.map fun p => (p.2, p.1 :: acc) := by
      rw [ProbOracleComp.eval_run_interpret, ← ProbOracleComp.runWith_eq_run_interpret]
      simp only [step, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_pure, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_query, BitString.eval_sampleList, pairDist,
        PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun m hm => ?_
      have hmlen : m.length = κ := BitString.length_of_mem_support_uniformList hm
      simp only [SignatureScheme.signingOracle, SignatureScheme.signingOracleOn, hmlen,
        beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, PMF.map]
      refine PMF.bind_congr_on_support _ _ _ fun σ hσ => ?_
      simp [List.take_of_length_le (hbound m hmlen σ hσ)]
    rw [hstep, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun p _ => ?_
    dsimp only [Function.comp_def]
    rw [ih (p.1 :: acc), PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => ?_)
    simp [List.ofFn_succ, List.reverse_cons, List.append_assoc]

private theorem isOraclePPT_forgerOfMechanism (sigBound dim n : ℕ → ℕ)
    (hsigPoly : ComputableInPolyTime sigBound encUnary encUnary)
    (hdimPoly : ComputableInPolyTime dim encUnary encUnary)
    (hnPoly : ComputableInPolyTime n encUnary encUnary)
    (encodeRow : ℕ → List Bool → List Bool → List Bool → List Bool)
    (hencRow : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) => encodeRow p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBits)
    (extract : ℕ → List Bool → List (List Bool) → Option (List Bool × List Bool))
    (hextract : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (List Bool) => extract p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) (encList encBits))
      (encSilentOption (encProd encBits encBits)))
    (M : ℕ × List Bool × List (List Bool) → ProbComp (List (List Bool)))
    (hMppt : IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) (encList encBits) M) :
    IsOraclePPT (encProd encBits encBits)
      (forgerOfMechanism sigBound dim n encodeRow extract M) := by
  have hm_ppt : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => ProbOracleComp.sample (BitString.sampleList p.1)) :=
    (ComputableInPolyTime.sampleList (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
      (Operation := Unit)
  have hq_ppt : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun q : (ℕ × List Bool) × List Bool =>
        List.take (sigBound q.1.1) <$> ProbOracleComp.query ((), q.2)) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.snd _ _)
      (hsigPoly.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hstep_ppt : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => do
        let m ← ProbOracleComp.sample (BitString.sampleList p.1)
        let σ ← List.take (sigBound p.1) <$> ProbOracleComp.query ((), m)
        pure (encodeRow p.1 p.2 m σ)) :=
    hm_ppt.bind_with (hq_ppt.map_with (hencRow.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _)))))
  have hrep_ppt := hstep_ppt.replicate ((hnPoly.comp hdimPoly).comp (ComputableInPolyTime.fst _ _))
  have hM_ppt : IsOraclePPTOn (encProd (encProd encUnary encBits) (encList encBits))
      (encList encBits)
      (fun q : (ℕ × List Bool) × List (List Bool) =>
        ProbOracleComp.sample (M (q.1.1, q.1.2, q.2))) :=
    (hMppt.preprocess (by polytime)).isOraclePPTOn (Operation := Unit)
  have hpost : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List (List Bool) => (extract q.1.1 q.1.2 q.2).getD ([], []))
      (encProd (encProd encUnary encBits) (encList encBits)) (encProd encBits encBits) :=
    ComputableInPolyTime.optionGetDWithInput hextract (ComputableInPolyTime.const ([], []))
  exact (hrep_ppt.bind_with (hM_ppt.map_with
    (f := fun q z => (extract q.1.1 q.1.2 z).getD ([], []))
    (hpost.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))))).isOraclePPT

private theorem mem_support_iid_signedRow {α : Type*} (S : SignatureScheme) (κ : ℕ)
    (sk : List Bool) (f : List Bool → List Bool → α) {k : ℕ} {v : Fin k → List Bool × α}
    (hv : v ∈ (PMF.iid ((BitString.uniformList κ).bind fun m =>
      (ProbComp.eval (S.sign sk m)).map fun σ => (m, f m σ)) k).support) (i : Fin k) :
    ∃ m σ, m.length = κ ∧ σ ∈ (ProbComp.eval (S.sign sk m)).support ∧ v i = (m, f m σ) := by
  obtain ⟨m, hm, hσ⟩ := (PMF.mem_support_bind_iff _ _ _).mp ((PMF.mem_support_iid_iff _ _).mp hv i)
  obtain ⟨σ, hσ, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hσ
  exact ⟨m, σ, BitString.length_of_mem_support_uniformList hm, hσ, heq.symm⟩

private theorem forger_eval_eq_iid_bind (S : SignatureScheme)
    (sigBound dim n : ℕ → ℕ)
    (encodeRow : ℕ → List Bool → List Bool → List Bool → List Bool)
    (extract : ℕ → List Bool → List (List Bool) → Option (List Bool × List Bool))
    (M : ℕ × List Bool × List (List Bool) → ProbComp (List (List Bool)))
    (κ : ℕ) (keys : List Bool × List Bool)
    (hsigLe : ∀ m, m.length = κ → ∀ σ ∈ (ProbComp.eval (S.sign keys.2 m)).support,
      σ.length ≤ sigBound κ)
    (hlenRow : ∀ m, m.length = κ → ∀ σ ∈ (ProbComp.eval (S.sign keys.2 m)).support,
      (encodeRow κ keys.1 m σ).length = dim κ) :
    let pairDist := (BitString.uniformList κ).bind fun m =>
      (ProbComp.eval (S.sign keys.2 m)).map fun σ =>
        (m, rowOfBits (dim κ) (encodeRow κ keys.1 m σ))
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        (S.signingOracle κ keys.2))
      (forgerOfMechanism sigBound dim n encodeRow extract M κ keys.1)).run [])).map fun out =>
        (out.1.1.length == κ) && !out.2.contains out.1.1 &&
          S.verify keys.1 out.1.1 out.1.2) =
      (PMF.iid pairDist (n (dim κ))).bind fun v =>
        (ProbComp.eval (M (κ, keys.1, datasetRows fun i => (v i).2))).map fun zHat =>
          let p := (extract κ keys.1 zHat).getD ([], [])
          (p.1.length == κ) && !(List.ofFn fun i => (v i).1).reverse.contains p.1 &&
            S.verify keys.1 p.1 p.2 := by
  intro pairDist
  have hinterp := eval_interpret_replicate_signedRow S sigBound encodeRow κ keys.1 keys.2
    hsigLe (n (dim κ)) []
  have hpair_eq : PMF.iid pairDist (n (dim κ)) =
      (PMF.iid ((BitString.uniformList κ).bind fun m =>
        (ProbComp.eval (S.sign keys.2 m)).map fun σ => (m, encodeRow κ keys.1 m σ))
        (n (dim κ))).map (fun v i => ((v i).1, rowOfBits (dim κ) (v i).2)) := by
    have h1 : pairDist = ((BitString.uniformList κ).bind fun m =>
        (ProbComp.eval (S.sign keys.2 m)).map fun σ => (m, encodeRow κ keys.1 m σ)).map
        (fun p => (p.1, rowOfBits (dim κ) p.2)) := by
      simp [pairDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [h1, PMF.iid_map]
  simp only [forgerOfMechanism, OracleComp.interpret_bind, StateT.run_bind, ProbComp.eval_bind,
    hinterp, hpair_eq, PMF.map_bind, PMF.bind_map, Function.comp_def, List.append_nil]
  refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
  have hrows_eq : List.ofFn (fun i => (v i).2) =
      datasetRows (fun i => rowOfBits (dim κ) (v i).2) :=
    List.ext_getElem (by simp [datasetRows]) fun t ht _ => by
      obtain ⟨m, σ, hmlen, hσ, heq⟩ :=
        mem_support_iid_signedRow S κ keys.2 _ hv ⟨t, by simpa using ht⟩
      simpa [datasetRows] using (ofFn_rowOfBits_of_length_eq
        ((congrArg (fun p => p.2.length) heq).trans (hlenRow m hmlen σ hσ))).symm
  rw [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map,
    ProbOracleComp.eval_run_interpret, ← ProbOracleComp.runWith_eq_run_interpret,
    ProbOracleComp.runWith_sample, PMF.map_comp, PMF.map_comp, hrows_eq]
  rfl

private theorem forger_win_add_copy_ge_of_key (S : SignatureScheme)
    (sigBound dim n : ℕ → ℕ)
    (encodeRow : ℕ → List Bool → List Bool → List Bool → List Bool)
    (extract : ℕ → List Bool → List (List Bool) → Option (List Bool × List Bool))
    (M : ℕ × List Bool × List (List Bool) → ProbComp (List (List Bool)))
    (ε : ℝ) (δ : ℕ → ℝ≥0∞) (p_acc : ℝ) (κ : ℕ)
    (keys : List Bool × List Bool)
    (hsigLe : ∀ m, m.length = κ → ∀ σ ∈ (ProbComp.eval (S.sign keys.2 m)).support,
      σ.length ≤ sigBound κ)
    (hlenRow : ∀ m, m.length = κ → ∀ σ ∈ (ProbComp.eval (S.sign keys.2 m)).support,
      (encodeRow κ keys.1 m σ).length = dim κ)
    (hdp : DifferentiallyPrivate HammingAdjacent
      (fun x : Fin (n (dim κ)) → BitString (dim κ) => ProbComp.eval (M (κ, keys.1, datasetRows x)))
      ε (δ (dim κ)))
    (hacc : ∀ x : Fin (n (dim κ)) → BitString (dim κ),
      (∀ i, ∃ m σ, m.length = κ ∧ σ ∈ (ProbComp.eval (S.sign keys.2 m)).support ∧
        List.ofFn (x i) = encodeRow κ keys.1 m σ) →
      ENNReal.ofReal p_acc ≤
        (ProbComp.eval (M (κ, keys.1, datasetRows x))).toOuterMeasure
          {zHat | ∃ mHat σHat, extract κ keys.1 zHat = some (mHat, σHat) ∧
            mHat.length = κ ∧ S.verify keys.1 mHat σHat = true}) :
    ENNReal.ofReal p_acc ≤
      ((ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
          (S.signingOracle κ keys.2))
        (forgerOfMechanism sigBound dim n encodeRow extract M κ keys.1)).run [])).map fun out =>
          (out.1.1.length == κ) && !out.2.contains out.1.1 &&
            S.verify keys.1 out.1.1 out.1.2).toOuterMeasure {true} +
      (n (dim κ) : ℝ≥0∞) * (ENNReal.ofReal (Real.exp ε) / 2 ^ κ + δ (dim κ)) := by
  classical
  let pairDist := (BitString.uniformList κ).bind fun m =>
    (ProbComp.eval (S.sign keys.2 m)).map fun σ =>
      (m, rowOfBits (dim κ) (encodeRow κ keys.1 m σ))
  let M_eval (v : Fin (n (dim κ)) → List Bool × BitString (dim κ)) :=
    ProbComp.eval (M (κ, keys.1, datasetRows fun i => (v i).2))
  let isGood (zHat : List (List Bool)) :=
    decide (∃ mHat σHat, extract κ keys.1 zHat = some (mHat, σHat) ∧
      mHat.length = κ ∧ S.verify keys.1 mHat σHat = true)
  let isForge (v : Fin (n (dim κ)) → List Bool × BitString (dim κ)) (zHat : List (List Bool)) :=
    let p := (extract κ keys.1 zHat).getD ([], [])
    (p.1.length == κ) && !(List.ofFn fun i => (v i).1).reverse.contains p.1 &&
      S.verify keys.1 p.1 p.2
  have hcopy := prob_extract_mem_dataset_le hdp κ
    (fun m => (ProbComp.eval (S.sign keys.2 m)).map fun σ =>
      rowOfBits (dim κ) (encodeRow κ keys.1 m σ))
    (fun zHat => (extract κ keys.1 zHat).map Prod.fst)
  simp only [PMF.map_comp, Function.comp_def] at hcopy
  have hgood : ENNReal.ofReal p_acc ≤
      ((PMF.iid pairDist (n (dim κ))).bind fun v =>
        (M_eval v).map isGood).toOuterMeasure {true} := by
    rw [PMF.toOuterMeasure_apply_singleton, PMF.bind_apply, ← one_mul (ENNReal.ofReal p_acc),
      ← (PMF.iid pairDist (n (dim κ))).tsum_coe, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun v => ?_
    by_cases hv : v ∈ (PMF.iid pairDist (n (dim κ))).support
    · refine mul_le_mul_right ((hacc (fun i => (v i).2) fun i => ?_).trans_eq ?_) _
      · obtain ⟨m, σ, hmlen, hσ, heq⟩ := mem_support_iid_signedRow S κ keys.2 _ hv i
        exact ⟨m, σ, hmlen, hσ,
          (congrArg (fun r => List.ofFn r.2) heq).trans
            (ofFn_rowOfBits_of_length_eq (hlenRow m hmlen σ hσ))⟩
      · rw [PMF.toOuterMeasure_apply, PMF.map_apply]
        exact tsum_congr fun zHat => by
          by_cases h : ∃ mHat σHat, extract κ keys.1 zHat = some (mHat, σHat) ∧
            mHat.length = κ ∧ S.verify keys.1 mHat σHat = true
          · simp [isGood, h, M_eval]
          · simp [isGood, h]
    · rw [PMF.mem_support_iff, not_not] at hv
      simp [hv]
  have hunion := pmf_bind_map_toOuterMeasure_le_add (PMF.iid pairDist (n (dim κ))) M_eval
    (fun _ => isGood) isForge
    (fun v zHat =>
      decide (∃ i : Fin (n (dim κ)), (extract κ keys.1 zHat).map Prod.fst = some (v i).1))
    (fun v zHat hz => by
      obtain ⟨mHat, σHat, hex, hmlen, hver⟩ := of_decide_eq_true hz
      by_cases hmem : ∃ i : Fin (n (dim κ)), (v i).1 = mHat
      · obtain ⟨i, hi⟩ := hmem
        exact Or.inr (decide_eq_true ⟨i, by simp [hex, hi]⟩)
      · left
        simpa [isForge, hex, hmlen, hver] using fun i hi => hmem ⟨i, hi⟩)
  rw [forger_eval_eq_iid_bind S sigBound dim n encodeRow extract M κ keys hsigLe hlenRow]
  exact hgood.trans (hunion.trans (add_le_add_right hcopy _))

private theorem not_dp_mechanism_of_extractable (S : SignatureScheme) (hS : S.EUFCMA)
    (sigBound dim n : ℕ → ℕ)
    (hsigPoly : ComputableInPolyTime sigBound encUnary encUnary)
    (hsigLe : ∀ κ, ∀ keys ∈ (ProbComp.eval (S.keyGen κ)).support, ∀ m, m.length = κ →
      ∀ σ ∈ (ProbComp.eval (S.sign keys.2 m)).support, σ.length ≤ sigBound κ)
    (hdimPoly : ComputableInPolyTime dim encUnary encUnary)
    (hnPoly : ComputableInPolyTime n encUnary encUnary)
    (encodeRow : ℕ → List Bool → List Bool → List Bool → List Bool)
    (hencRow : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) => encodeRow p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBits)
    (hlenRow : ∀ κ, ∀ keys ∈ (ProbComp.eval (S.keyGen κ)).support, ∀ m, m.length = κ →
      ∀ σ ∈ (ProbComp.eval (S.sign keys.2 m)).support,
        (encodeRow κ keys.1 m σ).length = dim κ)
    (extract : ℕ → List Bool → List (List Bool) → Option (List Bool × List Bool))
    (hextract : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (List Bool) => extract p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) (encList encBits))
      (encSilentOption (encProd encBits encBits)))
    (M : ℕ × List Bool × List (List Bool) → ProbComp (List (List Bool)))
    (hMppt : IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) (encList encBits) M)
    (ε : ℝ) (δ : ℕ → ℝ≥0∞) (c_δ p_acc : ℝ) (hp_pos : 0 < p_acc) (hc_lt : c_δ < p_acc)
    (hδ_bnd : ∀ d, (n d : ℝ≥0∞) * δ d ≤ ENNReal.ofReal c_δ)
    (hdp : ∀ κ pk, DifferentiallyPrivate HammingAdjacent
      (fun x : Fin (n (dim κ)) → BitString (dim κ) => ProbComp.eval (M (κ, pk, datasetRows x)))
      ε (δ (dim κ)))
    (hacc : ∀ κ, ∀ keys ∈ (ProbComp.eval (S.keyGen κ)).support,
      ∀ x : Fin (n (dim κ)) → BitString (dim κ),
        (∀ i, ∃ m σ, m.length = κ ∧ σ ∈ (ProbComp.eval (S.sign keys.2 m)).support ∧
          List.ofFn (x i) = encodeRow κ keys.1 m σ) →
        ENNReal.ofReal p_acc ≤
          (ProbComp.eval (M (κ, keys.1, datasetRows x))).toOuterMeasure
            {zHat | ∃ mHat σHat, extract κ keys.1 zHat = some (mHat, σHat) ∧
              mHat.length = κ ∧ S.verify keys.1 mHat σHat = true}) :
    False := by
  let A := forgerOfMechanism sigBound dim n encodeRow extract M
  let err (κ : ℕ) : ℝ≥0 := Game.succProbability (ProbComp.eval (S.eufCmaGame A κ)) +
    (n (dim κ) : ℝ≥0) * Real.toNNReal (Real.exp ε) / 2 ^ κ
  have hbound_win (κ : ℕ) : ENNReal.ofReal p_acc ≤ (err κ : ℝ≥0∞) + ENNReal.ofReal c_δ := by
    let winProb (keys : List Bool × List Bool) : ℝ≥0∞ :=
      ((ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
          (S.signingOracle κ keys.2)) (A κ keys.1)).run [])).map fun out =>
          (out.1.1.length == κ) && !out.2.contains out.1.1 &&
            S.verify keys.1 out.1.1 out.1.2).toOuterMeasure {true}
    have hgame : (Game.succProbability (ProbComp.eval (S.eufCmaGame A κ)) : ℝ≥0∞) =
        ∑' keys, (ProbComp.eval (S.keyGen κ)) keys * winProb keys := by
      rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
      simp only [SignatureScheme.eufCmaGame, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.toOuterMeasure_apply_singleton, PMF.bind_apply, PMF.map_apply, PMF.pure_apply, winProb]
      exact tsum_congr fun keys => congrArg _ (tsum_congr fun out => by split_ifs <;> simp)
    have havg : ENNReal.ofReal p_acc ≤ (Game.succProbability (ProbComp.eval (S.eufCmaGame A κ)) :
        ℝ≥0∞) + ((n (dim κ) : ℝ≥0∞) * (ENNReal.ofReal (Real.exp ε) / 2 ^ κ) +
          (n (dim κ) : ℝ≥0∞) * δ (dim κ)) := by
      simpa only [hgame, mul_add, tsum_add, ENNReal.tsum_mul_right,
        (ProbComp.eval (S.keyGen κ)).tsum_coe, one_mul] using
        (tsum_le_tsum (f := fun keys => ProbComp.eval (S.keyGen κ) keys * ENNReal.ofReal p_acc)
          (g := fun keys => ProbComp.eval (S.keyGen κ) keys * (winProb keys +
            (n (dim κ) : ℝ≥0∞) * (ENNReal.ofReal (Real.exp ε) / 2 ^ κ + δ (dim κ)))) fun keys => by
          by_cases hk : keys ∈ (ProbComp.eval (S.keyGen κ)).support
          · exact mul_le_mul_right (forger_win_add_copy_ge_of_key S sigBound dim n encodeRow extract
              M ε δ p_acc κ keys (hsigLe κ keys hk) (hlenRow κ keys hk) (hdp κ keys.1)
              (hacc κ keys hk)) _
          · simp [not_not.mp (mt (PMF.mem_support_iff _ _).mpr hk)])
    rw [← add_assoc, show (n (dim κ) : ℝ≥0∞) * (ENNReal.ofReal (Real.exp ε) / 2 ^ κ) =
        (((n (dim κ) : ℝ≥0) * Real.toNNReal (Real.exp ε) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) by
      change (n (dim κ) : ℝ≥0∞) * ((Real.toNNReal (Real.exp ε) : ℝ≥0∞) / 2 ^ κ) = _
      push_cast
      rw [mul_div_assoc], ← ENNReal.coe_add] at havg
    exact havg.trans (add_le_add_right (hδ_bnd (dim κ)) _)
  have hndim_poly : PolynomiallyBounded (fun κ => n (dim κ)) :=
    let ⟨P, hP⟩ := (hnPoly.comp hdimPoly).exists_polynomial_eval_length_le Polynomial.X
    (PolynomiallyBounded.polynomial_eval P).mono (Filter.Eventually.of_forall fun κ => by
      simpa only [Function.comp_def, encUnary_apply, List.length_replicate, Polynomial.eval_X]
        using hP κ)
  have hneg_sum : Negligible err :=
    (hS.negligible A (isOraclePPT_forgerOfMechanism sigBound dim n hsigPoly hdimPoly hnPoly
      encodeRow hencRow extract hextract M hMppt)).add
      ((hndim_poly.negligible_div_two_pow.const_mul (Real.toNNReal (Real.exp ε))).congr fun κ => by
        rw [div_eq_mul_inv]
        ring)
  obtain ⟨κ, (hκ : (err κ : ℝ) < min p_acc (p_acc - c_δ))⟩ :=
    ((NNReal.continuous_coe.continuousAt.tendsto.comp
      (by simpa using hneg_sum 0)).eventually_lt_const (lt_min hp_pos (sub_pos.mpr hc_lt))).exists
  have hle2 := hbound_win κ
  have hmax : ENNReal.ofReal c_δ = ENNReal.ofReal (max 0 c_δ) := by
    by_cases hc : 0 ≤ c_δ
    · simp [hc]
    · simp [le_of_not_ge hc, ENNReal.ofReal_of_nonpos]
  rw [← ENNReal.ofReal_coe_nnreal, hmax,
    ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (le_max_left 0 c_δ)] at hle2
  exact ((ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr (by
    rcases max_choice 0 c_δ with h | h <;>
      linarith [min_le_left p_acc (p_acc - c_δ), min_le_right p_acc (p_acc - c_δ)])).not_ge hle2

/-! ### Section 5: Warm-Up — Hard Single-Query Synthetic Data ([Vadhan2016, §6.2, p. 57]) -/

private theorem ofFn_rowOfBits_eq_take_padBits (d : ℕ) (w : List Bool) :
    List.ofFn (rowOfBits d w) = (padBits d w).take d := by
  have hlen : d ≤ (padBits d w).length := by
    simp only [padBits, List.length_append, List.length_replicate]
    omega
  refine List.ext_getElem (by simp [Nat.min_eq_left hlen]) fun i hi _ => ?_
  have hi' : i < d := by simpa using hi
  rw [List.getElem_ofFn, List.getElem_take]
  have hget : (padBits d w)[i]'(hi'.trans_le hlen) = (padBits d w).getD i false := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hi'.trans_le hlen)]
  rw [hget, getD_padBits]
  rfl

private theorem isPolyTime_findSome_decSigWitness (S : SignatureScheme)
    {cand : (ℕ × List Bool) × List Bool → List Bool}
    (hcand : ComputableInPolyTime cand (encProd (encProd encUnary encBits) encBits) encBits) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (List Bool) =>
        p.2.findSome? fun w =>
          let pair := decSigWitness p.1.1 (cand (p.1, w))
          if (pair.1.length == p.1.1) && S.verify p.1.2 pair.1 pair.2 then some pair else none)
      (encProd (encProd encUnary encBits) (encList encBits))
      (encSilentOption (encProd encBits encBits)) := by
  have hproj : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List (List Bool)) × List Bool => (p.1.1, p.2))
      (encProd (encProd (encProd encUnary encBits) (encList encBits)) encBits)
      (encProd (encProd encUnary encBits) encBits) :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  have hpair := isPolyTime_decSigWitness_pair
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) hcand
  have hcond := isPolyTime_verify_decSigWitness S
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) hcand
  have hbody := ComputableInPolyTime.ite hcond
    ((ComputableInPolyTime.optionSome (encProd encBits encBits)).comp hpair)
    (ComputableInPolyTime.const none)
  exact ComputableInPolyTime.listFindSome?_with (ComputableInPolyTime.snd _ _) (hbody.comp hproj)

private theorem exists_extracted_of_mem_valid (S : SignatureScheme) (κ : ℕ) (pk : List Bool)
    (cand : List Bool → List Bool) {zHat : List (List Bool)} {w : List Bool} (hw : w ∈ zHat)
    (hmlen : (decSigWitness κ (cand w)).1.length = κ)
    (hver : S.verify pk (decSigWitness κ (cand w)).1 (decSigWitness κ (cand w)).2 = true) :
    let extract : List (List Bool) → Option (List Bool × List Bool) := fun rows =>
      rows.findSome? fun u =>
        let pair := decSigWitness κ (cand u)
        if (pair.1.length == κ) && S.verify pk pair.1 pair.2 then some pair else none
    ∃ mHat σHat,
      extract zHat = some (mHat, σHat) ∧ mHat.length = κ ∧ S.verify pk mHat σHat = true := by
  intro extract
  have hfind : ∃ p, extract zHat = some p := by
    cases h : extract zHat with
    | none =>
      have := List.findSome?_eq_none_iff.mp h w hw
      simp [hmlen, hver] at this
    | some p => exact ⟨p, rfl⟩
  obtain ⟨⟨mHat, σHat⟩, hfind⟩ := hfind
  obtain ⟨w₀, -, hcond⟩ := List.exists_of_findSome?_eq_some hfind
  dsimp only at hcond
  split_ifs at hcond with hq0
  obtain ⟨rfl⟩ := Option.some.inj hcond
  simp only [Bool.and_eq_true, beq_iff_eq] at hq0
  exact ⟨_, _, hfind, hq0.1, hq0.2⟩

/-- **Warm-Up: Hard Single Query for DP Synthetic Data from EUF-CMA Signatures**
([Vadhan2016, §6.2, p. 57]): given any `EUFCMA` signature scheme `S`, there exist a polynomial-time
dimension `dim` and a polynomial-time single counting query family
`q κ pk : BitString (dim κ) → Bool` (signature verification on padded `(m, σ)` rows) such that NO
uniform strict PPT mechanism
`M : (ℕ × List Bool × List (List Bool)) → ProbComp (List (List Bool))` (even receiving `(κ, pk)`)
for any poly-time positive dataset size `n` can simultaneously be `(ε, δ d)`-DP with
`n d * δ d ≤ c_δ < p_acc` and approximate `q κ pk` within any `α < 1` with probability `≥ p_acc`. -/
theorem not_syntheticMechanism_singleQuery_of_eufCMA (S : SignatureScheme) (hS : S.EUFCMA) :
    ∃ (dim : ℕ → ℕ) (q : ℕ → List Bool → List Bool → Bool),
      ComputableInPolyTime dim encUnary encUnary ∧
      ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => q p.1.1 p.1.2 p.2)
        (encProd (encProd encUnary encBits) encBits) encBool ∧
      ∀ (n : ℕ → ℕ), ComputableInPolyTime n encUnary encUnary → (∀ d, 1 ≤ n d) →
        ∀ (M : ℕ × List Bool × List (List Bool) → ProbComp (List (List Bool))),
          IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) (encList encBits) M →
          ∀ (ε : ℝ) (δ : ℕ → ℝ≥0∞) (c_δ p_acc α : ℝ),
            0 < p_acc → c_δ < p_acc → α < 1 →
            (∀ d, (n d : ℝ≥0∞) * δ d ≤ ENNReal.ofReal c_δ) →
            (∀ κ pk, DifferentiallyPrivate HammingAdjacent
              (fun x : Fin (n (dim κ)) → BitString (dim κ) =>
                ProbComp.eval (M (κ, pk, datasetRows x))) ε (δ (dim κ))) →
            ¬(∀ κ pk (x : Fin (n (dim κ)) → BitString (dim κ)),
                ENNReal.ofReal p_acc ≤
                  (ProbComp.eval (M (κ, pk, datasetRows x))).toOuterMeasure
                    {zHat | IsAccurateFor {fun r => q κ pk (List.ofFn r)} α x zHat}) := by
  obtain ⟨sigBound, hsigPoly, hsigLe⟩ := S.exists_sign_length_bound_of_length_eq
  let dim : ℕ → ℕ := fun κ => κ + 2 * sigBound κ + 1
  let q : ℕ → List Bool → List Bool → Bool := fun κ pk w =>
    let pair := decSigWitness κ w
    (pair.1.length == κ) && S.verify pk pair.1 pair.2
  have hdimPoly : ComputableInPolyTime dim encUnary encUnary := by
    unfold dim
    polytime
  refine ⟨dim, q, hdimPoly, isPolyTime_verify_decSigWitness S (by polytime) (by polytime)
    (by polytime),
    fun n hnPoly hnPos M hMppt ε δ c_δ p_acc α hp_pos hc_lt hα_lt hδ_bnd hdp hacc => ?_⟩
  let encodeRow : ℕ → List Bool → List Bool → List Bool → List Bool :=
    fun κ _pk m σ => encSigWitness (dim κ) m σ
  let cand : (ℕ × List Bool) × List Bool → List Bool := fun p =>
    List.ofFn (rowOfBits (dim p.1.1) p.2)
  let extract : ℕ → List Bool → List (List Bool) → Option (List Bool × List Bool) :=
    fun κ pk zHat => zHat.findSome? fun w =>
      let pair := decSigWitness κ (cand ((κ, pk), w))
      if (pair.1.length == κ) && S.verify pk pair.1 pair.2 then some pair else none
  have hcand : ComputableInPolyTime cand (encProd (encProd encUnary encBits) encBits) encBits := by
    have hdimF := hdimPoly.comp ((ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst (encProd encUnary encBits) encBits))
    have hpad_w := isPolyTime_padBits hdimF (ComputableInPolyTime.snd _ _)
    have htake : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => (padBits (dim p.1.1) p.2).take (dim p.1.1))
        (encProd (encProd encUnary encBits) encBits) encBits := by polytime
    exact htake.of_enc_eq fun p => congrArg encBits (ofFn_rowOfBits_eq_take_padBits _ _)
  refine not_dp_mechanism_of_extractable S hS sigBound dim n hsigPoly hsigLe hdimPoly hnPoly
    encodeRow (isPolyTime_padBits (hdimPoly.comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))) (by polytime))
    (fun κ keys hkeys m hm σ hσ => length_encSigWitness hm (by
      have := hsigLe κ keys hkeys m hm σ hσ
      dsimp only [dim]
      omega))
    extract (isPolyTime_findSome_decSigWitness S hcand) M hMppt ε δ c_δ p_acc hp_pos hc_lt
    hδ_bnd hdp fun κ keys hkeys x hx => ?_
  refine (hacc κ keys.1 x).trans
    ((ProbComp.eval _).toOuterMeasure.mono fun zHat ⟨hne, hq_err⟩ => ?_)
  have havg_x : syntheticQueryAvg (fun r : BitString (dim κ) => q κ keys.1 (List.ofFn r))
      (datasetRows x) = 1 := by
    refine syntheticQueryAvg_eq_one_of_forall (datasetRows_ne_nil (hnPos (dim κ)) x) fun w hw => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    obtain ⟨m, σ, hm, hσ, hrow⟩ := hx i
    have hle : κ + 2 * σ.length + 1 ≤ dim κ := by
      have := hsigLe κ keys hkeys m hm σ hσ
      dsimp only [dim]
      omega
    rw [rowOfBits_ofFn, hrow]
    simp only [q, encodeRow, decSigWitness_encSigWitness hm hle, hm, beq_self_eq_true,
      Bool.true_and]
    exact S.verify_sign κ keys hkeys m hm σ hσ
  have herr := hq_err (fun r : BitString (dim κ) => q κ keys.1 (List.ofFn r)) rfl
  rw [havg_x] at herr
  obtain ⟨w, hw, hqw⟩ := exists_mem_of_syntheticQueryAvg_pos (rows := zHat)
    (by linarith [(abs_le.mp herr).1])
  simp only [q, Bool.and_eq_true, beq_iff_eq] at hqw
  exact exists_extracted_of_mem_valid S κ keys.1 (fun u => cand ((κ, keys.1), u)) hw hqw.1 hqw.2

/-- **Warm-Up: Hard Single Query for DP Synthetic Data from One-Way Functions**
([Vadhan2016, §6.2, p. 57]): assuming any uniform `OneWay` function exists, there is a
polynomial-time single counting query family hard for every uniform strict PPT DP synthetic-data
mechanism. -/
theorem not_syntheticMechanism_singleQuery_of_oneWay {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ (dim : ℕ → ℕ) (q : ℕ → List Bool → List Bool → Bool),
      ComputableInPolyTime dim encUnary encUnary ∧
      ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => q p.1.1 p.1.2 p.2)
        (encProd (encProd encUnary encBits) encBits) encBool ∧
      ∀ (n : ℕ → ℕ), ComputableInPolyTime n encUnary encUnary → (∀ d, 1 ≤ n d) →
        ∀ (M : ℕ × List Bool × List (List Bool) → ProbComp (List (List Bool))),
          IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) (encList encBits) M →
          ∀ (ε : ℝ) (δ : ℕ → ℝ≥0∞) (c_δ p_acc α : ℝ),
            0 < p_acc → c_δ < p_acc → α < 1 →
            (∀ d, (n d : ℝ≥0∞) * δ d ≤ ENNReal.ofReal c_δ) →
            (∀ κ pk, DifferentiallyPrivate HammingAdjacent
              (fun x : Fin (n (dim κ)) → BitString (dim κ) =>
                ProbComp.eval (M (κ, pk, datasetRows x))) ε (δ (dim κ))) →
            ¬(∀ κ pk (x : Fin (n (dim κ)) → BitString (dim κ)),
                ENNReal.ofReal p_acc ≤
                  (ProbComp.eval (M (κ, pk, datasetRows x))).toOuterMeasure
                    {zHat | IsAccurateFor {fun r => q κ pk (List.ofFn r)} α x zHat}) := by
  obtain ⟨S, hS⟩ := hf.exists_eufCMA
  exact not_syntheticMechanism_singleQuery_of_eufCMA S hS

/-! ### Section 6: 3-Way Conjunctions and 2-Way Marginals ([Vadhan2016, Theorem 6.12]) -/

/-- Upper bound `dim κ ≥ 3` on `(red (κ, pk)).vars.length` over all `pk` supported by `S.keyGen κ`,
computable in polynomial time in unary `κ`. -/
private theorem exists_pcp_dim_bound (S : SignatureScheme)
    {red : ℕ × List Bool → CNF ℕ}
    (hred : ComputableInPolyTime red (encProd encUnary encBits) encCNF) :
    ∃ dim : ℕ → ℕ,
      ComputableInPolyTime dim encUnary encUnary ∧
      (∀ κ, 3 ≤ dim κ) ∧
      (∀ κ, ∀ keys ∈ (ProbComp.eval (S.keyGen κ)).support,
        (red (κ, keys.1)).vars.length ≤ dim κ) := by
  obtain ⟨ck, dk, hlenk⟩ := S.keyGen_ppt.length_le
  have hvarsPoly : ComputableInPolyTime (fun a : ℕ × List Bool => (red a).vars.length)
      (encProd encUnary encBits) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((CNF.computableInPolyTime_vars encNat).comp hred)
  obtain ⟨P, hP⟩ := hvarsPoly.exists_polynomial_eval_length_le Polynomial.X
  let dim : ℕ → ℕ := fun κ => max 3 (P.eval (2 * κ + 2 * (ck * (κ + 1) ^ dk) + 4))
  refine ⟨dim, ?_, fun κ => le_max_left _ _, fun κ keys hkeys => ?_⟩
  · have harg : ComputableInPolyTime (fun κ : ℕ => 2 * κ + 2 * (ck * (κ + 1) ^ dk) + 4)
        encUnary encUnary := by polytime
    exact ComputableInPolyTime.unary_max' (ComputableInPolyTime.const 3)
      ((ComputableInPolyTime.unary_eval P).comp harg)
  · have hlen_keys := hlenk κ keys hkeys
    have hpk_le : keys.1.length ≤ ck * (κ + 1) ^ dk := by
      enc_len at hlen_keys ⊢
    have hin_le : (encProd encUnary encBits (κ, keys.1)).length ≤
        2 * κ + 2 * (ck * (κ + 1) ^ dk) + 4 := by
      enc_len
    have hv_le : (red (κ, keys.1)).vars.length ≤
        P.eval (encProd encUnary encBits (κ, keys.1)).length := by
      simpa only [encUnary_apply, List.length_replicate, Polynomial.eval_X] using hP (κ, keys.1)
    exact (hv_le.trans (P.eval_mono hin_le)).trans (le_max_right _ _)

private theorem isPolyTime_pcp_encodeRow {certPoly : Polynomial ℕ} {dim : ℕ → ℕ}
    {enc : (ℕ × List Bool) × List Bool → List Bool}
    (hdimPoly : ComputableInPolyTime dim encUnary encUnary)
    (henc : ComputableInPolyTime enc (encProd (encProd encUnary encBits) encBits) encBits) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) =>
        padBits (dim p.1.1)
          (enc (p.1, encSigWitness (certPoly.eval (encProd encUnary encBits p.1).length)
            p.2.1 p.2.2)))
      (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBits := by
  have hlenIn : ComputableInPolyTime
      (fun p : ℕ × List Bool => (encProd encUnary encBits p).length)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.of_enc_eq .id' fun _ => rfl)
  have hL : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) =>
        certPoly.eval (encProd encUnary encBits p.1).length)
      (encProd (encProd encUnary encBits) (encProd encBits encBits)) encUnary :=
    ((ComputableInPolyTime.unary_eval certPoly).comp hlenIn).comp (ComputableInPolyTime.fst _ _)
  exact isPolyTime_padBits
    (hdimPoly.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    (henc.comp ((ComputableInPolyTime.fst _ _).prod (isPolyTime_padBits hL (by polytime))))

/-- Shared PCP-to-conjunction synthetic-data hardness engine instantiated for both `3`-way
conjunctions (`Gap-3SAT`) and `2`-way marginals (`Gap-MAX-2SAT`). -/
private theorem not_syntheticMechanism_pcp_of_eufCMA (S : SignatureScheme) (hS : S.EUFCMA)
    (sigBound : ℕ → ℕ) (R : NPRelation (encProd encUnary encBits))
    (hsigPoly : ComputableInPolyTime sigBound encUnary encUnary)
    (hsigLe : ∀ κ, ∀ keys ∈ (ProbComp.eval (S.keyGen κ)).support, ∀ m, m.length = κ →
      ∀ σ ∈ (ProbComp.eval (S.sign keys.2 m)).support, σ.length ≤ sigBound κ)
    (hR_enc : ∀ κ pk m σ, m.length = κ → σ.length ≤ sigBound κ → S.verify pk m σ = true →
      R.IsWitness (κ, pk)
        (encSigWitness (R.certLength.eval (encProd encUnary encBits (κ, pk)).length) m σ))
    (hR_dec : ∀ κ pk w, R.IsWitness (κ, pk) w →
      (decSigWitness κ w).1.length = κ ∧
      S.verify pk (decSigWitness κ w).1 (decSigWitness κ w).2 = true)
    (t : ℕ) (ht1 : 1 ≤ t) (ht3 : t ≤ 3) (α θ_comp θ_sound : ℝ)
    (hα : 0 ≤ α) (hgap : θ_sound < θ_comp - (2 : ℝ) ^ (t - 1) * α)
    (red : ℕ × List Bool → CNF ℕ)
    (enc dec : (ℕ × List Bool) × List Bool → List Bool)
    (hred : ComputableInPolyTime red (encProd encUnary encBits) encCNF)
    (henc : ComputableInPolyTime enc (encProd (encProd encUnary encBits) encBits) encBits)
    (hdec : ComputableInPolyTime dec (encProd (encProd encUnary encBits) encBits) encBits)
    (hclen : ∀ inst, ∀ c ∈ red inst, c.length ≤ t)
    (hvars : ∀ inst, ∀ v ∈ (red inst).vars, v < (red inst).vars.length)
    (hcomp_len : ∀ inst w, R.IsWitness inst w → (enc (inst, w)).length = (red inst).vars.length)
    (hcomp_sat : ∀ inst w, R.IsWitness inst w →
      θ_comp * (red inst).length ≤
        ((red inst).countP (Clause.eval fun v => (enc (inst, w)).getD v false) : ℝ))
    (hsound_sat : ∀ inst w,
      (θ_sound * (red inst).length <
          ((red inst).countP (Clause.eval fun v => w.getD v false) : ℝ) ∨ red inst = []) →
      R.IsWitness inst (dec (inst, w)))
    (n : ℕ → ℕ) (hnPoly : ComputableInPolyTime n encUnary encUnary) (hnPos : ∀ d, 1 ≤ n d)
    (M : ℕ × List (List Bool) → ProbComp (List (List Bool)))
    (hMppt : IsPPTOn encDatasetInput (encList encBits) M)
    (ε : ℝ) (δ : ℕ → ℝ≥0∞) (c_δ p_acc : ℝ) (hp_pos : 0 < p_acc) (hc_lt : c_δ < p_acc)
    (hδ_bnd : ∀ d, (n d : ℝ≥0∞) * δ d ≤ ENNReal.ofReal c_δ)
    (hdp : ∀ d, DifferentiallyPrivate HammingAdjacent
      (fun x : Fin (n d) → BitString d => ProbComp.eval (M (d, datasetRows x))) ε (δ d))
    (hacc : ∀ d (x : Fin (n d) → BitString d),
      ENNReal.ofReal p_acc ≤
        (ProbComp.eval (M (d, datasetRows x))).toOuterMeasure
          {zHat | IsAccurateFor (tWayConjunctions d t) α x zHat}) :
    False := by
  obtain ⟨dim, hdimPoly, hdim3, hdim_le⟩ := exists_pcp_dim_bound S hred
  let encodeRow : ℕ → List Bool → List Bool → List Bool → List Bool := fun κ pk m σ =>
    let L := R.certLength.eval (encProd encUnary encBits (κ, pk)).length
    padBits (dim κ) (enc ((κ, pk), encSigWitness L m σ))
  let extract : ℕ → List Bool → List (List Bool) → Option (List Bool × List Bool) :=
    fun κ pk zHat => zHat.findSome? fun w =>
      let pair := decSigWitness κ (dec ((κ, pk), w))
      if (pair.1.length == κ) && S.verify pk pair.1 pair.2 then some pair else none
  refine not_dp_mechanism_of_extractable S hS sigBound dim n hsigPoly hsigLe hdimPoly hnPoly
    encodeRow (isPolyTime_pcp_encodeRow hdimPoly henc)
    (fun κ keys hkeys m hm σ hσ => length_padBits_of_le
      ((hcomp_len (κ, keys.1) _ (hR_enc κ keys.1 m σ hm (hsigLe κ keys hkeys m hm σ hσ)
        (S.verify_sign κ keys hkeys m hm σ hσ))).le.trans (hdim_le κ keys hkeys)))
    extract (isPolyTime_findSome_decSigWitness S hdec) (fun q => M (dim q.1, q.2.2))
    (hMppt.preprocess ((hdimPoly.comp (ComputableInPolyTime.fst _ _)).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
    ε δ c_δ p_acc hp_pos hc_lt hδ_bnd (fun κ _ => hdp (dim κ)) fun κ keys hkeys x hx => ?_
  refine (hacc (dim κ) x).trans ((ProbComp.eval _).toOuterMeasure.mono fun zHat ⟨hne, hq_err⟩ => ?_)
  let φ := red (κ, keys.1)
  have hφ_vars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < dim κ := fun c hc l hl =>
    (hvars (κ, keys.1) l.1 (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩)).trans_le
      (hdim_le κ keys hkeys)
  have hne_x := datasetRows_ne_nil (hnPos (dim κ)) x
  have hsum_x : θ_comp * φ.length ≤
      (φ.map fun c => syntheticQueryAvg (clausePred (dim κ) c) (datasetRows x)).sum := by
    rw [sum_syntheticQueryAvg_clausePred φ hφ_vars (datasetRows x), inv_mul_eq_div,
      le_div_iff₀' (Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne_x)),
      ← List.sum_map_eq_length_mul (l := datasetRows x) (c := θ_comp * φ.length) fun _ _ => rfl]
    refine List.sum_le_sum fun w hw => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    obtain ⟨m, σ, hm, hσ, hrow⟩ := hx i
    simpa only [hrow, encodeRow, getD_padBits] using hcomp_sat (κ, keys.1) _
      (hR_enc κ keys.1 m σ hm (hsigLe κ keys hkeys m hm σ hσ)
        (S.verify_sign κ keys hkeys m hm σ hσ))
  have hsum_ge : (θ_comp - (2 : ℝ) ^ (t - 1) * α) * φ.length ≤
      (φ.map fun c => syntheticQueryAvg (clausePred (dim κ) c) zHat).sum := by
    have hle := List.sum_le_sum
      (f := fun c =>
        syntheticQueryAvg (clausePred (dim κ) c) (datasetRows x) - (2 : ℝ) ^ (t - 1) * α)
      (g := fun c => syntheticQueryAvg (clausePred (dim κ) c) zHat) fun c hc => by
        linarith [(abs_le.mp (abs_sub_syntheticQueryAvg_clause_le ht1 (ht3.trans (hdim3 κ)) hne
          hne_x hα (fun ρ hρ => hq_err (conjunctionQuery ρ) ⟨ρ, hρ, rfl⟩) c
          (hclen (κ, keys.1) c hc) (hφ_vars c hc))).1]
    rw [list_sum_map_sub_const] at hle
    linarith
  obtain ⟨w, hw, hcount⟩ := exists_row_countP_ge_of_sum_avg hφ_vars hne hsum_ge
  have hgt :
      θ_sound * φ.length < (φ.countP (Clause.eval fun v => w.getD v false) : ℝ) ∨ φ = [] := by
    rcases eq_or_ne φ [] with hemp | hne_φ
    · exact Or.inr hemp
    · left
      have hposR : (0 : ℝ) < φ.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne_φ)
      nlinarith
  obtain ⟨hmlen, hver⟩ := hR_dec κ keys.1 _ (hsound_sat (κ, keys.1) w hgt)
  exact exists_extracted_of_mem_valid S κ keys.1 (fun u => dec ((κ, keys.1), u)) hw hmlen hver

/-- **Hardness of DP Synthetic Data for 3-Way Conjunctions from EUF-CMA Signatures**
([Vadhan2016, §6.2, pp. 57–58]): assuming an `EUFCMA` signature scheme `S`, no uniform strict PPT
synthetic-data mechanism `M : (ℕ × List (List Bool)) → ProbComp (List (List Bool))` for any
poly-time positive dataset size `n` can simultaneously be `(ε, δ d)`-DP under `HammingAdjacent`
with `n d * δ d ≤ c_δ < p_acc` and approximate every exact `3`-way conjunction in
`tWayConjunctions d 3` within additive error `1 / 2 ^ 81` with probability at least `p_acc`. -/
theorem not_syntheticMechanism_threeWayConjunctions_of_eufCMA (S : SignatureScheme) (hS : S.EUFCMA)
    (n : ℕ → ℕ) (hnPoly : ComputableInPolyTime n encUnary encUnary) (hnPos : ∀ d, 1 ≤ n d)
    (M : ℕ × List (List Bool) → ProbComp (List (List Bool)))
    (hMppt : IsPPTOn encDatasetInput (encList encBits) M)
    (ε : ℝ) (δ : ℕ → ℝ≥0∞) (c_δ p_acc : ℝ) (hp_pos : 0 < p_acc) (hc_lt : c_δ < p_acc)
    (hδ_bnd : ∀ d, (n d : ℝ≥0∞) * δ d ≤ ENNReal.ofReal c_δ)
    (hdp : ∀ d, DifferentiallyPrivate HammingAdjacent
      (fun x : Fin (n d) → BitString d => ProbComp.eval (M (d, datasetRows x))) ε (δ d)) :
    ¬(∀ d (x : Fin (n d) → BitString d),
        ENNReal.ofReal p_acc ≤
          (ProbComp.eval (M (d, datasetRows x))).toOuterMeasure
            {zHat | IsAccurateFor (tWayConjunctions d 3) (1 / 2 ^ 81) x zHat}) := by
  intro hacc
  obtain ⟨sigBound, R, hsigPoly, hsigLe, hR_enc, hR_dec⟩ := exists_sigNPRelation S
  obtain ⟨red, enc, dec, hred, henc, hdec, hlen3, hvars3, hcomp3, hsound3⟩ :=
    exists_levinGapThreeSAT (encProd encUnary encBits) R
  refine not_syntheticMechanism_pcp_of_eufCMA S hS sigBound R hsigPoly hsigLe hR_enc hR_dec
    3 (by decide) (by decide) (1 / 2 ^ 81) 1 (1 - 1 / (3 * 2 ^ 77)) (by positivity) (by norm_num)
    red enc dec hred henc hdec (fun inst c hc => (hlen3 inst c hc).le) hvars3
    (fun inst w hw => (hcomp3 inst w hw).1)
    (fun inst w hw => by
      have hall := (CNF.eval_eq_true_iff _ _).mp (hcomp3 inst w hw).2
      rw [one_mul, List.countP_eq_length.mpr hall])
    (fun inst w hgt => hsound3 inst w (by
      rcases hgt with hlt | hemp
      · left
        have htot : ((red inst).countUnsat (fun v => w.getD v false) : ℝ) +
            ((red inst).countP (Clause.eval fun v => w.getD v false) : ℝ) = (red inst).length := by
          rw [add_comm]
          exact_mod_cast (List.length_eq_countP_add_countP
            (Clause.eval fun v => w.getD v false) (l := red inst)).symm
        linarith
      · right
        rw [hemp]
        rfl))
    n hnPoly hnPos M hMppt ε δ c_δ p_acc hp_pos hc_lt hδ_bnd hdp hacc

/-- **Hardness of DP Synthetic Data for 3-Way Conjunctions from One-Way Functions**
([Vadhan2016, §6.2, pp. 57–58]). -/
theorem not_syntheticMechanism_threeWayConjunctions_of_oneWay {f : List Bool → List Bool}
    (hf : OneWay f)
    (n : ℕ → ℕ) (hnPoly : ComputableInPolyTime n encUnary encUnary) (hnPos : ∀ d, 1 ≤ n d)
    (M : ℕ × List (List Bool) → ProbComp (List (List Bool)))
    (hMppt : IsPPTOn encDatasetInput (encList encBits) M)
    (ε : ℝ) (δ : ℕ → ℝ≥0∞) (c_δ p_acc : ℝ) (hp_pos : 0 < p_acc) (hc_lt : c_δ < p_acc)
    (hδ_bnd : ∀ d, (n d : ℝ≥0∞) * δ d ≤ ENNReal.ofReal c_δ)
    (hdp : ∀ d, DifferentiallyPrivate HammingAdjacent
      (fun x : Fin (n d) → BitString d => ProbComp.eval (M (d, datasetRows x))) ε (δ d)) :
    ¬(∀ d (x : Fin (n d) → BitString d),
        ENNReal.ofReal p_acc ≤
          (ProbComp.eval (M (d, datasetRows x))).toOuterMeasure
            {zHat | IsAccurateFor (tWayConjunctions d 3) (1 / 2 ^ 81) x zHat}) := by
  obtain ⟨S, hS⟩ := hf.exists_eufCMA
  exact not_syntheticMechanism_threeWayConjunctions_of_eufCMA S hS n hnPoly hnPos M hMppt ε δ c_δ
    p_acc hp_pos hc_lt hδ_bnd hdp

/-- **Theorem 6.12: Hardness of DP Synthetic Data for 2-Way Marginals from EUF-CMA Signatures**
([Vadhan2016, §6.2, Theorem 6.12, p. 56]): assuming an `EUFCMA` signature scheme `S`, no uniform
strict PPT synthetic-data mechanism `M : (ℕ × List (List Bool)) → ProbComp (List (List Bool))` for
any poly-time positive dataset size `n` can simultaneously be `(ε, δ d)`-DP under `HammingAdjacent`
with `n d * δ d ≤ c_δ < p_acc` and approximate every `2`-way marginal in `tWayConjunctions d 2`
within additive error `1 / 2 ^ 83` with probability at least `p_acc`. -/
theorem not_syntheticMechanism_twoWayMarginals_of_eufCMA (S : SignatureScheme) (hS : S.EUFCMA)
    (n : ℕ → ℕ) (hnPoly : ComputableInPolyTime n encUnary encUnary) (hnPos : ∀ d, 1 ≤ n d)
    (M : ℕ × List (List Bool) → ProbComp (List (List Bool)))
    (hMppt : IsPPTOn encDatasetInput (encList encBits) M)
    (ε : ℝ) (δ : ℕ → ℝ≥0∞) (c_δ p_acc : ℝ) (hp_pos : 0 < p_acc) (hc_lt : c_δ < p_acc)
    (hδ_bnd : ∀ d, (n d : ℝ≥0∞) * δ d ≤ ENNReal.ofReal c_δ)
    (hdp : ∀ d, DifferentiallyPrivate HammingAdjacent
      (fun x : Fin (n d) → BitString d => ProbComp.eval (M (d, datasetRows x))) ε (δ d)) :
    ¬(∀ d (x : Fin (n d) → BitString d),
        ENNReal.ofReal p_acc ≤
          (ProbComp.eval (M (d, datasetRows x))).toOuterMeasure
            {zHat | IsAccurateFor (tWayConjunctions d 2) (1 / 2 ^ 83) x zHat}) := by
  intro hacc
  obtain ⟨sigBound, R, hsigPoly, hsigLe, hR_enc, hR_dec⟩ := exists_sigNPRelation S
  obtain ⟨red, enc, dec, hred, henc, hdec, hlen2, hvars2, hcomp2, hsound2⟩ :=
    exists_levinGapMaxTwoSAT (encProd encUnary encBits) R
  exact not_syntheticMechanism_pcp_of_eufCMA S hS sigBound R hsigPoly hsigLe hR_enc hR_dec
    2 (by decide) (by decide) (1 / 2 ^ 83) (7 / 10) (7 / 10 - 1 / (30 * 2 ^ 77))
    (by positivity) (by norm_num) red enc dec hred henc hdec hlen2 hvars2
    (fun inst w hw => (hcomp2 inst w hw).1)
    (fun inst w hw => by
      have h10 : (10 : ℝ) *
          ((red inst).countP (Clause.eval fun v => (enc (inst, w)).getD v false) : ℝ) =
          7 * (red inst).length := by exact_mod_cast (hcomp2 inst w hw).2
      linarith)
    hsound2 n hnPoly hnPos M hMppt ε δ c_δ p_acc hp_pos hc_lt hδ_bnd hdp hacc

/-- **Theorem 6.12: Hardness of DP Synthetic Data for 2-Way Marginals from One-Way Functions**
([Vadhan2016, §6.2, Theorem 6.12, p. 56]). -/
theorem not_syntheticMechanism_twoWayMarginals_of_oneWay {f : List Bool → List Bool}
    (hf : OneWay f)
    (n : ℕ → ℕ) (hnPoly : ComputableInPolyTime n encUnary encUnary) (hnPos : ∀ d, 1 ≤ n d)
    (M : ℕ × List (List Bool) → ProbComp (List (List Bool)))
    (hMppt : IsPPTOn encDatasetInput (encList encBits) M)
    (ε : ℝ) (δ : ℕ → ℝ≥0∞) (c_δ p_acc : ℝ) (hp_pos : 0 < p_acc) (hc_lt : c_δ < p_acc)
    (hδ_bnd : ∀ d, (n d : ℝ≥0∞) * δ d ≤ ENNReal.ofReal c_δ)
    (hdp : ∀ d, DifferentiallyPrivate HammingAdjacent
      (fun x : Fin (n d) → BitString d => ProbComp.eval (M (d, datasetRows x))) ε (δ d)) :
    ¬(∀ d (x : Fin (n d) → BitString d),
        ENNReal.ofReal p_acc ≤
          (ProbComp.eval (M (d, datasetRows x))).toOuterMeasure
            {zHat | IsAccurateFor (tWayConjunctions d 2) (1 / 2 ^ 83) x zHat}) := by
  obtain ⟨S, hS⟩ := hf.exists_eufCMA
  exact not_syntheticMechanism_twoWayMarginals_of_eufCMA S hS n hnPoly hnPos M hMppt ε δ c_δ
    p_acc hp_pos hc_lt hδ_bnd hdp

/-- **Theorem 6.12 (canonical Vadhan parameters)**: assuming a uniform one-way function exists, no
uniform strict PPT `(1, 1 / (10 * n d))`-differentially private mechanism outputs nonempty
synthetic data approximating all `2`-way marginals within `1 / 2 ^ 83` with probability `≥ 1 / 2`
([Vadhan2016, §6.2, Theorem 6.12, pp. 56–58]). -/
theorem not_syntheticMechanism_twoWayMarginals_vadhan612 {f : List Bool → List Bool}
    (hf : OneWay f)
    (n : ℕ → ℕ) (hnPoly : ComputableInPolyTime n encUnary encUnary) (hnPos : ∀ d, 1 ≤ n d)
    (M : ℕ × List (List Bool) → ProbComp (List (List Bool)))
    (hMppt : IsPPTOn encDatasetInput (encList encBits) M)
    (hdp : ∀ d, DifferentiallyPrivate HammingAdjacent
      (fun x : Fin (n d) → BitString d => ProbComp.eval (M (d, datasetRows x)))
      1 (ENNReal.ofReal (1 / (10 * (n d : ℝ))))) :
    ¬(∀ d (x : Fin (n d) → BitString d),
        ENNReal.ofReal (1 / 2) ≤
          (ProbComp.eval (M (d, datasetRows x))).toOuterMeasure
            {zHat | IsAccurateFor (tWayConjunctions d 2) (1 / 2 ^ 83) x zHat}) :=
  not_syntheticMechanism_twoWayMarginals_of_oneWay hf n hnPoly hnPos M hMppt
    1 (fun d => ENNReal.ofReal (1 / (10 * (n d : ℝ)))) (1 / 10) (1 / 2) (by norm_num) (by norm_num)
    (fun d => by
      have hpos : (0 : ℝ) < n d := Nat.cast_pos.mpr (hnPos d)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by
        field_simp [hpos.ne']
        exact le_rfl)) hdp

/-! ### Section 7: Non-Vacuity and Falsification Boundary Witnesses -/

/-- Without differential privacy, the identity mechanism is strict PPT and achieves exact `0`
additive error on all `t`-way conjunctions for every nonempty dataset. -/
private example (n : ℕ → ℕ) (hnPos : ∀ d, 1 ≤ n d) (t : ℕ) :
    let M : ℕ × List (List Bool) → ProbComp (List (List Bool)) := fun p => pure p.2
    IsPPTOn encDatasetInput (encList encBits) M ∧
      ∀ d (x : Fin (n d) → BitString d),
        ENNReal.ofReal 1 ≤ (ProbComp.eval (M (d, datasetRows x))).toOuterMeasure
          {zHat | IsAccurateFor (tWayConjunctions d t) 0 x zHat} := by
  refine ⟨(ComputableInPolyTime.snd encUnary (encList encBits)).isPPTOn, fun d x => ?_⟩
  have hacc : IsAccurateFor (tWayConjunctions d t) 0 x (datasetRows x) := by
    refine ⟨?_, fun q _ => by simp⟩
    simp only [datasetRows, ne_eq, List.ofFn_eq_nil_iff]
    have := hnPos d
    omega
  simp [hacc]

/-- Without accuracy, the constant mechanism is strict PPT and `(1, 1 / (10 * n d))`-DP for every
dataset size `n`. -/
private example (n : ℕ → ℕ) :
    let M : ℕ × List (List Bool) → ProbComp (List (List Bool)) := fun _ => pure [[]]
    IsPPTOn encDatasetInput (encList encBits) M ∧
      ∀ d, DifferentiallyPrivate HammingAdjacent
        (fun x : Fin (n d) → BitString d => ProbComp.eval (M (d, datasetRows x)))
        1 (ENNReal.ofReal (1 / (10 * (n d : ℝ)))) := by
  refine ⟨(ComputableInPolyTime.const [[]]).isPPTOn, fun d _ _ _ S => ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp zero_le_one)
  calc (ProbComp.eval (pure [[]])).toOuterMeasure S
      = 1 * (ProbComp.eval (pure [[]])).toOuterMeasure S := (one_mul _).symm
    _ ≤ ENNReal.ofReal (Real.exp 1) * (ProbComp.eval (pure [[]])).toOuterMeasure S +
          ENNReal.ofReal (1 / (10 * (n d : ℝ))) :=
        (mul_le_mul_left h1 _).trans le_self_add

/-- Concrete instantiation of the DP anti-copying bound at `n = 2`, `κ = 4`, `ε = 0`, `δ = 0`. -/
private example (extract : Unit → Option (List Bool)) :
    let rowDist : List Bool → PMF Unit := fun _ => PMF.pure ()
    let pairDist : PMF (List Bool × Unit) :=
      (BitString.uniformList 4).bind fun m => (rowDist m).map fun x => (m, x)
    ((PMF.iid pairDist 2).bind fun v =>
        (PMF.pure ()).map fun r =>
          decide (∃ i : Fin 2, extract r = some (v i).1)).toOuterMeasure {true} ≤
      (2 : ℝ≥0∞) * (ENNReal.ofReal (Real.exp 0) / 2 ^ 4 + 0) :=
  prob_extract_mem_dataset_le (M := fun _ : Fin 2 → Unit => PMF.pure ())
    (fun _ _ _ _ => by simp) 4 (fun _ => PMF.pure ()) extract

end Cslib.Privacy
