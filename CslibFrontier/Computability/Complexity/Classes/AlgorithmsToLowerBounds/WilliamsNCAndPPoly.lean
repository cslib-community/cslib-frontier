/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.DeMorganVerify
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.LinearReduction
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.CircuitFact31
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Williams Exact-SAT and IKW Subexponential-CAPP Lower-Bound Bridges for `P/poly` and `NCᵏ`

This module formalizes two PCP-free algorithm-to-lower-bound bridges on canonical
`Turing.MultiTapeTM` (`ComputableInO`) and non-uniform De Morgan circuit (`PPoly`, `NC k`) models:

1. **Exact-`CircuitSAT` regime (`2 ^ n / n ^ ω(1)`)** ([Williams2010], Theorem 1.1 & Theorem 3.2;
   [Williams2014], Theorem 3.2 & Section 5; [Zak1983]):
   - Combining Žák's fine exponential hierarchy (`fineExpLazyDiagonal`), Williams's Fact 3.1
     quasilinear succinct 3-CNF decoder (`CookLevin.Quasilinear.exists_circuitSuccinctReduction`),
     and the IKW Easy-Witness Lemma (`EasyWitness.easyWitness_of_NEXP_subset_PPoly`) shows that
     `2 ^ n / n ^ ω(1)` deterministic `MultiTapeTM` `CircuitSAT` on polynomial-size De Morgan
     circuits implies **`E^NP ⊄ P/poly`**, **`NEXP ⊄ P/poly`**, and
     **`NTIME(2^{n^{1/t}}) ⊄ P/poly`** (`t ≥ 1`).
   - For fixed `k ≥ 1`, combining `verifyAndOutputCertBM` (`DeMorganVerify.lean`) with universal
     wire-evaluator simulation (`exists_wireEvaluatorBM_of_evalCircuits`) proves that fast
     `NCᵏ`-`CircuitSAT` implies superpolynomial witness-circuit hardness under
     `circuitEvalLanguage ∈ NC k` ([Williams2010], Theorem 3.2; [Williams2014], Theorem 3.2),
     **`E^NP ⊄ NC k`**, **`NEXP ⊄ NC k`**, **`NTIME(2^{n^{1/t}}) ⊄ NC k`**, and
     **`NEXP ⊄ ⋃ k, NC k`** across all `k ≥ 1`.
   - Companion (`exists_poly_NC_witness_of_NEXP_subset_NC`): `NEXP ⊆ NC k` yields polynomial-size,
     depth-`O((log n)^k)` witness circuits for any polynomial-time De Morgan succinct 3-CNF decoder.
2. **IKW subexponential white-box `CAPP` regime (`∀ r ≥ 1`, `O(2 ^ Nat.nthRoot r m)`)**
   ([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Lemma 3.1 & Theorem 5.2):
   - Without PCPs, deterministic `MultiTapeTM` `±(1/6)`-error white-box `CAPP` in time and space
     `O(2 ^ Nat.nthRoot r m)` for all `r ≥ 1` on polynomial-size De Morgan (resp. `NC k`, `k ≥ 1`)
     circuits implies **`NEXP ⊄ P/poly`** (resp. **`NEXP ⊄ NC k`**, and **`NEXP ⊄ ⋃ k, NC k`**).
   - Under `NEXP ⊆ P/poly` (resp. `NC k`), `NEXP_eq_MA_of_NEXP_subset_PPoly`
     ([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Theorem 5.2) places
     `expLazyDiagonal 1 ∈ NTIME(2^{24 n}) \ NTIME(2^n)` in `MA`, amplified to error `≤ 1/8` and
     compiled via `CircuitValue.exists_uniformCircuitFamily` to `C_{x,y}`; estimating `C_{x,y}` (or
     `verifyCircuitBM` and `outputCircuitBM` via `satCount_outputCircuitBM_le_add_verifyCircuitBM`)
     contradicts `expLazyDiagonal 1 ∉ NTIME(2^n)`.

## Main definitions

* `Cslib.Complexity.AlgorithmsToLowerBounds.HasSuperpolySavingsDeMorganSAT`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.HasSuperpolySavingsNCSAT`:
  `2 ^ n / n ^ ω(1)` deterministic `MultiTapeTM` `CircuitSAT` predicates for `P/poly` and `NC k`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.HasForallSubexpDeMorganCAPP`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.HasForallSubexpNCCAPP`:
  `∀ r ≥ 1`, `O(2 ^ Nat.nthRoot r n)` deterministic `MultiTapeTM` `±(1/6)`-error white-box `CAPP`
  predicates for `P/poly` and `NC k`.

## Main results

* `Cslib.Complexity.AlgorithmsToLowerBounds.exists_poly_NC_witness_of_NEXP_subset_NC`:
  IKW easy-witness lemma with `NC k` witness circuits.
* `NEXP_subset_PPoly_of_NTIME_two_pow_nthRoot_subset_PPoly`,
  `NEXP_subset_NC_of_NTIME_two_pow_nthRoot_subset_NC`:
  polynomial padding transfers for `P/poly` and `NC k`.
* `exists_mem_ENP_notMem_PPoly_of_fast_CircuitSAT`,
  `exists_mem_NEXP_notMem_PPoly_of_fast_CircuitSAT`,
  `exists_mem_NTIME_two_pow_nthRoot_notMem_PPoly_of_fast_CircuitSAT`:
  Williams (2010) Theorem 1.1 & Lemma 3.2 lower bounds against `P/poly`.
* `exists_hard_deMorgan_witness_of_circuitEval_mem_NC_of_fast_NC_SAT`,
  `exists_mem_ENP_notMem_NC_of_fast_NC_SAT`,
  `exists_mem_NEXP_notMem_NC_of_fast_NC_SAT`,
  `exists_mem_NTIME_two_pow_nthRoot_notMem_NC_of_fast_NC_SAT`,
  `exists_mem_NEXP_notMem_iUnion_NC_of_fast_NC_SAT`:
  Williams exact-SAT lower bounds against `NC k` (`k ≥ 1`) and `⋃ k, NC k`.
* `exists_mem_NEXP_notMem_PPoly_of_forall_subexp_CAPP`,
  `exists_mem_NEXP_notMem_NC_of_forall_subexp_NC_CAPP`,
  `exists_mem_NEXP_notMem_iUnion_NC_of_forall_subexp_NC_CAPP`:
  PCP-free IKW-regime subexponential white-box `CAPP` lower bounds against `P/poly`, `NC k`, and
  `⋃ k, NC k`.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In Search of an Easy Witness: Exponential Time vs.
  Probabilistic Polynomial Time*][ImpagliazzoKabanetsWigderson2002]
* [R. Williams, *Improving Exhaustive Search Implies Superpolynomial Lower Bounds*][Williams2010]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
* [S. Žák, *A Turing Machine Time Hierarchy*][Zak1983]
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.Logic.PL Filter

attribute [local irreducible] ComputableInO

/-! ### 1. Faithful algorithmic predicates and asymptotic helpers -/

/-- Superpolynomial-savings (`2 ^ n / n ^ ω(1)`) deterministic `MultiTapeTM` `CircuitSAT` for
polynomial-size De Morgan circuits ([Williams2010], Theorem 1.1). -/
@[expose] def HasSuperpolySavingsDeMorganSAT : Prop :=
  ∀ d_s : ℕ, ∃ (sat : (Σ n, Circuit Boolean.signature n 1) → Bool)
      (T S : (Σ n, Circuit Boolean.signature n 1) → ℕ),
    ComputableInO sat (Boolean.encCircuit 1) encBool T S ∧
    (∀ c, c.2.size ≤ (c.1 + 1) ^ d_s → (sat c = true ↔ c ∈ CircuitSAT)) ∧
    ∀ a : ℕ, ∃ M : ℕ, ∀ c, M ≤ c.1 → c.2.size ≤ (c.1 + 1) ^ d_s →
      T c ≤ 2 ^ c.1 / (c.1 + 1) ^ a

/-- Superpolynomial-savings (`2 ^ n / n ^ ω(1)`) deterministic `MultiTapeTM` `CircuitSAT` for
polynomial-size, depth-`O((log n) ^ k)` (`NCᵏ`) De Morgan circuits. -/
@[expose] def HasSuperpolySavingsNCSAT (k : ℕ) : Prop :=
  ∀ d_s c_d : ℕ, ∃ (sat : (Σ n, Circuit Boolean.signature n 1) → Bool)
      (T S : (Σ n, Circuit Boolean.signature n 1) → ℕ),
    ComputableInO sat (Boolean.encCircuit 1) encBool T S ∧
    (∀ c, c.2.size ≤ (c.1 + 1) ^ d_s → c.2.depth ≤ c_d * (Nat.log 2 c.1 + 1) ^ k →
      (sat c = true ↔ c ∈ CircuitSAT)) ∧
    ∀ a : ℕ, ∃ M : ℕ, ∀ c, M ≤ c.1 → c.2.size ≤ (c.1 + 1) ^ d_s →
      c.2.depth ≤ c_d * (Nat.log 2 c.1 + 1) ^ k → T c ≤ 2 ^ c.1 / (c.1 + 1) ^ a

/-- Subexponential (`∀ r ≥ 1`, `O(2 ^ Nat.nthRoot r n)`) deterministic `MultiTapeTM` white-box
`±(1 / 6)`-error `CAPP` for polynomial-size De Morgan circuits (IKW regime; time and space both
bounded by `T` so rational output bit length is `O(T)`). -/
@[expose] def HasForallSubexpDeMorganCAPP : Prop :=
  ∀ d_s r_exp : ℕ, 1 ≤ r_exp → ∃ (est : (Σ n, Circuit Boolean.signature n 1) → ℚ)
      (T : (Σ n, Circuit Boolean.signature n 1) → ℕ) (C : ℕ),
    ComputableInO est (Boolean.encCircuit 1) encRat T T ∧
    ∀ c, c.2.size ≤ (c.1 + 1) ^ d_s →
      |est c - (c.2.satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ c.1| ≤ 1 / 6 ∧
      T c ≤ C * 2 ^ Nat.nthRoot r_exp c.1 + C

/-- Subexponential (`∀ r ≥ 1`, `O(2 ^ Nat.nthRoot r n)`) deterministic `MultiTapeTM` white-box
`±(1 / 6)`-error `CAPP` for polynomial-size, depth-`O((log n) ^ k)` (`NCᵏ`) De Morgan circuits
(IKW regime). -/
@[expose] def HasForallSubexpNCCAPP (k : ℕ) : Prop :=
  ∀ d_s c_d r_exp : ℕ, 1 ≤ r_exp → ∃ (est : (Σ n, Circuit Boolean.signature n 1) → ℚ)
      (T : (Σ n, Circuit Boolean.signature n 1) → ℕ) (C : ℕ),
    ComputableInO est (Boolean.encCircuit 1) encRat T T ∧
    ∀ c, c.2.size ≤ (c.1 + 1) ^ d_s → c.2.depth ≤ c_d * (Nat.log 2 c.1 + 1) ^ k →
      |est c - (c.2.satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ c.1| ≤ 1 / 6 ∧
      T c ≤ C * 2 ^ Nat.nthRoot r_exp c.1 + C

private theorem log_poly_le_mul_log {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    ∃ e : ℕ, ∀ n, Nat.log 2 (s n) + 1 ≤ e * (Nat.log 2 n + 1) := by
  obtain ⟨e, he⟩ :=
    PolynomiallyBounded.exists_clog_le_mul_log (hs.add (PolynomiallyBounded.const 1))
  refine ⟨e + 1, fun n => ?_⟩
  have := (Nat.log_mono_right (Nat.le_add_right (s n) 1)).trans (Nat.log_le_clog 2 _)
  have := he n
  rw [Nat.add_mul, one_mul]
  omega

private theorem exists_pow_of_poly_at_ge_one {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ d : ℕ, ∀ n m : ℕ, n + 1 ≤ m → f n ≤ (m + 1) ^ d := by
  obtain ⟨C, e, hC⟩ := polynomiallyBounded_iff_le.mp hf
  refine ⟨C.size + e, fun n m hnm => ?_⟩
  calc f n ≤ 2 ^ C.size * (m + 1) ^ e := (hC n).trans
        (Nat.mul_le_mul (Nat.lt_size_self C).le (Nat.pow_le_pow_left (by omega) e))
    _ ≤ (m + 1) ^ C.size * (m + 1) ^ e :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) C.size)
    _ = (m + 1) ^ (C.size + e) := (pow_add _ _ _).symm

private theorem depth_prefixCircuit_le {n m : ℕ} (pref : List Bool)
    (C : Circuit Boolean.signature (pref.length + n) m) :
    (Boolean.prefixCircuit pref C).depth ≤ C.depth + 1 := by
  have h2 := depth_substituteCircuit_le (prefixInputs pref n)
  change (C.comp (substituteCircuit (prefixInputs pref n))).depth ≤ _
  circuit_bound

private theorem eval_prefixCircuit_slice {L : Language Bool} {m : ℕ} (pref : List Bool)
    {C : Circuit Boolean.signature (pref.length + m) 1}
    (hC : C.Computes Boolean.interpretation (single (L.slice (pref.length + m))))
    (y : BitString m) :
    (Boolean.prefixCircuit pref C).eval Boolean.interpretation y 0 = true ↔
      pref ++ List.ofFn y ∈ L := by
  rw [Boolean.eval_prefixCircuit, Circuit.computes_single_iff.mp hC,
    Language.slice_eq_true_iff, List.ofFn_fin_append, List.ofFn_getElem]

private theorem exists_monotone_eval_NC {k : ℕ} (hEval_NC : circuitEvalLanguage ∈ NC k) :
    ∃ (cE CE dE_exp : ℕ),
      let sE_fn (N : ℕ) : ℕ := CE * (N + 1) ^ dE_exp
      let dE_fn (N : ℕ) : ℕ := cE * (Nat.log 2 N + 1) ^ k
      Monotone sE_fn ∧ Monotone dE_fn ∧
      ∀ N : ℕ, ∃ U : Circuit Boolean.signature N 1,
        U.Computes Boolean.interpretation (single (circuitEvalLanguage.slice N)) ∧
        U.size ≤ sE_fn N ∧ U.depth ≤ dE_fn N := by
  obtain ⟨cE, sE_raw, hsE_poly, hU_raw⟩ := hEval_NC
  obtain ⟨CE, dE_exp, hsE_le⟩ := polynomiallyBounded_iff_le.mp hsE_poly
  refine ⟨cE, CE, dE_exp,
    fun _ _ h => Nat.mul_le_mul_left CE (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) dE_exp),
    fun _ _ h => Nat.mul_le_mul_left cE
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) k),
    fun N => ?_⟩
  obtain ⟨U, hUc, hUd, hUs⟩ := hU_raw N
  exact ⟨U, hUc, hUs.trans (hsE_le N), hUd⟩

private theorem polylog_mul_add_one_le {k cE eN n N : ℕ}
    (hlog : Nat.log 2 N + 1 ≤ eN * (Nat.log 2 n + 1)) :
    cE * (Nat.log 2 N + 1) ^ k + 1 ≤ (cE * eN ^ k + 1) * (Nat.log 2 n + 1) ^ k := by
  have hpow : (Nat.log 2 N + 1) ^ k ≤ eN ^ k * (Nat.log 2 n + 1) ^ k := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlog k
  have hmul : cE * (Nat.log 2 N + 1) ^ k ≤ cE * eN ^ k * (Nat.log 2 n + 1) ^ k := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cE hpow
  have h1 : 1 ≤ (Nat.log 2 n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  rw [Nat.add_mul, one_mul]; omega

private theorem polylog_depth_combine {k cE_tot eB n m : ℕ} (hk : 1 ≤ k) (hnm : n ≤ m) :
    cE_tot * (Nat.log 2 n + 1) ^ k + eB * (Nat.log 2 n + 1) + 5 ≤
      (cE_tot + eB + 5) * (Nat.log 2 m + 1) ^ k := by
  have hlog : Nat.log 2 n + 1 ≤ Nat.log 2 m + 1 := Nat.add_le_add_right (Nat.log_mono_right hnm) 1
  have h1 : Nat.log 2 n + 1 ≤ (Nat.log 2 m + 1) ^ k := hlog.trans (Nat.le_self_pow (by omega) _)
  have h2 : (Nat.log 2 n + 1) ^ k ≤ (Nat.log 2 m + 1) ^ k := Nat.pow_le_pow_left hlog k
  have h3 : 1 ≤ (Nat.log 2 m + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have := Nat.mul_le_mul_left eB h1
  have := Nat.mul_le_mul_left cE_tot h2
  conv_rhs => rw [Nat.add_mul, Nat.add_mul]
  omega

private theorem quasilinear_le_linear {c : ℕ} {u : List Bool → ℕ}
    (hu : ∀ x, u x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) (x : List Bool) :
    u x ≤ (c + 1) * x.length + (3 * c + 1) := by
  have h1 := hu x
  have h2 : c * Nat.log 2 (x.length + 2) ≤ c * (x.length + 2) :=
    Nat.mul_le_mul_left c (Nat.log_le_self 2 _)
  rw [Nat.mul_add] at h2
  rw [Nat.add_mul, one_mul]
  omega

/-! ### 2. `NCᵏ` Easy-Witness Lemma -/

private theorem equivFin_substitute_padInputs {r m : ℕ} (hrm : r ≤ m) (y : BitString r) :
    (Cslib.BitString.equivFin m (substitute (padInputs r m) y) : ℕ) =
      (Cslib.BitString.equivFin r y : ℕ) := by
  rw [Cslib.BitString.val_equivFin_eq_sum, Cslib.BitString.val_equivFin_eq_sum]
  calc ∑ i : Fin m, (substitute (padInputs r m) y i).toNat * 2 ^ i.val
      = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < r),
          (substitute (padInputs r m) y i).toNat * 2 ^ i.val := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [substitute, padInputs, hi]
    _ = ∑ i : Fin r, (y i).toNat * 2 ^ i.val :=
        Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun i _ => ⟨⟨i.val, i.isLt.trans_le hrm⟩, by simp [i.isLt], Fin.ext rfl⟩)
          fun i hi => by simp [substitute, padInputs, (Finset.mem_filter.mp hi).2]

/-- Easy-witness lemma specialized to arbitrary polynomial-time De Morgan succinct 3-CNF decoders
`(q, r, D)`, derived from `EasyWitness.easyWitness_of_NEXP_subset_PPoly`. -/
private theorem exists_poly_witness_of_NEXP_subset_PPolyOn
    (h : NEXP encBits ⊆ PPolyOn encBits)
    {A : Set (List Bool)} {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1)))
    (hq_pt : ComputableInPolyTime q encBits encUnary)
    (hr_pt : ComputableInPolyTime r encBits encUnary)
    (hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode)
    (hA_sat : ∀ x, x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) :
    ∃ s : Polynomial ℕ, ∀ x ∈ A,
      ∃ f : BitString (r x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true ∧
        complexity Boolean.interpretation (single f) ≤ s.eval x.length := by
  let m (x : List Bool) : ℕ := max (r x) (q x)
  let verify (p : List Bool × List Bool) : Bool :=
    (List.range p.2.length).all fun ci =>
      !decide (ci < 2 ^ q p.1) ||
        (clauseOfOutputs (r p.1)
          (evalCircuitOutputs (D p.1).code (Cslib.BitString.lowBits (q p.1) ci))).eval
          fun v => p.2.getD v false
  have hverify_pt : ComputableInPolyTime verify (encProd encBits encBits) encBool := by
    let encU := encProd (encProd encBits encBits) encUnary
    have hcl : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ =>
        clauseOfOutputs (r u.1.1)
          (evalCircuitOutputs (D u.1.1).code (Cslib.BitString.lowBits (q u.1.1) u.2)))
        encU (encList (encProd encNat encBool)) :=
      computableInPolyTime_clauseOfOutputs (by polytime)
        (ComputableInPolyTime.bitsToList.comp (computableInPolyTime_evalCircuitOutputs (by polytime)
          (ComputableInPolyTime.bitsLow (by polytime)
            (ComputableInPolyTime.unary_to_binary.comp (by polytime)))))
    have hlitGet : ComputableInPolyTime (fun v : List Bool × (ℕ × Bool) => v.1.getD v.2.1 false)
        (encProd encBits (encProd encNat encBool)) encBool :=
      ComputableInPolyTime.listGetD_binary false (by polytime) (by polytime)
    have hlitEval : ComputableInPolyTime
        (fun v : List Bool × (ℕ × Bool) => (v.1.getD v.2.1 false == v.2.2))
        (encProd encBits (encProd encNat encBool)) encBool := by
      polytime
    have hclauseOK : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ =>
        (clauseOfOutputs (r u.1.1)
          (evalCircuitOutputs (D u.1.1).code (Cslib.BitString.lowBits (q u.1.1) u.2))).eval
          fun v => u.1.2.getD v false) encU encBool :=
      (ComputableInPolyTime.anyWith hlitEval
        (by polytime : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ => u.1.2)
          encU encBits) hcl).of_enc_eq fun _ => rfl
    have hlt := ComputableInPolyTime.unary_lt_two_pow' (encIn := encU)
      (by polytime : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ => u.2) _ _)
      (by polytime : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ => q u.1.1) _ _)
    exact (ComputableInPolyTime.allWithInput (by polytime) (show ComputableInPolyTime
      (fun u : (List Bool × List Bool) × ℕ => !decide (u.2 < 2 ^ q u.1.1) ||
        (clauseOfOutputs (r u.1.1)
          (evalCircuitOutputs (D u.1.1).code (Cslib.BitString.lowBits (q u.1.1) u.2))).eval
          fun v => u.1.2.getD v false) encU encBool by polytime)).of_enc_eq fun _ => rfl
  have hm_pt : ComputableInPolyTime m encBits encUnary := by polytime [m]
  obtain ⟨dV, _, hdV⟩ := hverify_pt.exists_degree
  obtain ⟨Cm, dm, hCm⟩ := hm_pt.polyBounded.exists_le
  let V : EasyWitness.ExactLengthVerifier :=
    ⟨fun x => 2 ^ m x, verify, fun p => ((encProd encBits encBits p).length + 1) ^ dV,
      fun p => ((encProd encBits encBits p).length + 1) ^ dV,
      ComputableInPolyTime.binary_two_pow.comp hm_pt, hdV.inO⟩
  have hV_bd : ∃ B k : ℕ, ∀ x y : List Bool, y.length = V.witnessLen x →
      V.witnessLen x + V.time (x, y) < 2 ^ (B * (x.length + 1) ^ k) := by
    refine ⟨(dV + 2) * (Cm + 4), max dm 1, fun x y hy => ?_⟩
    dsimp only [V] at hy ⊢
    have hmx : m x ≤ Cm * (x.length + 1) ^ dm := by simpa only [encBits_apply] using hCm x
    have hmx' : m x + x.length + 3 ≤ (Cm + 4) * (x.length + 1) ^ max dm 1 := by
      have := Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_left dm 1)
      have := Nat.le_self_pow (by omega : max dm 1 ≠ 0) (x.length + 1)
      have := Nat.one_le_pow (max dm 1) (x.length + 1) (Nat.succ_pos _)
      nlinarith
    have hp : (encProd encBits encBits (x, y)).length + 1 ≤ 2 ^ (m x + x.length + 3) := by
      have := Nat.lt_two_pow_self (n := x.length)
      have := Nat.pow_le_pow_right two_pos (Nat.le_add_right (m x) x.length)
      have := Nat.pow_le_pow_right two_pos (Nat.le_add_left x.length (m x))
      have : 2 ^ (m x + x.length + 3) = 8 * 2 ^ (m x + x.length) := by rw [pow_add]; ring
      have : (encProd encBits encBits (x, y)).length = 2 * x.length + 1 + y.length := by enc_len
      omega
    set E := (dV + 1) * (m x + x.length + 3) with hE
    have htime : ((encProd encBits encBits (x, y)).length + 1) ^ dV ≤ 2 ^ E :=
      ((Nat.pow_le_pow_left hp dV).trans_eq (by rw [← pow_mul, mul_comm])).trans
        (Nat.pow_le_pow_right two_pos (by nlinarith))
    have hw1 : 2 ^ m x ≤ 2 ^ E := Nat.pow_le_pow_right two_pos (by nlinarith)
    have hlt4 : 2 ^ m x + ((encProd encBits encBits (x, y)).length + 1) ^ dV < 2 ^ (E + 2) := by
      have : 2 ^ (E + 2) = 4 * 2 ^ E := by rw [pow_add]; ring
      have := Nat.two_pow_pos E
      omega
    exact hlt4.trans_le (Nat.pow_le_pow_right two_pos (by
      have hmul := Nat.mul_le_mul_left (dV + 2) hmx'
      rw [← Nat.mul_assoc] at hmul
      nlinarith))
  have hverify_iff (x T : List Bool) (hT : T.length = 2 ^ m x) :
      verify (x, T) = true ↔
        (SuccinctVerifier.toCNF (D x)).eval
          (fun y => T.getD (Cslib.BitString.equivFin (r x) y : ℕ) false) = true := by
    have hq_le_T : 2 ^ q x ≤ T.length :=
      hT ▸ Nat.pow_le_pow_right two_pos (le_max_right (r x) (q x))
    rw [SuccinctVerifier.eval_toCNF_eq_true_iff]
    simp only [verify, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    refine ⟨fun hall idx => ?_, fun hall ci _ => ?_⟩
    · have h1 :=
        (hall _ (lt_of_lt_of_le (Cslib.BitString.equivFin (q x) idx).isLt hq_le_T)).resolve_left
          (by omega)
      have hlow := Cslib.BitString.lowBits_eq_ofFn_equivFin_symm (q x)
        (Cslib.BitString.equivFin (q x) idx)
      rw [hlow, Equiv.symm_apply_apply, eval_clauseOfOutputs] at h1
      exact h1
    · by_cases hci : ci < 2 ^ q x
      · refine Or.inr ?_
        rw [Cslib.BitString.lowBits_eq_ofFn_equivFin_symm (q x) ⟨ci, hci⟩, eval_clauseOfOutputs]
        exact hall _
      · exact Or.inl (Nat.le_of_not_lt hci)
  have hget_tt (x : List Bool) (g : BitString (m x) → Bool) (y : BitString (r x)) :
      (List.ofFn (MCSP.truthTable (m x) g)).getD (Cslib.BitString.equivFin (r x) y : ℕ) false =
        g (substitute (padInputs (r x) (m x)) y) := by
    dsimp only [m]
    rw [← equivFin_substitute_padInputs (le_max_left (r x) (q x)) y]
    simp [List.getD_eq_getElem?_getD, MCSP.truthTable_apply]
  obtain ⟨c, hc⟩ := EasyWitness.easyWitness_of_NEXP_subset_PPoly
    (fun L hL => mem_PPolyOn_encBits_iff.mp (h hL)) V hV_bd
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ c + Polynomial.C 2, fun x hxA => ?_⟩
  obtain ⟨a, ha⟩ := (hA_sat x).mp hxA
  let a' : BitString (m x) → Bool := fun u => a fun i => u (Fin.castLE (le_max_left (r x) (q x)) i)
  have hy₀_ver : V.verify (x, List.ofFn (MCSP.truthTable (m x) a')) = true :=
    (hverify_iff x _ List.length_ofFn).mpr <| by
      simpa only [hget_tt, a', substitute, padInputs, Fin.val_castLE, Fin.is_lt, ↓reduceDIte,
        Sum.elim_inl, Fin.eta] using ha
  obtain ⟨f₀, hf₀_comp, hf₀_ver⟩ := hc x _ List.length_ofFn hy₀_ver
  have hclog : Nat.clog 2 (V.witnessLen x) = m x := Nat.clog_pow 2 (m x) one_lt_two
  generalize hm' : Nat.clog 2 (V.witnessLen x) = m' at f₀ hf₀_comp hf₀_ver hclog
  subst hclog
  rw [List.take_of_length_le (by simp [V])] at hf₀_ver
  refine ⟨fun y => f₀ (substitute (padInputs (r x) (m x)) y),
    by simpa only [hget_tt] using (hverify_iff x _ List.length_ofFn).mp hf₀_ver, ?_⟩
  have hcomp := (complexity_substitute_le (padInputs (r x) (m x)) f₀).trans
    (Nat.add_le_add_right hf₀_comp 2)
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] using hcomp

/-- **IKW Easy-Witness Lemma with `NCᵏ` witness circuits**
([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Lemma 5.1): under `NEXP ⊆ NC k`, every
polynomial-time uniform De Morgan succinct 3-CNF decoder `(q, r, D)` deciding `A` admits
polynomial-size, depth-`O((log (|x| + 2)) ^ k)` witness circuits on `A`. -/
theorem exists_poly_NC_witness_of_NEXP_subset_NC {k : ℕ}
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ NC k)
    {A : Set (List Bool)} {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1)))
    (hq_pt : ComputableInPolyTime q encBits encUnary)
    (hr_pt : ComputableInPolyTime r encBits encUnary)
    (hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode)
    (hA_sat : ∀ x, x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) :
    ∃ (c : ℕ) (s : Polynomial ℕ), ∀ x ∈ A, ∃ W : Circuit Boolean.signature (r x) 1,
      (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) = true ∧
      W.size ≤ s.eval x.length ∧
      W.depth ≤ c * (Nat.log 2 (x.length + 2) + 1) ^ k + c := by
  have hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits := fun L hL =>
    mem_PPolyOn_encBits_iff.mpr (NC_subset_PPoly k (h L hL))
  obtain ⟨s₀, hs₀⟩ :=
    exists_poly_witness_of_NEXP_subset_PPolyOn hNEXP_PPoly D hq_pt hr_pt hD_pt hA_sat
  obtain ⟨cE, sE_raw, hsE_poly, hU⟩ :=
    h circuitEvalLanguage (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P)))
  obtain ⟨CE, dE, hsE_le⟩ := polynomiallyBounded_iff_le.mp hsE_poly
  obtain ⟨Cr, dr, hCr⟩ := hr_pt.polyBounded.exists_le
  obtain ⟨Cs, ds, hCs⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval s₀)
  let N_bd (n : ℕ) : ℕ :=
    Cr * (n + 1) ^ dr +
      124 * (Cs * (n + 1) ^ ds + 1) * (Cr * (n + 1) ^ dr + Cs * (n + 1) ^ ds + 2)
  have hN_pb : PolynomiallyBounded N_bd := by dsimp only [N_bd]; fun_prop
  obtain ⟨CN, dN, hCN⟩ := polynomiallyBounded_iff_le.mp hN_pb
  obtain ⟨eN, heN⟩ := log_poly_le_mul_log hN_pb
  let s_out : Polynomial ℕ :=
    Polynomial.C CE * (Polynomial.C CN * (Polynomial.X + 1) ^ dN + 1) ^ dE + Polynomial.C 2
  refine ⟨cE * eN ^ k + 1, s_out, fun x hxA => ?_⟩
  obtain ⟨f, hf_sat, hf_comp⟩ := hs₀ x hxA
  obtain ⟨W₀, hW₀_comp, hW₀_sz⟩ := complexity_le_iff.mp hf_comp
  let pref := evalPrefix W₀
  have hrx : r x ≤ Cr * (x.length + 1) ^ dr := by simpa only [encBits_apply] using hCr x
  have hWsz : W₀.size ≤ Cs * (x.length + 1) ^ ds := hW₀_sz.trans (hCs x.length)
  have hpref : pref.length + r x ≤ N_bd x.length := by
    have hlog : Nat.log 2 (r x + W₀.size + 1) + 1 ≤ r x + W₀.size + 2 :=
      Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
    have h2 := (length_evalPrefix_le W₀).trans (Nat.mul_le_mul_left _ hlog)
    have h3 : 124 * (W₀.size + 1) * (r x + W₀.size + 2) ≤
        124 * (Cs * (x.length + 1) ^ ds + 1) *
          (Cr * (x.length + 1) ^ dr + Cs * (x.length + 1) ^ ds + 2) := by gcongr
    dsimp only [pref, N_bd]; omega
  obtain ⟨U, hUc, hUd, hUs⟩ := hU (pref.length + r x)
  let W := Boolean.prefixCircuit pref U
  have hW_eval (y : BitString (r x)) : W.eval Boolean.interpretation y 0 = f y := by
    rw [Bool.eq_iff_iff, eval_prefixCircuit_slice pref hUc y, mem_circuitEvalLanguage_evalPrefix,
      Circuit.computes_single_iff.mp hW₀_comp]
  refine ⟨W, (congrArg (SuccinctVerifier.toCNF (D x)).eval (funext hW_eval)).trans hf_sat, ?_, ?_⟩
  · rw [Boolean.size_prefixCircuit]
    have := ((hUs.trans (hsE_le _)).trans
      (Nat.mul_le_mul_left CE (Nat.pow_le_pow_left (Nat.add_le_add_right hpref 1) dE))).trans
      (Nat.mul_le_mul_left CE (Nat.pow_le_pow_left (Nat.add_le_add_right (hCN x.length) 1) dE))
    simp only [s_out, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]; omega
  · have hd1 := (depth_prefixCircuit_le pref U).trans (Nat.add_le_add_right hUd 1)
    have hlog1 : Nat.log 2 (pref.length + r x) + 1 ≤ eN * (Nat.log 2 (x.length + 2) + 1) :=
      ((Nat.add_le_add_right (Nat.log_mono_right hpref) 1).trans (heN x.length)).trans
        (Nat.mul_le_mul_left eN
          (Nat.add_le_add_right (Nat.log_mono_right (Nat.le_add_right _ 2)) 1))
    have hmul : cE * (Nat.log 2 (pref.length + r x) + 1) ^ k ≤
        cE * eN ^ k * (Nat.log 2 (x.length + 2) + 1) ^ k := by
      rw [Nat.mul_assoc, ← Nat.mul_pow]
      exact Nat.mul_le_mul_left cE (Nat.pow_le_pow_left hlog1 k)
    dsimp only [W] at hd1 ⊢
    rw [Nat.add_mul, one_mul]; omega

/-! ### 3. Polynomial padding transfers for `P/poly` and `NCᵏ` -/

section PaddingTransfers

private def zeroPadSubstitution (n P : ℕ) : Fin (2 * n + 1 + P) → Fin n ⊕ Bool := fun j =>
  (frameWiring n P j).elim (appendInputs fun _ => false) .inr

private theorem ofFn_substitute_zeroPadSubstitution (n P : ℕ) (x : Fin n → Bool) :
    List.ofFn (substitute (zeroPadSubstitution n P) x) =
      delimit (List.ofFn x) ++ List.replicate P false := by
  unfold zeroPadSubstitution
  rw [substitute_bind, substitute_appendInputs, ofFn_substitute_frameWiring, List.ofFn_const]

private theorem exists_padded_mem_NTIME_two_pow_nthRoot {t : ℕ} (ht : 1 ≤ t)
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ NEXP encBits) :
    ∃ (L_pad : Language Bool) (P : ℕ → ℕ),
      (L_pad : Set (List Bool)) ∈ NTIME encBits (fun m => 2 ^ Nat.nthRoot t m) ∧
      PolynomiallyBounded P ∧
      ∀ x : List Bool, x ∈ L ↔ delimit x ++ List.replicate (P x.length) false ∈ L_pad := by
  have ht0 : t ≠ 0 := by omega
  obtain ⟨k, hLk⟩ := Set.mem_iUnion.mp hL
  obtain ⟨V, c, hVO, hVspec⟩ := exists_verifier_of_mem_NTIME hLk
  let r_half (y : List Bool) : ℕ := Nat.nthRoot t y.length / 2
  let ℓ (y : List Bool) : ℕ := 2 ^ r_half y
  have hrh_pt : ComputableInPolyTime r_half encBits encUnary := by
    have hbin : ComputableInPolyTime (fun y : List Bool => Nat.nthRoot t y.length)
        encBits encNat :=
      ComputableInPolyTime.binary_nthRoot' (by polytime)
        (ComputableInPolyTime.unary_to_binary.comp (by polytime))
    have hun : ComputableInPolyTime (fun y : List Bool => Nat.nthRoot t y.length)
        encBits encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded hbin (by polytime) fun y =>
        (Nat.le_self_pow ht0 _).trans (Nat.pow_nthRoot_le (n := t) (a := y.length) (Or.inl ht0))
    exact (ComputableInPolyTime.unary_div_const 2).comp hun
  obtain ⟨Tr, Sr, hTr, _, hrhO⟩ := hrh_pt.exists_computableInO
  obtain ⟨Cr, dr, hTr_le⟩ := hTr.exists_le
  let V_pad (p : List Bool × List Bool) : Bool := V (undelimit p.1, p.2)
  have hVpadO : ComputableInO V_pad (encProd encBits encBits) encBool
      (fun p => 3 * (encProd encBits encBits p).length)
      (fun p => 3 * (encProd encBits encBits p).length) := by
    have harg := (ComputableInO.undelimit' (ComputableInO.fst encBits encBits)).prod
      (ComputableInO.snd encBits encBits)
    refine (hVO.comp harg).mono_le (fun p => ?_) (fun p => ?_) <;>
      · have := length_undelimit_le p.1
        have h1 : (encProd encBits encBits (undelimit p.1, p.2)).length =
            2 * (undelimit p.1).length + 1 + p.2.length := by enc_len
        have h2 : (encProd encBits encBits p).length = 2 * p.1.length + 1 + p.2.length := by enc_len
        omega
  obtain ⟨Cp, dp, hCp⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded (fun m => m + Cr * (m + 1) ^ dr + 3 * (2 * m + 1)) by fun_prop)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (Nat.eventually_mul_pow_le_two_pow_nthRoot (by omega : 0 < t) Cp dp)
  let B₀ : ℕ := M₀ + Cr * (M₀ + 1) ^ dr + 3 * (2 * M₀ + 1)
  let L_pad : Language Bool := {y | ∃ w : List Bool, w.length = ℓ y ∧ V_pad (y, w) = true}
  have hLpad_mem : (L_pad : Set (List Bool)) ∈ NTIME encBits (fun m => 2 ^ Nat.nthRoot t m) := by
    refine setOf_exists_mem_NTIME (C := B₀ + 6) (ComputableInO.unary_two_pow.comp hrhO)
      hVpadO fun y w hw => ?_
    simp only [encBits_apply, encProd_apply, List.length_append, length_delimit, hw]
    have hpow_r : (r_half y + 1) * 2 ^ r_half y ≤ 2 ^ Nat.nthRoot t y.length :=
      ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (r_half y).lt_two_pow_self)).trans_eq
        (by rw [← pow_add, two_mul])).trans (Nat.pow_le_pow_right two_pos (Nat.mul_div_le _ 2))
    have hℓ_le : ℓ y ≤ 2 ^ Nat.nthRoot t y.length :=
      Nat.pow_le_pow_right two_pos (Nat.div_le_self _ 2)
    have hTr_y : Tr y ≤ Cr * (y.length + 1) ^ dr := hTr_le y
    have hpoly_y : y.length + Cr * (y.length + 1) ^ dr + 3 * (2 * y.length + 1) ≤
        2 ^ Nat.nthRoot t y.length + B₀ := by
      by_cases hy : M₀ ≤ y.length
      · exact ((hCp y.length).trans (hM₀ y.length hy)).trans (Nat.le_add_right _ _)
      · have := Nat.mul_le_mul_left Cr
          (Nat.pow_le_pow_left (Nat.add_le_add_right (by omega : y.length ≤ M₀) 1) dr)
        exact (by dsimp only [B₀]; omega : _ ≤ B₀).trans (Nat.le_add_left _ _)
    have hB2 : B₀ ≤ B₀ * 2 ^ Nat.nthRoot t y.length :=
      Nat.le_mul_of_pos_right B₀ (Nat.two_pow_pos _)
    conv_rhs => rw [Nat.add_mul]
    omega
  let C₀ : ℕ := (2 * c + 1).size
  let P (n : ℕ) : ℕ := (2 * (n ^ k + C₀ + 1)) ^ t
  refine ⟨L_pad, P, hLpad_mem, by dsimp only [P]; fun_prop, fun x => ?_⟩
  set y := delimit x ++ List.replicate (P x.length) false
  have hnr_ge : 2 * (x.length ^ k + C₀ + 1) ≤ Nat.nthRoot t y.length := by
    rw [Nat.le_nthRoot_iff ht0]
    simp only [y, List.length_append, length_delimit, List.length_replicate, P]; omega
  have hL_ge : c * 2 ^ x.length ^ k + c ≤ ℓ y := by
    have h2 : c * 2 ^ x.length ^ k + c ≤ (2 * c + 1) * 2 ^ x.length ^ k := by
      have := Nat.le_mul_of_pos_right c (Nat.two_pow_pos (x.length ^ k))
      have := Nat.two_pow_pos (x.length ^ k); nlinarith
    have h3 : (2 * c + 1) * 2 ^ x.length ^ k ≤ 2 ^ (C₀ + x.length ^ k) :=
      (Nat.mul_le_mul_right _ (Nat.lt_size_self (2 * c + 1)).le).trans_eq (pow_add 2 _ _).symm
    exact (h2.trans h3).trans (Nat.pow_le_pow_right two_pos (by dsimp only [r_half]; omega))
  change x ∈ L ↔ ∃ w : List Bool, w.length = ℓ y ∧ V (undelimit y, w) = true
  rw [undelimit_delimit_append]
  exact hVspec x (ℓ y) hL_ge

/-- Polynomial padding transfer: `NTIME(2 ^ n^{1/t}) ⊆ P/poly` (`t ≥ 1`) implies `NEXP ⊆ P/poly`. -/
theorem NEXP_subset_PPoly_of_NTIME_two_pow_nthRoot_subset_PPoly {t : ℕ} (ht : 1 ≤ t)
    (h : ∀ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) → L ∈ PPoly) :
    ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly := by
  intro L hL
  obtain ⟨L_pad, P, hLpad_mem, hP_pb, hiff⟩ := exists_padded_mem_NTIME_two_pow_nthRoot ht hL
  obtain ⟨cP, dP, hCP⟩ := polynomiallyBounded_iff_le.mp (mem_PPoly.mp (h L_pad hLpad_mem))
  let M (n : ℕ) : ℕ := 2 * n + 1 + P n
  refine mem_PPoly.mpr (PolynomiallyBounded.mono_of_le (g := fun n => cP * (M n + 1) ^ dP + 2)
    (by dsimp only [M]; fun_prop) fun n => ?_)
  have hslice : L.slice n =
      fun x => L_pad.slice (M n) (substitute (zeroPadSubstitution n (P n)) x) := by
    funext x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff,
      ofFn_substitute_zeroPadSubstitution]
    simpa only [List.length_ofFn] using hiff (List.ofFn x)
  rw [hslice]
  exact (complexity_substitute_le (zeroPadSubstitution n (P n)) (L_pad.slice (M n))).trans
    (Nat.add_le_add_right (hCP (M n)) 2)

/-- Polynomial padding transfer: `NTIME(2 ^ n^{1/t}) ⊆ NC k` (`t ≥ 1`) implies `NEXP ⊆ NC k`. -/
theorem NEXP_subset_NC_of_NTIME_two_pow_nthRoot_subset_NC {k t : ℕ} (ht : 1 ≤ t)
    (h : ∀ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) → L ∈ NC k) :
    ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ NC k := by
  intro L hL
  obtain ⟨L_pad, P, hLpad_mem, hP_pb, hiff⟩ := exists_padded_mem_NTIME_two_pow_nthRoot ht hL
  obtain ⟨c, s, hs, hC⟩ := h L_pad hLpad_mem
  let M (n : ℕ) : ℕ := 2 * n + 1 + P n
  have hM_pb : PolynomiallyBounded M := by dsimp only [M]; fun_prop
  obtain ⟨eM, heM⟩ := log_poly_le_mul_log hM_pb
  refine ⟨c * eM ^ k + 1, fun n => s (M n) + 2, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC (M n)
  let ρ := zeroPadSubstitution n (P n)
  refine ⟨C.comp (substituteCircuit ρ), fun x => ?_, ?_, ?_⟩
  · funext o
    rw [Subsingleton.elim o 0, Circuit.eval_comp, eval_substituteCircuit,
      Circuit.computes_single_iff.mp hCc, Bool.eq_iff_iff]
    simp only [single_apply, Language.slice_eq_true_iff, ρ, ofFn_substitute_zeroPadSubstitution]
    simpa only [List.length_ofFn] using (hiff (List.ofFn x)).symm
  · have hd2 := depth_substituteCircuit_le ρ
    have := polylog_mul_add_one_le (k := k) (cE := c) (heM n)
    dsimp only at hCd ⊢
    circuit_bound
  · simp only [Circuit.size_comp, size_substituteCircuit]
    omega

end PaddingTransfers

/-! ### 4. Williams (2010) Exact-`CircuitSAT` Lower Bounds for `P/poly` and `NCᵏ` -/

section ExactSATBridges

private def padInputsBM {q : ℕ} (C : Circuit Boolean.signature q 1) (n : ℕ) :
    Circuit Boolean.signature (max q n) 1 :=
  C.comp (Circuit.wiring Boolean.signature (Fin.castLE (le_max_left q n)))

private theorem size_padInputsBM {q : ℕ} (C : Circuit Boolean.signature q 1) (n : ℕ) :
    (padInputsBM C n).size = C.size := by
  simp only [padInputsBM, Circuit.size_comp, Circuit.size_wiring, zero_add]

private theorem depth_padInputsBM_le {q : ℕ} (C : Circuit Boolean.signature q 1) (n : ℕ) :
    (padInputsBM C n).depth ≤ C.depth := by
  unfold padInputsBM
  circuit_bound

private theorem computableInPolyTime_padInputsBM {α : Type} {enc : α ↪ List Bool}
    {q nPad : α → ℕ} {C : ∀ a, Circuit Boolean.signature (q a) 1}
    (hq : ComputableInPolyTime q enc encUnary)
    (hnPad : ComputableInPolyTime nPad enc encUnary)
    (hC : ComputableInPolyTime (fun a => (⟨q a, C a⟩ : Σ n, Circuit Boolean.signature n 1))
      enc (Circuit.encCircuit (σ := Boolean.signature) Boolean.encOp 1)) :
    ComputableInPolyTime
      (fun a => (⟨max (q a) (nPad a), padInputsBM (C a) (nPad a)⟩ :
        Σ n, Circuit Boolean.signature n 1))
      enc (Circuit.encCircuit (σ := Boolean.signature) Boolean.encOp 1) := by
  have hCode : ComputableInPolyTime (fun a => (C a).code) enc (Circuit.encCode Boolean.encOp) :=
    (Circuit.computableInPolyTime_arity_code (σ := Boolean.signature) Boolean.encOp 1).snd'.comp hC
  have hmax : ComputableInPolyTime (fun a => max (q a) (nPad a)) enc encUnary := by polytime
  have hrange : ComputableInPolyTime (fun a => List.range (q a)) enc (encList encNat) :=
    (ComputableInPolyTime.unary_to_binary.map.comp (ComputableInPolyTime.range.comp hq)).of_enc_eq
      fun _ => congrArg (encList encNat) (by simp)
  have hcomp := Circuit.computableInPolyTime_compCode
    (ComputableInPolyTime.unary_to_binary.comp hmax) hCode
    (show ComputableInPolyTime (fun a => (([] : List (Boolean.Op × List ℕ)), List.range (q a)))
      enc Boolean.encCode by polytime)
  refine (hmax.prod hcomp).of_enc_eq fun a => ?_
  rw [Boolean.encCircuit_apply]
  congr 1
  refine Prod.ext rfl ?_
  have hw : (Circuit.wiring Boolean.signature (Fin.castLE (le_max_left (q a) (nPad a)))).code =
      ([], List.range (q a)) :=
    (Circuit.code_wiring_eq_map (σ := Boolean.signature)
      (f := Fin.castLE (le_max_left (q a) (nPad a))) (g := id) fun _ => rfl).trans
      (congrArg (Prod.mk []) (List.map_id _))
  simp only [padInputsBM, Circuit.code_comp, hw]; rfl

private theorem padInputsBM_notMem_CircuitSAT_iff {q n : ℕ} (C : Circuit Boolean.signature q 1) :
    (⟨max q n, padInputsBM C n⟩ ∉ CircuitSAT) ↔ (⟨q, C⟩ ∉ CircuitSAT) := by
  simp only [mem_CircuitSAT, not_exists, padInputsBM, Circuit.eval_comp, Circuit.eval_wiring]
  refine ⟨fun h x => ?_, fun h x => h (x ∘ Fin.castLE (le_max_left q n))⟩
  have hx := h (fun i => if hi : i.val < q then x ⟨i.val, hi⟩ else false)
  have hcomp :
      ((fun i : Fin (max q n) => if hi : i.val < q then x ⟨i.val, hi⟩ else false) ∘
        Fin.castLE (le_max_left q n)) = x := by
    funext i; simp [Fin.eta]
  rwa [hcomp] at hx

private theorem exists_quasilinear_div_pow_bound (c e : ℕ) {p_pre : ℕ → ℕ}
    (hp : PolynomiallyBounded p_pre) :
    ∃ M₀ C₀ : ℕ, ∀ n m T_val : ℕ, M₀ ≤ n → n ≤ m →
      m ≤ n + c * Nat.log 2 (n + 2) + c →
      T_val ≤ 2 ^ m / (m + 1) ^ (c + e + 3) →
      p_pre n + T_val ≤ C₀ * (2 ^ n / (n + 1) ^ (e + 1)) + C₀ := by
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp <|
    PolynomiallyBounded.eventually_lt_two_pow
      (f := fun n => (p_pre n + 1) * (n + 1) ^ (e + 1)) (by fun_prop)
  refine ⟨max M₁ (2 ^ (c + 2)), 2 ^ (2 * c + 1) + 2, fun n m T_val hMn hnm hm_le hT => ?_⟩
  have hpos_n : 0 < n + 1 := by omega
  have hpre_div : p_pre n ≤ 2 ^ n / (n + 1) ^ (e + 1) := by
    have hlt := hM₁ n ((le_max_left _ _).trans hMn)
    have := Nat.mul_le_mul_right ((n + 1) ^ (e + 1)) (by omega : p_pre n ≤ p_pre n + 1)
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos hpos_n)).mpr (by omega)
  have h2m_le : 2 ^ m ≤ 2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n := by
    have hpow_log : 2 ^ Nat.log 2 (n + 2) ≤ 2 * (n + 1) :=
      (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
    calc 2 ^ m ≤ 2 ^ (n + c * Nat.log 2 (n + 2) + c) := Nat.pow_le_pow_right two_pos hm_le
      _ = 2 ^ c * (2 ^ Nat.log 2 (n + 2)) ^ c * 2 ^ n := by
          rw [pow_add, pow_add, mul_comm c (Nat.log 2 (n + 2)), pow_mul]; ring
      _ ≤ 2 ^ c * (2 * (n + 1)) ^ c * 2 ^ n := by gcongr
      _ = 2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n := by
          rw [mul_pow, show 2 ^ c * (2 ^ c * (n + 1) ^ c) = (2 ^ c * 2 ^ c) * (n + 1) ^ c by ring,
            ← pow_add, two_mul]
  have hT_div : T_val ≤ 2 ^ (2 * c) * (2 ^ n / (n + 1) ^ (e + 1)) + 2 ^ (2 * c) := by
    have hstep1 : T_val ≤ (2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n) / (n + 1) ^ (c + e + 3) :=
      (hT.trans (Nat.div_le_div_left (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_pos hpos_n))).trans (Nat.div_le_div_right h2m_le)
    have hpow_split : (n + 1) ^ (c + e + 3) = (n + 1) ^ c * ((n + 1) ^ (e + 1) * (n + 1) ^ 2) := by
      rw [show c + e + 3 = c + ((e + 1) + 2) by omega, pow_add, pow_add]
    have hstep2 : (2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n) / (n + 1) ^ (c + e + 3) ≤
        (2 ^ (2 * c) * 2 ^ n) / (n + 1) ^ (e + 1) := by
      rw [hpow_split, show 2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n =
          (n + 1) ^ c * (2 ^ (2 * c) * 2 ^ n) by ring,
        Nat.mul_div_mul_left _ _ (Nat.pow_pos hpos_n)]
      exact Nat.div_le_div_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos hpos_n))
        (Nat.pow_pos hpos_n)
    have hstep3 : (2 ^ (2 * c) * 2 ^ n) / (n + 1) ^ (e + 1) ≤
        2 ^ (2 * c) * (2 ^ n / (n + 1) ^ (e + 1)) + 2 ^ (2 * c) := by
      have hdm := Nat.div_add_mod (2 ^ n) ((n + 1) ^ (e + 1))
      have hmod := Nat.mod_lt (2 ^ n) (Nat.pow_pos hpos_n (n := e + 1))
      refine Nat.div_le_of_le_mul ?_
      have h1 : 2 ^ (2 * c) * 2 ^ n =
          2 ^ (2 * c) * ((n + 1) ^ (e + 1) * (2 ^ n / (n + 1) ^ (e + 1)) +
            2 ^ n % (n + 1) ^ (e + 1)) := congrArg (2 ^ (2 * c) * ·) hdm.symm
      rw [Nat.mul_add] at h1
      have := Nat.mul_le_mul_left (2 ^ (2 * c)) hmod.le
      rw [Nat.mul_add, mul_left_comm ((n + 1) ^ (e + 1)) (2 ^ (2 * c)),
        mul_comm ((n + 1) ^ (e + 1)) (2 ^ (2 * c))]
      omega
    exact hstep1.trans (hstep2.trans hstep3)
  have h2c : 2 ^ (2 * c) + 1 ≤ 2 ^ (2 * c + 1) + 2 := by rw [pow_succ]; omega
  have hmulQ := Nat.mul_le_mul_right (2 ^ n / (n + 1) ^ (e + 1)) h2c
  rw [Nat.add_mul, one_mul] at hmulQ; omega

/-- Fine-diagonal language `H ∈ NTIME(2 ^ n) \ NTIME(2 ^ n / (n+1)^(e+1))` with a quasilinear
succinct 3-CNF decoder whose `decoderWitnessLanguage` lies in `E^NP`. -/
private theorem exists_hard_NTIME_quasilinear :
    ∃ (e : ℕ) (H : Set (List Bool)) (q r : List Bool → ℕ)
      (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (c : ℕ),
      H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      H ∉ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ (e + 1)) ∧
      ComputableInPolyTime q encBits encUnary ∧
      ComputableInPolyTime r encBits encUnary ∧
      ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
      (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, (D x).size ≤ c * (x.length + 1) ^ c + c) ∧
      (∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) ∧
      (decoderWitnessLanguage D : Set (List Bool)) ∈ ENP encBits := by
  obtain ⟨e, he⟩ := exists_fineExpLazyDiagonal_mem_NTIME
  obtain ⟨c_h, hc_h⟩ := he e le_rfl
  let H := fineExpLazyDiagonal e c_h
  have hH_mem : H ∈ NTIME encBits (fun n => 2 ^ n) := hc_h c_h le_rfl
  obtain ⟨c, -, hfact⟩ := CookLevin.Quasilinear.exists_circuitSuccinctReduction
  obtain ⟨q, r, D, hq, hr, hD, hq_le0, hr_le0, hD_sz, hred⟩ := hfact hH_mem
  have hq_le (x : List Bool) : q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c :=
    (hq_le0 x).trans (Nat.le_add_right _ c)
  have hr_le (x : List Bool) : r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c :=
    (hr_le0 x).trans (Nat.le_add_right _ c)
  exact ⟨e, H, q, r, D, c, hH_mem, fineExpLazyDiagonal_notMem_NTIME e c_h, hq, hr, hD,
    hq_le, hr_le, hD_sz, hred,
    decoderWitnessLanguage_mem_ENP D hq hr hD (quasilinear_le_linear hq_le)⟩

private theorem exists_poly_witness_of_witnessLanguage_mem_PPoly
    {H : Set (List Bool)} {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (c : ℕ)
    (hr_le : ∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c)
    (hred : ∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable)
    (hWL_PPoly : decoderWitnessLanguage D ∈ PPoly) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
      ∀ x ∈ H, ∃ W : Circuit Boolean.signature (r x) 1, W.size ≤ s x.length ∧
        (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) =
          true := by
  obtain ⟨CW, dW, hCW⟩ := polynomiallyBounded_iff_le.mp (mem_PPoly.mp hWL_PPoly)
  let N_in (n : ℕ) : ℕ := 2 * n + 1 + ((c + 1) * n + (3 * c + 1))
  refine ⟨fun n => CW * (N_in n + 1) ^ dW + 2, by dsimp only [N_in]; fun_prop, fun x hxH => ?_⟩
  have hN_le : (delimit x).length + r x ≤ N_in x.length := by
    have := quasilinear_le_linear hr_le x
    have hdel : (delimit x).length = 2 * x.length + 1 := by enc_len
    dsimp only [N_in]
    omega
  obtain ⟨C, hC_comp, hC_sz⟩ := complexity_le_iff.mp (hCW ((delimit x).length + r x))
  refine ⟨Boolean.prefixCircuit (delimit x) C, ?_,
    eval_toCNF_prefixCircuit_decoderWitnessLanguage D ((hred x).mp hxH) C hC_comp⟩
  rw [Boolean.size_prefixCircuit]
  have := hC_sz.trans (Nat.mul_le_mul_left CW
    (Nat.pow_le_pow_left (by omega : (delimit x).length + r x + 1 ≤ N_in x.length + 1) dW))
  dsimp only
  omega

private theorem mem_NTIME_div_pow_of_sat_query {H : Set (List Bool)} {q : List Bool → ℕ}
    {ℓ_of : ℕ → ℕ} {query : List Bool × List Bool → Σ n, Circuit Boolean.signature n 1}
    {sat : (Σ n, Circuit Boolean.signature n 1) → Bool}
    {Tℓ Sℓ : List Bool → ℕ} {Tq Sq : List Bool × List Bool → ℕ}
    {T_sat S_sat : (Σ n, Circuit Boolean.signature n 1) → ℕ} {c e M_sat : ℕ}
    (hℓ_pb : PolynomiallyBounded ℓ_of) (hTℓ : PolyBounded (fun a => (encBits a).length) Tℓ)
    (hTq : PolyBounded (fun a => (encProd encBits encBits a).length) Tq)
    (hLO : ComputableInO (fun x : List Bool => ℓ_of x.length) encBits encUnary Tℓ Sℓ)
    (hqO : ComputableInO query (encProd encBits encBits) (Boolean.encCircuit 1) Tq Sq)
    (hsatO : ComputableInO sat (Boolean.encCircuit 1) encBool T_sat S_sat)
    (hq_le : ∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c)
    (hquery_fst : ∀ x w, (query (x, w)).1 = max (q x) (x.length + 1))
    (hM_sat : ∀ x w, M_sat ≤ (query (x, w)).1 →
      T_sat (query (x, w)) ≤ 2 ^ (query (x, w)).1 / ((query (x, w)).1 + 1) ^ ((c + 1) + e + 3))
    (hlang : {x : List Bool | ∃ w : List Bool, w.length = ℓ_of x.length ∧
      (!sat (query (x, w))) = true} = H) :
    H ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ (e + 1)) := by
  obtain ⟨Cℓ, dℓ, hCℓ⟩ := hTℓ.exists_le
  obtain ⟨Cq, dq, hCq⟩ := hTq.exists_le
  let p_pre (n : ℕ) : ℕ :=
    n + Cℓ * (n + 1) ^ dℓ + Cq * (2 * n + 1 + ℓ_of n + 1) ^ dq + 4
  obtain ⟨M₀, C₀, hM₀⟩ :=
    exists_quasilinear_div_pow_bound (c + 1) e (p_pre := p_pre) (by dsimp only [p_pre]; fun_prop)
  rw [← hlang]
  refine setOf_exists_mem_NTIME_of_eventually (ℓ_len := ℓ_of) (M₀ := max M₀ M_sat) (C₀ := C₀)
    hLO ((hsatO.comp hqO).not') fun x w hbig hw => ?_
  have hfst := hquery_fst x w
  have hM0 : M₀ ≤ x.length := (le_max_left _ _).trans hbig
  have hMs : M_sat ≤ (query (x, w)).1 :=
    ((le_max_right _ _).trans hbig).trans (hfst ▸ (Nat.le_succ _).trans (le_max_right _ _))
  have hnm : x.length ≤ (query (x, w)).1 := hfst ▸ (Nat.le_succ _).trans (le_max_right _ _)
  have hm_le : (query (x, w)).1 ≤ x.length + (c + 1) * Nat.log 2 (x.length + 2) + (c + 1) := by
    have h1 := hq_le x
    have := Nat.mul_le_mul_right (Nat.log 2 (x.length + 2)) (Nat.le_add_right c 1)
    rw [hfst]
    exact max_le (by omega) (by omega)
  have hpre_x : x.length + Tℓ x + (Tq (x, w) + 1) ≤ p_pre x.length := by
    have h1 : Tℓ x ≤ Cℓ * (x.length + 1) ^ dℓ := by simpa only [encBits_apply] using hCℓ x
    have h2 : Tq (x, w) ≤ Cq * (2 * x.length + 1 + ℓ_of x.length + 1) ^ dq := by
      have : (encProd encBits encBits (x, w)).length = 2 * x.length + 1 + ℓ_of x.length := by
        rw [← hw]; enc_len
      simpa only [this] using hCq (x, w)
    dsimp only [p_pre]; omega
  have hmain := hM₀ x.length (query (x, w)).1 (T_sat (query (x, w))) hM0 hnm hm_le (hM_sat x w hMs)
  omega

private theorem witness_cert_length_le {c Cs ds : ℕ} {r : List Bool → ℕ}
    (hr_le : ∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c)
    (x : List Bool) {W : Circuit Boolean.signature (r x) 1}
    (hW : W.size ≤ Cs * (x.length + 1) ^ ds) :
    (Boolean.certificate (r x) (Cs * (x.length + 1) ^ ds) W.code.1 (W.outputs 0).toNat).length ≤
      3 * (((c + 1) * x.length + (3 * c + 1)) + Cs * (x.length + 1) ^ ds + 1) ^ 2 := by
  have h1 := Boolean.length_certificate_code W hW
  have h2 := Boolean.certLength_le_three_mul_sq (r x) (Cs * (x.length + 1) ^ ds)
  have h3 := quasilinear_le_linear hr_le x
  have hsq : (r x + Cs * (x.length + 1) ^ ds + 1) ^ 2 ≤
      (((c + 1) * x.length + (3 * c + 1)) + Cs * (x.length + 1) ^ ds + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

/-- Core `P/poly` simulation: under `HasSuperpolySavingsDeMorganSAT`, any quasilinear succinct
3-CNF family with polynomial-size De Morgan witnesses lies in `NTIME(2 ^ n / (n + 1) ^ (e + 1))`. -/
private theorem mem_NTIME_div_pow_of_poly_witness_of_fast_CircuitSAT
    (hSAT : HasSuperpolySavingsDeMorganSAT) (e : ℕ)
    {H : Set (List Bool)} {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (c : ℕ)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode)
    (hq_le : ∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c)
    (hr_le : ∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c)
    (hD_sz : ∀ x, (D x).size ≤ c * (x.length + 1) ^ c + c)
    (hred : ∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable)
    {s : ℕ → ℕ} (hs_pb : PolynomiallyBounded s)
    (hs_wit : ∀ x ∈ H, ∃ W : Circuit Boolean.signature (r x) 1, W.size ≤ s x.length ∧
      (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) = true) :
    H ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ (e + 1)) := by
  classical
  obtain ⟨Cs, ds, hCs⟩ := polynomiallyBounded_iff_le.mp hs_pb
  let s_cap (x : List Bool) : ℕ := Cs * (x.length + 1) ^ ds
  let ℓ_of (n : ℕ) : ℕ := 3 * (((c + 1) * n + (3 * c + 1)) + Cs * (n + 1) ^ ds + 1) ^ 2
  let B_fn (p : List Bool × List Bool) : Circuit Boolean.signature (q p.1) 1 :=
    SuccinctVerifier.certificateCircuit (D p.1) (s_cap p.1) p.2
  let query (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    ⟨max (q p.1) (p.1.length + 1), padInputsBM (B_fn p) (p.1.length + 1)⟩
  have hL_pt : ComputableInPolyTime (fun x : List Bool => ℓ_of x.length) encBits encUnary := by
    polytime [ℓ_of]
  have hq_pt : ComputableInPolyTime query (encProd encBits encBits) (Boolean.encCircuit 1) := by
    have hB_circ : ComputableInPolyTime
        (fun p : List Bool × List Bool => (⟨q p.1, B_fn p⟩ : Σ n, Circuit Boolean.signature n 1))
        (encProd encBits encBits) (Boolean.encCircuit 1) :=
      SuccinctVerifier.computableInPolyTime_certificateCircuit
        (by polytime) (by polytime) (by polytime [s_cap]) (by polytime) (by polytime)
    exact computableInPolyTime_padInputsBM (by polytime) (by polytime) hB_circ
  obtain ⟨d_s, hd_s⟩ := exists_pow_of_poly_at_ge_one
    (f := fun n => c * (n + 1) ^ c + c + 3 * (Cs * (n + 1) ^ ds) + 17) (by fun_prop)
  have hq_size (x w : List Bool) : (query (x, w)).2.size ≤ ((query (x, w)).1 + 1) ^ d_s := by
    have hsz := SuccinctVerifier.size_certificateCircuit_le (D x) (s_cap x) w
    have hpad : (query (x, w)).2.size = (B_fn (x, w)).size := size_padInputsBM _ _
    have := hD_sz x
    dsimp only [B_fn, s_cap] at hpad hsz
    exact (by omega : (query (x, w)).2.size ≤
      c * (x.length + 1) ^ c + c + 3 * (Cs * (x.length + 1) ^ ds) + 17).trans
      (hd_s x.length _ (le_max_right (q x) (x.length + 1)))
  obtain ⟨sat, T_sat, S_sat, hsatO, hsat_spec, hsat_time⟩ := hSAT d_s
  obtain ⟨M_sat, hM_sat⟩ := hsat_time ((c + 1) + e + 3)
  obtain ⟨Tℓ, Sℓ, hTℓ, _, hLO⟩ := hL_pt.exists_computableInO
  obtain ⟨Tq, Sq, hTq, _, hqO⟩ := hq_pt.exists_computableInO
  have hlang : {x : List Bool | ∃ w : List Bool, w.length = ℓ_of x.length ∧
      (!sat (query (x, w))) = true} = H := by
    ext x
    change (∃ w : List Bool, w.length = ℓ_of x.length ∧ (!sat (query (x, w))) = true) ↔ x ∈ H
    have hsat_iff (w : List Bool) : ((!sat (query (x, w))) = true) ↔
        ∃ W : Circuit Boolean.signature (r x) 1,
          SuccinctVerifier.decodeCertificate (r x) (s_cap x) w = some W ∧
          (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) =
            true := by
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hsat_spec (query (x, w)) (hq_size x w)]
      change (⟨max (q x) (x.length + 1), padInputsBM (B_fn (x, w)) (x.length + 1)⟩ ∉
        CircuitSAT) ↔ _
      rw [padInputsBM_notMem_CircuitSAT_iff]
      exact SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff (D x) (s_cap x) w
    simp only [hsat_iff]
    refine ⟨fun ⟨_, _, W, _, hW⟩ => (hred x).mpr ⟨_, hW⟩, fun hxH => ?_⟩
    obtain ⟨W, hWsz, hWsat⟩ := hs_wit x hxH
    have hW_cap : W.size ≤ s_cap x := hWsz.trans (hCs x.length)
    let cert := Boolean.certificate (r x) (s_cap x) W.code.1 (W.outputs 0).toNat
    have hcert_len : cert.length ≤ ℓ_of x.length := witness_cert_length_le hr_le x hW_cap
    let pad := List.replicate (ℓ_of x.length - cert.length) false
    exact ⟨cert ++ pad, by simp [pad]; omega,
      W, SuccinctVerifier.decodeCertificate_certificate_append W hW_cap pad, hWsat⟩
  exact mem_NTIME_div_pow_of_sat_query (ℓ_of := ℓ_of) (by dsimp only [ℓ_of]; fun_prop)
    hTℓ hTq hLO hqO hsatO hq_le (fun _ _ => rfl) (fun x w hMs => hM_sat _ hMs (hq_size x w)) hlang

/-- **Williams (2010), Lemma 3.2 / Theorem 1.1 (`E^NP` form)**: `HasSuperpolySavingsDeMorganSAT`
implies **`E^NP ⊄ P/poly`**. -/
theorem exists_mem_ENP_notMem_PPoly_of_fast_CircuitSAT
    (hSAT : HasSuperpolySavingsDeMorganSAT) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ PPoly := by
  obtain ⟨e, H, q, r, D, c, _, hH_not, hq, hr, hD, hq_le, hr_le, hD_sz, hred, hWL_ENP⟩ :=
    exists_hard_NTIME_quasilinear
  refine ⟨decoderWitnessLanguage D, hWL_ENP, fun hWL_PPoly => hH_not ?_⟩
  obtain ⟨s_wit, hs_pb, hs_wit⟩ :=
    exists_poly_witness_of_witnessLanguage_mem_PPoly D c hr_le hred hWL_PPoly
  exact mem_NTIME_div_pow_of_poly_witness_of_fast_CircuitSAT hSAT e D c hq hr hD hq_le hr_le
    hD_sz hred hs_pb hs_wit

/-- **Williams (2010), Theorem 1.1**: `HasSuperpolySavingsDeMorganSAT` implies
**`NEXP ⊄ P/poly`**. -/
theorem exists_mem_NEXP_notMem_PPoly_of_fast_CircuitSAT
    (hSAT : HasSuperpolySavingsDeMorganSAT) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  by_contra hAll; push Not at hAll
  have hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits := fun L hL =>
    mem_PPolyOn_encBits_iff.mpr (hAll L hL)
  obtain ⟨e, H, q, r, D, c, _, hH_not, hq, hr, hD, hq_le, hr_le, hD_sz, hred, -⟩ :=
    exists_hard_NTIME_quasilinear
  obtain ⟨s, hs⟩ := exists_poly_witness_of_NEXP_subset_PPolyOn hNEXP_PPoly D hq hr hD hred
  refine hH_not (mem_NTIME_div_pow_of_poly_witness_of_fast_CircuitSAT hSAT e D c hq hr hD hq_le
    hr_le hD_sz hred (s := fun n => s.eval n) (PolynomiallyBounded.polynomial_eval s)
    fun x hxH => ?_)
  obtain ⟨f, hf_sat, hf_comp⟩ := hs x hxH
  obtain ⟨W, hW_comp, hW_sz⟩ := complexity_le_iff.mp hf_comp
  exact ⟨W, hW_sz, (congrArg (SuccinctVerifier.toCNF (D x)).eval
    (funext (Circuit.computes_single_iff.mp hW_comp))).trans hf_sat⟩

/-- Subexponential strengthening of Williams (2010), Theorem 1.1: for `t ≥ 1`,
`HasSuperpolySavingsDeMorganSAT` implies **`NTIME(2 ^ Nat.nthRoot t n) ⊄ P/poly`**. -/
theorem exists_mem_NTIME_two_pow_nthRoot_notMem_PPoly_of_fast_CircuitSAT
    (hSAT : HasSuperpolySavingsDeMorganSAT) {t : ℕ} (ht : 1 ≤ t) :
    ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ∧ L ∉ PPoly := by
  by_contra hAll; push Not at hAll
  obtain ⟨L, hL, hnot⟩ := exists_mem_NEXP_notMem_PPoly_of_fast_CircuitSAT hSAT
  exact hnot (NEXP_subset_PPoly_of_NTIME_two_pow_nthRoot_subset_PPoly ht hAll L hL)

private theorem exists_ncWireEvalEnv {k : ℕ} (hk : 1 ≤ k) (hEval_NC : circuitEvalLanguage ∈ NC k)
    (Q_bd S_B : ℕ → ℕ) (hQ_pb : PolynomiallyBounded Q_bd) (hS_pb : PolynomiallyBounded S_B)
    (hQ_pt : ComputableInPolyTime (fun x : List Bool => Q_bd x.length) encBits encUnary)
    (hS_pt : ComputableInPolyTime (fun x : List Bool => S_B x.length) encBits encUnary) :
    ∃ (sE_bd dE_bd L_E : ℕ → ℕ) (d_s c_d : ℕ),
      PolynomiallyBounded sE_bd ∧ PolynomiallyBounded L_E ∧
      ComputableInPolyTime (fun x : List Bool => sE_bd x.length) encBits encUnary ∧
      ComputableInPolyTime (fun x : List Bool => dE_bd x.length) encBits encUnary ∧
      ComputableInPolyTime (fun x : List Bool => L_E x.length) encBits encUnary ∧
      (∀ n m : ℕ, n + 1 ≤ m → 2 * sE_bd n + 8 * S_B n + 2 ≤ (m + 1) ^ d_s) ∧
      (∀ n m s : ℕ, n ≤ m → s ≤ S_B n →
        dE_bd n + Nat.clog 2 s + 5 ≤ c_d * (Nat.log 2 m + 1) ^ k) ∧
      ∀ (n q : ℕ) (B : Circuit Boolean.signature q 1), q ≤ Q_bd n → B.size ≤ S_B n →
        ∃ E : Circuit Boolean.signature q B.size,
          E.eval Boolean.interpretation = B.program.eval Boolean.interpretation ∧
          E.size ≤ sE_bd n ∧ E.depth ≤ dE_bd n ∧ (Boolean.encCode E.code).length ≤ L_E n := by
  obtain ⟨cE, CE, dE_exp, hsE_mono, hdE_mono, hEval⟩ := exists_monotone_eval_NC hEval_NC
  let sE_fn (N : ℕ) : ℕ := CE * (N + 1) ^ dE_exp
  let N_max (n : ℕ) : ℕ := Q_bd n + 124 * (S_B n + 1) * (Q_bd n + S_B n + 2)
  let sE_bd (n : ℕ) : ℕ := S_B n * (sE_fn (N_max n) + 2)
  have hNmax_pb : PolynomiallyBounded N_max := by dsimp only [N_max]; fun_prop
  have hsEbd_pb : PolynomiallyBounded sE_bd := by dsimp only [sE_bd, sE_fn]; fun_prop
  obtain ⟨eN, heN⟩ := log_poly_le_mul_log hNmax_pb
  obtain ⟨eB, heB⟩ := PolynomiallyBounded.exists_clog_le_mul_log hS_pb
  let cE_tot : ℕ := cE * eN ^ k + 1
  let dE_bd (n : ℕ) : ℕ := cE_tot * (Nat.log 2 n + 1) ^ k
  let L_E (n : ℕ) : ℕ :=
    2 * sE_bd n * (23 + 8 * (Q_bd n + sE_bd n)) + 1 + S_B n * (2 * (Q_bd n + sE_bd n) + 1)
  have hLE_pb : PolynomiallyBounded L_E := by dsimp only [L_E]; fun_prop
  obtain ⟨d_s, hd_s⟩ :=
    exists_pow_of_poly_at_ge_one (f := fun n => 2 * sE_bd n + 8 * S_B n + 2) (by fun_prop)
  have hNmax_pt : ComputableInPolyTime (fun x : List Bool => N_max x.length) encBits encUnary :=
    (show ComputableInPolyTime (fun t : ℕ × ℕ => t.1 + 124 * (t.2 + 1) * (t.1 + t.2 + 2))
      (encProd encUnary encUnary) encUnary by polytime).comp (hQ_pt.prod hS_pt)
  have hsE_pt : ComputableInPolyTime (fun x : List Bool => sE_bd x.length) encBits encUnary := by
    have hpow : ComputableInPolyTime (fun x : List Bool => (N_max x.length + 1) ^ dE_exp)
        encBits encUnary :=
      (ComputableInPolyTime.unary_pow dE_exp).comp (by polytime)
    exact (show ComputableInPolyTime (fun t : ℕ × ℕ => t.1 * (CE * t.2 + 2))
      (encProd encUnary encUnary) encUnary by polytime).comp (hS_pt.prod hpow)
  have hdE_pt : ComputableInPolyTime (fun x : List Bool => dE_bd x.length) encBits encUnary := by
    have hlog : ComputableInPolyTime (fun x : List Bool => Nat.log 2 x.length) encBits encUnary :=
      ComputableInPolyTime.binary_log_two.comp
        (ComputableInPolyTime.unary_to_binary.comp (by polytime))
    exact (show ComputableInPolyTime (fun n : ℕ => cE_tot * (n + 1) ^ k)
      encUnary encUnary by polytime).comp hlog
  have hLE_pt : ComputableInPolyTime (fun x : List Bool => L_E x.length) encBits encUnary :=
    (show ComputableInPolyTime
      (fun t : (ℕ × ℕ) × ℕ =>
        2 * t.2 * (23 + 8 * (t.1.1 + t.2)) + 1 + t.1.2 * (2 * (t.1.1 + t.2) + 1))
      (encProd (encProd encUnary encUnary) encUnary) encUnary by polytime).comp
      ((hQ_pt.prod hS_pt).prod hsE_pt)
  refine ⟨sE_bd, dE_bd, L_E, d_s, cE_tot + eB + 5, hsEbd_pb, hLE_pb, hsE_pt, hdE_pt, hLE_pt,
    hd_s, fun n m s hnm hs => ?_, fun n q B hq hB => ?_⟩
  · have hclog : Nat.clog 2 s ≤ eB * (Nat.log 2 n + 1) :=
      (Nat.clog_mono_right 2 hs).trans (heB n)
    have hcomb := polylog_depth_combine (cE_tot := cE_tot) (eB := eB) hk hnm
    dsimp only [dE_bd]; omega
  · obtain ⟨E, hE_eval, hE_sz, hE_dep, hE_len⟩ :=
      exists_wireEvaluatorBM_of_evalCircuits hsE_mono hdE_mono hEval B
    have hN_le : q + 124 * (B.size + 1) * (q + B.size + 2) ≤ N_max n := by
      dsimp only [N_max]
      gcongr
    have hSE : B.size * (sE_fn (q + 124 * (B.size + 1) * (q + B.size + 2)) + 2) ≤ sE_bd n := by
      have := hsE_mono hN_le; dsimp only [sE_bd]; gcongr
    refine ⟨E, hE_eval, hE_sz.trans hSE,
      (hE_dep.trans (Nat.add_le_add_right (hdE_mono hN_le) 1)).trans
        (polylog_mul_add_one_le (k := k) (cE := cE) (heN n)),
      hE_len.trans (by dsimp only [L_E]; gcongr)⟩

/-- Core `NCᵏ` (`k ≥ 1`) simulation: given `circuitEvalLanguage ∈ NC k` and
`HasSuperpolySavingsNCSAT k`, any quasilinear succinct 3-CNF family with polynomial-size De Morgan
witnesses lies in `NTIME(2 ^ n / (n + 1) ^ (e + 1))` via `verifyAndOutputCertBM`. -/
private theorem mem_NTIME_div_pow_of_poly_witness_of_fast_NC_SAT
    {k : ℕ} (hk : 1 ≤ k) (hEval_NC : circuitEvalLanguage ∈ NC k)
    (hSAT : HasSuperpolySavingsNCSAT k) (e : ℕ)
    {H : Set (List Bool)} {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (c : ℕ)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode)
    (hq_le : ∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c)
    (hr_le : ∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c)
    (hD_sz : ∀ x, (D x).size ≤ c * (x.length + 1) ^ c + c)
    (hred : ∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable)
    {s : ℕ → ℕ} (hs_pb : PolynomiallyBounded s)
    (hs_wit : ∀ x ∈ H, ∃ W : Circuit Boolean.signature (r x) 1, W.size ≤ s x.length ∧
      (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) = true) :
    H ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ (e + 1)) := by
  classical
  obtain ⟨Cs, ds, hCs⟩ := polynomiallyBounded_iff_le.mp hs_pb
  let s_cap (x : List Bool) : ℕ := Cs * (x.length + 1) ^ ds
  let qr_bd (n : ℕ) : ℕ := (c + 1) * n + (3 * c + 1)
  let S_B (n : ℕ) : ℕ := c * (n + 1) ^ c + c + 3 * (Cs * (n + 1) ^ ds) + 17
  let L_W (n : ℕ) : ℕ := 3 * (qr_bd n + Cs * (n + 1) ^ ds + 1) ^ 2
  obtain ⟨sE_bd, dE_bd, L_E, d_s, c_d, _, hLE_pb, hsE_x_pt, hdE_x_pt, hLE_pt, hd_s, hdep_comb,
      hEnv_eval⟩ :=
    exists_ncWireEvalEnv hk hEval_NC qr_bd S_B (by dsimp only [qr_bd]; fun_prop)
      (by dsimp only [S_B]; fun_prop) (by polytime [qr_bd]) (by polytime [S_B])
  let ℓ_of (n : ℕ) : ℕ := 2 * L_W n + 2 * L_E n + 2
  let B_fn (p : List Bool × List Bool) : Circuit Boolean.signature (q p.1) 1 :=
    SuccinctVerifier.certificateCircuit (D p.1) (s_cap p.1) (undelimit p.2)
  let Q_unpad (p : List Bool × List Bool) : Circuit Boolean.signature (q p.1) 1 :=
    verifyAndOutputCertBM (B_fn p) (sE_bd p.1.length) (dE_bd p.1.length) (dropDelimited p.2)
  let query (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    ⟨max (q p.1) (p.1.length + 1), padInputsBM (Q_unpad p) (p.1.length + 1)⟩
  have hℓ_pt : ComputableInPolyTime (fun x : List Bool => ℓ_of x.length) encBits encUnary :=
    (show ComputableInPolyTime (fun t : ℕ × ℕ => 2 * t.1 + 2 * t.2 + 2)
      (encProd encUnary encUnary) encUnary by polytime).comp
      ((by polytime [L_W, qr_bd] :
        ComputableInPolyTime (fun x : List Bool => L_W x.length) encBits encUnary).prod hLE_pt)
  have hquery_pt : ComputableInPolyTime query (encProd encBits encBits) (Boolean.encCircuit 1) := by
    let encP := encProd encBits encBits
    have hB_code :=
      (Circuit.computableInPolyTime_arity_code (σ := Boolean.signature) Boolean.encOp 1).snd'.comp
        (SuccinctVerifier.computableInPolyTime_certificateCircuit
          (enc := encP) (q := fun p : List Bool × List Bool => q p.1)
          (r := fun p : List Bool × List Bool => r p.1) (D := fun p => D p.1)
          (s := fun p => s_cap p.1) (w := fun p => undelimit p.2)
          (by polytime) (by polytime) (by polytime [s_cap]) (by polytime) (by polytime))
    exact computableInPolyTime_padInputsBM (by polytime) (by polytime)
      ((computableInPolyTime_verifyAndOutputCertBM B_fn
        (sE := fun p : List Bool × List Bool => sE_bd p.1.length)
        (dE := fun p : List Bool × List Bool => dE_bd p.1.length)
        (by polytime) hB_code (by polytime) (by polytime)).comp
        (by polytime : ComputableInPolyTime
          (fun p : List Bool × List Bool => (p, dropDelimited p.2)) encP (encProd encP encBits)))
  have hB_sz (x w : List Bool) : (B_fn (x, w)).size ≤ S_B x.length := by
    have h1 := SuccinctVerifier.size_certificateCircuit_le (D x) (s_cap x) (undelimit w)
    have h2 := hD_sz x
    dsimp only [B_fn, S_B, s_cap] at h1 ⊢
    omega
  have hq_size (x w : List Bool) : (query (x, w)).2.size ≤ ((query (x, w)).1 + 1) ^ d_s :=
    ((size_padInputsBM _ _).trans_le ((size_verifyAndOutputCertBM_le _ _ _ _).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (hB_sz x w)) _) 2))).trans
      (hd_s x.length _ (le_max_right _ _))
  have hq_depth (x w : List Bool) :
      (query (x, w)).2.depth ≤ c_d * (Nat.log 2 (query (x, w)).1 + 1) ^ k :=
    ((depth_padInputsBM_le _ _).trans (depth_verifyAndOutputCertBM_le _ _ _ _)).trans
      (hdep_comb x.length (query (x, w)).1 _ ((Nat.le_succ _).trans (le_max_right _ _)) (hB_sz x w))
  obtain ⟨sat, T_sat, S_sat, hsatO, hsat_spec, hsat_time⟩ := hSAT d_s c_d
  obtain ⟨M_sat, hM_sat⟩ := hsat_time ((c + 1) + e + 3)
  obtain ⟨Tℓ, Sℓ, hTℓ, _, hLO⟩ := hℓ_pt.exists_computableInO
  obtain ⟨Tq, Sq, hTq, _, hqO⟩ := hquery_pt.exists_computableInO
  have hlang : {x : List Bool | ∃ w : List Bool, w.length = ℓ_of x.length ∧
      (!sat (query (x, w))) = true} = H := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have hsat_iff (w : List Bool) : ((!sat (query (x, w))) = true) ↔
        ∃ E : Circuit Boolean.signature (q x) (B_fn (x, w)).size,
          decodeWireEvalBM (q x) (B_fn (x, w)).size (sE_bd x.length) (dE_bd x.length)
            (dropDelimited w) = some E ∧
          E.eval Boolean.interpretation = (B_fn (x, w)).program.eval Boolean.interpretation ∧
          (⟨q x, B_fn (x, w)⟩ ∉ CircuitSAT) := by
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        hsat_spec (query (x, w)) (hq_size x w) (hq_depth x w)]
      change (⟨max (q x) (x.length + 1), padInputsBM (Q_unpad (x, w)) (x.length + 1)⟩ ∉
        CircuitSAT) ↔ _
      rw [padInputsBM_notMem_CircuitSAT_iff]
      exact not_mem_CircuitSAT_verifyAndOutputCertBM_iff _ _ _ _
    refine ⟨fun ⟨w, _, hacc⟩ => ?_, fun hxH => ?_⟩
    · obtain ⟨_, -, -, hB_unsat⟩ := (hsat_iff w).mp hacc
      obtain ⟨W, -, hWsat⟩ := (SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff (D x)
        (s_cap x) (undelimit w)).mp hB_unsat
      exact (hred x).mpr ⟨_, hWsat⟩
    · obtain ⟨W, hWsz, hWsat⟩ := hs_wit x hxH
      have hW_cap : W.size ≤ s_cap x := hWsz.trans (hCs x.length)
      let uW := Boolean.certificate (r x) (s_cap x) W.code.1 (W.outputs 0).toNat
      have hlenW : uW.length ≤ L_W x.length := witness_cert_length_le hr_le x hW_cap
      let B := SuccinctVerifier.certificateCircuit (D x) (s_cap x) uW
      obtain ⟨E, hE_eval, hE_sz', hE_dep', hE_len'⟩ :=
        hEnv_eval x.length (q x) B (quasilinear_le_linear hq_le x)
          (by simpa only [B, B_fn, undelimit_delimit] using hB_sz x (delimit uW))
      let pref := delimit uW ++ delimit (Boolean.encCode E.code)
      have hpref_len : pref.length ≤ ℓ_of x.length := by
        simp only [pref, ℓ_of, List.length_append, length_delimit]
        omega
      let w := pref ++ List.replicate (ℓ_of x.length - pref.length) false
      refine ⟨w, ?_, (hsat_iff w).mpr ?_⟩
      · simp only [w, List.length_append, List.length_replicate]
        omega
      · have hunf_w : undelimit w = uW := by simp [w, pref, List.append_assoc]
        have hdrop_w : dropDelimited w =
            delimit (Boolean.encCode E.code) ++
              List.replicate (ℓ_of x.length - pref.length) false := by
          simp [w, pref, List.append_assoc]
        rw [show B_fn (x, w) = B from congrArg (SuccinctVerifier.certificateCircuit (D x) (s_cap x))
          hunf_w, hdrop_w]
        exact ⟨E, decodeWireEvalBM_frame_append E hE_sz' hE_dep' _, hE_eval,
          (SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff (D x) (s_cap x) uW).mpr
            ⟨W, by simpa only [List.append_nil] using
              SuccinctVerifier.decodeCertificate_certificate_append W hW_cap [], hWsat⟩⟩
  exact mem_NTIME_div_pow_of_sat_query (ℓ_of := ℓ_of) (by dsimp only [ℓ_of, L_W, qr_bd]; fun_prop)
    hTℓ hTq hLO hqO hsatO hq_le (fun _ _ => rfl)
    (fun x w hMs => hM_sat _ hMs (hq_size x w) (hq_depth x w)) hlang

/-- **Williams's Theorem 3.2 witness-circuit hardness for `NCᵏ` (`k ≥ 1`)** ([Williams2010],
Theorem 3.2; [Williams2014], Theorem 3.2): if `circuitEvalLanguage ∈ NC k` and
`HasSuperpolySavingsNCSAT k`, some `H ∈ NTIME(2 ^ n)` has a quasilinear succinct 3-CNF decoder
whose witnesses require superpolynomial De Morgan circuits. -/
theorem exists_hard_deMorgan_witness_of_circuitEval_mem_NC_of_fast_NC_SAT
    {k : ℕ} (hk : 1 ≤ k) (hEval_NC : circuitEvalLanguage ∈ NC k)
    (hSAT : HasSuperpolySavingsNCSAT k) :
    ∃ (H : Set (List Bool)) (q r : List Bool → ℕ)
      (D : ∀ x : List Bool, Circuit Boolean.signature (q x) (3 * (r x + 1))),
      H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      ComputableInPolyTime q encBits encUnary ∧
      ComputableInPolyTime r encBits encUnary ∧
      ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
      (∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) ∧
      ∀ s : Polynomial ℕ, ∃ x ∈ H,
        ∀ f : BitString (r x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
          s.eval x.length < complexity Boolean.interpretation (single f) := by
  obtain ⟨e, H, q, r, D, c, hH_mem, hH_not, hq, hr, hD, hq_le, hr_le, hD_sz, hred, -⟩ :=
    exists_hard_NTIME_quasilinear
  refine ⟨H, q, r, D, hH_mem, hq, hr, hD, hred, fun s => ?_⟩
  by_contra! hsmall
  refine hH_not (mem_NTIME_div_pow_of_poly_witness_of_fast_NC_SAT hk hEval_NC hSAT e D c hq hr hD
    hq_le hr_le hD_sz hred (s := fun n => s.eval n) (PolynomiallyBounded.polynomial_eval s)
    fun x hxH => ?_)
  obtain ⟨f, hf_sat, hf_comp⟩ := hsmall x hxH
  obtain ⟨W, hW_comp, hW_sz⟩ := complexity_le_iff.mp hf_comp
  exact ⟨W, hW_sz, (congrArg (SuccinctVerifier.toCNF (D x)).eval
    (funext (Circuit.computes_single_iff.mp hW_comp))).trans hf_sat⟩

/-- **Williams's `E^NP ⊄ NCᵏ` from fast `NCᵏ`-`CircuitSAT`** (`k ≥ 1`). -/
theorem exists_mem_ENP_notMem_NC_of_fast_NC_SAT {k : ℕ} (hk : 1 ≤ k)
    (hSAT : HasSuperpolySavingsNCSAT k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ NC k := by
  by_contra hAll; push Not at hAll
  have hEval_NC : circuitEvalLanguage ∈ NC k :=
    hAll circuitEvalLanguage (E_subset_ENP encBits (P_subset_E circuitEvalLanguage_mem_P))
  obtain ⟨e, H, q, r, D, c, _, hH_not, hq, hr, hD, hq_le, hr_le, hD_sz, hred, hWL_ENP⟩ :=
    exists_hard_NTIME_quasilinear
  obtain ⟨s_wit, hs_pb, hs_wit⟩ :=
    exists_poly_witness_of_witnessLanguage_mem_PPoly D c hr_le hred
      (NC_subset_PPoly k (hAll _ hWL_ENP))
  exact hH_not (mem_NTIME_div_pow_of_poly_witness_of_fast_NC_SAT hk hEval_NC hSAT e D c hq hr hD
    hq_le hr_le hD_sz hred hs_pb hs_wit)

/-- **Williams's `NEXP ⊄ NCᵏ` from fast `NCᵏ`-`CircuitSAT`** (`k ≥ 1`; covers `NC¹` at `k = 1`). -/
theorem exists_mem_NEXP_notMem_NC_of_fast_NC_SAT {k : ℕ} (hk : 1 ≤ k)
    (hSAT : HasSuperpolySavingsNCSAT k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ NC k := by
  by_contra hAll; push Not at hAll
  have hEval_NC : circuitEvalLanguage ∈ NC k :=
    hAll circuitEvalLanguage (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P)))
  have hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits := fun L hL =>
    mem_PPolyOn_encBits_iff.mpr (NC_subset_PPoly k (hAll L hL))
  obtain ⟨H, q, r, D, _, hq, hr, hD, hred, hhard⟩ :=
    exists_hard_deMorgan_witness_of_circuitEval_mem_NC_of_fast_NC_SAT hk hEval_NC hSAT
  obtain ⟨s, hs⟩ := exists_poly_witness_of_NEXP_subset_PPolyOn hNEXP_PPoly D hq hr hD hred
  obtain ⟨x, hxH, hgt⟩ := hhard s
  obtain ⟨f, hf_sat, hf_le⟩ := hs x hxH
  exact (not_lt_of_ge hf_le) (hgt f hf_sat)

/-- Subexponential strengthening: for `k ≥ 1` and `t ≥ 1`, `HasSuperpolySavingsNCSAT k` implies
**`NTIME(2 ^ Nat.nthRoot t n) ⊄ NC k`**. -/
theorem exists_mem_NTIME_two_pow_nthRoot_notMem_NC_of_fast_NC_SAT {k t : ℕ} (hk : 1 ≤ k)
    (ht : 1 ≤ t) (hSAT : HasSuperpolySavingsNCSAT k) :
    ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ∧ L ∉ NC k := by
  by_contra hAll; push Not at hAll
  obtain ⟨L, hL, hnot⟩ := exists_mem_NEXP_notMem_NC_of_fast_NC_SAT hk hSAT
  exact hnot (NEXP_subset_NC_of_NTIME_two_pow_nthRoot_subset_NC ht hAll L hL)

private theorem exists_eval_NC_of_NEXP_subset_iUnion_NC
    (hAll : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ ⋃ k, NC k) :
    ∃ k : ℕ, 1 ≤ k ∧ circuitEvalLanguage ∈ NC k := by
  have hEval_u : circuitEvalLanguage ∈ ⋃ k, NC k :=
    hAll circuitEvalLanguage (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P)))
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hEval_u
  exact ⟨max k₀ 1, le_max_right k₀ 1, NC_mono (le_max_left k₀ 1) hk₀⟩

/-- **Williams's `NEXP ⊄ ⋃ k, NC k` (`NC/poly`) from fast `NCᵏ`-`CircuitSAT` for all `k ≥ 1`**. -/
theorem exists_mem_NEXP_notMem_iUnion_NC_of_fast_NC_SAT
    (hSAT : ∀ k : ℕ, 1 ≤ k → HasSuperpolySavingsNCSAT k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ ⋃ k, NC k := by
  by_contra hAll; push Not at hAll
  obtain ⟨k₁, hk₁, hEval_NC⟩ := exists_eval_NC_of_NEXP_subset_iUnion_NC hAll
  have hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits := fun L hL => by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hAll L hL)
    exact mem_PPolyOn_encBits_iff.mpr (NC_subset_PPoly k hk)
  obtain ⟨H, q, r, D, _, hq, hr, hD, hred, hhard⟩ :=
    exists_hard_deMorgan_witness_of_circuitEval_mem_NC_of_fast_NC_SAT hk₁ hEval_NC (hSAT k₁ hk₁)
  obtain ⟨s, hs⟩ := exists_poly_witness_of_NEXP_subset_PPolyOn hNEXP_PPoly D hq hr hD hred
  obtain ⟨x, hxH, hgt⟩ := hhard s
  obtain ⟨f, hf_sat, hf_le⟩ := hs x hxH
  exact (not_lt_of_ge hf_le) (hgt f hf_sat)

end ExactSATBridges

/-! ### 5. PCP-free IKW-Regime Subexponential White-Box `CAPP` Lower Bounds -/

section SubexpCAPPBridges

private theorem satCount_pad_take {n P₀ pad : ℕ} (hn : n = P₀ + pad)
    (C : Circuit Boolean.signature n 1) (f : BitString P₀ → Bool)
    (hf : ∀ r : BitString n,
      C.eval Boolean.interpretation r 0 = f (fun i => r ⟨i.val, by omega⟩)) :
    C.satCount Boolean.interpretation =
      (Finset.univ.filter fun r₀ : BitString P₀ => f r₀ = true).card * 2 ^ pad := by
  classical
  let e : BitString n ≃ BitString P₀ × BitString pad :=
    (Equiv.piCongrLeft' (fun _ => Bool) (finCongr hn)).trans (Fin.appendEquiv P₀ pad).symm
  unfold Circuit.satCount
  have hbij : (Finset.univ.filter fun r : BitString n =>
      C.eval Boolean.interpretation r 0 = true).card =
      ((Finset.univ.filter fun r₀ : BitString P₀ => f r₀ = true) ×ˢ
        (Finset.univ : Finset (BitString pad))).card := by
    refine Finset.card_equiv e fun r => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true, hf]
    have hfst : (e r).1 = fun i : Fin P₀ => r ⟨i.val, by omega⟩ := funext fun _ => rfl
    rw [hfst]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Amplified `(7 / 8, 1 / 8)` uniform De Morgan `MA` circuit environment for `expLazyDiagonal 1`
under `NEXP ⊆ P/poly` ([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Theorem 5.2). -/
private theorem exists_amplified_MA_env (hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits) :
    ∃ (q_ma p_ma : Polynomial ℕ)
      (C_ma : ∀ u : List Bool,
        Circuit Boolean.signature (p_ma.eval (undelimit u).length + (undelimit u).length + 1) 1)
      (C_v C_p d_p C_q d_q : ℕ),
      ComputableInPolyTime (fun u => (C_ma u).code) encBits Boolean.encCode ∧
      (∀ n, p_ma.eval n + n + 1 ≤ C_p * (n + 1) ^ d_p) ∧
      (∀ n, q_ma.eval n ≤ C_q * (n + 1) ^ d_q) ∧
      (∀ x y : List Bool, y.length ≤ q_ma.eval x.length →
        (C_ma (delimit x ++ y)).size ≤
          C_v * (2 * x.length + 1 + C_q * (x.length + 1) ^ d_q + 1) ^ C_v + C_v) ∧
      ∀ x : List Bool,
        let Q := q_ma.eval x.length
        let P := p_ma.eval x.length + x.length + 1
        (x ∈ expLazyDiagonal 1 → ∃ y : List Bool, y.length = Q ∧
          (7 : ℚ) / 8 ≤ ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) /
            (2 : ℚ) ^ P) ∧
        (x ∉ expLazyDiagonal 1 → ∀ y : List Bool, y.length = Q →
          ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) /
            (2 : ℚ) ^ P ≤ (1 : ℚ) / 8) := by
  have hH_MA : expLazyDiagonal 1 ∈ MA encBits := by
    rw [← NEXP_eq_MA_of_NEXP_subset_PPoly fun L hL => mem_PPolyOn_encBits_iff.mp (hNEXP_PPoly hL)]
    exact NE_subset_NEXP (mem_NE_iff.mpr ⟨24, expLazyDiagonal_mem_NTIME 1⟩)
  obtain ⟨q_ma, hMA_all⟩ := mem_MA_iff_exists_forall_errorExponent.mp hH_MA
  obtain ⟨p_ma, V, hV, hMA⟩ := hMA_all (Polynomial.C 3)
  let q_pad (u : List Bool) : ℕ := p_ma.eval (undelimit u).length + (undelimit u).length + 1
  let f_ma (s : List Bool × List Bool) : List Bool :=
    [V (undelimit s.1,
      (dropDelimited s.1).take (q_ma.eval (undelimit s.1).length) ++
        s.2.take (p_ma.eval (undelimit s.1).length))]
  have hf_ma_pt : ComputableInPolyTime f_ma (encProd encBits encBits) encBits :=
    (show ComputableInPolyTime (fun s : List Bool × List Bool =>
      V (undelimit s.1, (dropDelimited s.1).take (q_ma.eval (undelimit s.1).length) ++
        s.2.take (p_ma.eval (undelimit s.1).length)))
      (encProd encBits encBits) encBool by polytime).of_enc_eq fun _ => rfl
  obtain ⟨C_ma, hC_code, hC_eval⟩ := CircuitValue.exists_uniformCircuitFamily
    (n := q_pad) (m := fun _ => 1) (by polytime [q_pad]) (ComputableInPolyTime.const 1) hf_ma_pt
  obtain ⟨cu, du, hCsize⟩ := (((show ComputableInPolyTime (fun l : List (Boolean.Op × List ℕ) =>
    l.length) (encList Boolean.encGate) encUnary by polytime).comp hC_code.fst').of_enc_eq
      fun u => congrArg encUnary (Circuit.length_code_fst (C_ma u)).symm)
    |>.polyBounded_length.exists_le
  obtain ⟨C_p, d_p, hCp⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded (fun n => p_ma.eval n + n + 1) by fun_prop)
  obtain ⟨C_q, d_q, hCq⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval q_ma)
  refine ⟨q_ma, p_ma, C_ma, max cu du, C_p, d_p, C_q, d_q, hC_code, hCp, hCq,
    fun x y hy => ?_, fun x => ?_⟩
  · have h1 : (C_ma (delimit x ++ y)).size ≤ cu * ((delimit x ++ y).length + 1) ^ du := by
      simpa only [encUnary_apply, List.length_replicate, encBits_apply] using
        hCsize (delimit x ++ y)
    have hulen : (delimit x ++ y).length ≤ 2 * x.length + 1 + C_q * (x.length + 1) ^ d_q := by
      have hlen : (delimit x ++ y).length = 2 * x.length + 1 + y.length := by enc_len
      have := hCq x.length
      omega
    exact (h1.trans (Nat.mul_le_mul (le_max_left _ _)
      ((Nat.pow_le_pow_left (by omega) du).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))))).trans (Nat.le_add_right _ _)
  · let Q := q_ma.eval x.length
    let P₀ := p_ma.eval x.length
    let pad := x.length + 1
    have hsat_of_y (y : List Bool) (hy : y.length = Q) :
        (C_ma (delimit x ++ y)).satCount Boolean.interpretation =
          (Finset.univ.filter fun r₀ : BitString P₀ => V (x, y ++ List.ofFn r₀) = true).card *
            2 ^ pad := by
      have hqp_eq : q_pad (delimit x ++ y) = P₀ + pad := by
        simp only [q_pad, undelimit_delimit_append, P₀, pad, Nat.add_assoc]
      refine satCount_pad_take hqp_eq (C_ma (delimit x ++ y)) _ fun r => ?_
      rw [hC_eval (delimit x ++ y)]
      simp only [f_ma, Fin.val_zero, List.getD_cons_zero, undelimit_delimit_append,
        dropDelimited_delimit_append]
      rw [List.take_of_length_le hy.le]
      congr 3
      refine List.ext_getElem
        (by simp only [List.length_take, List.length_ofFn, P₀]; omega)
        fun i hi₁ hi₂ => by simp only [List.getElem_take, List.getElem_ofFn]
    have hP_eq : p_ma.eval x.length + x.length + 1 = P₀ + pad := by dsimp only [P₀, pad]; omega
    constructor
    · intro hxH
      obtain ⟨y₀, hy₀⟩ := (hMA x).1 hxH
      have hy₀_len : (List.ofFn y₀).length = Q := by
        simpa only [encBits_apply] using List.length_ofFn
      refine ⟨List.ofFn y₀, hy₀_len, ?_⟩
      have herr : 8 * (Finset.univ.filter fun r₀ : BitString P₀ =>
          V (x, List.ofFn y₀ ++ List.ofFn r₀) = false).card ≤ 2 ^ P₀ := by
        simp only [ErrorExponentAt, Polynomial.eval_C, encBits_apply, Bool.not_true] at hy₀
        convert hy₀ using 2
        exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
      have hsplit : (Finset.univ.filter fun r₀ : BitString P₀ =>
            V (x, List.ofFn y₀ ++ List.ofFn r₀) = true).card +
          (Finset.univ.filter fun r₀ : BitString P₀ =>
            V (x, List.ofFn y₀ ++ List.ofFn r₀) = false).card = 2 ^ P₀ := by
        simpa only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (BitString P₀)))
          (p := fun r₀ => V (x, List.ofFn y₀ ++ List.ofFn r₀) = true)
      have hgoodQ : (7 : ℚ) * (2 : ℚ) ^ P₀ ≤
          8 * ((Finset.univ.filter fun r₀ : BitString P₀ =>
            V (x, List.ofFn y₀ ++ List.ofFn r₀) = true).card : ℚ) := by
        exact_mod_cast (by omega : 7 * 2 ^ P₀ ≤ 8 * _)
      rw [hP_eq, le_div_iff₀ (by positivity), hsat_of_y _ hy₀_len, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, pow_add (2 : ℚ) P₀ pad]
      have := mul_le_mul_of_nonneg_right hgoodQ (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ pad)
      linarith
    · intro hxnot y hy
      let y₀ : Fin Q → Bool := fun i => y[i.val]'(by rw [hy]; exact i.isLt)
      have hy₀_eq : List.ofFn y₀ = y :=
        List.ext_getElem (by simp [hy, Q]) fun i _ _ => by simp [y₀]
      have herr : 8 * (Finset.univ.filter fun r₀ : BitString P₀ =>
          V (x, y ++ List.ofFn r₀) = true).card ≤ 2 ^ P₀ := by
        have h := (hMA x).2 hxnot y₀
        simp only [ErrorExponentAt, Polynomial.eval_C, encBits_apply, hy₀_eq, Bool.not_false] at h
        convert h using 2
        exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
      rw [hP_eq, div_le_iff₀ (by positivity), hsat_of_y y hy, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, pow_add (2 : ℚ) P₀ pad]
      have herrQ : 8 * ((Finset.univ.filter fun r₀ : BitString P₀ =>
          V (x, y ++ List.ofFn r₀) = true).card : ℚ) ≤ (2 : ℚ) ^ P₀ := by exact_mod_cast herr
      have := mul_le_mul_of_nonneg_right herrQ (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ pad)
      linarith

/-- Contradicts `expLazyDiagonal 1 ∉ NTIME(2 ^ n)` given a nondeterministic verifier `V` whose
runtime splits into a polynomial prefix plus subexponential `2 ^ Nat.nthRoot (d_p + 2)`
estimation and polynomial post-check. -/
private theorem false_of_expLazyDiagonal_subexp_verifier
    {ℓ_len p_pre : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    {Tℓ Sℓ : List Bool → ℕ} {T S : List Bool × List Bool → ℕ}
    {C_p d_p K_t K_l Cc dc : ℕ}
    (hp_pre : PolynomiallyBounded p_pre)
    (hLO : ComputableInO (fun x : List Bool => ℓ_len x.length) encBits encUnary Tℓ Sℓ)
    (hVO : ComputableInO V (encProd encBits encBits) encBool T S)
    (hlang : {x : List Bool | ∃ w : List Bool, w.length = ℓ_len x.length ∧ V (x, w) = true} =
      expLazyDiagonal 1)
    (hbound : ∀ x w : List Bool, w.length = ℓ_len x.length →
      let A := 2 ^ Nat.nthRoot (d_p + 2) (C_p * (x.length + 1) ^ d_p)
      ∃ pre T_est L_out Tc_val : ℕ,
        x.length + Tℓ x + T (x, w) ≤ pre + T_est + Tc_val ∧
        pre ≤ p_pre x.length ∧
        T_est ≤ K_t * (A + 1) ∧
        L_out + 1 ≤ K_l * (A + 1) ∧
        Tc_val ≤ Cc * (L_out + 1) ^ dc) :
    False := by
  have hev1 : ∀ᶠ n : ℕ in atTop, 2 * p_pre n < 2 ^ n :=
    PolynomiallyBounded.eventually_lt_two_pow (by fun_prop)
  let K_sub : ℕ := K_t + Cc * K_l ^ dc
  have hev2 := Nat.eventually_poly_two_pow_nthRoot_le_two_pow C_p d_p K_sub (max dc 1)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev1.and hev2)
  have hH_in : expLazyDiagonal 1 ∈ NTIME encBits (fun n => 2 ^ n) := by
    rw [← hlang]
    refine setOf_exists_mem_NTIME_of_eventually (ℓ_len := ℓ_len) (M₀ := M₀) (C₀ := 2) hLO hVO
      fun x w hbig hw => ?_
    obtain ⟨hpre_lt, hsub_le⟩ := hM₀ x.length hbig
    obtain ⟨pre, T_est, L_out, Tc_val, hsum, hpre, hT, hL, hTc⟩ := hbound x w hw
    set A := 2 ^ Nat.nthRoot (d_p + 2) (C_p * (x.length + 1) ^ d_p)
    have hT_pow : T_est ≤ K_t * (A + 1) ^ max dc 1 :=
      hT.trans (Nat.mul_le_mul_left K_t (Nat.le_self_pow (by omega) (A + 1)))
    have hTc_pow : Tc_val ≤ Cc * K_l ^ dc * (A + 1) ^ max dc 1 := by
      have hpow : (L_out + 1) ^ dc ≤ K_l ^ dc * (A + 1) ^ max dc 1 :=
        ((Nat.pow_le_pow_left hL dc).trans_eq (mul_pow _ _ _)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos A) (le_max_left dc 1)))
      exact hTc.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cc hpow)
    have hsub_tot : T_est + Tc_val ≤ 2 ^ x.length :=
      (show T_est + Tc_val ≤ K_sub * (A + 1) ^ max dc 1 by
        dsimp only [K_sub]; rw [Nat.add_mul]; omega).trans hsub_le
    omega
  exact expLazyDiagonal_notMem_NTIME 1 (by simpa only [one_mul] using hH_in)

/-- **PCP-free IKW-regime subexponential white-box `CAPP` implies `NEXP ⊄ P/poly`**
([ImpagliazzoKabanetsWigderson2002]): `±(1 / 6)`-error white-box `CAPP` in time and space
`O(2 ^ Nat.nthRoot r_exp n)` for all `d_s` and `r_exp ≥ 1` implies `NEXP ⊄ P/poly`. -/
theorem exists_mem_NEXP_notMem_PPoly_of_forall_subexp_CAPP
    (hCAPP : HasForallSubexpDeMorganCAPP) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  classical
  by_contra hAll; push Not at hAll
  obtain ⟨q_ma, p_ma, C_ma, C_v, C_p, d_p, C_q, d_q, hC_code, hCp, hCq_bd, hC_sz_d, hC_gap⟩ :=
    exists_amplified_MA_env (fun L hL => mem_PPolyOn_encBits_iff.mpr (hAll L hL))
  obtain ⟨d_s, hd_s⟩ := exists_pow_of_poly_at_ge_one
    (f := fun n => C_v * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ C_v + C_v) (by fun_prop)
  obtain ⟨est, T_est, C_est, hestO, hest_spec⟩ := hCAPP d_s (d_p + 2) (by omega)
  let mkCirc (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    let u := delimit p.1 ++ p.2
    ⟨p_ma.eval (undelimit u).length + (undelimit u).length + 1, C_ma u⟩
  have hmk_pt : ComputableInPolyTime mkCirc (encProd encBits encBits) (Boolean.encCircuit 1) := by
    have hu : ComputableInPolyTime (fun p : List Bool × List Bool => delimit p.1 ++ p.2)
        (encProd encBits encBits) encBits := ComputableInPolyTime.of_eq fun _ => rfl
    exact ((show ComputableInPolyTime (fun p : List Bool × List Bool =>
        p_ma.eval (undelimit (delimit p.1 ++ p.2)).length +
          (undelimit (delimit p.1 ++ p.2)).length + 1) (encProd encBits encBits) encUnary by
        polytime).prod (hC_code.comp hu)).of_enc_eq fun p => by rw [Boolean.encCircuit_apply]; rfl
  obtain ⟨Tℓ, Sℓ, hTℓ, _, hLO⟩ := (show ComputableInPolyTime
    (fun x : List Bool => q_ma.eval x.length) encBits encUnary by polytime).exists_computableInO
  obtain ⟨Tm, Sm, hTm, _, hmkO⟩ := hmk_pt.exists_computableInO
  obtain ⟨Tc, Sc, hTc, _, hcmpO⟩ := (show ComputableInPolyTime
    (fun r : ℚ => decide ((1 : ℚ) / 2 ≤ r)) encRat encBool by polytime).exists_computableInO
  obtain ⟨C_len, hC_len⟩ := hestO.length_le
  have hsz_ok (x y : List Bool) (hy : y.length = q_ma.eval x.length) :
      (mkCirc (x, y)).2.size ≤ ((mkCirc (x, y)).1 + 1) ^ d_s :=
    (hC_sz_d x y hy.le).trans
      (hd_s x.length _ (by simp only [mkCirc, undelimit_delimit_append]; omega))
  have hlang : {x : List Bool | ∃ y : List Bool, y.length = q_ma.eval x.length ∧
      decide ((1 : ℚ) / 2 ≤ est (mkCirc (x, y))) = true} = expLazyDiagonal 1 := by
    ext x
    change (∃ y : List Bool, y.length = q_ma.eval x.length ∧
      decide ((1 : ℚ) / 2 ≤ est (mkCirc (x, y))) = true) ↔ x ∈ expLazyDiagonal 1
    simp only [decide_eq_true_eq]
    have herr_at (y : List Bool) (hy : y.length = q_ma.eval x.length) :
        |est (mkCirc (x, y)) - ((mkCirc (x, y)).2.satCount Boolean.interpretation : ℚ) /
          (2 : ℚ) ^ (p_ma.eval x.length + x.length + 1)| ≤ 1 / 6 := by
      have h := (hest_spec (mkCirc (x, y)) (hsz_ok x y hy)).1
      have hq_eq : (mkCirc (x, y)).1 = p_ma.eval x.length + x.length + 1 := by
        simp only [mkCirc, undelimit_delimit_append]
      rw [← hq_eq]
      exact h
    refine ⟨fun ⟨y, hy, hge⟩ => ?_, fun hxH => ?_⟩
    · by_contra hxnot
      have := (hC_gap x).2 hxnot y hy; have := (abs_le.mp (herr_at y hy)).2; linarith
    · obtain ⟨y, hy, hgap⟩ := (hC_gap x).1 hxH
      have := (abs_le.mp (herr_at y hy)).1; exact ⟨y, hy, by linarith⟩
  obtain ⟨Cℓ, dℓ, hCℓ⟩ := hTℓ.exists_le
  obtain ⟨Cm, dm, hCm⟩ := hTm.exists_le
  obtain ⟨Cc, dc, hCc⟩ := hTc.exists_le
  let p_pre (n : ℕ) : ℕ :=
    n + Cℓ * (n + 1) ^ dℓ + Cm * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ dm + 4
  exact false_of_expLazyDiagonal_subexp_verifier (ℓ_len := fun n => q_ma.eval n) (p_pre := p_pre)
    (by dsimp only [p_pre]; fun_prop)
    hLO (hcmpO.comp (hestO.comp hmkO)) hlang (C_p := C_p) (d_p := d_p) (K_t := C_est)
    (K_l := C_len * (2 * C_est + 2) + 2) (Cc := Cc) (dc := dc) fun x y hy => by
    have hT' : T_est (mkCirc (x, y)) ≤
        C_est * (2 ^ Nat.nthRoot (d_p + 2) (C_p * (x.length + 1) ^ d_p) + 1) := by
      have hT := (hest_spec (mkCirc (x, y)) (hsz_ok x y hy)).2
      have hq_le : (mkCirc (x, y)).1 ≤ C_p * (x.length + 1) ^ d_p := by
        simpa only [mkCirc, undelimit_delimit_append] using hCp x.length
      have hnr : 2 ^ Nat.nthRoot (d_p + 2) (mkCirc (x, y)).1 ≤
          2 ^ Nat.nthRoot (d_p + 2) (C_p * (x.length + 1) ^ d_p) :=
        Nat.pow_le_pow_right two_pos ((Nat.le_nthRoot_iff (by omega)).mpr
          ((Nat.pow_nthRoot_le (Or.inl (by omega))).trans hq_le))
      nlinarith only [hT, hnr]
    refine ⟨x.length + Tℓ x + Tm (x, y), T_est (mkCirc (x, y)),
      (encRat (est (mkCirc (x, y)))).length, Tc (est (mkCirc (x, y))), by
        dsimp only [Function.comp_apply]
        omega, ?_, hT', ?_, hCc _⟩
    · have h1 : Tℓ x ≤ Cℓ * (x.length + 1) ^ dℓ := by simpa only [encBits_apply] using hCℓ x
      have h2 : Tm (x, y) ≤ Cm * (2 * x.length + 1 + C_q * (x.length + 1) ^ d_q + 1) ^ dm :=
        (hCm (x, y)).trans (Nat.mul_le_mul_left Cm (Nat.pow_le_pow_left (by
          have : (encProd encBits encBits (x, y)).length = 2 * x.length + 1 + y.length := by enc_len
          have := hCq_bd x.length
          omega) dm))
      dsimp only [p_pre]
      omega
    · have hl := hC_len (mkCirc (x, y))
      have hA1 : 1 ≤ 2 ^ Nat.nthRoot (d_p + 2) (C_p * (x.length + 1) ^ d_p) := Nat.one_le_two_pow
      nlinarith only [hl, hT', hA1]

/-- **PCP-free IKW-regime subexponential `NCᵏ`-`CAPP` implies `NEXP ⊄ NCᵏ`** (`k ≥ 1`;
[ImpagliazzoKabanetsWigderson2002]; [Williams2014], Lemma 3.1): `±(1 / 6)`-error white-box
`NCᵏ`-`CAPP` in time and space `O(2 ^ Nat.nthRoot r_exp n)` for all `d_s`, `c_d`, and `r_exp ≥ 1`
implies `NEXP ⊄ NC k`. -/
theorem exists_mem_NEXP_notMem_NC_of_forall_subexp_NC_CAPP {k : ℕ} (hk : 1 ≤ k)
    (hCAPP : HasForallSubexpNCCAPP k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ NC k := by
  classical
  by_contra hAll
  push Not at hAll
  have hEval_NC : circuitEvalLanguage ∈ NC k :=
    hAll circuitEvalLanguage (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P)))
  obtain ⟨q_ma, p_ma, C_ma, C_v, C_p, d_p, C_q, d_q, hC_code, hCp, hCq_bd, hC_sz_d, hC_gap⟩ :=
    exists_amplified_MA_env
      (fun L hL => mem_PPolyOn_encBits_iff.mpr (NC_subset_PPoly k (hAll L hL)))
  let P_bd (n : ℕ) : ℕ := C_p * (n + 1) ^ d_p
  let S_B (n : ℕ) : ℕ := C_v * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ C_v + C_v
  obtain ⟨sE_bd, dE_bd, L_E, d_s, c_d, hsE_pb, hLE_pb, hsE_x_pt, hdE_x_pt, hLE_x_pt, hd_s,
      hdep_comb, hEnv_eval⟩ :=
    exists_ncWireEvalEnv hk hEval_NC P_bd S_B (by dsimp only [P_bd]; fun_prop)
      (by dsimp only [S_B]; fun_prop) (by polytime [P_bd]) (by polytime [S_B])
  obtain ⟨est, T_est, C_est, hestO, hest_spec⟩ := hCAPP d_s c_d (d_p + 2) (by omega)
  let pairU (p : List Bool × List Bool) : List Bool :=
    delimit p.1 ++ p.2.take (q_ma.eval p.1.length)
  let q_u (p : List Bool × List Bool) : ℕ :=
    p_ma.eval (undelimit (pairU p)).length + (undelimit (pairU p)).length + 1
  let B_fn (p : List Bool × List Bool) : Circuit Boolean.signature (q_u p) 1 := C_ma (pairU p)
  let badCirc (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    ⟨q_u p, verifyCircuitBM (B_fn p) (sE_bd p.1.length) (dE_bd p.1.length)
      (p.2.drop (q_ma.eval p.1.length))⟩
  let outCirc (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    ⟨q_u p, outputCircuitBM (B_fn p) (sE_bd p.1.length) (dE_bd p.1.length)
      (p.2.drop (q_ma.eval p.1.length))⟩
  let pairCheck (r : ℚ × ℚ) : Bool := decide (r.1 ≤ (1 : ℚ) / 6) && decide ((2 : ℚ) / 3 ≤ r.2)
  have hbad_out_pt : ComputableInPolyTime (fun p : List Bool × List Bool => (badCirc p, outCirc p))
      (encProd encBits encBits) (encProd (Boolean.encCircuit 1) (Boolean.encCircuit 1)) := by
    have hu_p : ComputableInPolyTime pairU (encProd encBits encBits) encBits :=
      (show ComputableInPolyTime (fun p : List Bool × List Bool =>
        (p.1, p.2.take (q_ma.eval p.1.length))) (encProd encBits encBits)
        (encProd encBits encBits) by polytime).of_enc_eq fun _ => rfl
    have hqu_pt : ComputableInPolyTime q_u (encProd encBits encBits) encUnary := by polytime [q_u]
    have harg : ComputableInPolyTime (fun p : List Bool × List Bool =>
        (p, p.2.drop (q_ma.eval p.1.length))) (encProd encBits encBits)
        (encProd (encProd encBits encBits) encBits) := by polytime
    exact ((computableInPolyTime_verifyCircuitBM B_fn (sE := fun p => sE_bd p.1.length)
      (dE := fun p => dE_bd p.1.length) hqu_pt (hC_code.comp hu_p) (by polytime)
      (by polytime)).comp harg).prod
      ((computableInPolyTime_outputCircuitBM B_fn (sE := fun p => sE_bd p.1.length)
        (dE := fun p => dE_bd p.1.length) hqu_pt (hC_code.comp hu_p) (by polytime)
        (by polytime)).comp harg)
  have hB_sz (x w : List Bool) : (B_fn (x, w)).size ≤ S_B x.length :=
    hC_sz_d x (w.take (q_ma.eval x.length)) (List.length_take_le _ _)
  have hqu_eq (x w : List Bool) : q_u (x, w) = p_ma.eval x.length + x.length + 1 := by
    simp only [q_u, pairU, undelimit_delimit_append]
  have hsz_dep (x w : List Bool) (C : Σ n, Circuit Boolean.signature n 1) (h1 : C.1 = q_u (x, w))
      (hsz : C.2.size ≤ sE_bd x.length + 8 * S_B x.length + 2)
      (hdep : C.2.depth ≤ dE_bd x.length + Nat.clog 2 (B_fn (x, w)).size + 5) :
      C.2.size ≤ (C.1 + 1) ^ d_s ∧ C.2.depth ≤ c_d * (Nat.log 2 C.1 + 1) ^ k :=
    ⟨(by omega : C.2.size ≤ 2 * sE_bd x.length + 8 * S_B x.length + 2).trans
        (hd_s x.length C.1 (by rw [h1, hqu_eq]; omega)),
      hdep.trans (hdep_comb x.length C.1 _ (by rw [h1, hqu_eq]; omega) (hB_sz x w))⟩
  have hbad_sz (x w : List Bool) :
      (badCirc (x, w)).2.size ≤ sE_bd x.length + 8 * S_B x.length + 2 :=
    (size_verifyCircuitBM_le _ _ _ _).trans
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (hB_sz x w)) _) (by decide))
  have hout_sz (x w : List Bool) :
      (outCirc (x, w)).2.size ≤ sE_bd x.length + 8 * S_B x.length + 2 :=
    (size_outputCircuitBM_le _ _ _ _).trans (Nat.add_le_add (Nat.le_add_right _ _) (by decide))
  have hbad_ok (x w : List Bool) := hsz_dep x w (badCirc (x, w)) rfl (hbad_sz x w)
    ((depth_verifyCircuitBM_le _ _ _ _).trans (Nat.add_le_add_left (by decide) _))
  have hout_ok (x w : List Bool) := hsz_dep x w (outCirc (x, w)) rfl (hout_sz x w)
    ((depth_outputCircuitBM_le _ _ _ _).trans (Nat.add_le_add (Nat.le_add_right _ _) (by decide)))
  obtain ⟨Tℓ, Sℓ, hTℓ, _, hLO⟩ := ((show ComputableInPolyTime (fun t : ℕ × ℕ => t.1 + (2 * t.2 + 1))
    (encProd encUnary encUnary) encUnary by polytime).comp
    ((by polytime : ComputableInPolyTime (fun x : List Bool => q_ma.eval x.length)
      encBits encUnary).prod hLE_x_pt)).exists_computableInO
  obtain ⟨Tm, Sm, hTm, _, hmkO⟩ := hbad_out_pt.exists_computableInO
  obtain ⟨Tc, Sc, hTc, _, hchkO⟩ := (show ComputableInPolyTime pairCheck
    (encProd encRat encRat) encBool by polytime [pairCheck]).exists_computableInO
  obtain ⟨C_len, hC_len⟩ := hestO.length_le
  have hpairEst :=
    (hestO.comp (ComputableInO.fst (Boolean.encCircuit 1) (Boolean.encCircuit 1))).prod
      (hestO.comp (ComputableInO.snd (Boolean.encCircuit 1) (Boolean.encCircuit 1)))
  have hlang : {x : List Bool | ∃ w : List Bool,
      w.length = q_ma.eval x.length + (2 * L_E x.length + 1) ∧
      pairCheck (est (badCirc (x, w)), est (outCirc (x, w))) = true} = expLazyDiagonal 1 := by
    ext x
    change (∃ w : List Bool, w.length = q_ma.eval x.length + (2 * L_E x.length + 1) ∧
      pairCheck (est (badCirc (x, w)), est (outCirc (x, w))) = true) ↔ x ∈ expLazyDiagonal 1
    simp only [pairCheck, Bool.and_eq_true, decide_eq_true_eq]
    have herrQ (w : List Bool) (C : Σ n, Circuit Boolean.signature n 1) (h1 : C.1 = q_u (x, w))
        (hok : C.2.size ≤ (C.1 + 1) ^ d_s ∧ C.2.depth ≤ c_d * (Nat.log 2 C.1 + 1) ^ k) :
        |est C - (C.2.satCount Boolean.interpretation : ℚ) /
          (2 : ℚ) ^ (p_ma.eval x.length + x.length + 1)| ≤ 1 / 6 := by
      have h := (hest_spec C hok.1 hok.2).1
      rwa [congrArg ((2 : ℚ) ^ ·) (h1.trans (hqu_eq x w))] at h
    refine ⟨fun ⟨w, hw, hbad_le, hout_ge⟩ => ?_, fun hxH => ?_⟩
    · by_contra hxnot
      have hgap := (hC_gap x).2 hxnot _ (show (w.take (q_ma.eval x.length)).length =
        q_ma.eval x.length by simp [hw])
      have hunion : ((outCirc (x, w)).2.satCount Boolean.interpretation : ℚ) /
            (2 : ℚ) ^ (p_ma.eval x.length + x.length + 1) ≤
          ((C_ma (pairU (x, w))).satCount Boolean.interpretation : ℚ) /
            (2 : ℚ) ^ (p_ma.eval x.length + x.length + 1) +
          ((badCirc (x, w)).2.satCount Boolean.interpretation : ℚ) /
            (2 : ℚ) ^ (p_ma.eval x.length + x.length + 1) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast satCount_outputCircuitBM_le_add_verifyCircuitBM _ _ _ _)
          (by positivity)
      have := (abs_le.mp (herrQ w _ rfl (hbad_ok x w))).1
      have := (abs_le.mp (herrQ w _ rfl (hout_ok x w))).2
      linarith
    · obtain ⟨y, hy_len, hgap⟩ := (hC_gap x).1 hxH
      let B := C_ma (delimit x ++ y)
      obtain ⟨E, hE_eval, hE_sz', hE_dep', hE_len'⟩ :=
        hEnv_eval x.length _ B (by simpa only [P_bd, undelimit_delimit_append] using hCp x.length)
          (hC_sz_d x y hy_len.le)
      let uE := delimit (Boolean.encCode E.code)
      have huE_len : uE.length ≤ 2 * L_E x.length + 1 := (length_delimit _).trans_le (by omega)
      set w := y ++ uE ++ List.replicate (2 * L_E x.length + 1 - uE.length) false
      have hpair_eq : pairU (x, w) = delimit x ++ y := by
        simp only [pairU, w, List.append_assoc, ← hy_len, List.take_left]
      have hdrop_w : w.drop (q_ma.eval x.length) =
          uE ++ List.replicate (2 * L_E x.length + 1 - uE.length) false := by
        simp only [w, List.append_assoc, ← hy_len, List.drop_left]
      have hBO : (badCirc (x, w)).2.satCount Boolean.interpretation = 0 ∧
          (outCirc (x, w)).2.satCount Boolean.interpretation =
            B.satCount Boolean.interpretation := by
        dsimp only [badCirc, outCirc, B_fn, q_u]
        generalize hu : pairU (x, w) = u
        rw [hpair_eq] at hu
        subst hu
        rw [hdrop_w]
        exact ⟨satCount_verifyCircuitBM_eq_zero_of_decode B
            (decodeWireEvalBM_frame_append E hE_sz' hE_dep' _) hE_eval,
          satCount_outputCircuitBM_eq_of_decode B
            (decodeWireEvalBM_frame_append E hE_sz' hE_dep' _) hE_eval⟩
      have hB := herrQ w _ rfl (hbad_ok x w)
      rw [hBO.1, Nat.cast_zero, zero_div, sub_zero] at hB
      have hO := herrQ w _ rfl (hout_ok x w)
      rw [hBO.2] at hO
      refine ⟨w, ?_, (abs_le.mp hB).2, ?_⟩
      · simp only [w, List.length_append, hy_len, List.length_replicate]
        omega
      · have := (abs_le.mp hO).1
        linarith
  obtain ⟨Cℓ, dℓ, hCℓ⟩ := hTℓ.exists_le
  obtain ⟨Cm, dm, hCm⟩ := hTm.exists_le
  obtain ⟨Cc, dc, hCc⟩ := hTc.exists_le
  obtain ⟨CLc, hCLc_pb, hCLc⟩ := Boolean.exists_polynomiallyBounded_length_encCircuit 1
    (q := P_bd) (g := fun n => sE_bd n + 8 * S_B n + 2)
    (by dsimp only [P_bd]; fun_prop) (by dsimp only [S_B]; fun_prop)
  let ℓ_of (n : ℕ) : ℕ := C_q * (n + 1) ^ d_q + (2 * L_E n + 1)
  let p_pre (n : ℕ) : ℕ :=
    n + Cℓ * (n + 1) ^ dℓ + Cm * (2 * n + 1 + ℓ_of n + 1) ^ dm + 6 * (CLc n + 1) + 8
  exact false_of_expLazyDiagonal_subexp_verifier
    (ℓ_len := fun n => q_ma.eval n + (2 * L_E n + 1)) (p_pre := p_pre)
    (by dsimp only [p_pre, ℓ_of]; fun_prop) hLO (hchkO.comp (hpairEst.comp hmkO)) hlang
    (C_p := C_p) (d_p := d_p) (K_t := 2 * C_est) (K_l := 6 * C_len * (2 * C_est + 2) + 8)
    (Cc := Cc) (dc := dc) fun x w hw => by
    set pairLen := (encProd (Boolean.encCircuit 1) (Boolean.encCircuit 1)
      (badCirc (x, w), outCirc (x, w))).length
    have hT_bd (C : Σ n, Circuit Boolean.signature n 1) (h1 : C.1 = q_u (x, w))
        (hok : C.2.size ≤ (C.1 + 1) ^ d_s ∧ C.2.depth ≤ c_d * (Nat.log 2 C.1 + 1) ^ k) :
        T_est C ≤ C_est * 2 ^ Nat.nthRoot (d_p + 2) (C_p * (x.length + 1) ^ d_p) + C_est :=
      (hest_spec C hok.1 hok.2).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C_est
        (Nat.pow_le_pow_right two_pos ((Nat.le_nthRoot_iff (by omega)).mpr
          ((Nat.pow_nthRoot_le (Or.inl (by omega))).trans
            (h1 ▸ (hqu_eq x w ▸ hCp x.length)))))) C_est)
    have hTB := hT_bd _ rfl (hbad_ok x w)
    have hTO := hT_bd _ rfl (hout_ok x w)
    refine ⟨x.length + Tℓ x + Tm (x, w) + 2 * pairLen,
      T_est (badCirc (x, w)) + T_est (outCirc (x, w)),
      (encProd encRat encRat (est (badCirc (x, w)), est (outCirc (x, w)))).length,
      Tc (est (badCirc (x, w)), est (outCirc (x, w))), ?_, ?_, by nlinarith only [hTB, hTO], ?_,
      hCc _⟩
    · dsimp only [Function.comp_apply]
      omega
    · have h1 : Tℓ x ≤ Cℓ * (x.length + 1) ^ dℓ := by simpa only [encBits_apply] using hCℓ x
      have h2 : Tm (x, w) ≤ Cm * (2 * x.length + 1 + ℓ_of x.length + 1) ^ dm :=
        (hCm (x, w)).trans (Nat.mul_le_mul_left Cm (Nat.pow_le_pow_left (by
          have hlen : (encProd encBits encBits (x, w)).length = 2 * x.length + 1 + w.length := by
            enc_len
          have := hCq_bd x.length
          dsimp only [ℓ_of]
          omega) dm))
      have hbad_len := hCLc x.length (badCirc (x, w))
        (by simpa only [badCirc, P_bd, hqu_eq] using hCp x.length) (hbad_sz x w)
      have hout_len := hCLc x.length (outCirc (x, w))
        (by simpa only [outCirc, P_bd, hqu_eq] using hCp x.length) (hout_sz x w)
      have : pairLen = 2 * (Boolean.encCircuit 1 (badCirc (x, w))).length + 1 +
          (Boolean.encCircuit 1 (outCirc (x, w))).length := length_encProd _ _ _
      dsimp only [p_pre]
      omega
    · rw [length_encProd]
      nlinarith only [hC_len (badCirc (x, w)), hC_len (outCirc (x, w)), hTB, hTO,
        (Nat.one_le_two_pow : 1 ≤ 2 ^ Nat.nthRoot (d_p + 2) (C_p * (x.length + 1) ^ d_p))]

/-- **PCP-free IKW-regime subexponential `NCᵏ`-`CAPP` for all `k ≥ 1` implies
`NEXP ⊄ ⋃ k, NC k`**. -/
theorem exists_mem_NEXP_notMem_iUnion_NC_of_forall_subexp_NC_CAPP
    (hCAPP : ∀ k : ℕ, 1 ≤ k → HasForallSubexpNCCAPP k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ ⋃ k, NC k := by
  by_contra hAll; push Not at hAll
  obtain ⟨k₁, hk₁, hEval_NC⟩ := exists_eval_NC_of_NEXP_subset_iUnion_NC hAll
  obtain ⟨cE, sE_raw, hsE_poly, hU⟩ := hEval_NC
  obtain ⟨CE, dE, hsE_le⟩ := polynomiallyBounded_iff_le.mp hsE_poly
  have hNEXP_NC : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ NC k₁ := by
    intro L hL
    obtain ⟨kL, hkL⟩ := Set.mem_iUnion.mp (hAll L hL)
    obtain ⟨Cfam, p, hp, hCfam⟩ := mem_PPoly_iff_exists_circuits.mp (NC_subset_PPoly kL hkL)
    let N_bd (n : ℕ) : ℕ := n + 124 * (p n + 1) * (n + p n + 2)
    have hN_pb : PolynomiallyBounded N_bd := by dsimp only [N_bd]; fun_prop
    obtain ⟨eN, heN⟩ := log_poly_le_mul_log hN_pb
    refine ⟨cE * eN ^ k₁ + 1, fun n => CE * (N_bd n + 1) ^ dE + 2, by fun_prop, fun n => ?_⟩
    obtain ⟨hCs, hCc⟩ := hCfam n
    let pref := evalPrefix (Cfam n)
    have hpref : pref.length + n ≤ N_bd n := by
      have hlog : Nat.log 2 (n + (Cfam n).size + 1) + 1 ≤ n + p n + 2 :=
        Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
      have h2 := (length_evalPrefix_le (Cfam n)).trans (Nat.mul_le_mul_left _ hlog)
      have h3 : 124 * ((Cfam n).size + 1) * (n + p n + 2) ≤ 124 * (p n + 1) * (n + p n + 2) := by
        gcongr
      dsimp only [N_bd, pref]; omega
    obtain ⟨U, hUc, hUd, hUs⟩ := hU (pref.length + n)
    refine ⟨Boolean.prefixCircuit pref U, fun x => ?_, ?_, ?_⟩
    · funext o
      rw [Subsingleton.elim o 0, Bool.eq_iff_iff, eval_prefixCircuit_slice pref hUc x,
        mem_circuitEvalLanguage_evalPrefix, Circuit.computes_single_iff.mp hCc]; rfl
    · exact ((depth_prefixCircuit_le pref U).trans (Nat.add_le_add_right hUd 1)).trans
        (polylog_mul_add_one_le (k := k₁) (cE := cE)
          ((Nat.add_le_add_right (Nat.log_mono_right hpref) 1).trans (heN n)))
    · rw [Boolean.size_prefixCircuit]
      have := (hUs.trans (hsE_le _)).trans
        (Nat.mul_le_mul_left CE (Nat.pow_le_pow_left (Nat.add_le_add_right hpref 1) dE))
      dsimp only; omega
  obtain ⟨L, hL, hnot⟩ := exists_mem_NEXP_notMem_NC_of_forall_subexp_NC_CAPP hk₁ (hCAPP k₁ hk₁)
  exact hnot (hNEXP_NC L hL)

end SubexpCAPPBridges

end Cslib.Complexity.AlgorithmsToLowerBounds
