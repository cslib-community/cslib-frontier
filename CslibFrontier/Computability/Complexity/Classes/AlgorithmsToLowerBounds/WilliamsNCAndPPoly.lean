/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.DeMorganVerify
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier.Encoding
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.SubexpBounds
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Oracle.WitnessBit
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.CircuitFact31
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Williams Exact-SAT and IKW Subexponential-CAPP Lower-Bound Bridges for `P/poly` and `NCᵏ`

This module formalizes two PCP-free algorithm-to-lower-bound bridges on canonical
`Turing.MultiTapeTM` (`ComputableInO`) and non-uniform De Morgan circuit (`PPoly`, `NC k`) models:

1. **Exact-`CircuitSAT` regime (`2 ^ n / n ^ ω(1)`)** ([Williams2010], Theorem 1.1 & Lemma 3.2;
   [Williams2014], Theorem 1.2 & Section 5; [Zak1983]):
   - Combining Žák's fine exponential hierarchy (`fineExpLazyDiagonal`), Williams's Fact 3.1
     quasilinear succinct 3-CNF decoder (`CookLevin.Quasilinear.exists_circuitSuccinctReduction`),
     and the IKW Easy-Witness Lemma (`EasyWitness.easyWitness_of_NEXP_subset_PPoly`) shows that
     `2 ^ n / n ^ ω(1)` deterministic `MultiTapeTM` `CircuitSAT` on polynomial-size De Morgan
     circuits implies **`E^NP ⊄ P/poly`**, **`NEXP ⊄ P/poly`**, and
     **`NTIME(2^{n^{1/t}}) ⊄ P/poly`** (`t ≥ 1`).
   - For fixed `k ≥ 1`, combining `verifyAndOutputCertBM` (`DeMorganVerify.lean`) with universal
     wire-evaluator simulation (`exists_wireEvaluatorBM_of_evalCircuits`) proves that fast
     `NCᵏ`-`CircuitSAT` implies superpolynomial witness-circuit hardness under
     `circuitEvalLanguage ∈ NC k`, **`E^NP ⊄ NC k`**, **`NEXP ⊄ NC k`**,
     **`NTIME(2^{n^{1/t}}) ⊄ NC k`**, and **`NEXP ⊄ ⋃ k, NC k`** across all `k ≥ 1`.
   - Companion (`exists_poly_NC_witness_of_NEXP_subset_NC`): `NEXP ⊆ NC k` yields polynomial-size,
     depth-`O((log n)^k)` witness circuits.
2. **IKW subexponential white-box `CAPP` regime (`∀ r ≥ 1`, `O(2 ^ Nat.nthRoot r m)`)**
   ([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Lemma 3.1):
   - Without PCPs, deterministic `MultiTapeTM` `±(1/6)`-error white-box `CAPP` in time and space
     `O(2 ^ Nat.nthRoot r m)` for all `r ≥ 1` on polynomial-size De Morgan (resp. `NC k`, `k ≥ 1`)
     circuits implies **`NEXP ⊄ P/poly`** (resp. **`NEXP ⊄ NC k`**, and **`NEXP ⊄ ⋃ k, NC k`**).
   - Under `NEXP ⊆ P/poly` (resp. `NC k`), `NEXP_eq_MA_of_NEXP_subset_PPoly` places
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
* `Cslib.Complexity.AlgorithmsToLowerBounds.hasSuperpolySavingsNCSAT_of_subexp_rpow`:
  subexponential-savings `2 ^ (n - c₀ * n ^ δ)` `NC k`-SAT deciders satisfy
  `HasSuperpolySavingsNCSAT k`.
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

private theorem nthRoot_mono {r a b : ℕ} (hr : r ≠ 0) (hab : a ≤ b) :
    Nat.nthRoot r a ≤ Nat.nthRoot r b :=
  (Nat.le_nthRoot_iff hr).mpr ((Nat.pow_nthRoot_le (Or.inl hr)).trans hab)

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

/-- Subexponential-savings (`2 ^ (n - c₀ * n ^ δ)`) `NCᵏ`-`CircuitSAT` deciders on circuits of
encoding length `≤ 2 ^ (n ^ ε)` satisfy `HasSuperpolySavingsNCSAT k`. -/
theorem hasSuperpolySavingsNCSAT_of_subexp_rpow {k : ℕ}
    (hsub : ∀ K : ℕ, ∃ (ε δ c₀ : ℝ), 0 < ε ∧ 0 < δ ∧ 0 < c₀ ∧
      ∃ (sat : (Σ n, Circuit Boolean.signature n 1) → Bool)
        (T S : (Σ n, Circuit Boolean.signature n 1) → ℕ) (M_sat : ℕ),
        ComputableInO sat (Boolean.encCircuit 1) encBool T S ∧
        (∀ c, c.2.depth ≤ K * (Nat.log 2 c.1 + 1) ^ k →
          ((Boolean.encCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (sat c = true ↔ c ∈ CircuitSAT)) ∧
        (∀ c, c.2.depth ≤ K * (Nat.log 2 c.1 + 1) ^ k →
          ((Boolean.encCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (T c : ℝ) ≤ M_sat * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M_sat)) :
    HasSuperpolySavingsNCSAT k := by
  classical
  intro d_s c_d
  obtain ⟨ε, δ, c₀, hε, hδ, hc₀, sat, T, S, M_sat, hO, hspec, htime⟩ := hsub c_d
  have henc_le (c : Σ n, Circuit Boolean.signature n 1) (hsz : c.2.size ≤ (c.1 + 1) ^ d_s) :
      (Boolean.encCircuit 1 c).length ≤
        2 * c.1 + 1 + ((c.1 + 1) ^ d_s + 2) * (48 + 22 * (c.1 + (c.1 + 1) ^ d_s + 1)) := by
    have := length_encCode_boolean_le c.2
    have h2 :
        (Boolean.encCircuit 1 c).length = 2 * c.1 + 1 + (Boolean.encCode c.2.code).length := by
      rw [Boolean.encCircuit_apply, length_encProd, encUnary_apply, List.length_replicate]
    have := Nat.mul_le_mul (by omega : c.2.size + 1 + 1 ≤ (c.1 + 1) ^ d_s + 2)
      (by gcongr : 48 + 22 * (c.1 + c.2.size + 1) ≤ 48 + 22 * (c.1 + (c.1 + 1) ^ d_s + 1))
    omega
  obtain ⟨C_e, d_e, hCe⟩ := polynomiallyBounded_iff_le.mp (show PolynomiallyBounded (fun n =>
    2 * n + 1 + ((n + 1) ^ d_s + 2) * (48 + 22 * (n + (n + 1) ^ d_s + 1))) by fun_prop)
  have hev_enc : ∀ᶠ n : ℕ in atTop,
      ((C_e * (n + 1) ^ d_e : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
    filter_upwards [Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 1 1 1
      (K := (C_e.size + d_e + 1 : ℝ)) (by positivity) hε] with n hln
    have hnat : C_e * (n + 1) ^ d_e ≤ 2 ^ (C_e.size + d_e * (Nat.log 2 (n + 1) + 1)) := by
      rw [pow_add]
      refine Nat.mul_le_mul (Nat.lt_size_self C_e).le ?_
      exact (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two (n + 1)).le d_e).trans_eq
        (by rw [← pow_mul, mul_comm])
    have hcast : ((C_e * (n + 1) ^ d_e : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (((C_e.size + d_e * (Nat.log 2 (n + 1) + 1) : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]; exact_mod_cast hnat
    refine hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    rw [pow_one] at hln; push_cast at hln ⊢
    have h1 : (1 : ℝ) ≤ (Nat.log 2 (n + 1) : ℝ) + 1 := by
      linarith [(Nat.cast_nonneg (Nat.log 2 (n + 1)) : (0 : ℝ) ≤ _)]
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg C_e.size)
    ring_nf at hln this ⊢; linarith
  obtain ⟨M_enc, hM_enc⟩ := eventually_atTop.mp hev_enc
  let encFin : List (List Bool) :=
    ((List.range (C_e * (M_enc + 1) ^ d_e + 1)).flatMap BitString.enumList).filter fun u =>
      decide (∃ c : Σ n, Circuit Boolean.signature n 1,
        c.1 < M_enc ∧ c.2.size ≤ (c.1 + 1) ^ d_s ∧
        c.2.depth ≤ c_d * (Nat.log 2 c.1 + 1) ^ k ∧
        c ∈ CircuitSAT ∧ Boolean.encCircuit 1 c = u)
  let sat' (c : Σ n, Circuit Boolean.signature n 1) : Bool :=
    if c.1 < M_enc then decide (Boolean.encCircuit 1 c ∈ encFin) else sat c
  have hlt_pt : ComputableInPolyTime (fun c : Σ n, Circuit Boolean.signature n 1 =>
      decide (c.1 < M_enc)) (Boolean.encCircuit 1) encBool :=
    ComputableInPolyTime.unary_lt'
      ((Circuit.computableInPolyTime_arity_code (σ := Boolean.signature) Boolean.encOp 1).fst')
      (ComputableInPolyTime.const M_enc)
  have hfin_pt : ComputableInPolyTime (fun c : Σ n, Circuit Boolean.signature n 1 =>
      decide (Boolean.encCircuit 1 c ∈ encFin)) (Boolean.encCircuit 1) encBool :=
    ComputableInPolyTime.decide_mem (ComputableInPolyTime.const encFin)
      (ComputableInPolyTime.of_eq (encOut := encBits) fun _ => rfl)
  obtain ⟨Tlt, Slt, hTlt, _, hltO⟩ := hlt_pt.exists_computableInO
  obtain ⟨Tf, Sf, _, _, hfO⟩ := hfin_pt.exists_computableInO
  obtain ⟨Clt, dlt, hClt⟩ := hTlt.exists_le
  have hO' : ComputableInO sat' (Boolean.encCircuit 1) encBool
      (fun c => (Boolean.encCircuit 1 c).length + Tlt c + if c.1 < M_enc then Tf c else T c)
      (fun c => (Boolean.encCircuit 1 c).length + Slt c + if c.1 < M_enc then Sf c else S c) :=
    ((hltO.ite hfO hO).of_enc_eq (g := sat') fun c =>
      congrArg encBool (by simp only [sat', decide_eq_true_eq])).mono_le
      (fun _ => by simp only [decide_eq_true_eq]; omega)
      (fun _ => by simp only [decide_eq_true_eq]; omega)
  refine ⟨sat', _, _, hO', fun c hsz hd => ?_, fun a => ?_⟩
  · by_cases hlt : c.1 < M_enc
    · simp only [sat', hlt, ↓reduceIte, encFin, decide_eq_true_eq, List.mem_filter,
        List.mem_flatMap, List.mem_range, BitString.mem_enumList]
      refine ⟨fun ⟨_, _, _, _, _, hsat, heq⟩ => (Boolean.encCircuit 1).injective heq ▸ hsat,
        fun hsat => ?_⟩
      have hlen_c := ((henc_le c hsz).trans (hCe c.1)).trans
        (Nat.mul_le_mul_left C_e (Nat.pow_le_pow_left (Nat.add_le_add_right hlt.le 1) d_e))
      exact ⟨⟨(Boolean.encCircuit 1 c).length, by omega, rfl⟩, c, hlt, hsz, hd, hsat, rfl⟩
    · simp only [sat', hlt, ↓reduceIte]
      exact hspec c hd (le_trans (by exact_mod_cast (henc_le c hsz).trans (hCe c.1))
        (hM_enc c.1 (Nat.le_of_not_lt hlt)))
  · let polyPre (n : ℕ) : ℕ :=
      C_e * (n + 1) ^ d_e + Clt * (C_e * (n + 1) ^ d_e + 1) ^ dlt + M_sat + 2
    have hev_pre := PolynomiallyBounded.eventually_lt_two_pow
      (f := fun n => 2 * polyPre n * (n + 1) ^ a + (n + 1) ^ a) (by dsimp only [polyPre]; fun_prop)
    have hev_sav := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 1 1 1
      (K := ((a + (2 * (M_sat + 1)).size + 2 : ℕ) : ℝ) / c₀) (by positivity) hδ
    obtain ⟨M_a, hM_a⟩ := eventually_atTop.mp (hev_pre.and hev_sav)
    refine ⟨max M_enc M_a, fun c hMc hsz hd => ?_⟩
    have hc_enc : M_enc ≤ c.1 := (le_max_left _ _).trans hMc
    simp only [Nat.not_lt.mpr hc_enc, ↓reduceIte]
    obtain ⟨hpre_lt, hsav_le⟩ := hM_a c.1 ((le_max_right _ _).trans hMc)
    have henc_n : (Boolean.encCircuit 1 c).length ≤ C_e * (c.1 + 1) ^ d_e :=
      (henc_le c hsz).trans (hCe c.1)
    have hTlt_n : Tlt c ≤ Clt * (C_e * (c.1 + 1) ^ d_e + 1) ^ dlt :=
      (hClt c).trans (Nat.mul_le_mul_left Clt (Nat.pow_le_pow_left (by omega) dlt))
    have hTc_r := htime c hd (le_trans (by exact_mod_cast henc_n) (hM_enc c.1 hc_enc))
    have hmul_sav : ((a + (2 * (M_sat + 1)).size + 2 : ℕ) : ℝ) *
        ((Nat.log 2 (c.1 + 1) : ℝ) + 1) ≤ c₀ * (c.1 : ℝ) ^ δ := by
      rw [pow_one] at hsav_le
      have h := mul_le_mul_of_nonneg_left hsav_le hc₀.le
      rw [← mul_assoc, mul_div_cancel₀ _ hc₀.ne'] at h
      simpa only [Nat.cast_one] using h
    have hpow_a : (2 * (M_sat + 1)) * (c.1 + 1) ^ a ≤
        2 ^ ((2 * (M_sat + 1)).size + a * (Nat.log 2 (c.1 + 1) + 1)) := by
      rw [pow_add]
      refine Nat.mul_le_mul (Nat.lt_size_self _).le ?_
      exact (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two (c.1 + 1)).le a).trans_eq
        (by rw [← pow_mul, mul_comm])
    have hexp_le : (((2 * (M_sat + 1)).size + a * (Nat.log 2 (c.1 + 1) + 1) : ℕ) : ℝ) ≤
        c₀ * (c.1 : ℝ) ^ δ := by
      push_cast at hmul_sav ⊢
      have h1 : (1 : ℝ) ≤ (Nat.log 2 (c.1 + 1) : ℝ) + 1 := by
        linarith [(Nat.cast_nonneg (Nat.log 2 (c.1 + 1)) : (0 : ℝ) ≤ _)]
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (2 * (M_sat + 1)).size)
      ring_nf at hmul_sav this ⊢; linarith
    have hTc_half : 2 * (M_sat : ℝ) * ((c.1 : ℝ) + 1) ^ a *
        (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) ≤ (2 : ℝ) ^ (c.1 : ℝ) := by
      have h1 : ((2 * (M_sat + 1) * (c.1 + 1) ^ a : ℕ) : ℝ) ≤ (2 : ℝ) ^ (c₀ * (c.1 : ℝ) ^ δ) :=
        le_trans (by rw [Real.rpow_natCast]; exact_mod_cast hpow_a)
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
      have h2 : 2 * (M_sat : ℝ) * ((c.1 : ℝ) + 1) ^ a ≤ (2 : ℝ) ^ (c₀ * (c.1 : ℝ) ^ δ) := by
        push_cast at h1
        exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans h1
      exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq
        (by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_sub_cancel])
    refine (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos c.1))).mpr ?_
    suffices hR : ((((Boolean.encCircuit 1 c).length + Tlt c + T c) * (c.1 + 1) ^ a : ℕ) : ℝ) ≤
        ((2 ^ c.1 : ℕ) : ℝ) from mod_cast hR
    push_cast
    have hpre_nat : 2 * (((Boolean.encCircuit 1 c).length + Tlt c + M_sat) * (c.1 + 1) ^ a) ≤
        2 ^ c.1 := by
      have : (Boolean.encCircuit 1 c).length + Tlt c + M_sat ≤ polyPre c.1 := by
        dsimp only [polyPre]; omega
      rw [← Nat.mul_assoc]
      have hmul := Nat.mul_le_mul_right ((c.1 + 1) ^ a) (Nat.mul_le_mul_left 2 this)
      omega
    have hpre_r : 2 * (((Boolean.encCircuit 1 c).length + Tlt c + M_sat : ℝ) *
        ((c.1 : ℝ) + 1) ^ a) ≤ (2 : ℝ) ^ c.1 := by exact_mod_cast hpre_nat
    have hTc_mul := mul_le_mul_of_nonneg_right hTc_r (show (0 : ℝ) ≤ ((c.1 : ℝ) + 1) ^ a by
      positivity)
    rw [Real.rpow_natCast] at hTc_half
    ring_nf at hpre_r hTc_mul hTc_half ⊢
    linarith

private theorem log_poly_le_mul_log {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    ∃ e : ℕ, ∀ n, Nat.log 2 (s n) + 1 ≤ e * (Nat.log 2 n + 1) := by
  obtain ⟨e, he⟩ :=
    PolynomiallyBounded.exists_clog_le_mul_log (hs.add (PolynomiallyBounded.const 1))
  refine ⟨e + 1, fun n => ?_⟩
  have := (Nat.log_mono_right (Nat.le_add_right (s n) 1)).trans (Nat.log_le_clog 2 _)
  have := he n
  rw [Nat.add_mul, one_mul]; omega

private theorem poly_eval_polynomiallyBounded (s : Polynomial ℕ) :
    PolynomiallyBounded (fun n => s.eval n) := by
  refine polynomiallyBounded_iff_le.mpr ⟨s.sum fun _ a => a, s.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum]
  refine (Finset.sum_le_sum fun e he => Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (Nat.le_succ n) e).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp e he)))).trans_eq
    (by rw [← Finset.sum_mul, Polynomial.sum])

theorem exists_pow_of_poly_at_ge_one {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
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
  have h1 := Circuit.depth_comp_le C (substituteCircuit (prefixInputs pref n))
  have h2 := depth_substituteCircuit_le (prefixInputs pref n)
  change (C.comp (substituteCircuit (prefixInputs pref n))).depth ≤ _
  omega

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

/-! ### 2. `NCᵏ` Easy-Witness Lemma -/

private theorem ofBits_eq_lsbValue (w : List Bool) : ofBits w = Cslib.BitString.lsbValue w := by
  rw [← List.reverse_reverse w, ofBits_reverse, ← Cslib.BitString.lsbValue_eq_binaryValue_reverse,
    List.reverse_reverse]

private theorem ofBits_ofFn_eq_equivFin {n : ℕ} (x : BitString n) :
    ofBits (List.ofFn x) = (Cslib.BitString.equivFin n x : ℕ) := by
  rw [ofBits_eq_lsbValue, Cslib.BitString.lsbValue_ofFn]

/-- Easy-witness lemma specialized to arbitrary polynomial-time De Morgan succinct 3-CNF decoders
`(q, r, D)` with `q x ≤ r x + 2`, derived from `EasyWitness.easyWitness_of_NEXP_subset_PPoly`. -/
private theorem exists_poly_witness_of_NEXP_subset_PPolyOn
    (h : NEXP encBits ⊆ PPolyOn encBits)
    {A : Set (List Bool)} {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1)))
    (hq_pt : ComputableInPolyTime q encBits encUnary)
    (hr_pt : ComputableInPolyTime r encBits encUnary)
    (hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode)
    (hqr : ∀ x, q x ≤ r x + 2)
    (hA_sat : ∀ x, x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) :
    ∃ s : Polynomial ℕ, ∀ x ∈ A,
      ∃ f : BitString (r x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true ∧
        complexity Boolean.interpretation (single f) ≤ s.eval x.length := by
  let clauseOK (x T : List Bool) (ci : ℕ) : Bool :=
    let out := evalCircuitOutputs (D x).code (Cslib.BitString.lowBits (q x) ci)
    ([0, 1, 2] : List ℕ).any fun j =>
      let addr := (List.range (r x)).map fun i => out.getD (j * (r x + 1) + i) false
      let sign := out.getD (j * (r x + 1) + r x) false
      T.getD (ofBits addr) false == sign
  let verify (p : List Bool × List Bool) : Bool :=
    (List.range (4 * p.2.length)).all fun ci =>
      !decide (ci < 2 ^ q p.1) || clauseOK p.1 p.2 ci
  have hclauseOK_pt :
      ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ => clauseOK u.1.1 u.1.2 u.2)
        (encProd (encProd encBits encBits) encUnary) encBool := by
    open ComputableInPolyTime in
    let encU := encProd (encProd encBits encBits) encUnary
    have hx : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ => u.1.1) encU encBits :=
      (fst _ _).fst'
    have hT : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ => u.1.2) encU encBits :=
      (fst _ _).snd'
    have hci_bin : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ => u.2) encU encNat :=
      unary_to_binary.comp (snd _ _)
    have hlow : ComputableInPolyTime
        (fun u : (List Bool × List Bool) × ℕ => Cslib.BitString.lowBits (q u.1.1) u.2)
        encU encBits :=
      bitsLow (hq_pt.comp hx) hci_bin
    have hout : ComputableInPolyTime
        (fun u : (List Bool × List Bool) × ℕ =>
          evalCircuitOutputs (D u.1.1).code (Cslib.BitString.lowBits (q u.1.1) u.2))
        encU encBits :=
      computableInPolyTime_evalCircuitOutputs (hD_pt.comp hx) hlow
    have hlit (j : ℕ) : ComputableInPolyTime
        (fun u : (List Bool × List Bool) × ℕ =>
          let out := evalCircuitOutputs (D u.1.1).code (Cslib.BitString.lowBits (q u.1.1) u.2)
          let addr := (List.range (r u.1.1)).map fun i => out.getD (j * (r u.1.1 + 1) + i) false
          let sign := out.getD (j * (r u.1.1 + 1) + r u.1.1) false
          u.1.2.getD (ofBits addr) false == sign)
        encU encBool := by
      have hr_u : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ => r u.1.1)
          encU encUnary := hr_pt.comp hx
      have hidx_pt : ComputableInPolyTime
          (fun v : ((List Bool × List Bool) × ℕ) × ℕ => j * (r v.1.1.1 + 1) + v.2)
          (encProd encU encUnary) encNat :=
        unary_to_binary.comp (unary_add'
          (unary_mul' (const j) (unary_add' (hr_u.comp (fst _ _)) (const 1))) (snd _ _))
      have hget_bit : ComputableInPolyTime
          (fun v : ((List Bool × List Bool) × ℕ) × ℕ =>
            (evalCircuitOutputs (D v.1.1.1).code (Cslib.BitString.lowBits (q v.1.1.1) v.1.2)).getD
              (j * (r v.1.1.1 + 1) + v.2) false)
          (encProd encU encUnary) encBool :=
        listGetD_binary (encA := encBool) (encL := encBits) false (hout.comp (fst _ _)) hidx_pt
      have haddr : ComputableInPolyTime
          (fun u : (List Bool × List Bool) × ℕ =>
            ofBits ((List.range (r u.1.1)).map fun i =>
              (evalCircuitOutputs (D u.1.1).code (Cslib.BitString.lowBits (q u.1.1) u.2)).getD
                (j * (r u.1.1 + 1) + i) false))
          encU encNat :=
        bitsToNat.comp (listToBits.comp (mapWithInput (range.comp hr_u) hget_bit))
      have hsign_idx : ComputableInPolyTime
          (fun u : (List Bool × List Bool) × ℕ => j * (r u.1.1 + 1) + r u.1.1)
          encU encNat :=
        unary_to_binary.comp (unary_add' (unary_mul' (const j) (unary_add' hr_u (const 1))) hr_u)
      have hsign : ComputableInPolyTime
          (fun u : (List Bool × List Bool) × ℕ =>
            (evalCircuitOutputs (D u.1.1).code (Cslib.BitString.lowBits (q u.1.1) u.2)).getD
              (j * (r u.1.1 + 1) + r u.1.1) false)
          encU encBool :=
        listGetD_binary (encA := encBool) (encL := encBits) false hout hsign_idx
      have hval : ComputableInPolyTime
          (fun u : (List Bool × List Bool) × ℕ =>
            u.1.2.getD (ofBits ((List.range (r u.1.1)).map fun i =>
              (evalCircuitOutputs (D u.1.1).code (Cslib.BitString.lowBits (q u.1.1) u.2)).getD
                (j * (r u.1.1 + 1) + i) false)) false)
          encU encBool :=
        listGetD_binary (encA := encBool) (encL := encBits) false hT haddr
      exact decide_eq' hval hsign
    exact (bool_or' (hlit 0) (bool_or' (hlit 1) (hlit 2))).of_enc_eq fun u =>
      congrArg encBool (by simp only [clauseOK, List.any_cons, List.any_nil, Bool.or_false])
  have hverify_pt : ComputableInPolyTime verify (encProd encBits encBits) encBool := by
    open ComputableInPolyTime in
    let encP := encProd encBits encBits
    have hlt : ComputableInPolyTime
        (fun u : (List Bool × List Bool) × ℕ => decide (u.2 < 2 ^ q u.1.1))
        (encProd encP encUnary) encBool :=
      unary_lt_two_pow' (hq_pt.comp (fst encP encUnary).fst') (snd encP encUnary)
    have hnot : ComputableInPolyTime
        (fun u : (List Bool × List Bool) × ℕ => !decide (u.2 < 2 ^ q u.1.1))
        (encProd encP encUnary) encBool :=
      (hlt.ite (const false) (const true)).of_enc_eq fun u =>
        congrArg encBool (by cases decide (u.2 < 2 ^ q u.1.1) <;> rfl)
    have hbody := bool_or' hnot hclauseOK_pt
    have hrange :
        ComputableInPolyTime (fun p : List Bool × List Bool => List.range (4 * p.2.length))
          encP (encList encUnary) :=
      range.comp (unary_mul' (const 4) (length_bits.comp (snd encBits encBits)))
    exact (allWithInput hrange hbody).of_enc_eq fun _ => rfl
  have hlen_pt : ComputableInPolyTime (fun x : List Bool => 2 ^ r x) encBits encNat :=
    ComputableInPolyTime.binary_two_pow.comp hr_pt
  obtain ⟨dV, _, hdV⟩ := hverify_pt.exists_degree
  obtain ⟨Cr, dr, hCr⟩ := hr_pt.polyBounded.exists_le
  let V : EasyWitness.ExactLengthVerifier :=
    ⟨fun x => 2 ^ r x, verify, fun p => ((encProd encBits encBits p).length + 1) ^ dV,
      fun p => ((encProd encBits encBits p).length + 1) ^ dV, hlen_pt, hdV.inO⟩
  have hV_bd : ∃ B k : ℕ, ∀ x y : List Bool, y.length = V.witnessLen x →
      V.witnessLen x + V.time (x, y) < 2 ^ (B * (x.length + 1) ^ k) := by
    refine ⟨(dV + 2) * (Cr + 4), max dr 1, fun x y hy => ?_⟩
    have hrx : r x ≤ Cr * (x.length + 1) ^ dr := by simpa only [encBits_apply] using hCr x
    have hpow_le : (x.length + 1) ^ dr ≤ (x.length + 1) ^ max dr 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dr 1)
    have h1_le : x.length + 1 ≤ (x.length + 1) ^ max dr 1 :=
      Nat.le_self_pow (by omega) _
    have hrx' : r x + x.length + 3 ≤ (Cr + 4) * (x.length + 1) ^ max dr 1 := by
      have h1 : 1 ≤ (x.length + 1) ^ max dr 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have hy_len : y.length = 2 ^ r x := hy
    have hp : (encProd encBits encBits (x, y)).length + 1 ≤ 2 ^ (r x + x.length + 3) := by
      rw [length_encProd, encBits_apply, encBits_apply, hy_len]
      dsimp only
      have hx2 : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
      have h1 : 2 ^ r x ≤ 2 ^ (r x + x.length) :=
        Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
      have h2 : 2 ^ x.length ≤ 2 ^ (r x + x.length) :=
        Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _)
      have h3 : 2 ^ (r x + x.length + 3) = 8 * 2 ^ (r x + x.length) := by rw [pow_add]; ring
      omega
    have htime : V.time (x, y) ≤ 2 ^ (dV * (r x + x.length + 3)) :=
      (Nat.pow_le_pow_left hp dV).trans_eq (by rw [← pow_mul, mul_comm])
    have hw1 : V.witnessLen x ≤ 2 ^ ((dV + 1) * (r x + x.length + 3)) :=
      Nat.pow_le_pow_right two_pos (by nlinarith)
    have hw2 : V.time (x, y) ≤ 2 ^ ((dV + 1) * (r x + x.length + 3)) :=
      htime.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
    have hsum : V.witnessLen x + V.time (x, y) < 2 ^ ((dV + 1) * (r x + x.length + 3) + 2) := by
      have hpow : 2 ^ ((dV + 1) * (r x + x.length + 3) + 2) =
          4 * 2 ^ ((dV + 1) * (r x + x.length + 3)) := by rw [pow_add]; ring
      have hpos := Nat.two_pow_pos ((dV + 1) * (r x + x.length + 3))
      omega
    refine hsum.trans_le (Nat.pow_le_pow_right two_pos ?_)
    have hmul := Nat.mul_le_mul_left (dV + 2) hrx'
    rw [← Nat.mul_assoc] at hmul
    nlinarith
  have hverify_iff (x T : List Bool) (hT : T.length = 2 ^ r x) :
      verify (x, T) = true ↔
        (SuccinctVerifier.toCNF (D x)).eval
          (fun y => T.getD (Cslib.BitString.equivFin (r x) y : ℕ) false) = true := by
    have hq4 : 2 ^ q x ≤ 4 * T.length := by
      rw [hT]
      have := Nat.pow_le_pow_right two_pos (hqr x)
      rw [pow_add] at this; omega
    have hclause_iff (ci : ℕ) (hci : ci < 2 ^ q x) :
        clauseOK x T ci = true ↔
          (SuccinctVerifier.clause (D x) ((Cslib.BitString.equivFin (q x)).symm ⟨ci, hci⟩)).eval
            (fun y => T.getD (Cslib.BitString.equivFin (r x) y : ℕ) false) = true := by
      set idx := (Cslib.BitString.equivFin (q x)).symm ⟨ci, hci⟩
      have hlow : Cslib.BitString.lowBits (q x) ci = List.ofFn idx :=
        Cslib.BitString.lowBits_eq_ofFn_equivFin_symm (q x) ⟨ci, hci⟩
      have hout : evalCircuitOutputs (D x).code (Cslib.BitString.lowBits (q x) ci) =
          List.ofFn ((D x).eval Boolean.interpretation idx) := by
        rw [hlow, evalCircuitOutputs_code]
      have hlit_eq (j : Fin 3) :
          ofBits ((List.range (r x)).map fun i =>
            (List.ofFn ((D x).eval Boolean.interpretation idx)).getD
              (j.val * (r x + 1) + i) false) =
          (Cslib.BitString.equivFin (r x) fun i =>
            (D x).eval Boolean.interpretation idx (SuccinctVerifier.addressWire (r x) j i) : ℕ) ∧
          (List.ofFn ((D x).eval Boolean.interpretation idx)).getD (j.val * (r x + 1) + r x) false =
            (D x).eval Boolean.interpretation idx (SuccinctVerifier.signWire (r x) j) := by
        constructor
        · rw [← ofBits_ofFn_eq_equivFin]
          congr 1
          refine List.ext_getElem (by simp only [List.length_map, List.length_range,
            List.length_ofFn]) fun i hi₁ _ => ?_
          have hi : i < r x := by simpa only [List.length_map, List.length_range] using hi₁
          have hlt : j.val * (r x + 1) + i < 3 * (r x + 1) := by have := j.isLt; nlinarith
          simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
            List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, List.getElem_ofFn,
            SuccinctVerifier.addressWire]
        · have hlt : j.val * (r x + 1) + r x < 3 * (r x + 1) := by have := j.isLt; nlinarith
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
            Option.getD_some, SuccinctVerifier.signWire]
      rw [SuccinctVerifier.eval_clause_eq_true_iff]
      simp only [clauseOK, hout, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two]
      have h0 := hlit_eq 0
      have h1 := hlit_eq 1
      have h2 := hlit_eq 2
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
      rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
    rw [SuccinctVerifier.eval_toCNF_eq_true_iff]
    simp only [verify, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    constructor
    · intro hall idx
      have hlt : (Cslib.BitString.equivFin (q x) idx : ℕ) < 2 ^ q x :=
        (Cslib.BitString.equivFin (q x) idx).isLt
      have h1 := (hall _ (lt_of_lt_of_le hlt hq4)).resolve_left (by omega)
      have h2 := (hclause_iff _ hlt).mp h1
      simpa only [Fin.eta, Equiv.symm_apply_apply] using h2
    · intro hall ci hci4
      by_cases hci : ci < 2 ^ q x
      · exact Or.inr ((hclause_iff ci hci).mpr (hall _))
      · exact Or.inl (Nat.le_of_not_lt hci)
  obtain ⟨c, hc⟩ := EasyWitness.easyWitness_of_NEXP_subset_PPoly
    (fun L hL => mem_PPolyOn_encBits_iff.mp (h hL)) V hV_bd
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ c, fun x hxA => ?_⟩
  obtain ⟨a, ha⟩ := (hA_sat x).mp hxA
  let y₀ : List Bool := List.ofFn (MCSP.truthTable (r x) a)
  have hy₀_len : y₀.length = V.witnessLen x := List.length_ofFn
  have hy₀_get (u : BitString (r x)) :
      y₀.getD (Cslib.BitString.equivFin (r x) u : ℕ) false = a u := by
    have hlt := (Cslib.BitString.equivFin (r x) u).isLt
    simp only [y₀, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
      Option.getD_some, MCSP.truthTable_apply, Fin.eta, Equiv.symm_apply_apply]
  have hy₀_ver : V.verify (x, y₀) = true :=
    (hverify_iff x y₀ hy₀_len).mpr (by simpa only [hy₀_get] using ha)
  obtain ⟨f₀, hf₀_comp, hf₀_ver⟩ := hc x y₀ hy₀_len hy₀_ver
  have hclog : Nat.clog 2 (V.witnessLen x) = r x := Nat.clog_pow 2 (r x) one_lt_two
  generalize hm : Nat.clog 2 (V.witnessLen x) = m at f₀ hf₀_comp hf₀_ver hclog
  subst hclog
  have htake : (List.ofFn (MCSP.truthTable (r x) f₀)).take (V.witnessLen x) =
      List.ofFn (MCSP.truthTable (r x) f₀) :=
    List.take_of_length_le (by simp only [List.length_ofFn, V]; exact le_rfl)
  rw [htake] at hf₀_ver
  have hf_get (u : BitString (r x)) :
      (List.ofFn (MCSP.truthTable (r x) f₀)).getD (Cslib.BitString.equivFin (r x) u : ℕ) false =
        f₀ u := by
    have hlt := (Cslib.BitString.equivFin (r x) u).isLt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
      Option.getD_some, MCSP.truthTable_apply, Fin.eta, Equiv.symm_apply_apply]
  have hf_sat : (SuccinctVerifier.toCNF (D x)).eval f₀ = true := by
    have h1 := (hverify_iff x (List.ofFn (MCSP.truthTable (r x) f₀)) List.length_ofFn).mp hf₀_ver
    simpa only [hf_get] using h1
  refine ⟨f₀, hf_sat, ?_⟩
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one] using hf₀_comp

/-- **IKW Easy-Witness Lemma with `NCᵏ` witness circuits**
([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Lemma 5.1): under `NEXP ⊆ NC k`, every
polynomial-time uniform De Morgan succinct 3-CNF decoder `(q, r, D)` with `q x ≤ r x + 2`
deciding `A` admits polynomial-size, depth-`O((log (|x| + 2)) ^ k)` witness circuits on `A`. -/
theorem exists_poly_NC_witness_of_NEXP_subset_NC {k : ℕ}
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ NC k)
    {A : Set (List Bool)} {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1)))
    (hq_pt : ComputableInPolyTime q encBits encUnary)
    (hr_pt : ComputableInPolyTime r encBits encUnary)
    (hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode)
    (hqr : ∀ x, q x ≤ r x + 2)
    (hA_sat : ∀ x, x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) :
    ∃ (c : ℕ) (s : Polynomial ℕ), ∀ x ∈ A, ∃ W : Circuit Boolean.signature (r x) 1,
      (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) = true ∧
      W.size ≤ s.eval x.length ∧
      W.depth ≤ c * (Nat.log 2 (x.length + 2) + 1) ^ k + c := by
  have hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits := fun L hL =>
    mem_PPolyOn_encBits_iff.mpr (NC_subset_PPoly k (h L hL))
  obtain ⟨s₀, hs₀⟩ :=
    exists_poly_witness_of_NEXP_subset_PPolyOn hNEXP_PPoly D hq_pt hr_pt hD_pt hqr hA_sat
  obtain ⟨cE, sE_raw, hsE_poly, hU⟩ :=
    h circuitEvalLanguage (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P)))
  obtain ⟨CE, dE, hsE_le⟩ := polynomiallyBounded_iff_le.mp hsE_poly
  obtain ⟨Cr, dr, hCr⟩ := hr_pt.polyBounded.exists_le
  obtain ⟨Cs, ds, hCs⟩ := polynomiallyBounded_iff_le.mp (poly_eval_polynomiallyBounded s₀)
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
      rw [Nat.mul_assoc, ← Nat.mul_pow]; exact Nat.mul_le_mul_left cE (Nat.pow_le_pow_left hlog1 k)
    dsimp only [W] at hd1 ⊢; rw [Nat.add_mul, one_mul]; omega

/-! ### 3. Polynomial padding transfers for `P/poly` and `NCᵏ` -/

section PaddingTransfers

private theorem ofFn_frame_pad_bm (n P : ℕ) (x : BitString n) :
    let ρ : Fin (2 * n + 1 + P) → Fin n ⊕ Bool := fun j =>
      if hj : j.val < 2 * n then
        if j.val % 2 = 0 then .inr true else .inl ⟨j.val / 2, by omega⟩
      else .inr false
    List.ofFn (substitute ρ x) = delimit (List.ofFn x) ++ List.replicate P false := by
  have hLen_ofFn : (delimit (List.ofFn x)).length = 2 * n + 1 := by
    rw [length_delimit, List.length_ofFn]
  intro ρ
  refine List.ext_getElem (by
    simp only [List.length_ofFn, List.length_append, hLen_ofFn, List.length_replicate])
    fun j hj₁ _ => ?_
  simp only [List.getElem_ofFn, substitute, ρ]
  by_cases hj : j < 2 * n + 1
  · rw [List.getElem_append_left (by omega), getElem_delimit _ j (by omega)]
    by_cases h2 : j < 2 * n
    · have h2' : j < 2 * (List.ofFn x).length := by simpa only [List.length_ofFn] using h2
      simp only [h2, h2', ↓reduceDIte]
      split_ifs with hev <;> simp only [Sum.elim_inr, id_eq, Sum.elim_inl, List.getElem_ofFn]
    · have h2' : ¬ j < 2 * (List.ofFn x).length := by simpa only [List.length_ofFn] using h2
      simp only [h2, h2', ↓reduceDIte, Sum.elim_inr, id_eq]
  · have h2 : ¬ j < 2 * n := by omega
    simp only [h2, ↓reduceDIte, Sum.elim_inr, id_eq]
    rw [List.getElem_append_right (by omega), List.getElem_replicate]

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
  have hnr_self (m : ℕ) : Nat.nthRoot t m ≤ m :=
    (Nat.le_self_pow ht0 _).trans (Nat.pow_nthRoot_le (n := t) (a := m) (Or.inl ht0))
  have hrh_pt : ComputableInPolyTime r_half encBits encUnary := by
    have hlen : ComputableInPolyTime (fun y : List Bool => y.length) encBits encUnary := by
      fun_prop
    have hbin := ComputableInPolyTime.binary_nthRoot'
      (ComputableInPolyTime.const (encIn := encBits) t)
      (ComputableInPolyTime.unary_to_binary.comp hlen)
    exact (ComputableInPolyTime.unary_div_const 2).comp
      (ComputableInPolyTime.binary_to_unary_bounded hbin hlen fun y => hnr_self y.length)
  obtain ⟨Tr, Sr, hTr, _, hrhO⟩ := hrh_pt.exists_computableInO
  obtain ⟨Cr, dr, hTr_le⟩ := hTr.exists_le
  have hℓO := ComputableInO.unary_two_pow.comp hrhO
  let V_pad (p : List Bool × List Bool) : Bool := V (undelimit p.1, p.2)
  have hVpadO : ComputableInO V_pad (encProd encBits encBits) encBool
      (fun p => 3 * (encProd encBits encBits p).length)
      (fun p => 3 * (encProd encBits encBits p).length) := by
    have harg := (ComputableInO.undelimit' (ComputableInO.fst encBits encBits)).prod
      (ComputableInO.snd encBits encBits)
    refine (hVO.comp harg).mono_le (fun p => ?_) (fun p => ?_) <;>
      (simp only [encProd_apply, encBits_apply, List.length_append, length_delimit]
       have := length_undelimit_le p.1; omega)
  have hpoly_ev : ∀ᶠ m : ℕ in atTop,
      m + Cr * (m + 1) ^ dr + 3 * (2 * m + 1) ≤ 2 ^ Nat.nthRoot t m := by
    have hpb : PolynomiallyBounded (fun m => m + Cr * (m + 1) ^ dr + 3 * (2 * m + 1)) := by
      fun_prop
    obtain ⟨Cp, dp, hCp⟩ := polynomiallyBounded_iff_le.mp hpb
    have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 1 1 1
      (K := (Cp.size + dp + 2 : ℝ)) (by positivity) (by positivity : (0 : ℝ) < (t : ℝ)⁻¹)
    filter_upwards [hlog] with m hlm
    have hnat : Cp * (m + 1) ^ dp ≤ 2 ^ (Cp.size + dp * (Nat.log 2 (m + 1) + 1)) := by
      rw [pow_add]
      refine Nat.mul_le_mul (Nat.lt_size_self Cp).le ?_
      exact (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two (m + 1)).le dp).trans_eq
        (by rw [← pow_mul, mul_comm])
    refine (hCp m).trans (hnat.trans (Nat.pow_le_pow_right two_pos ?_))
    have hreal : ((Cp.size + dp * (Nat.log 2 (m + 1) + 1) : ℕ) : ℝ) + 1 ≤
        (m : ℝ) ^ ((t : ℝ)⁻¹) := by
      push_cast at hlm ⊢
      set L : ℝ := (Nat.log 2 (m + 1) : ℝ)
      have hlog_nn : 0 ≤ L := Nat.cast_nonneg _
      have hmul_nn : 0 ≤ (Cp.size : ℝ) * L := by positivity
      exact le_trans (by ring_nf; linarith) hlm
    have hlt := Real.rpow_lt_natCast_nthRoot_add_one t m ht0
    exact (Nat.cast_lt.mp (by linarith :
      ((Cp.size + dp * (Nat.log 2 (m + 1) + 1) : ℕ) : ℝ) < _)).le
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hpoly_ev
  let B₀ : ℕ := M₀ + Cr * (M₀ + 1) ^ dr + 3 * (2 * M₀ + 1)
  let L_pad : Language Bool := {y | ∃ w : List Bool, w.length = ℓ y ∧ V_pad (y, w) = true}
  have hLpad_mem : (L_pad : Set (List Bool)) ∈
      NTIME encBits (fun m => 2 ^ Nat.nthRoot t m) := by
    refine setOf_exists_mem_NTIME (C := B₀ + 6) hℓO hVpadO fun y w hw => ?_
    simp only [encBits_apply, encProd_apply, List.length_append, length_delimit, hw]
    have h2r : 2 * r_half y ≤ Nat.nthRoot t y.length := Nat.mul_div_le _ 2
    have hpow_r : (r_half y + 1) * 2 ^ r_half y ≤ 2 ^ Nat.nthRoot t y.length :=
      ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (r_half y).lt_two_pow_self)).trans_eq
        (by rw [← pow_add, two_mul])).trans (Nat.pow_le_pow_right two_pos h2r)
    have hℓ_le : ℓ y ≤ 2 ^ Nat.nthRoot t y.length :=
      Nat.pow_le_pow_right two_pos (Nat.div_le_self _ 2)
    have hTr_y : Tr y ≤ Cr * (y.length + 1) ^ dr := hTr_le y
    have hpoly_y : y.length + Cr * (y.length + 1) ^ dr + 3 * (2 * y.length + 1) ≤
        2 ^ Nat.nthRoot t y.length + B₀ := by
      by_cases hy : M₀ ≤ y.length
      · exact (hM₀ y.length hy).trans (Nat.le_add_right _ _)
      · have hle : y.length ≤ M₀ := Nat.le_of_lt (Nat.lt_of_not_ge hy)
        have hpow_m : (y.length + 1) ^ dr ≤ (M₀ + 1) ^ dr :=
          Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) dr
        have hB : y.length + Cr * (y.length + 1) ^ dr + 3 * (2 * y.length + 1) ≤ B₀ := by
          dsimp only [B₀]; have := Nat.mul_le_mul_left Cr hpow_m; omega
        exact hB.trans (Nat.le_add_left _ _)
    have hB2 : B₀ ≤ B₀ * 2 ^ Nat.nthRoot t y.length :=
      Nat.le_mul_of_pos_right B₀ (Nat.two_pow_pos _)
    conv_rhs => rw [Nat.add_mul]
    omega
  let C₀ : ℕ := (2 * c + 1).size
  let P (n : ℕ) : ℕ := (2 * (n ^ k + C₀ + 1)) ^ t
  refine ⟨L_pad, P, hLpad_mem, by dsimp only [P]; fun_prop, fun x => ?_⟩
  set y := delimit x ++ List.replicate (P x.length) false
  have hy_len : y.length = 2 * x.length + 1 + P x.length := by
    simp only [y, List.length_append, length_delimit, List.length_replicate]
  have hnr_ge : 2 * (x.length ^ k + C₀ + 1) ≤ Nat.nthRoot t y.length := by
    rw [Nat.le_nthRoot_iff ht0, hy_len]; dsimp only [P]; omega
  have hrh_ge : x.length ^ k + C₀ + 1 ≤ r_half y := by dsimp only [r_half]; omega
  have hL_ge : c * 2 ^ x.length ^ k + c ≤ ℓ y := by
    have h2 : c * 2 ^ x.length ^ k + c ≤ (2 * c + 1) * 2 ^ x.length ^ k := by
      refine (Nat.add_le_add_left (Nat.le_mul_of_pos_right c (Nat.two_pow_pos (x.length ^ k)))
        (c * 2 ^ x.length ^ k)).trans ?_
      rw [Nat.add_mul, one_mul, Nat.mul_assoc, two_mul]; exact Nat.le_add_right _ _
    have h3 : (2 * c + 1) * 2 ^ x.length ^ k ≤ 2 ^ (C₀ + x.length ^ k) :=
      (Nat.mul_le_mul_right _ (Nat.lt_size_self (2 * c + 1)).le).trans_eq (pow_add 2 _ _).symm
    exact (h2.trans h3).trans (Nat.pow_le_pow_right two_pos (by dsimp only [C₀]; omega))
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
  let ρ : Fin (M n) → Fin n ⊕ Bool := fun j =>
    if hj : j.val < 2 * n then
      if j.val % 2 = 0 then .inr true else .inl ⟨j.val / 2, by omega⟩
    else .inr false
  have hslice : L.slice n = fun x => L_pad.slice (M n) (substitute ρ x) := by
    funext x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff,
      ofFn_frame_pad_bm n (P n) x]
    simpa only [List.length_ofFn] using hiff (List.ofFn x)
  rw [hslice]
  exact (complexity_substitute_le ρ (L_pad.slice (M n))).trans (Nat.add_le_add_right (hCP (M n)) 2)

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
  let ρ : Fin (M n) → Fin n ⊕ Bool := fun j =>
    if hj : j.val < 2 * n then
      if j.val % 2 = 0 then .inr true else .inl ⟨j.val / 2, by omega⟩
    else .inr false
  refine ⟨C.comp (substituteCircuit ρ), fun x => ?_, ?_, ?_⟩
  · funext o
    rw [Subsingleton.elim o 0, Circuit.eval_comp, eval_substituteCircuit,
      Circuit.computes_single_iff.mp hCc, Bool.eq_iff_iff]
    simp only [single_apply, Language.slice_eq_true_iff]
    rw [ofFn_frame_pad_bm n (P n) x]
    simpa only [List.length_ofFn] using (hiff (List.ofFn x)).symm
  · have hd1 := Circuit.depth_comp_le C (substituteCircuit ρ)
    have hd2 := depth_substituteCircuit_le ρ
    have := polylog_mul_add_one_le (k := k) (cE := c) (heM n)
    dsimp only at hCd ⊢; omega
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
  have h := Circuit.depth_comp_le C
    (Circuit.wiring Boolean.signature (Fin.castLE (le_max_left q n)))
  simp only [Circuit.depth_wiring, add_zero] at h
  exact h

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
  open ComputableInPolyTime in
  have hCode : ComputableInPolyTime (fun a => (C a).code) enc (Circuit.encCode Boolean.encOp) :=
    (Circuit.computableInPolyTime_arity_code (σ := Boolean.signature) Boolean.encOp 1).snd'.comp hC
  have hmax : ComputableInPolyTime (fun a => max (q a) (nPad a)) enc encUnary :=
    ((unary_le' hq hnPad).ite hnPad hq).of_enc_eq fun a =>
      congrArg encUnary (by
        simp only [decide_eq_true_eq]
        split_ifs with h
        · exact Nat.max_eq_right h
        · exact Nat.max_eq_left (Nat.le_of_not_ge h))
  have hrange : ComputableInPolyTime
      (fun a => (([] : List (Boolean.Op × List ℕ)), List.range (q a))) enc Boolean.encCode :=
    (const []).prod
      ((unary_to_binary.map.comp (range.comp hq)).of_enc_eq fun _ =>
        congrArg (encList encNat) (by simp only [Function.comp_apply, List.map_id']))
  have hmaxBin := unary_to_binary.comp hmax
  have hcomp := Circuit.computableInPolyTime_compCode hmaxBin hCode hrange
  refine (hmax.prod hcomp).of_enc_eq fun a => ?_
  rw [Boolean.encCircuit_apply]
  congr 1
  refine Prod.ext rfl ?_
  have hw : (Circuit.wiring Boolean.signature (Fin.castLE (le_max_left (q a) (nPad a)))).code =
      ([], List.range (q a)) :=
    (Circuit.code_wiring_eq_map (σ := Boolean.signature)
      (f := Fin.castLE (le_max_left (q a) (nPad a))) (g := id) fun _ => rfl).trans
      (congrArg (Prod.mk []) (List.map_id _))
  simp only [padInputsBM, Circuit.code_comp, hw]
  rfl

private theorem padInputsBM_notMem_CircuitSAT_iff {q n : ℕ} (C : Circuit Boolean.signature q 1) :
    (⟨max q n, padInputsBM C n⟩ ∉ CircuitSAT) ↔ (⟨q, C⟩ ∉ CircuitSAT) := by
  simp only [mem_CircuitSAT, not_exists, padInputsBM, Circuit.eval_comp, Circuit.eval_wiring]
  constructor
  · intro h x
    have hx := h (fun i => if hi : i.val < q then x ⟨i.val, hi⟩ else false)
    have hcomp :
        ((fun i : Fin (max q n) => if hi : i.val < q then x ⟨i.val, hi⟩ else false) ∘
          Fin.castLE (le_max_left q n)) = x := by
      funext i
      simp only [Function.comp_apply, Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]
    rwa [hcomp] at hx
  · intro h x
    exact h (x ∘ Fin.castLE (le_max_left q n))

private def padWireNat (r r' idx : ℕ) : ℕ :=
  let j := idx / (r' + 1)
  let k := idx % (r' + 1)
  if k < r then j * (r + 1) + k
  else if k = r' then j * (r + 1) + r
  else 3 * (r + 1)

private theorem padWireNat_lt {r r' idx : ℕ} (hidx : idx < 3 * (r' + 1)) :
    padWireNat r r' idx < 3 * (r + 1) + 1 := by
  dsimp only [padWireNat]
  have hj : idx / (r' + 1) < 3 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos r')).2 (by omega)
  have hmul : (idx / (r' + 1) + 1) * (r + 1) ≤ 3 * (r + 1) :=
    Nat.mul_le_mul_right (r + 1) hj
  rw [Nat.succ_mul] at hmul
  split_ifs <;> omega

private def padWireMap (r r' : ℕ) : Fin (3 * (r' + 1)) → Fin (3 * (r + 1) + 1) :=
  fun idx => ⟨padWireNat r r' idx.val, padWireNat_lt idx.isLt⟩

private def padWitnessCircuit {q r r' : ℕ} (D : Circuit Boolean.signature q (3 * (r + 1))) :
    Circuit Boolean.signature q (3 * (r' + 1)) :=
  (Circuit.wiring Boolean.signature (padWireMap r r')).comp
    (D.append (Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0))

private theorem size_padWitnessCircuit {q r r' : ℕ}
    (D : Circuit Boolean.signature q (3 * (r + 1))) :
    (padWitnessCircuit (r' := r') D).size = D.size + 1 := by
  simp only [padWitnessCircuit, Circuit.size_comp, Circuit.size_wiring, Circuit.size_append,
    Circuit.size_oneGate]

private theorem eval_padWitnessCircuit_address {q r r' : ℕ}
    (D : Circuit Boolean.signature q (3 * (r + 1))) (x : BitString q)
    (j : Fin 3) (i : Fin r') :
    (padWitnessCircuit (r' := r') D).eval Boolean.interpretation x
      (SuccinctVerifier.addressWire r' j i) =
      if hi : i.val < r then
        D.eval Boolean.interpretation x (SuccinctVerifier.addressWire r j ⟨i.val, hi⟩)
      else false := by
  have hdiv : (j.val * (r' + 1) + i.val) / (r' + 1) = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos r'),
      Nat.div_eq_of_lt (Nat.lt_succ_of_lt i.isLt), zero_add]
  have hmod : (j.val * (r' + 1) + i.val) % (r' + 1) = i.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt i.isLt)]
  simp only [padWitnessCircuit, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Function.comp_apply]
  have hval : (padWireMap r r' (SuccinctVerifier.addressWire r' j i)).val =
      if i.val < r then j.val * (r + 1) + i.val else 3 * (r + 1) := by
    change padWireNat r r' (j.val * (r' + 1) + i.val) = _
    dsimp only [padWireNat]
    rw [hdiv, hmod]
    by_cases hi : i.val < r
    · simp only [hi, ↓reduceIte]
    · have hne : i.val ≠ r' := i.isLt.ne
      simp only [hi, hne, ↓reduceIte]
  by_cases hi : i.val < r
  · simp only [hi, ↓reduceDIte]
    have hmul : (j.val + 1) * (r + 1) ≤ 3 * (r + 1) := Nat.mul_le_mul_right (r + 1) j.isLt
    rw [Nat.succ_mul] at hmul
    have hidx : padWireMap r r' (SuccinctVerifier.addressWire r' j i) =
        Fin.castAdd 1 ⟨j.val * (r + 1) + i.val, by omega⟩ :=
      Fin.ext (by simp only [hval, hi, ↓reduceIte, Fin.val_castAdd])
    rw [hidx, Fin.append_left]
    rfl
  · simp only [hi, ↓reduceDIte]
    have hidx : padWireMap r r' (SuccinctVerifier.addressWire r' j i) =
        Fin.natAdd (3 * (r + 1)) (0 : Fin 1) :=
      Fin.ext (by simp only [hval, hi, ↓reduceIte, Fin.val_natAdd, Fin.val_zero, Nat.add_zero])
    rw [hidx, Fin.append_right]
    rfl

private theorem eval_padWitnessCircuit_sign {q r r' : ℕ} (hr : r ≤ r')
    (D : Circuit Boolean.signature q (3 * (r + 1))) (x : BitString q) (j : Fin 3) :
    (padWitnessCircuit (r' := r') D).eval Boolean.interpretation x
      (SuccinctVerifier.signWire r' j) =
      D.eval Boolean.interpretation x (SuccinctVerifier.signWire r j) := by
  have hdiv : (j.val * (r' + 1) + r') / (r' + 1) = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos r'),
      Nat.div_eq_of_lt (Nat.lt_succ_self r'), zero_add]
  have hmod : (j.val * (r' + 1) + r') % (r' + 1) = r' := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_self r')]
  have hnotlt : ¬ r' < r := Nat.not_lt.2 hr
  simp only [padWitnessCircuit, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Function.comp_apply]
  have hmul : (j.val + 1) * (r + 1) ≤ 3 * (r + 1) := Nat.mul_le_mul_right (r + 1) j.isLt
  rw [Nat.succ_mul] at hmul
  have hidx : padWireMap r r' (SuccinctVerifier.signWire r' j) =
      Fin.castAdd 1 ⟨j.val * (r + 1) + r, by omega⟩ := by
    apply Fin.ext
    change padWireNat r r' (j.val * (r' + 1) + r') = j.val * (r + 1) + r
    dsimp only [padWireNat]
    rw [hdiv, hmod]
    simp only [hnotlt, ↓reduceIte]
  rw [hidx, Fin.append_left]
  rfl

private theorem satisfiable_toCNF_padWitnessCircuit_iff {q r r' : ℕ} (hr : r ≤ r')
    (D : Circuit Boolean.signature q (3 * (r + 1))) :
    (SuccinctVerifier.toCNF (padWitnessCircuit (r' := r') D)).Satisfiable ↔
      (SuccinctVerifier.toCNF D).Satisfiable := by
  constructor
  · rintro ⟨f', hf'⟩
    refine ⟨fun y => f' fun i => if hi : i.val < r then y ⟨i.val, hi⟩ else false, ?_⟩
    rw [SuccinctVerifier.eval_toCNF_eq_true_iff] at hf' ⊢
    intro x
    have hfx := hf' x
    rw [SuccinctVerifier.eval_clause_eq_true_iff] at hfx ⊢
    obtain ⟨j, hj⟩ := hfx
    refine ⟨j, ?_⟩
    rw [eval_padWitnessCircuit_sign hr D x j] at hj
    have haddr : (fun i : Fin r' =>
        (padWitnessCircuit (r' := r') D).eval Boolean.interpretation x
          (SuccinctVerifier.addressWire r' j i)) =
        (fun i : Fin r' => if hi : i.val < r then
          D.eval Boolean.interpretation x (SuccinctVerifier.addressWire r j ⟨i.val, hi⟩)
          else false) :=
      funext fun i => eval_padWitnessCircuit_address D x j i
    rwa [haddr] at hj
  · rintro ⟨f, hf⟩
    refine ⟨fun y' => f fun i => y' ⟨i.val, i.isLt.trans_le hr⟩, ?_⟩
    rw [SuccinctVerifier.eval_toCNF_eq_true_iff] at hf ⊢
    intro x
    have hfx := hf x
    rw [SuccinctVerifier.eval_clause_eq_true_iff] at hfx ⊢
    obtain ⟨j, hj⟩ := hfx
    refine ⟨j, ?_⟩
    rw [eval_padWitnessCircuit_sign hr D x j]
    have haddr : (fun i : Fin r =>
        (padWitnessCircuit (r' := r') D).eval Boolean.interpretation x
          (SuccinctVerifier.addressWire r' j ⟨i.val, i.isLt.trans_le hr⟩)) =
        (fun i : Fin r =>
          D.eval Boolean.interpretation x (SuccinctVerifier.addressWire r j i)) := by
      funext i
      rw [eval_padWitnessCircuit_address D x j]
      simp only [i.isLt, ↓reduceDIte, Fin.eta]
    rwa [haddr]

private theorem computableInPolyTime_padWitnessCircuit {α : Type} {enc : α ↪ List Bool}
    {q r r' : α → ℕ}
    (D : ∀ a, Circuit Boolean.signature (q a) (3 * (r a + 1)))
    (hq : ComputableInPolyTime q enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hr' : ComputableInPolyTime r' enc encUnary)
    (hD : ComputableInPolyTime (fun a => (D a).code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => (padWitnessCircuit (r' := r' a) (D a)).code)
      enc Boolean.encCode := by
  open ComputableInPolyTime in
  have hqBin : ComputableInPolyTime q enc encNat := unary_to_binary.comp hq
  have hconstF : ComputableInPolyTime
      (fun a => (Circuit.oneGate (σ := Boolean.signature) (.const false)
        (Fin.elim0 : Fin 0 → Fin (q a))).code)
      enc Boolean.encCode :=
    ((const ([(Boolean.Op.const false, [])] : List (Boolean.Op × List ℕ))).prod
      (hqBin.cons' (const ([] : List ℕ)))).of_enc_eq fun a =>
        congrArg Boolean.encCode (by
          rw [Circuit.code_oneGate]
          simp only [List.ofFn_zero])
  have happ : ComputableInPolyTime
      (fun a => ((D a).append (Circuit.oneGate (.const false) Fin.elim0)).code)
      enc Boolean.encCode :=
    (Circuit.computableInPolyTime_appendCode hqBin hD hconstF).of_enc_eq fun a => by
      rw [Circuit.code_append]
  have hlenOut : ComputableInPolyTime (fun a => 3 * (r' a + 1)) enc encUnary :=
    unary_mul.comp ((const 3).prod (unary_add.comp (hr'.prod (const 1))))
  let encTrip := encProd (encProd encUnary encUnary) encUnary
  have hwireStep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => padWireNat p.1.1 p.1.2 p.2) encTrip encUnary := by
    have hr1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encTrip encUnary :=
      (fst _ _).comp (fst _ _)
    have hr2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encTrip encUnary :=
      (snd _ _).comp (fst _ _)
    have hidx : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encTrip encUnary := snd _ _
    have hr2s : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2 + 1) encTrip encUnary :=
      unary_add' hr2 (const 1)
    have hr1s : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1 + 1) encTrip encUnary :=
      unary_add' hr1 (const 1)
    have hj := unary_div' hidx hr2s
    have hk := unary_mod' hidx hr2s
    have hbranch1 := unary_add' (unary_mul' hj hr1s) hk
    have hbranch2 := unary_add' (unary_mul' hj hr1s) hr1
    have hbranch3 := unary_mul' (const 3) hr1s
    exact ((unary_lt' hk hr1).ite hbranch1
      ((decide_eq' hk hr2).ite hbranch2 hbranch3)).of_enc_eq
      fun p => congrArg encUnary (by
        simp only [padWireNat, decide_eq_true_eq])
  have hwireList : ComputableInPolyTime
      (fun a => (List.range (3 * (r' a + 1))).map fun idx => padWireNat (r a) (r' a) idx)
      enc (encList encNat) :=
    mapWith (unary_to_binary.comp hwireStep) (hr.prod hr') (range.comp hlenOut)
  have hwireCode : ComputableInPolyTime
      (fun a => (Circuit.wiring Boolean.signature (padWireMap (r a) (r' a))).code)
      enc Boolean.encCode :=
    ((const []).prod hwireList).of_enc_eq fun a => congrArg Boolean.encCode (by
      have hw := Circuit.code_wiring_eq_map (σ := Boolean.signature)
        (f := padWireMap (r a) (r' a)) (g := padWireNat (r a) (r' a)) fun _ => rfl
      simp only [hw])
  exact (Circuit.computableInPolyTime_compCode hqBin hwireCode happ).of_enc_eq fun a => by
    rw [padWitnessCircuit, Circuit.code_comp]

private def clauseFromOutBits (r_val : ℕ) (outBits : List Bool) : Clause ℕ :=
  [0, 1, 2].map fun j =>
    (ofBits ((List.range r_val).map fun i => outBits.getD (j * (r_val + 1) + i) false),
      outBits.getD (j * (r_val + 1) + r_val) false)

private def toNatCNF {q r : ℕ} (D : Circuit Boolean.signature q (3 * (r + 1))) : CNF ℕ :=
  (List.range (2 ^ q)).map fun ci =>
    clauseFromOutBits r (evalCircuitOutputs D.code (Cslib.BitString.lowBits q ci))

private theorem eval_toNatCNF {q r : ℕ} (D : Circuit Boolean.signature q (3 * (r + 1)))
    (a : ℕ → Bool) :
    (toNatCNF D).eval a =
      (SuccinctVerifier.toCNF D).eval (fun y => a (ofBits (List.ofFn y))) := by
  have hclause (ci : ℕ) (hci : ci < 2 ^ q) :
      (clauseFromOutBits r (evalCircuitOutputs D.code (Cslib.BitString.lowBits q ci))).eval a =
      (SuccinctVerifier.clause D ((Cslib.BitString.equivFin q).symm ⟨ci, hci⟩)).eval
        (fun y => a (ofBits (List.ofFn y))) := by
    set idx := (Cslib.BitString.equivFin q).symm ⟨ci, hci⟩
    have hlow : Cslib.BitString.lowBits q ci = List.ofFn idx :=
      Cslib.BitString.lowBits_eq_ofFn_equivFin_symm q ⟨ci, hci⟩
    have hout : evalCircuitOutputs D.code (Cslib.BitString.lowBits q ci) =
        List.ofFn (D.eval Boolean.interpretation idx) := by
      rw [hlow, evalCircuitOutputs_code]
    have hlit (j : Fin 3) :
        ((List.range r).map fun i =>
          (List.ofFn (D.eval Boolean.interpretation idx)).getD (j.val * (r + 1) + i) false) =
        List.ofFn (fun i : Fin r =>
          D.eval Boolean.interpretation idx (SuccinctVerifier.addressWire r j i)) ∧
        (List.ofFn (D.eval Boolean.interpretation idx)).getD (j.val * (r + 1) + r) false =
          D.eval Boolean.interpretation idx (SuccinctVerifier.signWire r j) := by
      constructor
      · refine List.ext_getElem
            (by simp only [List.length_map, List.length_range, List.length_ofFn]) fun i hi₁ _ => ?_
        have hi : i < r := by simpa only [List.length_map, List.length_range] using hi₁
        have hlt : j.val * (r + 1) + i < 3 * (r + 1) := by have := j.isLt; nlinarith
        simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, List.getElem_ofFn,
          SuccinctVerifier.addressWire]
      · have hlt : j.val * (r + 1) + r < 3 * (r + 1) := by have := j.isLt; nlinarith
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
          Option.getD_some, SuccinctVerifier.signWire]
    rw [hout, Bool.eq_iff_iff, SuccinctVerifier.eval_clause_eq_true_iff]
    simp only [clauseFromOutBits, List.map_cons, List.map_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.or_eq_true, beq_iff_eq, Fin.exists_fin_succ,
      Fin.exists_fin_zero, or_false, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have h0 := hlit 0
    have h1 := hlit 1
    have h2 := hlit 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
    rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  rw [Bool.eq_iff_iff, toNatCNF, CNF.eval_map_eq_true_iff, SuccinctVerifier.eval_toCNF_eq_true_iff]
  constructor
  · intro h idx
    have hlt := (Cslib.BitString.equivFin q idx).isLt
    have h1 := h _ (List.mem_range.mpr hlt)
    rw [hclause _ hlt] at h1
    simpa only [Fin.eta, Equiv.symm_apply_apply] using h1
  · intro h ci hci
    rw [List.mem_range] at hci
    rw [hclause ci hci]
    exact h _

private theorem mem_SAT_toNatCNF_iff {q r : ℕ}
    (D : Circuit Boolean.signature q (3 * (r + 1))) :
    toNatCNF D ∈ SAT ↔ (SuccinctVerifier.toCNF D).Satisfiable := by
  rw [mem_SAT]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun y => a (ofBits (List.ofFn y)), by rwa [← eval_toNatCNF]⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun v => a (fun i => v.testBit i.val), ?_⟩
    rw [eval_toNatCNF]
    have htest (y : BitString r) : (fun i : Fin r => (ofBits (List.ofFn y)).testBit i.val) = y := by
      funext i
      rw [ofBits_ofFn_eq_equivFin, Cslib.BitString.testBit_equivFin]
    simpa only [htest] using ha

private noncomputable def canonicalAssignment {q r : ℕ}
    (D : Circuit Boolean.signature q (3 * (r + 1))) (y : BitString r) : Bool :=
  SAT.witnessBit (toNatCNF D, ofBits (List.ofFn y))

private theorem eval_canonicalAssignment {q r : ℕ}
    {D : Circuit Boolean.signature q (3 * (r + 1))}
    (hsat : (SuccinctVerifier.toCNF D).Satisfiable) :
    (SuccinctVerifier.toCNF D).eval (canonicalAssignment D) = true := by
  have hmem : toNatCNF D ∈ SAT := (mem_SAT_toNatCNF_iff D).mpr hsat
  have h := SAT.eval_witnessBit hmem
  rw [eval_toNatCNF] at h
  exact h

/-- **Canonical witness language** of a De Morgan succinct 3-CNF decoder family `D`: contains the
delimited pairs `delimit x ++ List.ofFn y` (`y : BitString (r x)`) on which the canonical
`SAT.witnessBit` assignment to `toNatCNF (D x)` evaluates to `true`. -/
def decoderWitnessLanguage {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) : Language Bool :=
  {z | delimit (undelimit z) ++ dropDelimited z = z ∧ (dropDelimited z).length = r (undelimit z) ∧
    SAT.witnessBit (toNatCNF (D (undelimit z)), ofBits (dropDelimited z)) = true}

private theorem mem_decoderWitnessLanguage_delimit_append_ofFn {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1)))
    (x : List Bool) (y : BitString (r x)) :
    delimit x ++ List.ofFn y ∈ decoderWitnessLanguage D ↔ canonicalAssignment (D x) y = true := by
  change (delimit (undelimit (delimit x ++ List.ofFn y)) ++
      dropDelimited (delimit x ++ List.ofFn y) = delimit x ++ List.ofFn y ∧
    (dropDelimited (delimit x ++ List.ofFn y)).length = r (undelimit (delimit x ++ List.ofFn y)) ∧
    SAT.witnessBit (toNatCNF (D (undelimit (delimit x ++ List.ofFn y))),
      ofBits (dropDelimited (delimit x ++ List.ofFn y))) = true) ↔ _
  rw [undelimit_delimit_append, dropDelimited_delimit_append]
  simp only [List.length_ofFn, true_and]
  rfl

private theorem witnessBit_falseUnit : SAT.witnessBit ([[(0, false)]], 0) = false := by
  have hsat : ([[(0, false)]] : CNF ℕ) ∈ SAT :=
    mem_SAT.mpr ⟨fun _ => false, by decide⟩
  have h := SAT.eval_witnessBit hsat
  simpa only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
    Bool.or_false, Bool.and_true, beq_false, Bool.not_eq_true'] using h

private theorem decoderWitnessLanguage_mem_ENP {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) {C_q : ℕ}
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode)
    (hq_lin : ∀ x, q x ≤ C_q * x.length + C_q) :
    (decoderWitnessLanguage D : Set (List Bool)) ∈ ENP encBits := by
  let isValid (z : List Bool) : Bool :=
    decide (delimit (undelimit z) ++ dropDelimited z = z) &&
      decide ((dropDelimited z).length = r (undelimit z))
  let padPrep (p : List Bool × ℕ) : CNF ℕ × ℕ :=
    if isValid p.1 then
      ((List.range p.2).map fun ci =>
        clauseFromOutBits (r (undelimit p.1))
          (evalCircuitOutputs (D (undelimit p.1)).code
            (Cslib.BitString.lowBits (q (undelimit p.1)) ci)),
        ofBits (dropDelimited p.1))
    else ([[(0, false)]], 0)
  have hpadPrep_pt : ComputableInPolyTime padPrep (encProd encBits encUnary)
      (encProd encCNF encNat) := by
    open ComputableInPolyTime in
    let encP := encProd encBits encUnary
    have hz : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) encP encBits := fst _ _
    have hN : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encP encUnary := snd _ _
    have hx : ComputableInPolyTime (fun p : List Bool × ℕ => undelimit p.1) encP encBits :=
      Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp hz
    have hdrop : ComputableInPolyTime (fun p : List Bool × ℕ => dropDelimited p.1) encP encBits :=
      Internal.DecoderWords.dropDelimited_degree.computableInPolyTime.comp hz
    have hrebuilt : ComputableInPolyTime
        (fun p : List Bool × ℕ => delimit (undelimit p.1) ++ dropDelimited p.1) encP encBits :=
      (hx.prod hdrop).of_enc_eq fun _ => rfl
    have hval : ComputableInPolyTime (fun p : List Bool × ℕ => isValid p.1) encP encBool :=
      bool_and' (decide_eq' hrebuilt hz) (decide_eq' (length_bits.comp hdrop) (hr.comp hx))
    have hclause_step : ComputableInPolyTime
        (fun u : (List Bool × ℕ) × ℕ =>
          clauseFromOutBits (r (undelimit u.1.1))
            (evalCircuitOutputs (D (undelimit u.1.1)).code
              (Cslib.BitString.lowBits (q (undelimit u.1.1)) u.2)))
        (encProd encP encUnary) (encList (encProd encNat encBool)) := by
      let encU := encProd encP encUnary
      have hxu := hx.comp (fst encP encUnary)
      have hci := unary_to_binary.comp (snd encP encUnary)
      have hlow := bitsLow (hq.comp hxu) hci
      have hout := computableInPolyTime_evalCircuitOutputs (hD.comp hxu) hlow
      have hlit (j : ℕ) : ComputableInPolyTime
          (fun u : (List Bool × ℕ) × ℕ =>
            let out := evalCircuitOutputs (D (undelimit u.1.1)).code
              (Cslib.BitString.lowBits (q (undelimit u.1.1)) u.2)
            let rv := r (undelimit u.1.1)
            (ofBits ((List.range rv).map fun i => out.getD (j * (rv + 1) + i) false),
              out.getD (j * (rv + 1) + rv) false))
          encU (encProd encNat encBool) := by
        have hru : ComputableInPolyTime (fun u : (List Bool × ℕ) × ℕ => r (undelimit u.1.1))
            encU encUnary := hr.comp hxu
        have hidx : ComputableInPolyTime
            (fun v : ((List Bool × ℕ) × ℕ) × ℕ => j * (r (undelimit v.1.1.1) + 1) + v.2)
            (encProd encU encUnary) encNat :=
          unary_to_binary.comp (unary_add'
            (unary_mul' (const j) (unary_add' (hru.comp (fst _ _)) (const 1))) (snd _ _))
        have hget : ComputableInPolyTime
            (fun v : ((List Bool × ℕ) × ℕ) × ℕ =>
              (evalCircuitOutputs (D (undelimit v.1.1.1)).code
                (Cslib.BitString.lowBits (q (undelimit v.1.1.1)) v.1.2)).getD
                  (j * (r (undelimit v.1.1.1) + 1) + v.2) false)
            (encProd encU encUnary) encBool :=
          listGetD_binary (encA := encBool) (encL := encBits) false (hout.comp (fst _ _)) hidx
        have haddr : ComputableInPolyTime
            (fun u : (List Bool × ℕ) × ℕ =>
              ofBits ((List.range (r (undelimit u.1.1))).map fun i =>
                (evalCircuitOutputs (D (undelimit u.1.1)).code
                  (Cslib.BitString.lowBits (q (undelimit u.1.1)) u.2)).getD
                    (j * (r (undelimit u.1.1) + 1) + i) false))
            encU encNat :=
          bitsToNat.comp (listToBits.comp (mapWithInput (range.comp hru) hget))
        have hsidx := unary_to_binary.comp
          (unary_add' (unary_mul' (const j) (unary_add' hru (const 1))) hru)
        have hsign := listGetD_binary (encA := encBool) (encL := encBits) false hout hsidx
        exact haddr.prod hsign
      exact ((hlit 0).cons' ((hlit 1).cons' ((hlit 2).cons' (const [])))).of_enc_eq fun _ => rfl
    have hthen : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          ((List.range p.2).map fun ci =>
            clauseFromOutBits (r (undelimit p.1))
              (evalCircuitOutputs (D (undelimit p.1)).code
                (Cslib.BitString.lowBits (q (undelimit p.1)) ci)),
            ofBits (dropDelimited p.1)))
        encP (encProd encCNF encNat) :=
      (mapWithInput (range.comp hN) hclause_step).prod (bitsToNat.comp hdrop)
    exact (hval.ite hthen (const ([[(0, false)]], 0))).of_enc_eq fun _ => rfl
  have hν : ComputableInPolyTime (fun z : List Bool => q (undelimit z)) encBits encUnary :=
    hq.comp Internal.DecoderWords.undelimit_degree.computableInPolyTime
  obtain ⟨C_pad, D_pad, hprepO⟩ := hpadPrep_pt.exists_computableInO_pad hν
  have hmem := preimage_witnessBit_mem_ENP_of_computableInO_pad
    (ν := fun z => q (undelimit z)) (a := C_q) (b := C_q) (fun z => by
      have hunf_le : (undelimit z).length ≤ z.length := by
        have := length_undelimit_add_dropDelimited_le z; omega
      exact (hq_lin (undelimit z)).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left C_q hunf_le) C_q)) hprepO
  have heq_set : (decoderWitnessLanguage D : Set (List Bool)) =
      {z | SAT.witnessBit (padPrep (z, 2 ^ q (undelimit z))) = true} := by
    ext z
    change (delimit (undelimit z) ++ dropDelimited z = z ∧
      (dropDelimited z).length = r (undelimit z) ∧
      SAT.witnessBit (toNatCNF (D (undelimit z)), ofBits (dropDelimited z)) = true) ↔
      SAT.witnessBit (padPrep (z, 2 ^ q (undelimit z))) = true
    dsimp only [padPrep, isValid]
    by_cases h1 : delimit (undelimit z) ++ dropDelimited z = z
    · by_cases h2 : (dropDelimited z).length = r (undelimit z)
      · simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte, true_and, toNatCNF]
      · simp only [h1, h2, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, witnessBit_falseUnit, false_and, and_false]
    · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        witnessBit_falseUnit, false_and]
  rwa [heq_set]

theorem exists_quasilinear_div_pow_bound (c e : ℕ) {p_pre : ℕ → ℕ}
    (hp : PolynomiallyBounded p_pre) :
    ∃ M₀ C₀ : ℕ, ∀ n m T_val : ℕ, M₀ ≤ n → n ≤ m →
      m ≤ n + c * Nat.log 2 (n + 2) + c →
      T_val ≤ 2 ^ m / (m + 1) ^ (c + e + 3) →
      p_pre n + T_val ≤ C₀ * (2 ^ n / (n + 1) ^ (e + 1)) + C₀ := by
  have hev_pre : ∀ᶠ n : ℕ in atTop,
      (p_pre n + 1) * (n + 1) ^ (e + 1) < 2 ^ n :=
    PolynomiallyBounded.eventually_lt_two_pow (by fun_prop)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hev_pre
  refine ⟨max M₁ (2 ^ (c + 2)), 2 ^ (2 * c + 1) + 2, fun n m T_val hMn hnm hm_le hT => ?_⟩
  have hn1 : M₁ ≤ n := (le_max_left _ _).trans hMn
  have hpre_div : p_pre n ≤ 2 ^ n / (n + 1) ^ (e + 1) := by
    have hlt := hM₁ n hn1
    have hmul : p_pre n * (n + 1) ^ (e + 1) ≤ 2 ^ n := by
      have : p_pre n * (n + 1) ^ (e + 1) ≤ (p_pre n + 1) * (n + 1) ^ (e + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      omega
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos n))).mpr hmul
  have h2m_le : 2 ^ m ≤ 2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n := by
    have hpow_log : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
    have hn2_le : n + 2 ≤ 2 * (n + 1) := by omega
    calc 2 ^ m ≤ 2 ^ (n + c * Nat.log 2 (n + 2) + c) := Nat.pow_le_pow_right two_pos hm_le
      _ = 2 ^ c * (2 ^ Nat.log 2 (n + 2)) ^ c * 2 ^ n := by
          rw [pow_add, pow_add, mul_comm c (Nat.log 2 (n + 2)), pow_mul]; ring
      _ ≤ 2 ^ c * (2 * (n + 1)) ^ c * 2 ^ n := by
          gcongr; exact hpow_log.trans hn2_le
      _ = 2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n := by
          rw [mul_pow, show 2 ^ c * (2 ^ c * (n + 1) ^ c) = (2 ^ c * 2 ^ c) * (n + 1) ^ c by ring,
            ← pow_add, two_mul]
  have hT_div : T_val ≤ 2 ^ (2 * c) * (2 ^ n / (n + 1) ^ (e + 1)) + 2 ^ (2 * c) := by
    have hmono : 2 ^ m / (m + 1) ^ (c + e + 3) ≤ 2 ^ m / (n + 1) ^ (c + e + 3) :=
      Nat.div_le_div_left (Nat.pow_le_pow_left (by omega) _) (Nat.pow_pos (Nat.succ_pos n))
    have hstep1 : T_val ≤ (2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n) / (n + 1) ^ (c + e + 3) :=
      (hT.trans hmono).trans (Nat.div_le_div_right h2m_le)
    have hpow_split : (n + 1) ^ (c + e + 3) = (n + 1) ^ c * ((n + 1) ^ (e + 1) * (n + 1) ^ 2) := by
      rw [show c + e + 3 = c + ((e + 1) + 2) by omega, pow_add, pow_add]
    have hstep2 : (2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n) / (n + 1) ^ (c + e + 3) ≤
        (2 ^ (2 * c) * 2 ^ n) / (n + 1) ^ (e + 1) := by
      rw [hpow_split, show 2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n =
          (n + 1) ^ c * (2 ^ (2 * c) * 2 ^ n) by ring,
        Nat.mul_div_mul_left _ _ (Nat.pow_pos (Nat.succ_pos n))]
      exact Nat.div_le_div_left
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos n)))
        (Nat.pow_pos (Nat.succ_pos n))
    have hstep3 : (2 ^ (2 * c) * 2 ^ n) / (n + 1) ^ (e + 1) ≤
        2 ^ (2 * c) * (2 ^ n / (n + 1) ^ (e + 1)) + 2 ^ (2 * c) := by
      have hdm := Nat.div_add_mod (2 ^ n) ((n + 1) ^ (e + 1))
      have hmod : 2 ^ n % (n + 1) ^ (e + 1) < (n + 1) ^ (e + 1) :=
        Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos n))
      refine Nat.div_le_of_le_mul ?_
      have h1 : 2 ^ (2 * c) * 2 ^ n =
          2 ^ (2 * c) * ((n + 1) ^ (e + 1) * (2 ^ n / (n + 1) ^ (e + 1))) +
            2 ^ (2 * c) * (2 ^ n % (n + 1) ^ (e + 1)) := by
        rw [← Nat.mul_add, hdm]
      have h2 : 2 ^ (2 * c) * (2 ^ n % (n + 1) ^ (e + 1)) ≤
          2 ^ (2 * c) * (n + 1) ^ (e + 1) := Nat.mul_le_mul_left _ hmod.le
      have h3 : (n + 1) ^ (e + 1) * (2 ^ (2 * c) * (2 ^ n / (n + 1) ^ (e + 1)) + 2 ^ (2 * c)) =
          2 ^ (2 * c) * ((n + 1) ^ (e + 1) * (2 ^ n / (n + 1) ^ (e + 1))) +
            2 ^ (2 * c) * (n + 1) ^ (e + 1) := by ring
      omega
    exact hstep1.trans (hstep2.trans hstep3)
  have h2c : 2 ^ (2 * c) + 1 ≤ 2 ^ (2 * c + 1) + 2 := by rw [pow_succ]; omega
  have hmulQ := Nat.mul_le_mul_right (2 ^ n / (n + 1) ^ (e + 1)) h2c
  rw [Nat.add_mul, one_mul] at hmulQ
  omega

/-- Fine-diagonal language `H ∈ NTIME(2 ^ n) \ NTIME(2 ^ n / (n+1)^(e+1))` with a quasilinear
succinct 3-CNF decoder padded to `q x ≤ r x` whose `decoderWitnessLanguage` lies in `E^NP`. -/
theorem exists_hard_NTIME_quasilinear_padded :
    ∃ (e : ℕ) (H : Set (List Bool)) (q r : List Bool → ℕ)
      (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (c : ℕ),
      H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      H ∉ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ (e + 1)) ∧
      ComputableInPolyTime q encBits encUnary ∧
      ComputableInPolyTime r encBits encUnary ∧
      ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
      (∀ x, q x ≤ r x) ∧
      (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, (D x).size ≤ c * (x.length + 1) ^ c + c + 1) ∧
      (∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) ∧
      (decoderWitnessLanguage D : Set (List Bool)) ∈ ENP encBits := by
  obtain ⟨e, he⟩ := exists_fineExpLazyDiagonal_mem_NTIME
  obtain ⟨c_h, hc_h⟩ := he e le_rfl
  let H := fineExpLazyDiagonal e c_h
  have hH_mem : H ∈ NTIME encBits (fun n => 2 ^ n) := hc_h c_h le_rfl
  have hH_not : H ∉ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ (e + 1)) :=
    fineExpLazyDiagonal_notMem_NTIME e c_h
  obtain ⟨c, -, hfact⟩ := CookLevin.Quasilinear.exists_circuitSuccinctReduction
  obtain ⟨q, r0, D0, hq, hr0, hD0, hq_le0, hr0_le0, hD0_sz, hred0⟩ := hfact hH_mem
  have hq_le (x : List Bool) : q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c :=
    (hq_le0 x).trans (Nat.le_add_right _ c)
  have hr0_le (x : List Bool) : r0 x ≤ x.length + c * Nat.log 2 (x.length + 2) + c :=
    (hr0_le0 x).trans (Nat.le_add_right _ c)
  let r (x : List Bool) : ℕ := max (r0 x) (q x)
  let D (x : List Bool) : Circuit Boolean.signature (q x) (3 * (r x + 1)) :=
    padWitnessCircuit (r' := r x) (D0 x)
  have hr : ComputableInPolyTime r encBits encUnary :=
    ((ComputableInPolyTime.unary_le' hr0 hq).ite hq hr0).of_enc_eq fun x =>
      congrArg encUnary (by
        simp only [r, decide_eq_true_eq]
        split_ifs with h
        · exact Nat.max_eq_right h
        · exact Nat.max_eq_left (Nat.le_of_not_ge h))
  have hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode :=
    computableInPolyTime_padWitnessCircuit D0 hq hr0 hr hD0
  have hlin (x : List Bool) : q x ≤ (3 * c + 1) * x.length + (3 * c + 1) := by
    have h1 := hq_le x
    have h2 : c * Nat.log 2 (x.length + 2) ≤ c * (x.length + 2) :=
      Nat.mul_le_mul_left c (Nat.log_le_self 2 _)
    rw [Nat.mul_add] at h2; rw [Nat.add_mul, one_mul, Nat.mul_assoc]; omega
  refine ⟨e, H, q, r, D, c, hH_mem, hH_not, hq, hr, hD, fun x => le_max_right _ _, hq_le,
    fun x => max_le (hr0_le x) (hq_le x), fun x => ?_, fun x =>
      (hred0 x).trans (satisfiable_toCNF_padWitnessCircuit_iff (le_max_left _ _) (D0 x)).symm,
    decoderWitnessLanguage_mem_ENP D hq hr hD hlin⟩
  dsimp only [D]; rw [size_padWitnessCircuit]; exact Nat.add_le_add_right (hD0_sz x) 1

theorem exists_poly_witness_of_witnessLanguage_mem_PPoly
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
  let s_wit (n : ℕ) : ℕ := CW * (N_in n + 1) ^ dW + 2
  refine ⟨s_wit, by dsimp only [s_wit, N_in]; fun_prop, fun x hxH => ?_⟩
  set N := (delimit x).length + r x
  have hN_le : N ≤ N_in x.length := by
    have h1 := hr_le x
    have h2 : c * Nat.log 2 (x.length + 2) ≤ c * (x.length + 2) :=
      Nat.mul_le_mul_left c (Nat.log_le_self 2 _)
    have hfr := length_delimit x
    rw [Nat.mul_add] at h2; dsimp only [N, N_in]; rw [Nat.add_mul, one_mul]; omega
  obtain ⟨C, hC_comp, hC_sz⟩ := complexity_le_iff.mp (hCW N)
  let W := Boolean.prefixCircuit (delimit x) C
  have hW_sz : W.size ≤ s_wit x.length := by
    rw [Boolean.size_prefixCircuit]
    have h1 := hC_sz.trans
      (Nat.mul_le_mul_left CW (Nat.pow_le_pow_left (Nat.add_le_add_right hN_le 1) dW))
    dsimp only [s_wit]; omega
  have hW_eval : (fun y : BitString (r x) => W.eval Boolean.interpretation y 0) =
      canonicalAssignment (D x) := by
    funext y
    rw [Bool.eq_iff_iff, eval_prefixCircuit_slice (delimit x) hC_comp y,
      mem_decoderWitnessLanguage_delimit_append_ofFn]
  exact ⟨W, hW_sz, hW_eval.symm ▸ eval_canonicalAssignment ((hred x).mp hxH)⟩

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
      !sat (query (x, w)) = true} = H) :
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
    have h2 : c * Nat.log 2 (x.length + 2) ≤ (c + 1) * Nat.log 2 (x.length + 2) :=
      Nat.mul_le_mul_right _ (Nat.le_succ c)
    rw [hfst]; exact max_le (by omega) (by omega)
  have hpre_x : x.length + Tℓ x + (Tq (x, w) + 1) ≤ p_pre x.length := by
    have h1 : Tℓ x ≤ Cℓ * (x.length + 1) ^ dℓ := by simpa only [encBits_apply] using hCℓ x
    have hplen : (encProd encBits encBits (x, w)).length + 1 =
        2 * x.length + 1 + ℓ_of x.length + 1 := by simp only [length_encProd, encBits_apply, hw]
    have h2 : Tq (x, w) ≤ Cq * (2 * x.length + 1 + ℓ_of x.length + 1) ^ dq := by
      simpa only [hplen] using hCq (x, w)
    dsimp only [p_pre]; omega
  have hmain := hM₀ x.length (query (x, w)).1 (T_sat (query (x, w))) hM0 hnm hm_le (hM_sat x w hMs)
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
    (hD_sz : ∀ x, (D x).size ≤ c * (x.length + 1) ^ c + c + 1)
    (hred : ∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable)
    {s : ℕ → ℕ} (hs_pb : PolynomiallyBounded s)
    (hs_wit : ∀ x ∈ H, ∃ W : Circuit Boolean.signature (r x) 1, W.size ≤ s x.length ∧
      (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) = true) :
    H ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ (e + 1)) := by
  classical
  obtain ⟨Cs, ds, hCs⟩ := polynomiallyBounded_iff_le.mp hs_pb
  let s_cap (x : List Bool) : ℕ := Cs * (x.length + 1) ^ ds
  let r_bd (n : ℕ) : ℕ := (c + 1) * n + (3 * c + 1)
  have hrx_le (x : List Bool) : r x ≤ r_bd x.length := by
    have h1 := hr_le x
    have h2 : c * Nat.log 2 (x.length + 2) ≤ c * (x.length + 2) :=
      Nat.mul_le_mul_left c (Nat.log_le_self 2 _)
    rw [Nat.mul_add] at h2
    dsimp only [r_bd]; rw [Nat.add_mul, one_mul]; omega
  let ℓ_of (n : ℕ) : ℕ := 3 * (r_bd n + Cs * (n + 1) ^ ds + 1) ^ 2
  have hlen : ComputableInPolyTime List.length encBits encUnary :=
    (ComputableInPolyTime.encoding_length encBits).of_enc_eq fun _ => rfl
  have hlen1 : ComputableInPolyTime (fun x : List Bool => x.length + 1) encBits encUnary :=
    ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 1)
  have hs_pt : ComputableInPolyTime s_cap encBits encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const Cs)
      ((ComputableInPolyTime.unary_pow ds).comp hlen1)
  have hr_bd_pt : ComputableInPolyTime (fun x : List Bool => r_bd x.length) encBits encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (c + 1)) hlen)
      (ComputableInPolyTime.const (3 * c + 1))
  have hL_pt : ComputableInPolyTime (fun x : List Bool => ℓ_of x.length) encBits encUnary := by
    open ComputableInPolyTime in
    exact unary_mul' (const 3)
      ((unary_pow 2).comp (unary_add' (unary_add' hr_bd_pt hs_pt) (const 1)))
  let B_fn (p : List Bool × List Bool) : Circuit Boolean.signature (q p.1) 1 :=
    SuccinctVerifier.certificateCircuit (D p.1) (s_cap p.1) p.2
  let query (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    ⟨max (q p.1) (p.1.length + 1), padInputsBM (B_fn p) (p.1.length + 1)⟩
  have hq_pt : ComputableInPolyTime query (encProd encBits encBits) (Boolean.encCircuit 1) := by
    open ComputableInPolyTime in
    let encP := encProd encBits encBits
    have hB_circ : ComputableInPolyTime
        (fun p : List Bool × List Bool => (⟨q p.1, B_fn p⟩ : Σ n, Circuit Boolean.signature n 1))
        encP (Boolean.encCircuit 1) :=
      SuccinctVerifier.computableInPolyTime_certificateCircuit
        (hq.comp (fst encBits encBits)) (hr.comp (fst encBits encBits))
        (hs_pt.comp (fst encBits encBits)) (hD.comp (fst encBits encBits)) (snd encBits encBits)
    exact computableInPolyTime_padInputsBM (hq.comp (fst encBits encBits))
      (hlen1.comp (fst encBits encBits)) hB_circ
  have hsz_pb :
      PolynomiallyBounded (fun n => c * (n + 1) ^ c + c + 1 + 3 * (Cs * (n + 1) ^ ds) + 17) :=
    by fun_prop
  obtain ⟨d_s, hd_s⟩ := exists_pow_of_poly_at_ge_one hsz_pb
  have hq_size (x w : List Bool) : (query (x, w)).2.size ≤ ((query (x, w)).1 + 1) ^ d_s := by
    have hsz := SuccinctVerifier.size_certificateCircuit_le (D x) (s_cap x) w
    have hpad : (query (x, w)).2.size = (B_fn (x, w)).size := size_padInputsBM _ _
    have hm : x.length + 1 ≤ (query (x, w)).1 := le_max_right (q x) (x.length + 1)
    have hD_x := hD_sz x
    dsimp only [B_fn, s_cap] at hpad hsz
    exact (by omega : (query (x, w)).2.size ≤
      c * (x.length + 1) ^ c + c + 1 + 3 * (Cs * (x.length + 1) ^ ds) + 17).trans
      (hd_s x.length _ hm)
  obtain ⟨sat, T_sat, S_sat, hsatO, hsat_spec, hsat_time⟩ := hSAT d_s
  obtain ⟨M_sat, hM_sat⟩ := hsat_time ((c + 1) + e + 3)
  obtain ⟨Tℓ, Sℓ, hTℓ, _, hLO⟩ := hL_pt.exists_computableInO
  obtain ⟨Tq, Sq, hTq, _, hqO⟩ := hq_pt.exists_computableInO
  have hlang : {x : List Bool | ∃ w : List Bool, w.length = ℓ_of x.length ∧
      !sat (query (x, w)) = true} = H := by
    ext x
    change (∃ w : List Bool, w.length = ℓ_of x.length ∧ !sat (query (x, w)) = true) ↔ x ∈ H
    have hsat_iff (w : List Bool) :
        (!sat (query (x, w)) = true) ↔
          ∃ W : Circuit Boolean.signature (r x) 1,
            SuccinctVerifier.decodeCertificate (r x) (s_cap x) w = some W ∧
            (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) =
              true := by
      have h1 : !sat (query (x, w)) = true ↔ sat (query (x, w)) ≠ true := by
        cases sat (query (x, w)) <;> decide
      rw [h1, ne_eq, hsat_spec (query (x, w)) (hq_size x w)]
      change (⟨max (q x) (x.length + 1), padInputsBM (B_fn (x, w)) (x.length + 1)⟩ ∉
          CircuitSAT) ↔ _
      rw [padInputsBM_notMem_CircuitSAT_iff]
      exact SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff (D x) (s_cap x) w
    simp only [hsat_iff]
    constructor
    · rintro ⟨_, -, W, -, hW⟩; exact (hred x).mpr ⟨_, hW⟩
    · intro hxH
      obtain ⟨W, hWsz, hWsat⟩ := hs_wit x hxH
      have hW_cap : W.size ≤ s_cap x := hWsz.trans (hCs x.length)
      let cert := Boolean.certificate (r x) (s_cap x) W.code.1 (W.outputs 0).toNat
      have hcert_len : cert.length ≤ ℓ_of x.length := by
        have h1 := Boolean.length_certificate_code W hW_cap
        have h2 := Boolean.certLength_le_three_mul_sq (r x) (s_cap x)
        have h3 := hrx_le x
        dsimp only [cert, ℓ_of, s_cap] at h1 h2 ⊢
        have hsq : (r x + Cs * (x.length + 1) ^ ds + 1) ^ 2 ≤
            (r_bd x.length + Cs * (x.length + 1) ^ ds + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        omega
      let pad := List.replicate (ℓ_of x.length - cert.length) false
      refine ⟨cert ++ pad, by simp only [pad, List.length_append, List.length_replicate]; omega,
        W, SuccinctVerifier.decodeCertificate_certificate_append W hW_cap pad, hWsat⟩
  exact mem_NTIME_div_pow_of_sat_query (ℓ_of := ℓ_of) (by dsimp only [ℓ_of, r_bd]; fun_prop)
    hTℓ hTq hLO hqO hsatO hq_le (fun _ _ => rfl) (fun x w hMs => hM_sat _ hMs (hq_size x w)) hlang

/-- **Williams (2010), Lemma 3.2 / Theorem 1.1 (`E^NP` form)**: `HasSuperpolySavingsDeMorganSAT`
implies **`E^NP ⊄ P/poly`**. -/
theorem exists_mem_ENP_notMem_PPoly_of_fast_CircuitSAT
    (hSAT : HasSuperpolySavingsDeMorganSAT) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ PPoly := by
  obtain ⟨e, H, q, r, D, c, _, hH_not, hq, hr, hD, _, hq_le, hr_le, hD_sz, hred, hWL_ENP⟩ :=
    exists_hard_NTIME_quasilinear_padded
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
  obtain ⟨e, H, q, r, D, c, _, hH_not, hq, hr, hD, hqr, hq_le, hr_le, hD_sz, hred, -⟩ :=
    exists_hard_NTIME_quasilinear_padded
  obtain ⟨s, hs⟩ := exists_poly_witness_of_NEXP_subset_PPolyOn hNEXP_PPoly D hq hr hD
    (fun x => (hqr x).trans (Nat.le_add_right _ 2)) hred
  refine hH_not (mem_NTIME_div_pow_of_poly_witness_of_fast_CircuitSAT hSAT e D c hq hr hD hq_le
    hr_le hD_sz hred (s := fun n => s.eval n) (poly_eval_polynomiallyBounded s) fun x hxH => ?_)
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
    (hD_sz : ∀ x, (D x).size ≤ c * (x.length + 1) ^ c + c + 1)
    (hred : ∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable)
    {s : ℕ → ℕ} (hs_pb : PolynomiallyBounded s)
    (hs_wit : ∀ x ∈ H, ∃ W : Circuit Boolean.signature (r x) 1, W.size ≤ s x.length ∧
      (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) = true) :
    H ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ (e + 1)) := by
  classical
  obtain ⟨cE, CE, dE_exp, hsE_mono, hdE_mono, hEval⟩ := exists_monotone_eval_NC hEval_NC
  let sE_fn (N : ℕ) : ℕ := CE * (N + 1) ^ dE_exp
  let dE_fn (N : ℕ) : ℕ := cE * (Nat.log 2 N + 1) ^ k
  obtain ⟨Cs, ds, hCs⟩ := polynomiallyBounded_iff_le.mp hs_pb
  let s_cap (x : List Bool) : ℕ := Cs * (x.length + 1) ^ ds
  let qr_bd (n : ℕ) : ℕ := (c + 1) * n + (3 * c + 1)
  have hlin (u : List Bool → ℕ)
      (hu : ∀ x, u x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) (x : List Bool) :
      u x ≤ qr_bd x.length := by
    have h1 := hu x
    have h2 : c * Nat.log 2 (x.length + 2) ≤ c * (x.length + 2) :=
      Nat.mul_le_mul_left c (Nat.log_le_self 2 _)
    rw [Nat.mul_add] at h2; dsimp only [qr_bd]; rw [Nat.add_mul, one_mul]; omega
  let S_B (n : ℕ) : ℕ := c * (n + 1) ^ c + c + 1 + 3 * (Cs * (n + 1) ^ ds) + 17
  let N_max (n : ℕ) : ℕ := qr_bd n + 124 * (S_B n + 1) * (qr_bd n + S_B n + 2)
  let sE_bd (n : ℕ) : ℕ := S_B n * (sE_fn (N_max n) + 2)
  have hqr_pb : PolynomiallyBounded qr_bd := by dsimp only [qr_bd]; fun_prop
  have hSB_pb : PolynomiallyBounded S_B := by dsimp only [S_B]; fun_prop
  have hNmax_pb : PolynomiallyBounded N_max := by dsimp only [N_max]; fun_prop
  have hsEbd_pb : PolynomiallyBounded sE_bd := by dsimp only [sE_bd, sE_fn]; fun_prop
  obtain ⟨eN, heN⟩ := log_poly_le_mul_log hNmax_pb
  obtain ⟨eB, heB⟩ := PolynomiallyBounded.exists_clog_le_mul_log hSB_pb
  let cE_tot : ℕ := cE * eN ^ k + 1
  let dE_bd (n : ℕ) : ℕ := cE_tot * (Nat.log 2 n + 1) ^ k
  let L_W (n : ℕ) : ℕ := 3 * (qr_bd n + Cs * (n + 1) ^ ds + 1) ^ 2
  let L_E (n : ℕ) : ℕ := (sE_bd n + S_B n + 1) * (48 + 22 * (qr_bd n + sE_bd n + 1))
  let ℓ (x : List Bool) : ℕ := 2 * L_W x.length + 2 * L_E x.length + 2
  have hlen : ComputableInPolyTime List.length encBits encUnary :=
    (ComputableInPolyTime.encoding_length encBits).of_enc_eq fun _ => rfl
  have hlen1 : ComputableInPolyTime (fun x : List Bool => x.length + 1) encBits encUnary :=
    ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 1)
  have hs_pt : ComputableInPolyTime s_cap encBits encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const Cs)
      ((ComputableInPolyTime.unary_pow ds).comp hlen1)
  let B_fn (p : List Bool × List Bool) : Circuit Boolean.signature (q p.1) 1 :=
    SuccinctVerifier.certificateCircuit (D p.1) (s_cap p.1) (undelimit p.2)
  let Q_unpad (p : List Bool × List Bool) : Circuit Boolean.signature (q p.1) 1 :=
    verifyAndOutputCertBM (B_fn p) (sE_bd p.1.length) (dE_bd p.1.length) (dropDelimited p.2)
  let query (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    ⟨max (q p.1) (p.1.length + 1), padInputsBM (Q_unpad p) (p.1.length + 1)⟩
  have hqr_pt : ComputableInPolyTime (fun x : List Bool => qr_bd x.length) encBits encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (c + 1)) hlen)
      (ComputableInPolyTime.const (3 * c + 1))
  have hSB_pt : ComputableInPolyTime (fun x : List Bool => S_B x.length) encBits encUnary := by
    open ComputableInPolyTime in
    have h1 := unary_mul' (const c) ((unary_pow c).comp hlen1)
    have h2 := unary_mul' (const 3) hs_pt
    exact unary_add' (unary_add' (unary_add' (unary_add' h1 (const c)) (const 1)) h2) (const 17)
  have hNmax_pt : ComputableInPolyTime (fun x : List Bool => N_max x.length) encBits encUnary := by
    open ComputableInPolyTime in
    exact unary_add' hqr_pt (unary_mul'
      (unary_mul' (const 124) (unary_add' hSB_pt (const 1)))
      (unary_add' (unary_add' hqr_pt hSB_pt) (const 2)))
  have hsE_x_pt : ComputableInPolyTime (fun x : List Bool => sE_bd x.length) encBits encUnary := by
    open ComputableInPolyTime in
    have hfn := unary_mul' (const CE) ((unary_pow dE_exp).comp (unary_add' hNmax_pt (const 1)))
    exact unary_mul' hSB_pt (unary_add' hfn (const 2))
  have hLW_pt : ComputableInPolyTime (fun x : List Bool => L_W x.length) encBits encUnary := by
    open ComputableInPolyTime in
    exact unary_mul' (const 3)
      ((unary_pow 2).comp (unary_add' (unary_add' hqr_pt hs_pt) (const 1)))
  have hLE_pt : ComputableInPolyTime (fun x : List Bool => L_E x.length) encBits encUnary := by
    open ComputableInPolyTime in
    exact unary_mul' (unary_add' (unary_add' hsE_x_pt hSB_pt) (const 1))
      (unary_add' (const 48)
        (unary_mul' (const 22) (unary_add' (unary_add' hqr_pt hsE_x_pt) (const 1))))
  have hℓ_pt : ComputableInPolyTime ℓ encBits encUnary := by
    open ComputableInPolyTime in
    exact unary_add'
      (unary_add' (unary_mul' (const 2) hLW_pt) (unary_mul' (const 2) hLE_pt)) (const 2)
  have hquery_pt : ComputableInPolyTime query (encProd encBits encBits) (Boolean.encCircuit 1) := by
    open ComputableInPolyTime in
    let encP := encProd encBits encBits
    have hB_circ : ComputableInPolyTime
        (fun p : List Bool × List Bool => (⟨q p.1, B_fn p⟩ : Σ n, Circuit Boolean.signature n 1))
        encP (Boolean.encCircuit 1) :=
      SuccinctVerifier.computableInPolyTime_certificateCircuit
        (hq.comp (fst encBits encBits)) (hr.comp (fst encBits encBits))
        (hs_pt.comp (fst encBits encBits)) (hD.comp (fst encBits encBits))
        (Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp (snd encBits encBits))
    have hB_code : ComputableInPolyTime (fun p : List Bool × List Bool => (B_fn p).code)
        encP Boolean.encCode :=
      (Circuit.computableInPolyTime_arity_code (σ := Boolean.signature) Boolean.encOp 1).snd'.comp
        hB_circ
    have hqP : ComputableInPolyTime (fun p : List Bool × List Bool => q p.1) encP encUnary :=
      hq.comp (fst encBits encBits)
    have hsE_pt : ComputableInPolyTime (fun p : List Bool × List Bool => sE_bd p.1.length)
        encP encUnary :=
      hsE_x_pt.comp (fst encBits encBits)
    have hdE_pt : ComputableInPolyTime (fun p : List Bool × List Bool => dE_bd p.1.length)
        encP encUnary := by
      have hlog_pt : ComputableInPolyTime (fun p : List Bool × List Bool => Nat.log 2 p.1.length)
          encP encUnary :=
        binary_log_two.comp (unary_to_binary.comp (length_bits.comp (fst encBits encBits)))
      exact unary_mul' (const cE_tot) ((unary_pow k).comp (unary_add' hlog_pt (const 1)))
    have hver := computableInPolyTime_verifyAndOutputCertBM B_fn hqP hB_code hsE_pt hdE_pt
    have hdrop_arg : ComputableInPolyTime
        (fun p : List Bool × List Bool => (p, dropDelimited p.2)) encP (encProd encP encBits) :=
      id'.prod
        (Internal.DecoderWords.dropDelimited_degree.computableInPolyTime.comp (snd encBits encBits))
    have hQunpad : ComputableInPolyTime
        (fun p : List Bool × List Bool => (⟨q p.1, Q_unpad p⟩ : Σ n, Circuit Boolean.signature n 1))
        encP (Boolean.encCircuit 1) :=
      hver.comp hdrop_arg
    exact computableInPolyTime_padInputsBM hqP (hlen1.comp (fst encBits encBits)) hQunpad
  have hB_sz (x w : List Bool) : (B_fn (x, w)).size ≤ S_B x.length := by
    have h1 := SuccinctVerifier.size_certificateCircuit_le (D x) (s_cap x) (undelimit w)
    have h2 := hD_sz x
    dsimp only [B_fn, S_B, s_cap] at h1 ⊢; omega
  have hq_sz_pb : PolynomiallyBounded (fun n => 2 * sE_bd n + 8 * S_B n + 2) := by fun_prop
  obtain ⟨d_s, hd_s⟩ := exists_pow_of_poly_at_ge_one hq_sz_pb
  let c_d : ℕ := cE_tot + eB + 5
  have hq_size (x w : List Bool) : (query (x, w)).2.size ≤ ((query (x, w)).1 + 1) ^ d_s := by
    have h1 : (query (x, w)).2.size = (Q_unpad (x, w)).size := size_padInputsBM _ _
    dsimp only [Q_unpad] at h1
    have h2 := size_verifyAndOutputCertBM_le (B_fn (x, w)) (sE_bd x.length) (dE_bd x.length)
      (dropDelimited w)
    have h3 := hB_sz x w
    have hm : x.length + 1 ≤ (query (x, w)).1 := le_max_right (q x) (x.length + 1)
    exact (by omega : (query (x, w)).2.size ≤ 2 * sE_bd x.length + 8 * S_B x.length + 2).trans
      (hd_s x.length _ hm)
  have hq_depth (x w : List Bool) :
      (query (x, w)).2.depth ≤ c_d * (Nat.log 2 (query (x, w)).1 + 1) ^ k := by
    have h1 := (depth_padInputsBM_le (Q_unpad (x, w)) (x.length + 1)).trans
      (depth_verifyAndOutputCertBM_le (B_fn (x, w)) (sE_bd x.length) (dE_bd x.length)
        (dropDelimited w))
    have hclog : Nat.clog 2 (B_fn (x, w)).size ≤ eB * (Nat.log 2 x.length + 1) :=
      (Nat.clog_mono_right 2 (hB_sz x w)).trans (heB x.length)
    have hcomb := polylog_depth_combine (cE_tot := cE_tot) (eB := eB) hk
      ((Nat.le_succ _).trans (le_max_right (q x) (x.length + 1)) : x.length ≤ (query (x, w)).1)
    dsimp only [query, c_d, dE_bd] at h1 hcomb ⊢; omega
  obtain ⟨sat, T_sat, S_sat, hsatO, hsat_spec, hsat_time⟩ := hSAT d_s c_d
  obtain ⟨M_sat, hM_sat⟩ := hsat_time ((c + 1) + e + 3)
  obtain ⟨Tℓ, Sℓ, hTℓ, _, hLO⟩ := hℓ_pt.exists_computableInO
  obtain ⟨Tq, Sq, hTq, _, hqO⟩ := hquery_pt.exists_computableInO
  have hlang : {x : List Bool | ∃ w : List Bool, w.length = ℓ x ∧
      !sat (query (x, w)) = true} = H := by
    ext x
    change (∃ w : List Bool, w.length = ℓ x ∧ !sat (query (x, w)) = true) ↔ x ∈ H
    have hsat_iff (w : List Bool) :
        (!sat (query (x, w)) = true) ↔
          ∃ E : Circuit Boolean.signature (q x) (B_fn (x, w)).size,
            decodeWireEvalBM (q x) (B_fn (x, w)).size (sE_bd x.length) (dE_bd x.length)
                (dropDelimited w) = some E ∧
            E.eval Boolean.interpretation = (B_fn (x, w)).program.eval Boolean.interpretation ∧
            (⟨q x, B_fn (x, w)⟩ ∉ CircuitSAT) := by
      have h1 : !sat (query (x, w)) = true ↔ sat (query (x, w)) ≠ true := by
        cases sat (query (x, w)) <;> decide
      rw [h1, ne_eq, hsat_spec (query (x, w)) (hq_size x w) (hq_depth x w)]
      change (⟨max (q x) (x.length + 1), padInputsBM (Q_unpad (x, w)) (x.length + 1)⟩ ∉
          CircuitSAT) ↔ _
      rw [padInputsBM_notMem_CircuitSAT_iff]
      exact not_mem_CircuitSAT_verifyAndOutputCertBM_iff (B_fn (x, w)) (sE_bd x.length)
        (dE_bd x.length) (dropDelimited w)
    constructor
    · rintro ⟨w, -, hacc⟩
      obtain ⟨_, -, -, hB_unsat⟩ := (hsat_iff w).mp hacc
      obtain ⟨W, -, hWsat⟩ :=
        (SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff (D x) (s_cap x)
          (undelimit w)).mp hB_unsat
      exact (hred x).mpr ⟨_, hWsat⟩
    · intro hxH
      obtain ⟨W, hWsz, hWsat⟩ := hs_wit x hxH
      have hW_cap : W.size ≤ s_cap x := hWsz.trans (hCs x.length)
      let uW := Boolean.certificate (r x) (s_cap x) W.code.1 (W.outputs 0).toNat
      have hlenW : uW.length ≤ L_W x.length := by
        have h1 := Boolean.length_certificate_code W hW_cap
        have h2 := Boolean.certLength_le_three_mul_sq (r x) (s_cap x)
        have hrx := hlin r hr_le x
        dsimp only [uW, L_W, s_cap] at h1 h2 ⊢
        have hsq : (r x + Cs * (x.length + 1) ^ ds + 1) ^ 2 ≤
            (qr_bd x.length + Cs * (x.length + 1) ^ ds + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        omega
      let B : Circuit Boolean.signature (q x) 1 :=
        SuccinctVerifier.certificateCircuit (D x) (s_cap x) uW
      have hB_size : B.size ≤ S_B x.length := by
        have h1 := SuccinctVerifier.size_certificateCircuit_le (D x) (s_cap x) uW
        have h2 := hD_sz x
        dsimp only [B, S_B, s_cap] at h1 ⊢; omega
      have hqx_bd : q x ≤ qr_bd x.length := hlin q hq_le x
      obtain ⟨E, hE_eval, hE_sz, hE_dep, hE_len⟩ :=
        exists_wireEvaluatorBM_of_evalCircuits hsE_mono hdE_mono hEval B
      have hN_le : q x + 124 * (B.size + 1) * (q x + B.size + 2) ≤ N_max x.length := by
        dsimp only [N_max]; gcongr
      have hE_sz' : E.size ≤ sE_bd x.length := by
        refine hE_sz.trans ?_
        have := hsE_mono hN_le
        dsimp only [sE_bd]; gcongr
      have hE_dep' : E.depth ≤ dE_bd x.length :=
        (hE_dep.trans (Nat.add_le_add_right (hdE_mono hN_le) 1)).trans
          (polylog_mul_add_one_le (k := k) (cE := cE) (heN x.length))
      have hE_len' : (Boolean.encCode E.code).length ≤ L_E x.length := by
        refine hE_len.trans ?_
        have hSE : B.size * (sE_fn (q x + 124 * (B.size + 1) * (q x + B.size + 2)) + 2) ≤
            sE_bd x.length := by
          have := hsE_mono hN_le
          dsimp only [sE_bd]; gcongr
        dsimp only [L_E]; gcongr
      let uE := delimit (Boolean.encCode E.code)
      let pref := delimit uW ++ uE
      have hpref_len : pref.length ≤ ℓ x := by
        simp only [pref, uE, List.length_append, length_delimit, ℓ]; omega
      let w := pref ++ List.replicate (ℓ x - pref.length) false
      have hw_len : w.length = ℓ x := by
        simp only [w, List.length_append, List.length_replicate]; omega
      have hunf_w : undelimit w = uW := by
        simp only [w, pref, List.append_assoc, undelimit_delimit_append]
      have hdrop_w : dropDelimited w = uE ++ List.replicate (ℓ x - pref.length) false := by
        simp only [w, pref, List.append_assoc, dropDelimited_delimit_append]
      have hB_eq : B_fn (x, w) = B := by dsimp only [B_fn, B]; rw [hunf_w]
      refine ⟨w, hw_len, (hsat_iff w).mpr ?_⟩
      rw [hB_eq, hdrop_w]
      refine ⟨E, decodeWireEvalBM_frame_append E hE_sz' hE_dep' _, hE_eval, ?_⟩
      exact (SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff (D x) (s_cap x) uW).mpr
        ⟨W, by simpa only [List.append_nil] using
          SuccinctVerifier.decodeCertificate_certificate_append W hW_cap [], hWsat⟩
  have hLW_pb : PolynomiallyBounded L_W := by dsimp only [L_W]; fun_prop
  have hLE_pb : PolynomiallyBounded L_E := by dsimp only [L_E]; fun_prop
  let ℓ_of (n : ℕ) : ℕ := 2 * L_W n + 2 * L_E n + 2
  exact mem_NTIME_div_pow_of_sat_query (ℓ_of := ℓ_of) (by dsimp only [ℓ_of]; fun_prop)
    hTℓ hTq hLO hqO hsatO hq_le (fun _ _ => rfl)
    (fun x w hMs => hM_sat _ hMs (hq_size x w) (hq_depth x w)) hlang

/-- **Williams's Theorem 1.2 witness-circuit hardness for `NCᵏ` (`k ≥ 1`)**: if
`circuitEvalLanguage ∈ NC k` and `HasSuperpolySavingsNCSAT k`, some `H ∈ NTIME(2 ^ n)` has a
quasilinear succinct 3-CNF decoder whose witnesses require superpolynomial De Morgan circuits. -/
theorem exists_hard_deMorgan_witness_of_circuitEval_mem_NC_of_fast_NC_SAT
    {k : ℕ} (hk : 1 ≤ k) (hEval_NC : circuitEvalLanguage ∈ NC k)
    (hSAT : HasSuperpolySavingsNCSAT k) :
    ∃ (H : Set (List Bool)) (q r : List Bool → ℕ)
      (D : ∀ x : List Bool, Circuit Boolean.signature (q x) (3 * (r x + 1))),
      H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      ComputableInPolyTime q encBits encUnary ∧
      ComputableInPolyTime r encBits encUnary ∧
      ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
      (∀ x, q x ≤ r x) ∧
      (∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) ∧
      ∀ s : Polynomial ℕ, ∃ x ∈ H,
        ∀ f : BitString (r x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
          s.eval x.length < complexity Boolean.interpretation (single f) := by
  obtain ⟨e, H, q, r, D, c, hH_mem, hH_not, hq, hr, hD, hqr, hq_le, hr_le, hD_sz, hred, -⟩ :=
    exists_hard_NTIME_quasilinear_padded
  refine ⟨H, q, r, D, hH_mem, hq, hr, hD, hqr, hred, fun s => ?_⟩
  by_contra! hsmall
  refine hH_not (mem_NTIME_div_pow_of_poly_witness_of_fast_NC_SAT hk hEval_NC hSAT e D c hq hr hD
    hq_le hr_le hD_sz hred (s := fun n => s.eval n) (poly_eval_polynomiallyBounded s)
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
  obtain ⟨e, H, q, r, D, c, _, hH_not, hq, hr, hD, _, hq_le, hr_le, hD_sz, hred, hWL_ENP⟩ :=
    exists_hard_NTIME_quasilinear_padded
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
  obtain ⟨H, q, r, D, _, hq, hr, hD, hqr, hred, hhard⟩ :=
    exists_hard_deMorgan_witness_of_circuitEval_mem_NC_of_fast_NC_SAT hk hEval_NC hSAT
  obtain ⟨s, hs⟩ := exists_poly_witness_of_NEXP_subset_PPolyOn hNEXP_PPoly D hq hr hD
    (fun x => (hqr x).trans (Nat.le_add_right _ 2)) hred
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

/-- **Williams's `NEXP ⊄ ⋃ k, NC k` (`NC/poly`) from fast `NCᵏ`-`CircuitSAT` for all `k ≥ 1`**. -/
theorem exists_mem_NEXP_notMem_iUnion_NC_of_fast_NC_SAT
    (hSAT : ∀ k : ℕ, 1 ≤ k → HasSuperpolySavingsNCSAT k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ ⋃ k, NC k := by
  by_contra hAll; push Not at hAll
  have hEval_u : circuitEvalLanguage ∈ ⋃ k, NC k :=
    hAll circuitEvalLanguage (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P)))
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hEval_u
  have hEval_NC : circuitEvalLanguage ∈ NC (max k₀ 1) := NC_mono (le_max_left k₀ 1) hk₀
  have hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits := fun L hL => by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hAll L hL)
    exact mem_PPolyOn_encBits_iff.mpr (NC_subset_PPoly k hk)
  obtain ⟨H, q, r, D, _, hq, hr, hD, hqr, hred, hhard⟩ :=
    exists_hard_deMorgan_witness_of_circuitEval_mem_NC_of_fast_NC_SAT (le_max_right k₀ 1) hEval_NC
      (hSAT (max k₀ 1) (le_max_right k₀ 1))
  obtain ⟨s, hs⟩ := exists_poly_witness_of_NEXP_subset_PPolyOn hNEXP_PPoly D hq hr hD
    (fun x => (hqr x).trans (Nat.le_add_right _ 2)) hred
  obtain ⟨x, hxH, hgt⟩ := hhard s
  obtain ⟨f, hf_sat, hf_le⟩ := hs x hxH
  exact (not_lt_of_ge hf_le) (hgt f hf_sat)

end ExactSATBridges

/-! ### 5. PCP-free IKW-Regime Subexponential White-Box `CAPP` Lower Bounds -/

section SubexpCAPPBridges

/-- **PCP-free IKW-regime subexponential white-box `CAPP` implies `NEXP ⊄ P/poly`**
([ImpagliazzoKabanetsWigderson2002]): `±(1 / 6)`-error white-box `CAPP` in time and space
`O(2 ^ Nat.nthRoot r_exp n)` for all `d_s` and `r_exp ≥ 1` implies `NEXP ⊄ P/poly`. -/
theorem exists_mem_NEXP_notMem_PPoly_of_forall_subexp_CAPP
    (hCAPP : HasForallSubexpDeMorganCAPP) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  classical
  by_contra hAll; push Not at hAll
  have hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits := fun L hL =>
    mem_PPolyOn_encBits_iff.mpr (hAll L hL)
  obtain ⟨q_ma, p_ma, C_ma, C_v, hC_code, hC_sz, hC_gap⟩ :=
    exists_amplified_MA_circuit_expLazyDiagonal hNEXP_PPoly
  have hq_pb : PolynomiallyBounded (fun n => q_ma.eval n) := poly_eval_polynomiallyBounded q_ma
  have hp_pb : PolynomiallyBounded (fun n => p_ma.eval n + n + 1) :=
    ((poly_eval_polynomiallyBounded p_ma).add (by fun_prop)).add (PolynomiallyBounded.const 1)
  obtain ⟨C_p, d_p, hCp⟩ := polynomiallyBounded_iff_le.mp hp_pb
  obtain ⟨C_q, d_q, hCq_bd⟩ := polynomiallyBounded_iff_le.mp hq_pb
  let sz_bd (n : ℕ) : ℕ := C_v * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ C_v + C_v
  obtain ⟨d_s, hd_s⟩ := exists_pow_of_poly_at_ge_one (f := sz_bd) (by dsimp only [sz_bd]; fun_prop)
  obtain ⟨est, T_est, C_est, hestO, hest_spec⟩ := hCAPP d_s (d_p + 2) (by omega)
  let mkCirc (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    let u := delimit p.1 ++ p.2
    ⟨p_ma.eval (undelimit u).length + (undelimit u).length + 1, C_ma u⟩
  have hmk_pt : ComputableInPolyTime mkCirc (encProd encBits encBits) (Boolean.encCircuit 1) := by
    open ComputableInPolyTime in
    let encP := encProd encBits encBits
    have hu : ComputableInPolyTime (fun p : List Bool × List Bool => delimit p.1 ++ p.2)
        encP encBits := of_eq fun _ => rfl
    have hx := Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp hu
    have hxlen := length_bits.comp hx
    have hq_u := unary_add' (unary_add' ((unary_eval p_ma).comp hxlen) hxlen) (const 1)
    exact (hq_u.prod (hC_code.comp hu)).of_enc_eq fun p => by
      rw [Boolean.encCircuit_apply]; rfl
  have hcmp_pt : ComputableInPolyTime (fun q : ℚ => decide ((1 : ℚ) / 2 ≤ q)) encRat encBool :=
    ComputableInPolyTime.rat_le' (ComputableInPolyTime.const ((1 : ℚ) / 2))
      ComputableInPolyTime.id'
  have hℓ_pt : ComputableInPolyTime (fun x : List Bool => q_ma.eval x.length) encBits encUnary :=
    (ComputableInPolyTime.unary_eval q_ma).comp
      ((ComputableInPolyTime.encoding_length encBits).of_enc_eq fun _ => rfl)
  obtain ⟨Tℓ, Sℓ, hTℓ, _, hLO⟩ := hℓ_pt.exists_computableInO
  obtain ⟨Tm, Sm, hTm, _, hmkO⟩ := hmk_pt.exists_computableInO
  obtain ⟨Tc, Sc, hTc, _, hcmpO⟩ := hcmp_pt.exists_computableInO
  obtain ⟨C_len, hC_len⟩ := hestO.length_le
  have hVO := hcmpO.comp (hestO.comp hmkO)
  have hsz_ok (x y : List Bool) (hy : y.length = q_ma.eval x.length) :
      (mkCirc (x, y)).2.size ≤ ((mkCirc (x, y)).1 + 1) ^ d_s := by
    have h1 := hC_sz (delimit x ++ y)
    have hulen : (delimit x ++ y).length ≤ 2 * x.length + 1 + C_q * (x.length + 1) ^ d_q := by
      rw [List.length_append, length_delimit, hy]; have := hCq_bd x.length; omega
    have h2 : (mkCirc (x, y)).2.size ≤ sz_bd x.length := h1.trans (by dsimp only [sz_bd]; gcongr)
    have hm : x.length + 1 ≤ (mkCirc (x, y)).1 := by
      simp only [mkCirc, undelimit_delimit_append]; omega
    exact h2.trans (hd_s x.length _ hm)
  have hlang : {x : List Bool | ∃ y : List Bool, y.length = q_ma.eval x.length ∧
      decide ((1 : ℚ) / 2 ≤ est (mkCirc (x, y))) = true} = expLazyDiagonal 1 := by
    ext x
    change (∃ y : List Bool, y.length = q_ma.eval x.length ∧
      decide ((1 : ℚ) / 2 ≤ est (mkCirc (x, y))) = true) ↔ x ∈ expLazyDiagonal 1
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨y, hy, hge⟩
      by_contra hxnot
      have hgap := (hC_gap x).2 hxnot y hy
      have herr := (hest_spec (mkCirc (x, y)) (hsz_ok x y hy)).1
      have h2eq : (2 : ℚ) ^ (mkCirc (x, y)).1 = (2 : ℚ) ^ (p_ma.eval x.length + x.length + 1) :=
        congrArg ((2 : ℚ) ^ ·) (by simp only [mkCirc, undelimit_delimit_append])
      rw [h2eq] at herr
      have habs := (abs_le.mp herr).2; linarith
    · intro hxH
      obtain ⟨y, hy, hgap⟩ := (hC_gap x).1 hxH
      refine ⟨y, hy, ?_⟩
      have herr := (hest_spec (mkCirc (x, y)) (hsz_ok x y hy)).1
      have h2eq : (2 : ℚ) ^ (mkCirc (x, y)).1 = (2 : ℚ) ^ (p_ma.eval x.length + x.length + 1) :=
        congrArg ((2 : ℚ) ^ ·) (by simp only [mkCirc, undelimit_delimit_append])
      rw [h2eq] at herr
      have habs := (abs_le.mp herr).1; linarith
  obtain ⟨Cℓ, dℓ, hCℓ⟩ := hTℓ.exists_le
  obtain ⟨Cm, dm, hCm⟩ := hTm.exists_le
  obtain ⟨Cc, dc, hCc⟩ := hTc.exists_le
  let p_pre (n : ℕ) : ℕ :=
    n + Cℓ * (n + 1) ^ dℓ + Cm * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ dm + 4
  have hev1 : ∀ᶠ n : ℕ in atTop, 2 * p_pre n < 2 ^ n :=
    PolynomiallyBounded.eventually_lt_two_pow (by dsimp only [p_pre]; fun_prop)
  let K_sub : ℕ := 2 * (C_est + Cc * (C_len * (2 * C_est + 2) + 2) ^ dc + 2)
  have hev2 := eventually_poly_two_pow_nthRoot_le_two_pow C_p d_p K_sub (max dc 1)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev1.and hev2)
  have hH_in : expLazyDiagonal 1 ∈ NTIME encBits (fun n => 2 ^ n) := by
    rw [← hlang]
    refine setOf_exists_mem_NTIME_of_eventually (ℓ_len := fun n => q_ma.eval n)
      (M₀ := M₀) (C₀ := 2) hLO hVO fun x y hbig hy => ?_
    change x.length + Tℓ x + (Tm (x, y) + T_est (mkCirc (x, y)) + Tc (est (mkCirc (x, y)))) ≤ _
    obtain ⟨hpre_lt, hsub_le⟩ := hM₀ x.length hbig
    have h1 : Tℓ x ≤ Cℓ * (x.length + 1) ^ dℓ := by simpa only [encBits_apply] using hCℓ x
    have h2 : Tm (x, y) ≤ Cm * (2 * x.length + 1 + C_q * (x.length + 1) ^ d_q + 1) ^ dm := by
      have hlen_p : (encProd encBits encBits (x, y)).length + 1 ≤
          2 * x.length + 1 + C_q * (x.length + 1) ^ d_q + 1 := by
        simp only [length_encProd, encBits_apply, hy]; have := hCq_bd x.length; omega
      exact (hCm (x, y)).trans (Nat.mul_le_mul_left Cm (Nat.pow_le_pow_left hlen_p dm))
    have hTest : T_est (mkCirc (x, y)) ≤
        C_est * 2 ^ Nat.nthRoot (d_p + 2) (C_p * (x.length + 1) ^ d_p) + C_est := by
      have hT := (hest_spec (mkCirc (x, y)) (hsz_ok x y hy)).2
      have hq_le : (mkCirc (x, y)).1 ≤ C_p * (x.length + 1) ^ d_p := by
        simpa only [mkCirc, undelimit_delimit_append] using hCp x.length
      exact hT.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left C_est (Nat.pow_le_pow_right two_pos
          (nthRoot_mono (by omega : d_p + 2 ≠ 0) hq_le))) C_est)
    set A := 2 ^ Nat.nthRoot (d_p + 2) (C_p * (x.length + 1) ^ d_p)
    have hTc_bd : Tc (est (mkCirc (x, y))) ≤
        Cc * (C_len * (2 * C_est + 2) + 2) ^ dc * (A + 1) ^ max dc 1 := by
      have hlen_r : (encRat (est (mkCirc (x, y)))).length + 1 ≤
          (C_len * (2 * C_est + 2) + 2) * (A + 1) := by
        have hl := hC_len (mkCirc (x, y))
        have hA1 : 1 ≤ A := Nat.one_le_two_pow
        nlinarith only [hl, hTest, hA1]
      have hpow : ((encRat (est (mkCirc (x, y)))).length + 1) ^ dc ≤
          (C_len * (2 * C_est + 2) + 2) ^ dc * (A + 1) ^ max dc 1 :=
        ((Nat.pow_le_pow_left hlen_r dc).trans_eq (mul_pow _ _ _)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos A) (le_max_left dc 1)))
      exact (hCc _).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cc hpow)
    have hTest_pow : T_est (mkCirc (x, y)) ≤ C_est * (A + 1) ^ max dc 1 := by
      have h1 : A + 1 ≤ (A + 1) ^ max dc 1 := Nat.le_self_pow (by omega) (A + 1)
      have := Nat.mul_le_mul_left C_est h1
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    have hsub_tot : T_est (mkCirc (x, y)) + Tc (est (mkCirc (x, y))) ≤ 2 ^ x.length := by
      have hK : C_est + Cc * (C_len * (2 * C_est + 2) + 2) ^ dc ≤ K_sub := by
        dsimp only [K_sub]; omega
      have hmul := Nat.mul_le_mul_right ((A + 1) ^ max dc 1) hK
      rw [Nat.add_mul] at hmul
      exact (by omega : T_est (mkCirc (x, y)) + Tc (est (mkCirc (x, y))) ≤
        K_sub * (A + 1) ^ max dc 1).trans hsub_le
    have hpre_x : x.length + Tℓ x + Tm (x, y) ≤ p_pre x.length := by dsimp only [p_pre]; omega
    omega
  exact expLazyDiagonal_notMem_NTIME 1 (by simpa only [one_mul] using hH_in)

/-- **PCP-free IKW-regime subexponential `NCᵏ`-`CAPP` implies `NEXP ⊄ NCᵏ`** (`k ≥ 1`;
[ImpagliazzoKabanetsWigderson2002]; [Williams2014], Lemma 3.1): `±(1 / 6)`-error white-box
`NCᵏ`-`CAPP` in time and space `O(2 ^ Nat.nthRoot r_exp n)` for all `d_s`, `c_d`, and `r_exp ≥ 1`
implies `NEXP ⊄ NC k`. -/
theorem exists_mem_NEXP_notMem_NC_of_forall_subexp_NC_CAPP {k : ℕ} (hk : 1 ≤ k)
    (hCAPP : HasForallSubexpNCCAPP k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ NC k := by
  classical
  by_contra hAll; push Not at hAll
  have hEval_NC : circuitEvalLanguage ∈ NC k :=
    hAll circuitEvalLanguage (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P)))
  have hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits := fun L hL =>
    mem_PPolyOn_encBits_iff.mpr (NC_subset_PPoly k (hAll L hL))
  obtain ⟨cE, CE, dE_exp, hsE_mono, hdE_mono, hEval⟩ := exists_monotone_eval_NC hEval_NC
  let sE_fn (N : ℕ) : ℕ := CE * (N + 1) ^ dE_exp
  let dE_fn (N : ℕ) : ℕ := cE * (Nat.log 2 N + 1) ^ k
  obtain ⟨q_ma, p_ma, C_ma, C_v, hC_code, hC_sz, hC_gap⟩ :=
    exists_amplified_MA_circuit_expLazyDiagonal hNEXP_PPoly
  have hq_pb : PolynomiallyBounded (fun n => q_ma.eval n) := poly_eval_polynomiallyBounded q_ma
  have hp_pb : PolynomiallyBounded (fun n => p_ma.eval n + n + 1) :=
    ((poly_eval_polynomiallyBounded p_ma).add (by fun_prop)).add (PolynomiallyBounded.const 1)
  obtain ⟨C_p, d_p, hCp⟩ := polynomiallyBounded_iff_le.mp hp_pb
  obtain ⟨C_q, d_q, hCq_bd⟩ := polynomiallyBounded_iff_le.mp hq_pb
  let P_bd (n : ℕ) : ℕ := C_p * (n + 1) ^ d_p
  let S_B (n : ℕ) : ℕ := C_v * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ C_v + C_v
  let N_max (n : ℕ) : ℕ := P_bd n + 124 * (S_B n + 1) * (P_bd n + S_B n + 2)
  let sE_bd (n : ℕ) : ℕ := S_B n * (sE_fn (N_max n) + 2)
  have hP_pb : PolynomiallyBounded P_bd := by dsimp only [P_bd]; fun_prop
  have hSB_pb : PolynomiallyBounded S_B := by dsimp only [S_B]; fun_prop
  have hNmax_pb : PolynomiallyBounded N_max := by dsimp only [N_max]; fun_prop
  have hsEbd_pb : PolynomiallyBounded sE_bd := by dsimp only [sE_bd, sE_fn]; fun_prop
  obtain ⟨eN, heN⟩ := log_poly_le_mul_log hNmax_pb
  obtain ⟨eB, heB⟩ := PolynomiallyBounded.exists_clog_le_mul_log hSB_pb
  let cE_tot : ℕ := cE * eN ^ k + 1
  let dE_bd (n : ℕ) : ℕ := cE_tot * (Nat.log 2 n + 1) ^ k
  let L_E (n : ℕ) : ℕ := (sE_bd n + S_B n + 1) * (48 + 22 * (P_bd n + sE_bd n + 1))
  let ℓ (x : List Bool) : ℕ := q_ma.eval x.length + (2 * L_E x.length + 1)
  have hsz_tot_pb : PolynomiallyBounded (fun n => sE_bd n + 8 * S_B n + 2) := by fun_prop
  obtain ⟨d_s, hd_s⟩ := exists_pow_of_poly_at_ge_one hsz_tot_pb
  let c_d : ℕ := cE_tot + eB + 5
  obtain ⟨est, T_est, C_est, hestO, hest_spec⟩ := hCAPP d_s c_d (d_p + 2) (by omega)
  let pairU (p : List Bool × List Bool) : List Bool :=
    delimit p.1 ++ p.2.take (q_ma.eval p.1.length)
  let q_u (p : List Bool × List Bool) : ℕ :=
    p_ma.eval (undelimit (pairU p)).length + (undelimit (pairU p)).length + 1
  let B_fn (p : List Bool × List Bool) : Circuit Boolean.signature (q_u p) 1 :=
    C_ma (pairU p)
  let badCirc (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    ⟨q_u p, verifyCircuitBM (B_fn p) (sE_bd p.1.length) (dE_bd p.1.length)
      (p.2.drop (q_ma.eval p.1.length))⟩
  let outCirc (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    ⟨q_u p, outputCircuitBM (B_fn p) (sE_bd p.1.length) (dE_bd p.1.length)
      (p.2.drop (q_ma.eval p.1.length))⟩
  have hlen_x : ComputableInPolyTime List.length encBits encUnary :=
    (ComputableInPolyTime.encoding_length encBits).of_enc_eq fun _ => rfl
  have hlen1_x : ComputableInPolyTime (fun x : List Bool => x.length + 1) encBits encUnary :=
    ComputableInPolyTime.unary_add' hlen_x (ComputableInPolyTime.const 1)
  have hP_x_pt : ComputableInPolyTime (fun x : List Bool => P_bd x.length) encBits encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const C_p)
      ((ComputableInPolyTime.unary_pow d_p).comp hlen1_x)
  have hSB_x_pt : ComputableInPolyTime (fun x : List Bool => S_B x.length) encBits encUnary := by
    open ComputableInPolyTime in
    have hcq := unary_mul' (const C_q) ((unary_pow d_q).comp hlen1_x)
    have hin :=
      unary_add' (unary_add' (unary_add' (unary_mul' (const 2) hlen_x) (const 1)) hcq) (const 1)
    exact unary_add' (unary_mul' (const C_v) ((unary_pow C_v).comp hin)) (const C_v)
  have hNmax_x_pt :
      ComputableInPolyTime (fun x : List Bool => N_max x.length) encBits encUnary := by
    open ComputableInPolyTime in
    exact unary_add' hP_x_pt (unary_mul'
      (unary_mul' (const 124) (unary_add' hSB_x_pt (const 1)))
      (unary_add' (unary_add' hP_x_pt hSB_x_pt) (const 2)))
  have hsE_x_pt : ComputableInPolyTime (fun x : List Bool => sE_bd x.length) encBits encUnary := by
    open ComputableInPolyTime in
    have hfn :=
      unary_mul' (const CE) ((unary_pow dE_exp).comp (unary_add' hNmax_x_pt (const 1)))
    exact unary_mul' hSB_x_pt (unary_add' hfn (const 2))
  have hLE_x_pt : ComputableInPolyTime (fun x : List Bool => L_E x.length) encBits encUnary := by
    open ComputableInPolyTime in
    exact unary_mul' (unary_add' (unary_add' hsE_x_pt hSB_x_pt) (const 1))
      (unary_add' (const 48)
        (unary_mul' (const 22) (unary_add' (unary_add' hP_x_pt hsE_x_pt) (const 1))))
  have hℓ_pt : ComputableInPolyTime ℓ encBits encUnary := by
    open ComputableInPolyTime in
    exact unary_add' ((unary_eval q_ma).comp hlen_x)
      (unary_add' (unary_mul' (const 2) hLE_x_pt) (const 1))
  have hbad_out_pt :
      ComputableInPolyTime (fun p : List Bool × List Bool => (badCirc p, outCirc p))
        (encProd encBits encBits) (encProd (Boolean.encCircuit 1) (Boolean.encCircuit 1)) := by
    open ComputableInPolyTime in
    let encP := encProd encBits encBits
    obtain ⟨hu_p, hqu_pt, harg⟩ := computableInPolyTime_maPairSplit q_ma p_ma
    have hB_pt : ComputableInPolyTime (fun p => (B_fn p).code) encP Boolean.encCode :=
      hC_code.comp hu_p
    have hsE_pt : ComputableInPolyTime (fun p : List Bool × List Bool => sE_bd p.1.length)
        encP encUnary :=
      hsE_x_pt.comp (fst encBits encBits)
    have hdE_pt : ComputableInPolyTime (fun p : List Bool × List Bool => dE_bd p.1.length)
        encP encUnary := by
      have hlog_pt :=
        binary_log_two.comp (unary_to_binary.comp (length_bits.comp (fst encBits encBits)))
      exact unary_mul' (const cE_tot) ((unary_pow k).comp (unary_add' hlog_pt (const 1)))
    have hbad := (computableInPolyTime_verifyCircuitBM B_fn hqu_pt hB_pt hsE_pt hdE_pt).comp harg
    have hout := (computableInPolyTime_outputCircuitBM B_fn hqu_pt hB_pt hsE_pt hdE_pt).comp harg
    exact hbad.prod hout
  have hB_sz (x w : List Bool) : (B_fn (x, w)).size ≤ S_B x.length := by
    have h1 := hC_sz (pairU (x, w))
    have htake : (w.take (q_ma.eval x.length)).length ≤ C_q * (x.length + 1) ^ d_q :=
      (List.length_take_le _ _).trans (hCq_bd x.length)
    have hulen : (pairU (x, w)).length ≤ 2 * x.length + 1 + C_q * (x.length + 1) ^ d_q := by
      dsimp only [pairU]; rw [List.length_append, length_delimit]; omega
    exact h1.trans (by dsimp only [S_B]; gcongr)
  have hqu_eq (x w : List Bool) : q_u (x, w) = p_ma.eval x.length + x.length + 1 := by
    simp only [q_u, pairU, undelimit_delimit_append]
  have hbad_ok (x w : List Bool) :
      (badCirc (x, w)).2.size ≤ ((badCirc (x, w)).1 + 1) ^ d_s ∧
      (badCirc (x, w)).2.depth ≤ c_d * (Nat.log 2 (badCirc (x, w)).1 + 1) ^ k := by
    have hqu := hqu_eq x w
    have hm : x.length + 1 ≤ (badCirc (x, w)).1 := by dsimp only [badCirc]; omega
    constructor
    · have h1 := size_verifyCircuitBM_le (B_fn (x, w)) (sE_bd x.length) (dE_bd x.length)
        (w.drop (q_ma.eval x.length))
      have h2 := hB_sz x w
      exact (by dsimp only [badCirc]; omega :
        (badCirc (x, w)).2.size ≤ sE_bd x.length + 8 * S_B x.length + 2).trans (hd_s x.length _ hm)
    · have h1 := depth_verifyCircuitBM_le (B_fn (x, w)) (sE_bd x.length) (dE_bd x.length)
        (w.drop (q_ma.eval x.length))
      have hclog : Nat.clog 2 (B_fn (x, w)).size ≤ eB * (Nat.log 2 x.length + 1) :=
        (Nat.clog_mono_right 2 (hB_sz x w)).trans (heB x.length)
      have hcomb := polylog_depth_combine (cE_tot := cE_tot) (eB := eB) hk
        (by dsimp only [badCirc] at hm; omega : x.length ≤ q_u (x, w))
      dsimp only [badCirc, c_d, dE_bd] at h1 ⊢; omega
  have hout_ok (x w : List Bool) :
      (outCirc (x, w)).2.size ≤ ((outCirc (x, w)).1 + 1) ^ d_s ∧
      (outCirc (x, w)).2.depth ≤ c_d * (Nat.log 2 (outCirc (x, w)).1 + 1) ^ k := by
    have hqu := hqu_eq x w
    have hm : x.length + 1 ≤ (outCirc (x, w)).1 := by dsimp only [outCirc]; omega
    constructor
    · have h1 := size_outputCircuitBM_le (B_fn (x, w)) (sE_bd x.length) (dE_bd x.length)
        (w.drop (q_ma.eval x.length))
      exact (by dsimp only [outCirc]; omega :
        (outCirc (x, w)).2.size ≤ sE_bd x.length + 8 * S_B x.length + 2).trans (hd_s x.length _ hm)
    · have h1 := depth_outputCircuitBM_le (B_fn (x, w)) (sE_bd x.length) (dE_bd x.length)
        (w.drop (q_ma.eval x.length))
      have hcomb := polylog_depth_combine (cE_tot := cE_tot) (eB := eB) hk
        (by dsimp only [outCirc] at hm; omega : x.length ≤ q_u (x, w))
      dsimp only [outCirc, c_d, dE_bd] at h1 ⊢; omega
  obtain ⟨Tℓ, Sℓ, hTℓ, _, hLO⟩ := hℓ_pt.exists_computableInO
  obtain ⟨Tm, Sm, hTm, _, hmkO⟩ := hbad_out_pt.exists_computableInO
  obtain ⟨Tc, Sc, hTc, _, hchkO⟩ := computableInPolyTime_maPairCheck.exists_computableInO
  obtain ⟨C_len, hC_len⟩ := hestO.length_le
  have hpairEst :=
    (hestO.comp (ComputableInO.fst (Boolean.encCircuit 1) (Boolean.encCircuit 1))).prod
      (hestO.comp (ComputableInO.snd (Boolean.encCircuit 1) (Boolean.encCircuit 1)))
  have hVO := hchkO.comp (hpairEst.comp hmkO)
  have hlang : {x : List Bool | ∃ w : List Bool, w.length = ℓ x ∧
      maPairCheck (est (badCirc (x, w)), est (outCirc (x, w))) = true} = expLazyDiagonal 1 := by
    refine setOf_exists_maPairCheck_eq q_ma p_ma C_ma hC_gap L_E
      (fun p => (badCirc p).2.satCount Boolean.interpretation)
      (fun p => (outCirc p).2.satCount Boolean.interpretation)
      (fun p => est (badCirc p)) (fun p => est (outCirc p))
      (fun x w _ => satCount_outputCircuitBM_le_add_verifyCircuitBM (B_fn (x, w))
        (sE_bd x.length) (dE_bd x.length) (w.drop (q_ma.eval x.length)))
      (fun x w _ => by
        have h := (hest_spec (badCirc (x, w)) (hbad_ok x w).1 (hbad_ok x w).2).1
        rw [congrArg ((2 : ℚ) ^ ·) (hqu_eq x w)] at h
        have hR := (Rat.cast_le (K := ℝ)).mpr h
        simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
          Rat.cast_ofNat, Rat.cast_one] using hR)
      (fun x w _ => by
        have h := (hest_spec (outCirc (x, w)) (hout_ok x w).1 (hout_ok x w).2).1
        rw [congrArg ((2 : ℚ) ^ ·) (hqu_eq x w)] at h
        have hR := (Rat.cast_le (K := ℝ)).mpr h
        simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
          Rat.cast_ofNat, Rat.cast_one] using hR)
      fun x y hy_len => ?_
    let B := C_ma (delimit x ++ y)
    let qB :=
      p_ma.eval (undelimit (delimit x ++ y)).length + (undelimit (delimit x ++ y)).length + 1
    have hB_q : qB = p_ma.eval x.length + x.length + 1 := by
      simp only [qB, undelimit_delimit_append]
    have hB_size : B.size ≤ S_B x.length := by
      have h1 := hC_sz (delimit x ++ y)
      have hulen : (delimit x ++ y).length ≤ 2 * x.length + 1 + C_q * (x.length + 1) ^ d_q := by
        rw [List.length_append, length_delimit, hy_len]; have := hCq_bd x.length; omega
      exact h1.trans (by dsimp only [S_B]; gcongr)
    have hP_le : qB ≤ P_bd x.length := hB_q ▸ hCp x.length
    obtain ⟨E, hE_eval, hE_sz, hE_dep, hE_len⟩ :=
      exists_wireEvaluatorBM_of_evalCircuits hsE_mono hdE_mono hEval B
    have hN_le : qB + 124 * (B.size + 1) * (qB + B.size + 2) ≤ N_max x.length := by
      have hm1 : 124 * (B.size + 1) * (qB + B.size + 2) ≤
          124 * (S_B x.length + 1) * (P_bd x.length + S_B x.length + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 124 (Nat.add_le_add_right hB_size 1)) (by omega)
      dsimp only [N_max]; omega
    have hE_sz' : E.size ≤ sE_bd x.length :=
      hE_sz.trans (Nat.mul_le_mul hB_size (Nat.add_le_add_right (hsE_mono hN_le) 2))
    have hE_dep' : E.depth ≤ dE_bd x.length :=
      (hE_dep.trans (Nat.add_le_add_right (hdE_mono hN_le) 1)).trans
        (polylog_mul_add_one_le (k := k) (cE := cE) (heN x.length))
    have hE_len' : (Boolean.encCode E.code).length ≤ L_E x.length := by
      change (Boolean.encCode E.code).length ≤
        (B.size * (sE_fn (qB + 124 * (B.size + 1) * (qB + B.size + 2)) + 2) + B.size + 1) *
          (48 + 22 * (qB + B.size * (sE_fn (qB + 124 * (B.size + 1) * (qB + B.size + 2)) + 2) +
            1)) at hE_len
      have hSE : B.size * (sE_fn (qB + 124 * (B.size + 1) * (qB + B.size + 2)) + 2) ≤
          sE_bd x.length :=
        Nat.mul_le_mul hB_size (Nat.add_le_add_right (hsE_mono hN_le) 2)
      exact hE_len.trans (Nat.mul_le_mul (by omega)
        (Nat.add_le_add_left (Nat.mul_le_mul_left 22 (by omega)) 48))
    let uE := delimit (Boolean.encCode E.code)
    have huE_len : uE.length ≤ 2 * L_E x.length + 1 := by simp only [uE, length_delimit]; omega
    refine ⟨uE, huE_len, ?_⟩
    dsimp only
    set w := y ++ uE ++ List.replicate (2 * L_E x.length + 1 - uE.length) false
    have htake_w : w.take (q_ma.eval x.length) = y := by
      simp only [w, List.append_assoc, ← hy_len, List.take_left]
    have hdrop_w : w.drop (q_ma.eval x.length) =
        uE ++ List.replicate (2 * L_E x.length + 1 - uE.length) false := by
      simp only [w, List.append_assoc, ← hy_len, List.drop_left]
    have hpair_eq : pairU (x, w) = delimit x ++ y := by simp only [pairU, htake_w]
    have hsat_of_u (u : List Bool) (hu : u = delimit x ++ y) :
        (verifyCircuitBM (C_ma u) (sE_bd x.length) (dE_bd x.length)
            (w.drop (q_ma.eval x.length))).satCount Boolean.interpretation = 0 ∧
        (outputCircuitBM (C_ma u) (sE_bd x.length) (dE_bd x.length)
            (w.drop (q_ma.eval x.length))).satCount Boolean.interpretation =
          B.satCount Boolean.interpretation := by
      subst hu; rw [hdrop_w]
      have hdec := decodeWireEvalBM_frame_append E hE_sz' hE_dep'
        (List.replicate (2 * L_E x.length + 1 - uE.length) false)
      constructor
      · rw [verifyCircuitBM_eq_of_decode_eq_some B hdec, Circuit.satCount, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro idx _
        rw [(eval_verifyDeMorganBM_eq_false_iff B E idx).mpr (congrFun hE_eval idx)]; decide
      · rw [outputCircuitBM_eq_of_decode_eq_some B hdec]
        unfold Circuit.satCount
        congr 1; ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          eval_extractOutput0BM_of_eq B E (congrFun hE_eval idx)]
    exact hsat_of_u (pairU (x, w)) hpair_eq
  obtain ⟨Cℓ, dℓ, hCℓ⟩ := hTℓ.exists_le
  obtain ⟨Cm, dm, hCm⟩ := hTm.exists_le
  obtain ⟨Cc, dc, hCc⟩ := hTc.exists_le
  have hmk_len_pb : PolynomiallyBounded (fun n =>
      2 * (C_p * (n + 1) ^ d_p) + 1 +
        (sE_bd n + 8 * S_B n + 4) * (48 + 22 * (P_bd n + sE_bd n + 8 * S_B n + 4))) := by
    fun_prop
  obtain ⟨CLc, dLc, hCLc⟩ := polynomiallyBounded_iff_le.mp hmk_len_pb
  have hLE_pb : PolynomiallyBounded L_E := by dsimp only [L_E]; fun_prop
  let ℓ_of (n : ℕ) : ℕ := C_q * (n + 1) ^ d_q + (2 * L_E n + 1)
  let p_pre (n : ℕ) : ℕ :=
    n + Cℓ * (n + 1) ^ dℓ + Cm * (2 * n + 1 + ℓ_of n + 1) ^ dm +
      6 * (CLc * (n + 1) ^ dLc + 1) + 8
  have hev1 : ∀ᶠ n : ℕ in atTop, 2 * p_pre n < 2 ^ n :=
    PolynomiallyBounded.eventually_lt_two_pow (by dsimp only [p_pre, ℓ_of]; fun_prop)
  let K_sub : ℕ := 2 * (2 * C_est + Cc * (6 * C_len * (2 * C_est + 2) + 8) ^ dc + 4)
  have hev2 := eventually_poly_two_pow_nthRoot_le_two_pow C_p d_p K_sub (max dc 1)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev1.and hev2)
  let pairLen (p : List Bool × List Bool) : ℕ :=
    (encProd (Boolean.encCircuit 1) (Boolean.encCircuit 1) (badCirc p, outCirc p)).length
  have hH_in : expLazyDiagonal 1 ∈ NTIME encBits (fun n => 2 ^ n) := by
    rw [← hlang]
    refine setOf_exists_mem_NTIME_of_eventually
      (ℓ_len := fun n => q_ma.eval n + (2 * L_E n + 1)) (M₀ := M₀) (C₀ := 2) hLO hVO
      fun x w hbig hw => ?_
    change x.length + Tℓ x +
      (Tm (x, w) + (pairLen (x, w) + T_est (badCirc (x, w)) +
        (pairLen (x, w) + T_est (outCirc (x, w)))) +
        Tc (est (badCirc (x, w)), est (outCirc (x, w)))) ≤ _
    obtain ⟨hpre_lt, hsub_le⟩ := hM₀ x.length hbig
    have h1 : Tℓ x ≤ Cℓ * (x.length + 1) ^ dℓ := by simpa only [encBits_apply] using hCℓ x
    have h2 : Tm (x, w) ≤ Cm * (2 * x.length + 1 + ℓ_of x.length + 1) ^ dm := by
      have hlen_p : (encProd encBits encBits (x, w)).length + 1 ≤
          2 * x.length + 1 + ℓ_of x.length + 1 := by
        simp only [length_encProd, encBits_apply, hw, ℓ_of]
        have := hCq_bd x.length; omega
      exact (hCm (x, w)).trans (Nat.mul_le_mul_left Cm (Nat.pow_le_pow_left hlen_p dm))
    have hcl_bd (C : Σ n, Circuit Boolean.signature n 1) (h1 : C.1 ≤ P_bd x.length)
        (h2 : C.2.size ≤ sE_bd x.length + 8 * S_B x.length + 2) :
        (Boolean.encCircuit 1 C).length ≤ CLc * (x.length + 1) ^ dLc := by
      have hl1 := length_encCode_boolean_le C.2
      have hl2 :
          (Boolean.encCircuit 1 C).length = 2 * C.1 + 1 + (Boolean.encCode C.2.code).length := by
        rw [Boolean.encCircuit_apply, length_encProd, encUnary_apply, List.length_replicate]
      have hl3 : 2 * C.1 + 1 + (C.2.size + 1 + 1) * (48 + 22 * (C.1 + C.2.size + 1)) ≤
          2 * (C_p * (x.length + 1) ^ d_p) + 1 +
            (sE_bd x.length + 8 * S_B x.length + 4) *
              (48 + 22 * (P_bd x.length + sE_bd x.length + 8 * S_B x.length + 4)) := by
        dsimp only [P_bd] at h1 ⊢
        exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h1) 1)
          (Nat.mul_le_mul (by omega)
            (Nat.add_le_add_left (Nat.mul_le_mul_left 22 (by omega)) 48))
      exact (by omega : (Boolean.encCircuit 1 C).length ≤ _).trans (hCLc x.length)
    have hbad_len : (Boolean.encCircuit 1 (badCirc (x, w))).length ≤ CLc * (x.length + 1) ^ dLc :=
      hcl_bd (badCirc (x, w)) (by dsimp only [badCirc, P_bd]; rw [hqu_eq]; exact hCp x.length)
        (by
          have := size_verifyCircuitBM_le (B_fn (x, w)) (sE_bd x.length) (dE_bd x.length)
            (w.drop (q_ma.eval x.length))
          have := hB_sz x w; dsimp only [badCirc]; omega)
    have hout_len : (Boolean.encCircuit 1 (outCirc (x, w))).length ≤ CLc * (x.length + 1) ^ dLc :=
      hcl_bd (outCirc (x, w)) (by dsimp only [outCirc, P_bd]; rw [hqu_eq]; exact hCp x.length)
        (by
          have := size_outputCircuitBM_le (B_fn (x, w)) (sE_bd x.length) (dE_bd x.length)
            (w.drop (q_ma.eval x.length))
          dsimp only [outCirc]; omega)
    have hpair_len : pairLen (x, w) ≤ 3 * (CLc * (x.length + 1) ^ dLc) + 1 := by
      dsimp only [pairLen]; rw [length_encProd]; dsimp only; omega
    set A := 2 ^ Nat.nthRoot (d_p + 2) (C_p * (x.length + 1) ^ d_p)
    have hT_bd (C : Σ n, Circuit Boolean.signature n 1)
        (hok : C.2.size ≤ (C.1 + 1) ^ d_s ∧ C.2.depth ≤ c_d * (Nat.log 2 C.1 + 1) ^ k)
        (h1 : C.1 ≤ C_p * (x.length + 1) ^ d_p) : T_est C ≤ C_est * A + C_est :=
      (hest_spec C hok.1 hok.2).2.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left C_est (Nat.pow_le_pow_right two_pos
          (nthRoot_mono (by omega : d_p + 2 ≠ 0) h1))) C_est)
    have hTB := hT_bd (badCirc (x, w)) (hbad_ok x w)
      (by dsimp only [badCirc]; rw [hqu_eq]; exact hCp x.length)
    have hTO := hT_bd (outCirc (x, w)) (hout_ok x w)
      (by dsimp only [outCirc]; rw [hqu_eq]; exact hCp x.length)
    have hTc_bd : Tc (est (badCirc (x, w)), est (outCirc (x, w))) ≤
        Cc * (6 * C_len * (2 * C_est + 2) + 8) ^ dc * (A + 1) ^ max dc 1 := by
      have hlen_r :
          (encProd encRat encRat (est (badCirc (x, w)), est (outCirc (x, w)))).length + 1 ≤
            (6 * C_len * (2 * C_est + 2) + 8) * (A + 1) := by
        rw [length_encProd]; dsimp only
        have hl1 := hC_len (badCirc (x, w))
        have hl2 := hC_len (outCirc (x, w))
        have hA1 : 1 ≤ A := Nat.one_le_two_pow
        nlinarith only [hl1, hl2, hTB, hTO, hA1]
      have hpow :
          ((encProd encRat encRat (est (badCirc (x, w)), est (outCirc (x, w)))).length + 1) ^ dc ≤
            (6 * C_len * (2 * C_est + 2) + 8) ^ dc * (A + 1) ^ max dc 1 :=
        ((Nat.pow_le_pow_left hlen_r dc).trans_eq (mul_pow _ _ _)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos A) (le_max_left dc 1)))
      exact (hCc _).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cc hpow)
    have hsub_tot :
        T_est (badCirc (x, w)) + T_est (outCirc (x, w)) +
          Tc (est (badCirc (x, w)), est (outCirc (x, w))) ≤ 2 ^ x.length := by
      have hA_pow : A + 1 ≤ (A + 1) ^ max dc 1 := Nat.le_self_pow (by omega) (A + 1)
      have hTsum : T_est (badCirc (x, w)) + T_est (outCirc (x, w)) ≤
          2 * C_est * (A + 1) ^ max dc 1 := by
        have := Nat.mul_le_mul_left C_est hA_pow
        rw [Nat.mul_add, Nat.mul_one] at this
        rw [Nat.mul_assoc, two_mul]
        omega
      have hK : 2 * C_est + Cc * (6 * C_len * (2 * C_est + 2) + 8) ^ dc ≤ K_sub := by
        dsimp only [K_sub]; omega
      have hmul := Nat.mul_le_mul_right ((A + 1) ^ max dc 1) hK
      rw [Nat.add_mul] at hmul
      exact (by omega : _ ≤ K_sub * (A + 1) ^ max dc 1).trans hsub_le
    have hpre_x : x.length + Tℓ x + Tm (x, w) + 2 * pairLen (x, w) ≤ p_pre x.length := by
      dsimp only [p_pre]; omega
    omega
  exact expLazyDiagonal_notMem_NTIME 1 (by simpa only [one_mul] using hH_in)

/-- **PCP-free IKW-regime subexponential `NCᵏ`-`CAPP` for all `k ≥ 1` implies
`NEXP ⊄ ⋃ k, NC k`**. -/
theorem exists_mem_NEXP_notMem_iUnion_NC_of_forall_subexp_NC_CAPP
    (hCAPP : ∀ k : ℕ, 1 ≤ k → HasForallSubexpNCCAPP k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ ⋃ k, NC k := by
  by_contra hAll; push Not at hAll
  have hEval_u : circuitEvalLanguage ∈ ⋃ k, NC k :=
    hAll circuitEvalLanguage (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P)))
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hEval_u
  have hEval_NC : circuitEvalLanguage ∈ NC (max k₀ 1) := NC_mono (le_max_left k₀ 1) hk₀
  obtain ⟨cE, sE_raw, hsE_poly, hU⟩ := hEval_NC
  obtain ⟨CE, dE, hsE_le⟩ := polynomiallyBounded_iff_le.mp hsE_poly
  have hNEXP_NC :
      ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ NC (max k₀ 1) := by
    intro L hL
    obtain ⟨kL, hkL⟩ := Set.mem_iUnion.mp (hAll L hL)
    obtain ⟨Cfam, p, hp, hCfam⟩ := mem_PPoly_iff_exists_circuits.mp (NC_subset_PPoly kL hkL)
    let N_bd (n : ℕ) : ℕ := n + 124 * (p n + 1) * (n + p n + 2)
    have hN_pb : PolynomiallyBounded N_bd := by dsimp only [N_bd]; fun_prop
    obtain ⟨eN, heN⟩ := log_poly_le_mul_log hN_pb
    refine ⟨cE * eN ^ max k₀ 1 + 1, fun n => CE * (N_bd n + 1) ^ dE + 2, by fun_prop, fun n => ?_⟩
    obtain ⟨hCs, hCc⟩ := hCfam n
    let pref := evalPrefix (Cfam n)
    have hpref : pref.length + n ≤ N_bd n := by
      have h1 := length_evalPrefix_le (Cfam n)
      have hlog : Nat.log 2 (n + (Cfam n).size + 1) + 1 ≤ n + p n + 2 :=
        Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
      have h2 := h1.trans (Nat.mul_le_mul_left _ hlog)
      have h3 : 124 * ((Cfam n).size + 1) * (n + p n + 2) ≤ 124 * (p n + 1) * (n + p n + 2) := by
        gcongr
      dsimp only [N_bd, pref]; omega
    obtain ⟨U, hUc, hUd, hUs⟩ := hU (pref.length + n)
    let C' := Boolean.prefixCircuit pref U
    refine ⟨C', fun x => ?_, ?_, ?_⟩
    · funext o
      rw [Subsingleton.elim o 0, Bool.eq_iff_iff, eval_prefixCircuit_slice pref hUc x,
        mem_circuitEvalLanguage_evalPrefix, Circuit.computes_single_iff.mp hCc]
      rfl
    · have hd1 := (depth_prefixCircuit_le pref U).trans (Nat.add_le_add_right hUd 1)
      have hlog1 : Nat.log 2 (pref.length + n) + 1 ≤ eN * (Nat.log 2 n + 1) :=
        (Nat.add_le_add_right (Nat.log_mono_right hpref) 1).trans (heN n)
      exact hd1.trans (polylog_mul_add_one_le (k := max k₀ 1) (cE := cE) hlog1)
    · rw [Boolean.size_prefixCircuit]
      have := (hUs.trans (hsE_le _)).trans
        (Nat.mul_le_mul_left CE (Nat.pow_le_pow_left (Nat.add_le_add_right hpref 1) dE))
      dsimp only
      omega
  obtain ⟨L, hL, hnot⟩ := exists_mem_NEXP_notMem_NC_of_forall_subexp_NC_CAPP (le_max_right k₀ 1)
    (hCAPP (max k₀ 1) (le_max_right k₀ 1))
  exact hnot (hNEXP_NC L hL)

end SubexpCAPPBridges

end Cslib.Complexity.AlgorithmsToLowerBounds
