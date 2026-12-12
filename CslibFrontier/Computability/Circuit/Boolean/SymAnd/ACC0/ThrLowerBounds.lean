/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.ThresholdClass
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrWitnessVerifier
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.NQuasiP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.Classes.Time
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditional `ACC⁰ ∘ THR` circuit lower-bound transfers from `HasFastAccThrSAT`

This module proves conditional circuit lower-bound transfers for `ACC⁰ ∘ THR` assuming a
faster-than-brute-force satisfiability algorithm `∀ m ≥ 2, ∀ d, HasFastAccThrSAT m d`
(`Cslib.Circuits.Boolean.SymAnd.HasFastAccThrSAT`), unified on the canonical `RealAccThrCircuit`,
`ACC0Thr`, and `QuasiACC0Thr` definitions from
`CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold` and
`CslibFrontier.Computability.Circuit.Boolean.ACC0.ThresholdClass`.

These are intermediate conditional steps toward [Williams2014Thr], Theorems 1.2–1.3 and
[MurrayWilliams2018], Theorem 1.3 (open under #13025 and #889): the unconditional deterministic
`ACC⁰[m] ∘ THR`-SAT algorithm discharging `HasFastAccThrSAT` remains open under #13025.

1. **Root-exponential and `NEXP` transfers
   (`not_forall_NTIME_two_pow_nthRoot_mem_ACC0Thr_of_accThrSAT`,
   `not_forall_NEXP_mem_ACC0Thr_of_accThrSAT`)**: combining the unconditional polynomial padding
   transfer `NEXP_subset_ACC0Thr_of_NTIME_two_pow_nthRoot_subset_ACC0Thr`, `ACC0Thr ⊆ P/poly`,
   the Impagliazzo–Kabanets–Wigderson easy-witness lemma
   (`EasyWitness.succinctWitness_of_NEXP_subset_PPoly`), and the non-composing hard-formula
   transfer `exists_hard_formula_deMorgan_of_accThrSAT` yields
   `NTIME(2 ^ Nat.nthRoot t n) ⊄ ACC⁰ ∘ THR` for every `t ≥ 1` and `NEXP ⊄ ACC⁰ ∘ THR`.
2. **`NQuasiP` quasipolynomial transfer (`not_forall_NQuasiP_quasiPoly_ACC0Thr_of_accThrSAT`,
   `not_forall_NQuasiP_mem_ACC0Thr_of_accThrSAT`)**: simulating real-weight `ACC⁰[m] ∘ THR`
   circuits of size `2 ^ (c (log₂ n + 1) ^ κ)` by De Morgan circuits of size
   `2 ^ ((3 c + 2 m + 31) (log₂ n + 1) ^ (κ + 1))` via
   `RealAccThrCircuit.exists_deMorgan_simulation` plugs directly into
   `EasyWitness.QuasiPoly.subexpWitness_of_NQuasiP_subset_SIZE`, mirroring
   `CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0` (conditional step
   toward [MurrayWilliams2018], Theorem 1.3).
3. **`E ^ NP` quasipolynomial transfer (`not_forall_ENP_mem_QuasiACC0Thr_of_accThrSAT`)**:
   hardwiring `delimit x` into a quasipolynomial-size `RealAccThrCircuit` for
   `R.witnessLanguage ∈ E ^ NP` via `RealAccThrCircuit.substitute` and simulating via
   `RealAccThrCircuit.exists_deMorgan_simulation` produces a quasipolynomial-size De Morgan
   witness for `R.formula x`, contradicting `exists_hard_formula_deMorgan_of_accThrSAT`
   (conditional quasipolynomial-size step toward [Williams2014Thr], Theorems 1.2–1.3; does not
   state the fixed-`(d, m)` exponential `2 ^ (n ^ ε)` size-depth tradeoff of Theorem 1.2).

## Main results

* `Cslib.Circuits.Boolean.SymAnd.not_forall_NTIME_two_pow_nthRoot_mem_ACC0Thr_of_accThrSAT`
* `Cslib.Circuits.Boolean.SymAnd.not_forall_NEXP_mem_ACC0Thr_of_accThrSAT`
* `Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_quasiPoly_ACC0Thr_of_accThrSAT`
* `Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_mem_ACC0Thr_of_accThrSAT`
* `Cslib.Circuits.Boolean.SymAnd.not_forall_ENP_mem_QuasiACC0Thr_of_accThrSAT`

## References

* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*,
  Theorems 1.2 and 1.3][Williams2014Thr]
* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*, Theorem 1.3][MurrayWilliams2018]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL Filter

/-! ### 1. Root-exponential `NTIME` and `NEXP` lower-bound transfers -/

/-- Convert `C.eval m x 0 = f x` to `C.eval m x = single f x`. -/
private theorem eval_eq_single_of_zero {n m : ℕ} {C : RealAccThrCircuit n 1}
    {f : BitString n → Bool} (h : ∀ x : BitString n, C.eval m x 0 = f x) :
    ∀ x : BitString n, C.eval m x = single f x := fun x => funext fun o => by
  rw [Subsingleton.elim o 0, h x, single_apply]

/-- **Conditional root-exponential `NTIME` lower-bound transfer against `ACC⁰ ∘ THR`**
(conditional step toward [Williams2014Thr], Theorem 1.3; open under #13025): assuming
`HasFastAccThrSAT m d` for all `m ≥ 2` and `d`, for every `t ≥ 1` some language in
`NTIME(2 ^ Nat.nthRoot t n)` is not in polynomial-size `ACC⁰ ∘ THR`. -/
theorem not_forall_NTIME_two_pow_nthRoot_mem_ACC0Thr_of_accThrSAT
    (hSAT : ∀ m ≥ 2, ∀ d, HasFastAccThrSAT m d) {t : ℕ} (ht : 1 ≤ t) :
    ¬ ∀ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) → L ∈ ACC0Thr := by
  intro hall'
  have hall := NEXP_subset_ACC0Thr_of_NTIME_two_pow_nthRoot_subset_ACC0Thr ht hall'
  obtain ⟨m, hm, d, sE, hsE, hEval⟩ := mem_ACC0Thr_iff.1
    (hall circuitEvalLanguage (EXP_subset_NEXP (P_subset_EXP circuitEvalLanguage_mem_P)))
  obtain ⟨r, H, R, hr, -, hhard⟩ := exists_hard_formula_deMorgan_of_accThrSAT (hSAT m hm (d + 3))
    (.of_polynomiallyBounded hsE) fun N =>
      let ⟨C, hCe, hCd, hCs⟩ := hEval N
      ⟨C, eval_eq_single_of_zero hCe, hCd, hCs⟩
  obtain ⟨c, hc⟩ := EasyWitness.succinctWitness_of_NEXP_subset_PPoly
    (fun L hL => ACC0Thr_subset_PPoly (hall L hL)) R
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Nat.eventually_mul_pow_le_two_pow_nthRoot hr c c)
  obtain ⟨x, hxH, hx, hno⟩ := hhard 1 N₀
  obtain ⟨C, hCs, hCsat⟩ := hc x hxH
  have hfalse := hno C (by rw [one_mul]; exact hCs.trans (hN₀ _ hx))
  exact Bool.noConfusion (hCsat.symm.trans hfalse)

/-- **Conditional `NEXP ⊄ ACC⁰ ∘ THR` transfer** (conditional step toward [Williams2014Thr],
Theorem 1.3; open under #13025): assuming `HasFastAccThrSAT m d` for all `m ≥ 2` and `d`, some
language in `NEXP` is not in polynomial-size `ACC⁰ ∘ THR`. -/
theorem not_forall_NEXP_mem_ACC0Thr_of_accThrSAT
    (hSAT : ∀ m ≥ 2, ∀ d, HasFastAccThrSAT m d) :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ ACC0Thr := by
  have hroot1 : (fun n : ℕ => Nat.nthRoot 1 n) = id := funext fun n => by
    have h1 := Nat.pow_nthRoot_le (n := 1) (a := n) (Or.inl one_ne_zero)
    have h2 := Nat.lt_pow_nthRoot_add_one one_ne_zero n
    simp only [pow_one, id_eq] at h1 h2 ⊢
    omega
  intro h
  refine not_forall_NTIME_two_pow_nthRoot_mem_ACC0Thr_of_accThrSAT hSAT le_rfl fun L hL => ?_
  have hL' : (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ n) := by
    simpa only [show (fun n => 2 ^ Nat.nthRoot 1 n) = (fun n => 2 ^ n) from
      funext fun n => by rw [congrFun hroot1 n, id_eq]] using hL
  exact h L (NTIME_two_pow_subset_NEXP (h := fun n => n) (by fun_prop) hL')

/-! ### 2. `NQuasiP` quasipolynomial lower-bound transfer -/

/-- The size of the De Morgan simulation of a `RealAccThrCircuit` of size at most
`2 ^ (c (log₂ n + 1) ^ κ)` is at most `2 ^ ((3 c + 2 m + 31) (log₂ n + 1) ^ (κ + 1))`. -/
private theorem realAccThr_deMorgan_size_le {n S c κ m : ℕ}
    (hS : S ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ κ)) :
    S * (3430 * (n + 1) ^ 3 * (Nat.log 2 (n + 2) + 1) ^ 2) +
      S * (70 * (max m 1 * S + 1) ^ 2) ≤
      2 ^ ((3 * c + 2 * m + 31) * (Nat.log 2 n + 1) ^ (κ + 1)) := by
  have hu : 1 ≤ Nat.log 2 n + 1 := Nat.le_add_left 1 _
  have hn1 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlog : Nat.log 2 (n + 2) + 1 ≤ 2 ^ (Nat.log 2 n + 1) :=
    (Nat.add_le_add_right (log_add_two_le n) 1).trans
      ((Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := Nat.log 2 n + 1))).trans (by omega))
  have h1 : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ (κ + 1) := Nat.le_self_pow (by omega) _
  have h2 : (Nat.log 2 n + 1) ^ κ ≤ (Nat.log 2 n + 1) ^ (κ + 1) :=
    Nat.pow_le_pow_right hu (Nat.le_succ _)
  have h3 : 1 ≤ (Nat.log 2 n + 1) ^ (κ + 1) := Nat.one_le_pow _ _ hu
  generalize Nat.log 2 n + 1 = u at hS hn1 hlog h1 h2 h3 ⊢
  have hm : max m 1 ≤ 2 ^ m := max_le Nat.lt_two_pow_self.le Nat.one_le_two_pow
  have hterm1 : S * (3430 * (n + 1) ^ 3 * (Nat.log 2 (n + 2) + 1) ^ 2) ≤
      2 ^ (c * u ^ κ + 5 * u + 12) := by
    calc S * (3430 * (n + 1) ^ 3 * (Nat.log 2 (n + 2) + 1) ^ 2)
        ≤ 2 ^ (c * u ^ κ) * (2 ^ 12 * (2 ^ u) ^ 3 * (2 ^ u) ^ 2) :=
          Nat.mul_le_mul hS (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num)
            (Nat.pow_le_pow_left hn1 3)) (Nat.pow_le_pow_left hlog 2))
      _ = 2 ^ (c * u ^ κ + 5 * u + 12) := by
          simp only [← pow_mul, ← pow_add]
          congr 1
          ring
  have hbase : max m 1 * S + 1 ≤ 2 ^ (m + c * u ^ κ + 1) := by
    have h := Nat.mul_le_mul hm hS
    rw [← pow_add] at h
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := m + c * u ^ κ)
    omega
  have hterm2 : S * (70 * (max m 1 * S + 1) ^ 2) ≤ 2 ^ (3 * c * u ^ κ + 2 * m + 9) := by
    calc S * (70 * (max m 1 * S + 1) ^ 2)
        ≤ 2 ^ (c * u ^ κ) * (2 ^ 7 * (2 ^ (m + c * u ^ κ + 1)) ^ 2) :=
          Nat.mul_le_mul hS (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hbase 2))
      _ = 2 ^ (3 * c * u ^ κ + 2 * m + 9) := by
          simp only [← pow_mul, ← pow_add]
          congr 1
          ring
  have hE1 : c * u ^ κ + 5 * u + 12 + 1 ≤ (3 * c + 2 * m + 31) * u ^ (κ + 1) := by
    have := Nat.mul_le_mul_left c h2
    have e : (3 * c + 2 * m + 31) * u ^ (κ + 1) =
        3 * (c * u ^ (κ + 1)) + 2 * (m * u ^ (κ + 1)) + 31 * u ^ (κ + 1) := by ring
    omega
  have hE2 : 3 * c * u ^ κ + 2 * m + 9 + 1 ≤ (3 * c + 2 * m + 31) * u ^ (κ + 1) := by
    have := Nat.mul_le_mul_left c h2
    have hm' := Nat.mul_le_mul_left m h3
    rw [Nat.mul_one] at hm'
    have hmul : 3 * c * u ^ κ = 3 * (c * u ^ κ) := by ring
    have e : (3 * c + 2 * m + 31) * u ^ (κ + 1) =
        3 * (c * u ^ (κ + 1)) + 2 * (m * u ^ (κ + 1)) + 31 * u ^ (κ + 1) := by ring
    omega
  set E := (3 * c + 2 * m + 31) * u ^ (κ + 1)
  have hE_pos : 1 ≤ E := by omega
  have h1' : S * (3430 * (n + 1) ^ 3 * (Nat.log 2 (n + 2) + 1) ^ 2) ≤ 2 ^ (E - 1) :=
    hterm1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2' : S * (70 * (max m 1 * S + 1) ^ 2) ≤ 2 ^ (E - 1) :=
    hterm2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpow : 2 ^ (E - 1) + 2 ^ (E - 1) = 2 ^ E := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hE_pos]
  omega

/-- **Conditional `NQuasiP` quasipolynomial lower-bound transfer against `ACC⁰ ∘ THR`**
(conditional step toward [MurrayWilliams2018], Theorem 1.3; open under #889, #13025): assuming
`HasFastAccThrSAT m d` for all `m ≥ 2` and `d`, for every `κ` some language in `NQuasiP` has, for
no modulus `m ≥ 2`, top depth `d`, and constant `c`, real-weight `AC⁰[m] ∘ THR` circuits of top
depth `≤ d` and size `≤ 2 ^ (c * (log₂ n + 1) ^ κ)`. -/
theorem not_forall_NQuasiP_quasiPoly_ACC0Thr_of_accThrSAT
    (hSAT : ∀ m ≥ 2, ∀ d, HasFastAccThrSAT m d) (κ : ℕ) :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits →
      ∃ m d c : ℕ, 2 ≤ m ∧ ∀ n, ∃ C : RealAccThrCircuit n 1,
        (∀ x : BitString n, C.eval m x 0 = L.slice n x) ∧
        C.topDepth ≤ d ∧ C.size ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ κ) := by
  intro hall
  obtain ⟨m, d, c, hm, hEval⟩ := hall circuitEvalLanguage
    (P_subset_NQuasiP circuitEvalLanguage_mem_P)
  obtain ⟨r, H, R, hr, -, hhard⟩ := exists_hard_formula_deMorgan_of_accThrSAT (hSAT m hm (d + 3))
    (s := fun n => 2 ^ (c * (Nat.log 2 n + 1) ^ κ))
    (.of_le_two_pow_log_succ (c := c) (k := κ) fun _ => le_rfl) fun N =>
      let ⟨C, hCe, hCd, hCs⟩ := hEval N
      ⟨C, eval_eq_single_of_zero hCe, hCd, hCs⟩
  obtain ⟨c', hc⟩ := EasyWitness.QuasiPoly.subexpWitness_of_NQuasiP_subset_SIZE (κ := κ + 1)
    (fun L hL => by
      obtain ⟨m, d, c, -, h⟩ := hall L hL
      refine ⟨3 * c + 2 * m + 31, fun n => ?_⟩
      obtain ⟨C, hC, -, hsize⟩ := h n
      obtain ⟨D, hD, hDsize, -⟩ := C.exists_deMorgan_simulation m
      have hDC : D.Computes interpretation (single (L.slice n)) := fun v =>
        (congrFun hD v).trans (eval_eq_single_of_zero hC v)
      have hbot : C.bottomCount ≤ C.size := Nat.le_add_right _ _
      have htop : C.top.size ≤ C.size := Nat.le_add_left _ _
      have hbound : D.size ≤ C.size * (3430 * (n + 1) ^ 3 * (Nat.log 2 (n + 2) + 1) ^ 2) +
          C.size * (70 * (max m 1 * C.size + 1) ^ 2) := hDsize.trans (by gcongr)
      exact (complexity_le_of_computes D hDC).trans
        (hbound.trans (realAccThr_deMorgan_size_le hsize))) R hr
  obtain ⟨x, hxH, -, hno⟩ := hhard c' 0
  obtain ⟨C, hCs, hCsat⟩ := hc x hxH
  exact Bool.noConfusion (hCsat.symm.trans (hno C hCs))

/-- **Conditional `NQuasiP ⊄ ACC⁰ ∘ THR` transfer** (polynomial-size case of
`not_forall_NQuasiP_quasiPoly_ACC0Thr_of_accThrSAT`; conditional step toward [MurrayWilliams2018],
Theorem 1.3). -/
theorem not_forall_NQuasiP_mem_ACC0Thr_of_accThrSAT
    (hSAT : ∀ m ≥ 2, ∀ d, HasFastAccThrSAT m d) :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ ACC0Thr := by
  intro hall
  refine not_forall_NQuasiP_quasiPoly_ACC0Thr_of_accThrSAT hSAT 1 fun L hL => ?_
  obtain ⟨m, hm, d, s, hs, h⟩ := mem_ACC0Thr_iff.1 (hall L hL)
  obtain ⟨c, hc⟩ := hs.exists_le_two_pow_log
  refine ⟨m, d, 2 * c, hm, fun n => ?_⟩
  obtain ⟨C, hC, hd, hsize⟩ := h n
  have hlog := log_add_two_le n
  have hexp : c * Nat.log 2 (n + 2) + c ≤ 2 * c * (Nat.log 2 n + 1) ^ 1 := by
    rw [pow_one]
    nlinarith [Nat.mul_le_mul_left c hlog]
  exact ⟨C, hC, hd, hsize.trans ((hc n).trans (Nat.pow_le_pow_right (by norm_num) hexp))⟩

/-! ### 3. `E ^ NP` quasipolynomial lower-bound transfer -/

/-- **Conditional `E ^ NP ⊄ QuasiACC⁰ ∘ THR` transfer** (conditional quasipolynomial-size step
toward [Williams2014Thr], Theorems 1.2–1.3; open under #13025): assuming `HasFastAccThrSAT m d`
for all `m ≥ 2` and `d`, some language in `E ^ NP` has no quasipolynomial-size, constant-top-depth
`ACC⁰ ∘ THR` circuits. Note that this rules out quasipolynomial size across all `(m, d)`, rather
than the fixed-`(d, m)` exponential `2 ^ (n ^ ε)` size-depth tradeoff of [Williams2014Thr],
Theorem 1.2. -/
theorem not_forall_ENP_mem_QuasiACC0Thr_of_accThrSAT
    (hSAT : ∀ m ≥ 2, ∀ d, HasFastAccThrSAT m d) :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits → L ∈ QuasiACC0Thr := by
  intro hall
  obtain ⟨m, hm, d, sE, hsE, hEval⟩ := mem_QuasiACC0Thr_iff.1
    (hall circuitEvalLanguage (E_subset_ENP encBits (P_subset_E circuitEvalLanguage_mem_P)))
  obtain ⟨r, H, R, hr, -, hhard⟩ := exists_hard_formula_deMorgan_of_accThrSAT (hSAT m hm (d + 3))
    hsE fun N =>
      let ⟨C, hCe, hCd, hCs⟩ := hEval N
      ⟨C, eval_eq_single_of_zero hCe, hCd, hCs⟩
  obtain ⟨m', _, _, sW, hsW, hW⟩ := mem_QuasiACC0Thr_iff.1
    (hall R.witnessLanguage R.witnessLanguage_mem_ENP)
  obtain ⟨tW, htWm, htWq, hsWt⟩ := hsW.exists_monotone
  obtain ⟨cr, kr, hr_le⟩ := R.variableBits_polyTime.polyBounded_length.exists_le
  let N : ℕ → ℕ := fun n => 2 * n + 1 + cr * (n + 1) ^ kr
  let B : ℕ → ℕ := fun n =>
    tW (N n) * (3430 * (N n + 1) ^ 3 * (N n + 3) ^ 2) +
      tW (N n) * (70 * (max m' 1 * tW (N n) + 1) ^ 2)
  have hN_poly : PolynomiallyBounded N := by dsimp only [N]; fun_prop
  have htWN : QuasipolynomiallyBounded fun n => tW (N n) :=
    htWq.comp (.of_polynomiallyBounded hN_poly)
  have hB : QuasipolynomiallyBounded B := by
    have hpoly1 : QuasipolynomiallyBounded fun n => 3430 * (N n + 1) ^ 3 * (N n + 3) ^ 2 :=
      .of_polynomiallyBounded (by dsimp only [N]; fun_prop)
    have hinner : QuasipolynomiallyBounded fun n => max m' 1 * tW (N n) + 1 :=
      ((QuasipolynomiallyBounded.const _).mul htWN).add (.const 1)
    exact (htWN.mul hpoly1).add (htWN.mul ((QuasipolynomiallyBounded.const 70).mul (hinner.pow 2)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hB.eventually_le_two_pow_nthRoot hr)
  obtain ⟨x, hxH, hx, hno⟩ := hhard 1 N₀
  obtain ⟨C, hCe, -, hCs⟩ := hW ((delimit x).length + R.variableBits x)
  let ρ : Fin ((delimit x).length + R.variableBits x) → Fin (R.variableBits x) ⊕ Bool :=
    prependInputs (BitString.ofList (delimit x).length (delimit x))
  let Csub : RealAccThrCircuit (R.variableBits x) 1 := C.substitute ρ
  obtain ⟨W, hWe, hWs, -⟩ := Csub.exists_deMorgan_simulation m'
  have hr_x : R.variableBits x ≤ cr * (x.length + 1) ^ kr := by
    simpa [encUnary_apply] using hr_le x
  have hNx : (delimit x).length + R.variableBits x ≤ N x.length := by
    dsimp only [N]
    rw [length_delimit]
    exact Nat.add_le_add_left hr_x _
  have hC_le : Csub.size ≤ tW (N x.length) := by
    rw [RealAccThrCircuit.size_substitute]
    exact hCs.trans ((hsWt _).trans (htWm hNx))
  have hW_size : W.size ≤ 1 * 2 ^ Nat.nthRoot r x.length := by
    rw [one_mul]
    have hbot : Csub.bottomCount ≤ tW (N x.length) := (Nat.le_add_right _ _).trans hC_le
    have htop : Csub.top.size ≤ tW (N x.length) := (Nat.le_add_left _ _).trans hC_le
    have hv_le : R.variableBits x ≤ N x.length := (Nat.le_add_left _ _).trans hNx
    have hlog : Nat.log 2 (R.variableBits x + 2) + 1 ≤ N x.length + 3 :=
      Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
    exact (hWs.trans (by dsimp only [B]; gcongr)).trans (hN₀ _ hx)
  have htrue := R.eval_formula_of_agree_witnessBit hxH
    (f := fun v => W.eval interpretation v 0) fun v => by
      rw [congrFun (congrFun hWe v) 0, RealAccThrCircuit.eval_substitute, hCe,
        Language.slice_eq_true_iff, ← R.delimit_append_mem_witnessLanguage_iff x v]
      have hof : List.ofFn (substitute ρ v) = delimit x ++ List.ofFn v := by
        simp only [ρ, substitute_prependInputs, List.ofFn_fin_append,
          BitString.ofFn_ofList (rfl : (delimit x).length = (delimit x).length)]
      rw [hof]
  exact Bool.noConfusion (htrue.symm.trans (hno W hW_size))

end Cslib.Circuits.Boolean.SymAnd
