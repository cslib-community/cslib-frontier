/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.VerifyQuery
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential

import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
import CslibFrontier.Computability.Circuit.Boolean.DeMorgan
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.ClauseBits
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quasipolynomial `ACC⁰ ∘ THR` and exact-SAT-to-`E^NP ⊄ QuasiACC⁰ ∘ THR` transfer

This module defines the quasipolynomial-size classical constant-depth `ACC⁰` and `ACC⁰ ∘ THR`
circuit classes (`QuasiAC0Mod`, `QuasiACC0`, `QuasiAC0ModThr`, `QuasiACC0Thr`) and proves the
exact-SAT-to-`E^NP ⊄ QuasiACC⁰ ∘ THR` lower-bound transfer (following [Williams2014Thr]):

1. **Quasipolynomial `ACC⁰ ∘ THR` (`QuasiAC0ModThr`, `QuasiACC0Thr`)**:
   real-weight bottom linear threshold gates below a constant-depth `AC⁰[m]` top circuit of total
   gate count `k + U.size ≤ 2 ^ (c * (Nat.log 2 (n + 2)) ^ e + c)`. Small-weight discretization
   (`ACC0Thr.AccThrCircuit.exists_realAccThr_slice_iff`) gives exact equivalence with
   quasipolynomial `ACC0Thr.AccThrCircuit`s of bit-width `ACC0Thr.weightBitWidth n`
   (`mem_QuasiAC0ModThr_iff_exists_accThr`). Contains both `ACC0Thr` and `QuasiACC0`.
2. **Whole-query quasipolynomial witness pipeline**:
   assuming `E^NP ⊆ QuasiACC⁰ ∘ THR` together with a bare `MultiTapeTM` `ComputableInO`
   `2 ^ (n - c₀ * n ^ δ)` exact `ACC0Thr.AccThrCircuit`-SAT decider,
   - `circuitEvalLanguage ∈ P ⊆ E^NP ⊆ QuasiACC⁰ ∘ THR` supplies monotone quasipolynomial
     small-weight `ACC0Thr.AccThrCircuit`s for evaluating arbitrary De Morgan circuits via
     `ACC0Thr.AccThrCircuit.exists_wireEvaluatorAccThr_of_mono_eval`;
   - for a Žák hard language `H ∈ NTIME(2 ^ n) \ NTIME(⌊2 ^ (n - (c₀ / 2) * n ^ δ)⌋₊)` with
     quasilinear succinct 3-CNF reduction `R : CookLevin.Quasilinear.PolySuccinctReduction H` and
     uniform De Morgan clause-decoder circuit family `D`, the canonical witness language
     `R.witnessLanguage ∈ E^NP ⊆ QuasiACC⁰ ∘ THR` compiles per slice to quasipolynomial fan-in-two
     De Morgan circuits via `ACC0Thr.AccThrCircuit.exists_deMorgan_of_realAccThr`, yielding a
     quasipolynomial De Morgan witness circuit `W` satisfying `SuccinctVerifier.toCNF (D x)` and a
     single-bottom-`THR`-layer whole-query verifier
     `ACC0Thr.AccThrCircuit.verifyQuery (SuccinctVerifier.badClause (D x) W) E` of top depth
     `≤ d + 6` and quasipolynomial encoding length;
   - `ACC0Thr.AccThrCircuit.mem_NTIME_of_accThrSAT_verifier` then places `H` inside the smaller
     `NTIME` class, contradiction.

## Scope note

As in `CslibFrontier/Computability/Circuit/Boolean/ACC0Thr/VerifyQuery.lean`, the `E^NP`
lower-bound transfer here (`exists_mem_ENP_notMem_QuasiACC0Thr_of_accThrSAT`) is a conditional
transfer step stated explicitly on a bare `ComputableInO` `AccThrCircuit`-SAT decider; it is
discharged unconditionally in
`CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.WilliamsNEXPLowerBound`
via `exists_accThrSAT_decider`. The class definitions, Muroga normal form, and class inclusions
are unconditional.

## Main definitions

* `Cslib.Circuits.Boolean.QuasiAC0Mod`, `Cslib.Circuits.Boolean.QuasiACC0`:
  quasipolynomial-size classical constant-depth `AC⁰[m]` and `ACC⁰`.
* `Cslib.Circuits.Boolean.QuasiAC0ModThr`, `Cslib.Circuits.Boolean.QuasiACC0Thr`:
  quasipolynomial-size classical constant-depth `AC⁰[m] ∘ THR` and `ACC⁰ ∘ THR`.

## Main results

* `Cslib.Circuits.Boolean.mem_QuasiAC0ModThr_iff_exists_accThr`: Muroga integer-weight normal form
  for `QuasiAC0ModThr`.
* `Cslib.Circuits.Boolean.AC0ModThr_subset_QuasiAC0ModThr`,
  `Cslib.Circuits.Boolean.ACC0Thr_subset_QuasiACC0Thr`,
  `Cslib.Circuits.Boolean.QuasiAC0Mod_subset_QuasiAC0ModThr`,
  `Cslib.Circuits.Boolean.QuasiACC0_subset_QuasiACC0Thr`: class inclusions.
* `Cslib.Circuits.Boolean.exists_mem_ENP_notMem_QuasiACC0Thr_of_accThrSAT`: conditional
  exact-SAT-to-`E^NP ⊄ QuasiACC⁰ ∘ THR` transfer step toward [Williams2014Thr].

## References

* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*]
  [Williams2014Thr]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Theorem 1.1, Lemma 3.1, Section 5]
  [Williams2014]
* [S. Žák, *A Turing Machine Time Hierarchy*][Zak1983]
-/

public section

namespace Cslib.Circuits.Boolean

open Set Turing.MultiTapeTM Cslib.Circuits Cslib.Complexity Filter

/-! ### 1. Quasipolynomial `ACC⁰` and `ACC⁰ ∘ THR`, Muroga normal form, and class inclusions -/

/-- Quasipolynomial-size classical constant-depth `AC⁰[m]`: languages over `Bool` decided at every
input length `n` by circuits over `Unbounded.extInterpretation (modGate m)` of depth at most `d`
and size at most `2 ^ (c * (Nat.log 2 (n + 2)) ^ k + c)`. -/
@[expose] def QuasiAC0Mod (m : ℕ) : Set (Language Bool) :=
  {L | ∃ d c k : ℕ, ∀ n,
    ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation (modGate m)) (single (L.slice n)) ∧
      C.depth ≤ d ∧ C.size ≤ 2 ^ (c * (Nat.log 2 (n + 2)) ^ k + c)}

/-- Quasipolynomial-size classical `ACC⁰` (`⋃ m ≥ 2, QuasiAC0Mod m`). -/
@[expose] def QuasiACC0 : Set (Language Bool) :=
  ⋃ m ≥ 2, QuasiAC0Mod m

/-- Membership characterization of `QuasiACC0`. -/
theorem mem_QuasiACC0_iff {L : Language Bool} : L ∈ QuasiACC0 ↔ ∃ m ≥ 2, L ∈ QuasiAC0Mod m := by
  simp only [QuasiACC0, Set.mem_iUnion, exists_prop]

/-- **Quasipolynomial-size classical constant-depth `AC⁰[m] ∘ THR`** [Williams2014Thr]: languages
over `Bool` decided at every input length `n` by unrestricted real-weight linear threshold gates on
the primary inputs below a constant-depth `AC⁰[m]` circuit `U` with `U.depth ≤ d` and total gate
count `k + U.size ≤ 2 ^ (c * (Nat.log 2 (n + 2)) ^ e + c)`. -/
@[expose] def QuasiAC0ModThr (m : ℕ) : Set (Language Bool) :=
  {L | ∃ d c e : ℕ, ∀ n,
    ∃ (k : ℕ) (w : Fin k → Fin n → ℝ) (θ : Fin k → ℝ)
      (U : Circuit Unbounded.extSignature (n + k) 1),
      k + U.size ≤ 2 ^ (c * (Nat.log 2 (n + 2)) ^ e + c) ∧ U.depth ≤ d ∧
      ∀ x : BitString n, U.eval (Unbounded.extInterpretation (modGate m))
        (Fin.append x fun j => WeightedThreshold.ltfEval (w j) (θ j) x) 0 = L.slice n x}

/-- **Quasipolynomial-size classical `ACC⁰ ∘ THR`** (`⋃ m ≥ 2, QuasiAC0ModThr m`)
[Williams2014Thr]. -/
@[expose] def QuasiACC0Thr : Set (Language Bool) :=
  ⋃ m ≥ 2, QuasiAC0ModThr m

/-- Membership characterization of `QuasiACC0Thr`. -/
theorem mem_QuasiACC0Thr_iff {L : Language Bool} :
    L ∈ QuasiACC0Thr ↔ ∃ m ≥ 2, L ∈ QuasiAC0ModThr m := by
  simp only [QuasiACC0Thr, Set.mem_iUnion, exists_prop]

/-- **Small-weight integer normal form for `QuasiAC0ModThr`**: unrestricted real weights at the
bottom layer are equivalent to quasipolynomial-size integer-weight `ACC0Thr.AccThrCircuit`s whose
weights and thresholds have length `n` and magnitude at most `2 ^ ACC0Thr.weightBitWidth n`. -/
theorem mem_QuasiAC0ModThr_iff_exists_accThr {m : ℕ} {L : Language Bool} :
    L ∈ QuasiAC0ModThr m ↔ ∃ d c e : ℕ, ∀ n,
      ∃ C : ACC0Thr.AccThrCircuit n 1,
        (∀ x, C.eval m x 0 = L.slice n x) ∧
        C.top.depth ≤ d ∧
        C.size ≤ 2 ^ (c * (Nat.log 2 (n + 2)) ^ e + c) ∧
        ∀ g ∈ C.thr, g.weights.length = n ∧
          (∀ w ∈ g.weights, w.natAbs ≤ 2 ^ ACC0Thr.weightBitWidth n) ∧
          g.threshold.natAbs ≤ 2 ^ ACC0Thr.weightBitWidth n :=
  exists_congr fun d => exists_congr fun _ => exists_congr fun _ =>
    forall_congr' fun n => ACC0Thr.AccThrCircuit.exists_realAccThr_slice_iff m n d _ (L.slice n)

/-- Every polynomial-size `AC⁰[m] ∘ THR` language lies in `QuasiAC0ModThr m`. -/
theorem AC0ModThr_subset_QuasiAC0ModThr (m : ℕ) : AC0ModThr m ⊆ QuasiAC0ModThr m := by
  rintro L ⟨d, s, hs, hC⟩
  obtain ⟨c, hs_le⟩ := hs.exists_le_two_pow_log
  refine ⟨d, c, 1, fun n => ?_⟩
  obtain ⟨kt, w, θ, U, hsz, hd, hev⟩ := hC n
  exact ⟨kt, w, θ, U, hsz.trans (by simpa only [pow_one] using hs_le n), hd, hev⟩

/-- Every polynomial-size `ACC⁰ ∘ THR` language lies in `QuasiACC0Thr`. -/
theorem ACC0Thr_subset_QuasiACC0Thr : ACC0Thr ⊆ QuasiACC0Thr := by
  intro L hL
  obtain ⟨m, hm, hLm⟩ := mem_ACC0Thr_iff.1 hL
  exact mem_QuasiACC0Thr_iff.2 ⟨m, hm, AC0ModThr_subset_QuasiAC0ModThr m hLm⟩

/-- Every quasipolynomial-size `AC⁰[m]` language lies in `QuasiAC0ModThr m` (zero bottom LTFs). -/
theorem QuasiAC0Mod_subset_QuasiAC0ModThr (m : ℕ) : QuasiAC0Mod m ⊆ QuasiAC0ModThr m := by
  rintro L ⟨d, c, e, hC⟩
  refine ⟨d, c, e, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  exact ACC0Thr.AccThrCircuit.exists_realAccThr_of_extCircuit C hCc hCd hCs

/-- Every quasipolynomial-size `ACC⁰` language lies in `QuasiACC0Thr`. -/
theorem QuasiACC0_subset_QuasiACC0Thr : QuasiACC0 ⊆ QuasiACC0Thr := by
  intro L hL
  obtain ⟨m, hm, hLm⟩ := mem_QuasiACC0_iff.1 hL
  exact mem_QuasiACC0Thr_iff.2 ⟨m, hm, QuasiAC0Mod_subset_QuasiAC0ModThr m hLm⟩

/-! ### 2. Conditional exact-SAT-to-`E^NP ⊄ QuasiACC⁰ ∘ THR` transfer -/

private theorem quasipolynomiallyBounded_of_le_poly {f g P : ℕ → ℕ}
    (hg : QuasipolynomiallyBounded g) (hP : PolynomiallyBounded P)
    (hle : ∀ n, f n ≤ P (g n)) : QuasipolynomiallyBounded f := by
  obtain ⟨C, K, hPK⟩ := polynomiallyBounded_iff_le.1 hP
  obtain ⟨a, p, ha⟩ := (QuasipolynomiallyBounded.const C).mul ((hg.add (.const 1)).pow K)
  exact ⟨a, p, fun n => (hle n).trans ((hPK (g n)).trans (ha n))⟩

/-- **Conditional transfer step toward [Williams2014Thr], Theorem 1.1** (cf. [Williams2014],
Theorem 1.1): given any bare `MultiTapeTM` `ComputableInO` `2 ^ (n - c₀ * n ^ δ)` exact
`AccThrCircuit`-SAT decider for every top depth `d_tot` and modulus `m > 0`, there exists a
language in `E^NP` that admits no constant-depth, quasipolynomial-size classical `ACC⁰ ∘ THR`
circuits. -/
theorem exists_mem_ENP_notMem_QuasiACC0Thr_of_accThrSAT
    (hSAT : ∀ (d_tot m : ℕ), 0 < m →
      ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∃ (decideSAT : (Σ n, ACC0Thr.AccThrCircuit n 1) → Bool)
          (T : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ),
          ComputableInO decideSAT (ACC0Thr.AccThrCircuit.encAccThr 1) encBool T T ∧
          (∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (decideSAT c = true ↔ ∃ z : BitString c.1, c.2.eval m z 0 = true)) ∧
          ∃ M : ℕ, ∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ QuasiACC0Thr := by
  by_contra hAll
  push Not at hAll
  -- 1. Extract monotone quasipolynomial small-weight circuits for `circuitEvalLanguage`.
  have hEval_Q : circuitEvalLanguage ∈ QuasiACC0Thr :=
    hAll circuitEvalLanguage (E_subset_ENP encBits (P_subset_E circuitEvalLanguage_mem_P))
  obtain ⟨m, hm2, hEval_mod⟩ := mem_QuasiACC0Thr_iff.1 hEval_Q
  obtain ⟨d, cE, eE, hEval⟩ := mem_QuasiAC0ModThr_iff_exists_accThr.1 hEval_mod
  have hmono_qp (c0 e0 : ℕ) : Monotone fun N => 2 ^ (c0 * (Nat.log 2 (N + 2)) ^ e0 + c0) :=
    fun _ _ hab => Nat.pow_le_pow_right Nat.one_lt_two.le
      (Nat.add_le_add_right (Nat.mul_le_mul_left c0
        (Nat.pow_le_pow_left (Nat.log_mono_right (Nat.add_le_add_right hab 2)) e0)) c0)
  let sE (N : ℕ) : ℕ := 2 ^ (cE * (Nat.log 2 (N + 2)) ^ eE + cE)
  have hsE_mono : Monotone sE := hmono_qp cE eE
  -- 2. Instantiate `mem_NTIME_of_accThrSAT_verifier` at `d_tot := d + 6`, Žák, and Fact 3.1.
  set d_tot := d + 6
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ1, hc₀, decideSAT, T_sat, hSAT_O, hSAT_corr, M_sat, hSAT_time⟩ :=
    hSAT d_tot m (by omega)
  obtain ⟨r_w, hrw_pos, hsim⟩ :=
    ACC0Thr.AccThrCircuit.mem_NTIME_of_accThrSAT_verifier d_tot m hε hεδ hδ1 hc₀
      hSAT_O hSAT_corr hSAT_time
  obtain ⟨H, hH_mem, hH_not⟩ := Set.exists_of_ssubset
    (NTIME_two_pow_sub_rpow_ssubset (lt_trans hε hεδ) (show (0 : ℝ) < c₀ / 2 by positivity))
  obtain ⟨R⟩ := CookLevin.Quasilinear.exists_polySuccinctReduction hH_mem
  obtain ⟨D, hD, hDeval⟩ := CircuitValue.exists_uniformCircuitFamily
    R.addressBits_polyTime R.clauseBitsWidth_polyTime R.clauseOutputBits_polyTime
  have hDsize_pt : ComputableInPolyTime (fun x => (D x).size) encBits encUnary := by
    convert (ComputableInPolyTime.length_list Boolean.encGate).comp hD.fst' using 1
    exact funext fun x => (Circuit.length_code_fst (D x)).symm
  obtain ⟨cu, du, hDsize_raw⟩ := hDsize_pt.polyBounded_length.exists_le
  let q := R.addressBits
  let r := R.variableBits
  let c : ℕ := max 5 (max R.slack (max cu du))
  have hq_le (x : List Bool) : q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c := by
    have h1 := R.addressBits_le x
    have h2 : 5 * Nat.log 2 (x.length + 2) ≤ c * Nat.log 2 (x.length + 2) :=
      Nat.mul_le_mul_right _ (le_max_left _ _)
    have h3 : R.slack ≤ c := (le_max_left _ _).trans (le_max_right _ _)
    dsimp only [q]; omega
  have hr_le (x : List Bool) : r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c := by
    have h1 := R.variableBits_le x
    have h2 : 5 * Nat.log 2 (x.length + 2) ≤ c * Nat.log 2 (x.length + 2) :=
      Nat.mul_le_mul_right _ (le_max_left _ _)
    have h3 : R.slack ≤ c := (le_max_left _ _).trans (le_max_right _ _)
    dsimp only [r]; omega
  have hD_size (x : List Bool) : (D x).size ≤ c * (x.length + 1) ^ c + c := by
    have h1 : (D x).size ≤ cu * (x.length + 1) ^ du := by
      simpa [encUnary_apply] using hDsize_raw x
    have hcu : cu ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hdu : du ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    exact h1.trans ((Nat.mul_le_mul hcu (Nat.pow_le_pow_right (Nat.succ_pos _) hdu)).trans
      (Nat.le_add_right _ _))
  have hred (x : List Bool) : x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable :=
    (R.mem_iff x).trans (CookLevin.Quasilinear.satisfiable_toCNF_iff_formula R (hDeval x)).symm
  have hlin (u : List Bool → ℕ)
      (hu : ∀ x, u x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) (x : List Bool) :
      u x ≤ (c + 1) * x.length + (3 * c + 1) := by
    nlinarith [hu x, Nat.log_le_self 2 (x.length + 2)]
  -- 3. `R.witnessLanguage ∈ ENP ⊆ QuasiACC0Thr`.
  obtain ⟨mW, _, _, cW, eW, hW_q⟩ := mem_QuasiACC0Thr_iff.1 (hAll _ R.witnessLanguage_mem_ENP)
  -- 4. Uniform quasipolynomial upper bound on `|enc W| + |encThrTopCode (E.thr, E.top.code)|`.
  let N_qr (n : ℕ) : ℕ := (c + 1) * n + (3 * c + 1)
  let S_D (n : ℕ) : ℕ := c * (n + 1) ^ c + c
  let N_in (n : ℕ) : ℕ := 2 * n + 1 + N_qr n
  let Q_W (n : ℕ) : ℕ := 2 ^ (cW * (Nat.log 2 (N_in n + 2)) ^ eW + cW)
  let P_W (n : ℕ) : ℕ :=
    (N_in n + Q_W n) * (3430 * (N_in n + 1) ^ 3 * (N_in n + 3) ^ 2) +
      Q_W n * (70 * (max mW 1 * (N_in n + Q_W n) + 1) ^ 2) + 2
  let S_Q (n : ℕ) : ℕ := S_D n + 3 * P_W n + 17
  let L_W (n : ℕ) : ℕ := 70 * (P_W n + 2) * (N_qr n + P_W n + 2)
  let N_max (n : ℕ) : ℕ := N_qr n + 124 * (S_Q n + 1) * (N_qr n + S_Q n + 2)
  let S_one (n : ℕ) : ℕ := sE (N_max n)
  let B_max (n : ℕ) : ℕ := N_max n * (N_max n + 2)
  let L_gate (n : ℕ) : ℕ :=
    2 * (N_max n * (2 * (B_max n + 2) + 1)) + 1 + (N_max n + B_max n + 2)
  let S_top (n : ℕ) : ℕ := S_Q n * (S_one n + N_max n)
  let L_E (n : ℕ) : ℕ :=
    2 * (S_Q n * S_one n * (2 * L_gate n + 1)) + 1 +
      32 * (max m 1 + 1) * (S_top n + S_Q n + 1) * (N_qr n + S_Q n * S_one n + S_top n + 2) ^ 2
  have hqp_QW : QuasipolynomiallyBounded Q_W :=
    (QuasipolynomiallyBounded.of_polynomiallyBounded (by dsimp only [N_in, N_qr]; fun_prop))
      |>.comp_two_pow_log_pow cW eW
  have hqp_PW : QuasipolynomiallyBounded P_W :=
    quasipolynomiallyBounded_of_le_poly
      (g := fun n => N_in n + Q_W n)
      (P := fun u => u * (3430 * (u + 1) ^ 3 * (u + 3) ^ 2) +
        u * (70 * (max mW 1 * u + 1) ^ 2) + 2)
      ((QuasipolynomiallyBounded.of_polynomiallyBounded
        (by dsimp only [N_in, N_qr]; fun_prop)).add hqp_QW)
      (by fun_prop) fun n => by dsimp only [P_W]; gcongr <;> omega
  have hqp_SQ : QuasipolynomiallyBounded S_Q :=
    ((QuasipolynomiallyBounded.of_polynomiallyBounded (by dsimp only [S_D]; fun_prop)).add
      ((QuasipolynomiallyBounded.const 3).mul hqp_PW)).add (.const 17)
  have hqp_Nqr : QuasipolynomiallyBounded N_qr :=
    .of_polynomiallyBounded (by dsimp only [N_qr]; fun_prop)
  have hqp_Nmax : QuasipolynomiallyBounded N_max :=
    quasipolynomiallyBounded_of_le_poly (g := fun n => N_qr n + S_Q n)
      (P := fun u => u + 124 * (u + 1) * (u + u + 2))
      (hqp_Nqr.add hqp_SQ) (by fun_prop) fun n => by dsimp only [N_max]; gcongr <;> omega
  have hqp_tot : QuasipolynomiallyBounded (fun n => L_W n + L_E n) :=
    quasipolynomiallyBounded_of_le_poly
      (g := fun n => N_qr n + P_W n + S_Q n + N_max n + S_one n)
      (P := fun u => 70 * (u + 2) * (u + u + 2) +
        (2 * (u * u * (2 * (2 * (u * (2 * (u * (u + 2) + 2) + 1)) + 1 +
          (u + u * (u + 2) + 2)) + 1)) + 1 +
          32 * (max m 1 + 1) * (u * (u + u) + u + 1) * (u + u * u + u * (u + u) + 2) ^ 2))
      ((((hqp_Nqr.add hqp_PW).add hqp_SQ).add hqp_Nmax).add (hqp_Nmax.comp_two_pow_log_pow cE eE))
      (by fun_prop) fun n => by dsimp only [L_W, L_E, S_top, L_gate, B_max]; gcongr <;> omega
  obtain ⟨M_ew, hM_ew⟩ := eventually_atTop.mp (hqp_tot.eventually_le_two_pow_nthRoot hrw_pos)
  -- 5. Place `H ∈ NTIME(⌊2 ^ (n - (c₀ / 2) * n ^ δ)⌋₊)`, contradicting Žák (`hH_not`).
  refine hH_not (hsim (fun p =>
      ⟨max (q p.1) p.1.length,
        (ACC0Thr.AccThrCircuit.queryCertificate (D p.1) d_tot p.2).padInputs p.1.length⟩)
    c 2 M_ew
    (ACC0Thr.AccThrCircuit.computableInPolyTime_padQueryCertificate D R.addressBits_polyTime
      R.variableBits_polyTime hD d_tot)
    (fun x w => (ACC0Thr.AccThrCircuit.depth_padInputs_le _ _).trans
      (ACC0Thr.AccThrCircuit.depth_queryCertificate_le (D x) (by dsimp only [d_tot]; omega) w))
    (fun x _ => ⟨le_max_right _ _, max_le (hq_le x) (by dsimp only; omega)⟩)
    fun x hxM => ?_)
  have hiff :
      (∃ w : List Bool, w.length = 2 * 2 ^ Nat.nthRoot r_w x.length + 2 ∧
        ¬ ∃ z : BitString (max (q x) x.length),
          ((ACC0Thr.AccThrCircuit.queryCertificate (D x) d_tot w).padInputs x.length).eval
            m z 0 = true) ↔
      ∃ (W : Circuit Boolean.signature (r x) 1)
        (E : ACC0Thr.AccThrCircuit (q x) (SuccinctVerifier.badClause (D x) W).size),
        (ACC0Thr.AccThrCircuit.verifyQuery (SuccinctVerifier.badClause (D x) W) E).top.depth ≤
          d_tot ∧
        (Boolean.encCode W.code).length +
          (ACC0Thr.AccThrCircuit.encThrTopCode (E.thr, E.top.code)).length ≤
            2 ^ Nat.nthRoot r_w x.length ∧
        (∀ z, E.eval m z =
          (SuccinctVerifier.badClause (D x) W).program.eval Boolean.interpretation z) ∧
        (SuccinctVerifier.toCNF (D x)).eval
          (fun y => W.eval Boolean.interpretation y 0) = true := by
    rw [← ACC0Thr.AccThrCircuit.exists_cert_not_exists_eval_queryCertificate_iff m (D x) d_tot
      (2 ^ Nat.nthRoot r_w x.length)]
    exact exists_congr fun w => and_congr_right fun _ =>
      not_congr (ACC0Thr.AccThrCircuit.padInputs_exists_eval_iff m _ _)
  rw [hiff]
  constructor
  · intro hxH
    set n := x.length
    have hqx : q x ≤ N_qr n := hlin q hq_le x
    have hrx : r x ≤ N_qr n := hlin r hr_le x
    have hDx : (D x).size ≤ S_D n := hD_size x
    -- Build quasipolynomial De Morgan witness `W` from `R.witnessLanguage ∈ QuasiACC0Thr`
    set N := (delimit x).length + r x
    have hN_le : N ≤ N_in n := by
      have hfr := length_delimit x
      dsimp only [N, N_in]
      omega
    obtain ⟨kW, wW, θW, UW, hUW_sz, _, hUW_ev⟩ := hW_q N
    have hQW_le : 2 ^ (cW * (Nat.log 2 (N + 2)) ^ eW + cW) ≤ Q_W n :=
      hmono_qp cW eW hN_le
    obtain ⟨C_full, hCfull_ev, hCfull_sz⟩ :=
      ACC0Thr.AccThrCircuit.exists_deMorgan_of_realAccThr wW θW UW (hUW_sz.trans hQW_le)
    let W : Circuit Boolean.signature (r x) 1 :=
      C_full.comp (substituteCircuit (prependInputs
        (BitString.ofList (delimit x).length (delimit x))))
    have hW_size : W.size ≤ P_W n := by
      dsimp only [W]
      rw [Circuit.size_comp, size_substituteCircuit]
      have hlog : Nat.log 2 (N + 2) + 1 ≤ N_in n + 3 :=
        Nat.add_le_add_right ((Nat.log_le_self 2 (N + 2)).trans (by omega)) 1
      exact (Nat.add_comm 2 C_full.size).trans_le
        (Nat.add_le_add_right (hCfull_sz.trans (by gcongr)) 2)
    have hW_eval (y : BitString (r x)) :
        W.eval Boolean.interpretation y 0 =
          SAT.witnessBit (R.formula x, Cslib.BitString.binaryValue (List.ofFn y)) := by
      dsimp only [W]
      rw [Circuit.eval_comp, eval_substituteCircuit, substitute_prependInputs, hCfull_ev, hUW_ev,
        Bool.eq_iff_iff, Language.slice_eq_true_iff]
      have hof : List.ofFn (Fin.append (BitString.ofList (delimit x).length (delimit x)) y) =
          delimit x ++ List.ofFn y := by
        rw [List.ofFn_fin_append, BitString.ofFn_ofList rfl]
      rw [hof]
      exact R.delimit_append_mem_witnessLanguage_iff x y
    have hW_sat : (SuccinctVerifier.toCNF (D x)).eval
        (fun y => W.eval Boolean.interpretation y 0) = true := by
      rw [(SuccinctVerifier.eval_toCNF_eq_true_iff (D x) _).trans
        (CookLevin.Quasilinear.forall_eval_decodeClause_iff R
          (fun b => (D x).eval Boolean.interpretation b) (hDeval x) _)]
      have hsat := SAT.eval_witnessBit (show R.formula x ∈ SAT from (R.mem_iff x).1 hxH)
      rw [← hsat]
      refine Cslib.Logic.PL.CNF.eval_congr fun v hv => ?_
      obtain ⟨cl, hcl, s, hvs⟩ := Cslib.Logic.PL.CNF.mem_vars.1 hv
      rw [CookLevin.Quasilinear.PolySuccinctReduction.formula, List.mem_map] at hcl
      obtain ⟨i, -, rfl⟩ := hcl
      have hlt := R.clause_lt x i _ hvs
      rw [hW_eval, Cslib.BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hlt),
        Cslib.BitString.binaryValue_binaryWord]
    have hW_len : (Boolean.encCode W.code).length ≤ L_W n := by
      have h1 := Boolean.length_encCode_le W
      dsimp only [L_W]
      nlinarith
    -- Build single-bottom-`THR`-layer whole-query wire evaluator `E` for `Q = badClause (D x) W`
    set Q := SuccinctVerifier.badClause (D x) W
    have hQ_size : Q.size ≤ S_Q n := by
      have h1 : Q.size = (D x).size + 3 * W.size + 17 := SuccinctVerifier.size_badClause (D x) W
      dsimp only [S_Q]
      omega
    obtain ⟨E, hE_eval, hE_depth, hE_len⟩ :=
      ACC0Thr.AccThrCircuit.exists_wireEvaluatorAccThr_of_mono_eval hsE_mono hEval Q
    set N_qx := q x + 124 * (Q.size + 1) * (q x + Q.size + 2)
    have hNmax_le : N_qx ≤ N_max n := by dsimp only [N_qx, N_max]; gcongr
    have hSone_le : sE N_qx ≤ S_one n := hsE_mono hNmax_le
    have hBmax_le : N_qx * (N_qx + 2) ≤ B_max n := by dsimp only [B_max]; gcongr
    have hLgate_le : 2 * (N_qx * (2 * (N_qx * (N_qx + 2) + 2) + 1)) + 1 +
        (N_qx + N_qx * (N_qx + 2) + 2) ≤ L_gate n := by dsimp only [L_gate]; gcongr
    have hStop_le : Q.size * (sE N_qx + N_qx) ≤ S_top n := by dsimp only [S_top]; gcongr
    have hE_len_le : (ACC0Thr.AccThrCircuit.encThrTopCode (E.thr, E.top.code)).length ≤ L_E n :=
      hE_len.trans (by dsimp only [L_E]; gcongr)
    refine ⟨W, E,
      (ACC0Thr.AccThrCircuit.depth_verifyQuery_le Q E).trans (by dsimp only [d_tot]; omega),
      (Nat.add_le_add hW_len hE_len_le).trans (hM_ew n hxM),
      hE_eval, hW_sat⟩
  · rintro ⟨W, _, _, _, _, hsat⟩
    exact (hred x).2 ⟨fun y => W.eval Boolean.interpretation y 0, hsat⟩

end Cslib.Circuits.Boolean
