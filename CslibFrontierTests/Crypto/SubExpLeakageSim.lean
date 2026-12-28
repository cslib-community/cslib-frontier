/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SubExp.LeakageSim
public import CslibFrontier.Probability.PMF.Coin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Boundary and concrete witnesses for the CCL18 leakage simulation lemma

Exercises `Cslib.Crypto.SubExp.exists_leakageSim`, `exists_leakageSim_det`,
`exists_leakageSim_bit`, `exists_leakageSim_bit_det`, `exists_leakageSim_bit_of_indistinguishable`,
`leakageSimRounds`, and `leakageSimSize` on concrete and boundary instances:

1. **`w = 0`, `ell = 1` empty-input boundary**: a 1-bit leakage distribution paired with the unique
   0-bit input admits a simulator satisfying `CircuitIndistinguishableAt 1 4 (1 / 4)`.
2. **`w = 2`, `ell = 1` concrete parity leakage**: uniform 2-bit inputs with 1-bit XOR leakage at
   the JLS21 `sPRG` tolerance `ε = 1 / 10` and `s = 8`, verifying an explicit numerical De Morgan
   gate bound (`≤ 52000`) via `leakageSimSize_one_rounds_le`.
3. **`w = 2`, `ell = 2` multi-bit leakage**: deterministic 2-bit leakage `(x₀ ⊕ x₁, x₀ ∧ x₁)` at
   `s = 4`, `ε = 1 / 4`, verifying `CircuitIndistinguishableAt 4 4 (1 / 4)` and explicit gate bound
   (`≤ 37000`).
4. **`ell = 0` zero-leakage boundary**: verifies `leakageSimRounds 0 (1 / 2) = 1` and
   `exists_leakageSim` at `w = 1, ell = 0`.
5. **Hybrid transfer witness**: exercises `exists_leakageSim_bit_of_indistinguishable` on two
   distinct biased 1-bit distributions (`p = 0` vs `q = 1 / 16`) with nontrivial 1-bit leakage.
6. **Exact concrete circuit-size evaluation**: verifies `leakageSimSize` and
   `leakageSimSize_le_linear` on concrete parameters.
-/

public section

namespace CslibFrontierTests.Crypto.SubExpLeakageSim

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.SubExp
open scoped NNReal unitInterval

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-! ### 1. `w = 0`, `ell = 1` empty-input boundary witness -/

/-- At `w = 0`, `ell = 1`, a 1-bit biased leakage law paired with the unique 0-bit input admits a
bounded-size randomized simulator fooling size-`4` distinguishers within `1 / 4`. -/
theorem emptyInput_oneBit_boundary :
    let X0 : BitString 0 := fun i => i.elim0
    let μ : PMF (BitString 0 × Bool) :=
      (Cslib.Probability.PMF.coin ⟨1 / 2, by norm_num, by norm_num⟩).map fun b => (X0, b)
    ∃ sim : RandomizedCircuitSim 0 1,
      sim.sizeBound = leakageSimSize 1 4 (leakageSimRounds 1 (1 / 4)) ∧
      (sim.sizeBound : ℝ) ≤ 10600 ∧
      CircuitIndistinguishableAt 1 4 (1 / 4)
        (μ.map fun p => List.ofFn p.1 ++ [p.2])
        ((μ.map Prod.fst).bind fun x =>
          sim.law.map fun C => List.ofFn x ++ [C.eval interpretation x 0]) := by
  intro X0 μ
  obtain ⟨sim, hsize, hind⟩ := exists_leakageSim_bit μ 4 (ε := 1 / 4) (by norm_num)
  refine ⟨sim, hsize, ?_, hind⟩
  rw [hsize]
  have hle := leakageSimSize_one_rounds_le 4 (ε := 1 / 4) (by norm_num)
  have hlog : Real.log 2 ≤ 1 := log_two_le_one
  have hcoe : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  rw [hcoe] at hle
  refine hle.trans ?_
  norm_num
  linarith

/-! ### 2. `w = 2`, `ell = 1` deterministic parity leakage witness -/

/-- Concrete 1-bit leakage on uniform `BitString 2` (`f(x) = x₀ ⊕ x₁`) at the JLS21 `sPRG`
tolerance `ε = 1 / 10` and distinguisher size `s = 8`, with explicit gate bound `≤ 52000`. -/
theorem concrete_twoBit_parity_leakage :
    let X : PMF (BitString 2) := Cslib.Probability.PMF.uniformOfFintype (BitString 2)
    let f : BitString 2 → Bool := fun x => xor (x 0) (x 1)
    ∃ sim : RandomizedCircuitSim 2 1,
      sim.sizeBound = leakageSimSize 1 8 (leakageSimRounds 1 (1 / 10)) ∧
      (sim.sizeBound : ℝ) ≤ 52000 ∧
      CircuitIndistinguishableAt 3 8 (1 / 10)
        (X.map fun x => List.ofFn x ++ [f x])
        (X.bind fun x => sim.law.map fun C => List.ofFn x ++ [C.eval interpretation x 0]) := by
  intro X f
  obtain ⟨sim, hsize, hind⟩ := exists_leakageSim_bit_det X f 8 (ε := 1 / 10) (by norm_num)
  refine ⟨sim, hsize, ?_, hind⟩
  rw [hsize]
  have hle := leakageSimSize_one_rounds_le 8 (ε := 1 / 10) (by norm_num)
  have hlog : Real.log 2 ≤ 1 := log_two_le_one
  have hcoe : ((1 / 10 : ℝ≥0) : ℝ) = 1 / 10 := by norm_num
  rw [hcoe] at hle
  refine hle.trans ?_
  norm_num
  linarith

/-! ### 3. `w = 2`, `ell = 2` multi-bit leakage witness -/

/-- Concrete 2-bit deterministic leakage `f(x) = (x₀ ⊕ x₁, x₀ ∧ x₁)` on uniform `BitString 2` at
`s = 4`, `ε = 1 / 4`, verifying `CircuitIndistinguishableAt 4 4 (1 / 4)` and explicit gate bound
`≤ 37000`. -/
theorem concrete_multiBit_leakage :
    let X : PMF (BitString 2) := Cslib.Probability.PMF.uniformOfFintype (BitString 2)
    let f : BitString 2 → BitString 2 := fun x i => if i = 0 then xor (x 0) (x 1) else x 0 && x 1
    ∃ sim : RandomizedCircuitSim 2 2,
      sim.sizeBound = leakageSimSize 2 4 (leakageSimRounds 2 (1 / 4)) ∧
      (sim.sizeBound : ℝ) ≤ 37000 ∧
      CircuitIndistinguishableAt 4 4 (1 / 4)
        (jointLeakageDist (detLeakageJoint X f)) (sim.jointWordDist X) := by
  intro X f
  obtain ⟨sim, hsize, hind⟩ := exists_leakageSim_det X f 4 (ε := 1 / 4) (by norm_num)
  refine ⟨sim, hsize, ?_, hind⟩
  rw [hsize]
  have hle := leakageSimSize_rounds_le 2 4 (ε := 1 / 4) (by norm_num)
  have hlog : Real.log 2 ≤ 1 := log_two_le_one
  have hcoe : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  rw [hcoe] at hle
  refine hle.trans ?_
  norm_num
  linarith

/-! ### 4. `ell = 0` zero-leakage boundary witness -/

/-- At `ell = 0`, `leakageSimRounds 0 (1 / 2)` is exactly `1`, and `exists_leakageSim` produces a
size-`≤ leakageSimSize 0 3 1` simulator with `CircuitIndistinguishableAt 1 3 (1 / 2)`. -/
theorem zeroLeakage_boundary :
    leakageSimRounds 0 (1 / 2) = 1 ∧
      let μ : PMF (BitString 1 × BitString 0) :=
        Cslib.Probability.PMF.uniformOfFintype (BitString 1 × BitString 0)
      ∃ sim : RandomizedCircuitSim 1 0,
        sim.sizeBound = leakageSimSize 0 3 1 ∧
        CircuitIndistinguishableAt 1 3 (1 / 2)
          (jointLeakageDist μ) (sim.jointWordDist (μ.map Prod.fst)) := by
  have hrounds : leakageSimRounds 0 (1 / 2) = 1 := leakageSimRounds_zero (1 / 2)
  refine ⟨hrounds, ?_⟩
  intro μ
  obtain ⟨sim, hsize, hind⟩ := exists_leakageSim μ 3 (ε := 1 / 2) (by norm_num)
  rw [hrounds] at hsize
  exact ⟨sim, hsize, hind⟩

/-! ### 5. Hybrid transfer witness (`exists_leakageSim_bit_of_indistinguishable`) -/

/-- Biased 1-bit `BitString 1` distribution outputting `fun _ => true` with probability `p`. -/
noncomputable def biasedBitString1 (p : I) : PMF (BitString 1) :=
  (Cslib.Probability.PMF.coin p).map fun b _ => b

private theorem circuitIndistinguishableAt_biasedBitString1 {sizeBound : ℕ} {ε : ℝ≥0}
    {p q : I} (hdiff : |(p : ℝ) - q| ≤ ε) :
    CircuitIndistinguishableAt 1 sizeBound ε
      ((biasedBitString1 p).map List.ofFn) ((biasedBitString1 q).map List.ofFn) := by
  refine ⟨?_, ?_, fun D _ => ?_⟩
  · intro bs hbs
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    simp
  · intro bs hbs
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    simp
  · let f (b : Bool) : Bool := D.eval interpretation (toFixedBitString 1 [b]) 0
    have heval (r : I) :
        ((((biasedBitString1 r).map List.ofFn).map fun bs =>
          D.eval interpretation (toFixedBitString 1 bs) 0) true).toReal =
          (if f false then (1 : ℝ) else 0) +
            (r : ℝ) * ((if f true then (1 : ℝ) else 0) - (if f false then (1 : ℝ) else 0)) := by
      have hlist (b : Bool) : List.ofFn (fun _ : Fin 1 => b) = [b] := by simp [List.ofFn_succ]
      simp only [biasedBitString1, PMF.map_comp, PMF.map_apply, tsum_bool,
        Cslib.Probability.PMF.coin_apply, Function.comp_apply, hlist]
      rw [ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
      change (if true = f false then ENNReal.ofReal (1 - (r : ℝ)) else 0).toReal +
          (if true = f true then ENNReal.ofReal (r : ℝ) else 0).toReal = _
      cases f false <;> cases f true <;>
        simp [ENNReal.toReal_ofReal r.property.1,
          ENNReal.toReal_ofReal (sub_nonneg.mpr r.property.2)]
      ring
    apply NNReal.coe_le_coe.mp
    rw [coe_circuitDistinguishingAdvantage, heval p, heval q]
    have hfac : |((if f true then (1 : ℝ) else 0) - (if f false then (1 : ℝ) else 0))| ≤ 1 := by
      cases f true <;> cases f false <;> norm_num
    have hsub :
        (if f false then (1 : ℝ) else 0) +
            (p : ℝ) * ((if f true then (1 : ℝ) else 0) - (if f false then (1 : ℝ) else 0)) -
          ((if f false then (1 : ℝ) else 0) +
            (q : ℝ) * ((if f true then (1 : ℝ) else 0) - (if f false then (1 : ℝ) else 0))) =
          ((p : ℝ) - q) * ((if f true then (1 : ℝ) else 0) - (if f false then (1 : ℝ) else 0)) := by
      ring
    rw [hsub, abs_mul]
    calc |(p : ℝ) - q| * |(if f true then (1 : ℝ) else 0) - (if f false then (1 : ℝ) else 0)|
        ≤ |(p : ℝ) - q| * 1 := mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
      _ ≤ (ε : ℝ) := by linarith

/-- Concrete hybrid transfer witness exercising `exists_leakageSim_bit_of_indistinguishable` on two
distinct biased 1-bit distributions (`p = 0` vs `q = 1 / 16`) with correlated 1-bit leakage
`flag(x) = !(x 0)`. -/
theorem concrete_hybrid_bit_transfer_witness :
    let X : PMF (BitString 1) := biasedBitString1 ⟨0, by norm_num, by norm_num⟩
    let Y : PMF (BitString 1) := biasedBitString1 ⟨1 / 16, by norm_num, by norm_num⟩
    let μ : PMF (BitString 1 × Bool) := X.map fun x => (x, !(x 0))
    ∃ sim : RandomizedCircuitSim 1 1,
      sim.sizeBound = leakageSimSize 1 4 (leakageSimRounds 1 (1 / 4)) ∧
      CircuitIndistinguishableAt 2 4 (1 / 4 + 1 / 16)
        (μ.map fun p => List.ofFn p.1 ++ [p.2])
        (Y.bind fun x => sim.law.map fun C => List.ofFn x ++ [C.eval interpretation x 0]) := by
  intro X Y μ
  have hfst : μ.map Prod.fst = X := by
    simp only [μ, PMF.map_comp]
    exact PMF.map_id X
  refine exists_leakageSim_bit_of_indistinguishable (ε := 1 / 4) (δ := 1 / 16)
    (by norm_num) μ Y ?_
  rw [hfst]
  exact circuitIndistinguishableAt_biasedBitString1 (by norm_num)

/-! ### 6. Concrete exact circuit-size arithmetic check -/

/-- Exact concrete gate-count evaluation of `leakageSimSize` and `leakageSimSize_le_linear` at
`ell = 1`, `s = 10`, `k = 10`. -/
theorem leakageSimSize_concrete_check :
    leakageSimSize 1 10 10 = 10515 ∧
      leakageSimSize 1 10 10 ≤ 2 ^ 1 * (10 * (10 + 475) + 3 * 1 + 483) := by
  constructor
  · decide
  · exact leakageSimSize_le_linear 1 10 10

end CslibFrontierTests.Crypto.SubExpLeakageSim
